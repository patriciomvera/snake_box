import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s2452350 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 123154966773776) (lf 155655) (lf 155655)) (lf 11342766215) (lf 14564270217) (lf 139104396091597)) (node (node (lf 1171471) (lf 105565330604086) (lf 1171471) (lf 1171471)) (lf 63225610002451) (lf 7718215763) (lf 16712130803)) (node (node (lf 100615582834835) (lf 16107044965) (lf 100615582834835) (lf 100615582834835)) (lf 66524816023607) (lf 1558296054712647706) (lf 3244315)) (node (lf 157232310468622) (lf 103916399599773) (lf 1013431976714698912) (lf 3162451))) (node (node (node (lf 4764917767) (lf 123155503644696) (lf 4764917767) (lf 4764917767)) (lf 89464347826477860678582280) (lf 5436448781) (lf 7584161873)) (node (node (lf 7674566190327676371080) (lf 12483076154) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8929043885775664726162) (lf 7852466261) (lf 136905641238745)) (node (node (lf 119309428072601) (lf 16912449642) (lf 119309428072601) (lf 119309428072601)) (lf 136902151184567) (lf 68725987057755) (lf 3162407)) (node (lf 53328528777241) (lf 1441187618913452064) (lf 2007269) (lf 3408225))) (node (node (node (lf 110511187435657) (lf 15369207836) (lf 110511187435657) (lf 110511187435657)) (lf 1417261) (lf 14966939847) (lf 135806129692851)) (node (node (lf 12013707411) (lf 133053792796736) (lf 12013707411) (lf 12013707411)) (lf 12685090997) (lf 188022394601542) (lf 139104664527037)) (node (lf 3959644171) (lf 33539064487963) (lf 123709890977997) (lf 3522871)) (node (lf 123708011454617) (lf 11953940565911115726914) (lf 1108012517094375590) (lf 3309935))) (node (node (node (lf 10403045515) (lf 15033172003) (lf 10403045515) (lf 10403045515)) (lf 11409866894) (lf 14027432081) (lf 112434676543674628493180980)) (node (node (lf 117108257235091) (lf 131956025983066) (lf 117108257235091) (lf 117108257235091)) (lf 101717107859607) (lf 136904298930389) (lf 3326211)) (node (lf 85837127663781805736280076) (lf 68723839311931) (lf 9298167940976408625308) (lf 3506497)) (node (lf 10773348927599370633250) (lf 5436416071) (lf 7315742819) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 131951059927056) (lf 1204359) (lf 1204359)) (lf 12282290311) (lf 58829979623499) (lf 1135039063399366860)) (node (node (lf 9731956875) (lf 12214640694) (lf 9731956875) (lf 9731956875)) (lf 102816619602099) (lf 102158438020455122562727954) (lf 16577880247)) (node (node (lf 100065759912070) (lf 16643981413) (lf 100065759912070) (lf 100065759912070)) (lf 35737953542169) (lf 121510733439179) (lf 3522845)) (node (lf 2214830105) (lf 139101174472885) (lf 63229100089443) (lf 3424599))) (node (node (node (lf 11208351879) (lf 10201415704) (lf 11208351879) (lf 11208351879)) (lf 15637881001) (lf 15906480331) (lf 132506990739664)) (node (node (lf 936836693155217544) (lf 131953878499386) (lf 936836693155217544) (lf 936836693155217544)) (lf 4094074931) (lf 7852433429) (lf 1121531563521933528)) (node (node (lf 7969822190145161576596) (lf 136355683172466) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106115288703129) (lf 68725718605901) (lf 3375401)) (node (lf 35736342700049) (lf 106115490054304) (lf 6912794663) (lf 3539297))) (node (node (node (lf 1138699) (lf 133051376877596) (lf 1138699) (lf 1138699)) (lf 7315234859) (lf 122059750981830) (lf 1108019665061036210)) (node (node (lf 14161207443) (lf 15033172035) (lf 14161207443) (lf 14161207443)) (lf 16443220149) (lf 1777753) (lf 139104597409980)) (node (lf 102814874558611) (lf 1414162721943142426) (lf 121510733455517) (lf 3309881)) (node (lf 1008911880453062808) (lf 1745101) (lf 136905372803303) (lf 3424627))) (node (node (node (lf 13624369291) (lf 15436374118) (lf 13624369291) (lf 13624369291)) (lf 1360014) (lf 16175079633) (lf 136905641320629)) (node (node (lf 117108525703317) (lf 15033213024) (lf 117108525703317) (lf 117108525703317)) (lf 135801968418983) (lf 123709622395033) (lf 3547567)) (node (lf 121508719763613) (lf 68723570860077) (lf 1843297) (lf 3195205)) (node (lf 1417385) (lf 7047094345) (lf 59930564976683) (lf 3416479)))) (node (node (node (node (lf 1335443) (lf 85772107743256) (lf 1335443) (lf 1335443)) (lf 1384489) (lf 14698504331) (lf 925803)) (node (node (lf 1187983) (lf 131953610063926) (lf 1187983) (lf 1187983)) (lf 133603213615283) (lf 133605361344659) (lf 66528305946681)) (node (node (lf 84628054252200188107210760) (lf 15435907174) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 66524816023577) (lf 999920078253867210) (lf 3490079)) (node (lf 2214797329) (lf 139100905971869) (lf 133056209641634) (lf 3359067))) (node (node (node (lf 13356032135) (lf 138548666662936) (lf 13356032135) (lf 13356032135)) (lf 58827831877675) (lf 15906611405) (lf 132506990739664)) (node (node (lf 3422724115) (lf 12885450816) (lf 3422724115) (lf 3422724115)) (lf 7852204085) (lf 14295916693) (lf 1121530463204868280)) (node (lf 1269787) (lf 136902151184553) (lf 53332555767837) (lf 3162419)) (node (lf 88521223381137) (lf 12953518240) (lf 135805324288167) (lf 3211625))) (node (node (node (lf 1812062219) (lf 12215148598) (lf 1812062219) (lf 1812062219)) (lf 7315365933) (lf 122059348295822) (lf 1108019114164240562)) (node (node (lf 7748434236364146507923) (lf 16241279043) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 31339772698647) (lf 8120967257) (lf 2015454)) (node (lf 120409073885339) (lf 103366643826858) (lf 139103322218709) (lf 3440955)) (node (lf 352291) (lf 1630279) (lf 136904835915945) (lf 3342709))) (node (node (node (lf 24740957921293) (lf 16107462768) (lf 24740957921293) (lf 24740957921293)) (lf 35737416572945) (lf 123709085556881) (lf 139104933028053)) (node (node (lf 3691192343) (lf 131956428636256) (lf 3691192343) (lf 3691192343)) (lf 9076626847213796245654) (lf 1008925627771322520) (lf 3227925)) (node (lf 6936696433977169445004) (lf 68723839311901) (lf 1585320401323098144) (lf 3342661)) (node (lf 1876141) (lf 14027399367) (lf 13355929156955920744490) (lf 3383707)))) (node (node (node (node (lf 2617319431) (lf 102264782405656) (lf 2617319431) (lf 2617319431)) (lf 3825606697) (lf 6241755211) (lf 1974385)) (node (node (lf 44531361898509) (lf 105565599039546) (lf 44531361898509) (lf 44531361898509)) (lf 133602945163411) (lf 133055538421906) (lf 1693419987324829752)) (node (node (lf 101715094462601) (lf 138553901154406) (lf 101715094462601) (lf 101715094462601)) (lf 101717107974297) (lf 999919527894007962) (lf 3227941)) (node (lf 6509830161) (lf 9298010295745849426076) (lf 958565) (lf 3539291))) (node (node (node (lf 22541666230281) (lf 105563585773596) (lf 22541666230281) (lf 22541666230281)) (lf 11611234443) (lf 14027415695) (lf 1666395641519816754)) (node (node (lf 5570256915) (lf 15369502784) (lf 5570256915) (lf 5570256915)) (lf 12416622771) (lf 16443482325) (lf 1711436585663037500)) (node (lf 6107144219) (lf 9150449853405433594024) (lf 68725718491165) (lf 3359031)) (node (lf 123705863938193) (lf 811075) (lf 1108013067185963174) (lf 3244397))) (node (node (node (lf 5033385995) (lf 12886237248) (lf 5033385995) (lf 5033385995)) (lf 12684992653) (lf 53331750363153) (lf 66528306159669)) (node (node (lf 10182981059645284720658) (lf 14630559834) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 1396146124410372118) (lf 8120901657) (lf 3227907)) (node (lf 981870491076804746) (lf 1548349) (lf 139103322218653) (lf 3350935)) (node (lf 1400995) (lf 13490512007) (lf 136904835670185) (lf 3424633))) (node (node (node (lf 112710479126669) (lf 16644333688) (lf 112710479126669) (lf 112710479126669)) (lf 1466419) (lf 132505178546321) (lf 9298276040563618513076)) (node (node (lf 188435) (lf 15435874405) (lf 188435) (lf 188435)) (lf 35737953558581) (lf 51133398278219) (lf 3375385)) (node (lf 8117414155484147122316) (lf 106115557187741) (lf 123709890961569) (lf 3342663)) (node (lf 30239321546759) (lf 14564335817) (lf 68727060930637) (lf 100065222246416))))) (node (node (node (node (node (lf 548871) (lf 15369109520) (lf 548871) (lf 548871)) (lf 15503532199) (lf 15638012041) (lf 139104396091565)) (node (node (lf 1140973579) (lf 12214362166) (lf 1140973579) (lf 1140973579)) (lf 92484965266054652776169490) (lf 7718264915) (lf 16712130791)) (node (node (lf 100615582834823) (lf 16108003440) (lf 100615582834823) (lf 100615582834823)) (lf 31339772715033) (lf 1558296054712582170) (lf 3391773)) (node (lf 157232310435854) (lf 139100906021037) (lf 1013431976446263456) (lf 3277139))) (node (node (node (lf 4765048839) (lf 10201374744) (lf 4765048839) (lf 4765048839)) (lf 12416524455) (lf 7315496973) (lf 7584161841)) (node (node (lf 936828446616682632) (lf 15369453626) (lf 936828446616682632) (lf 936828446616682632)) (lf 8929061900174174208146) (lf 5973385237) (lf 136905641238713)) (node (node (lf 119309428007049) (lf 133057014022256) (lf 119309428007049) (lf 119309428007049)) (lf 101717107875993) (lf 53332555816989) (lf 3260711)) (node (lf 35736342732817) (lf 1441187618913386528) (lf 1892455) (lf 3440993))) (node (node (node (lf 110512261243017) (lf 126454307012636) (lf 110512261243017) (lf 110512261243017)) (lf 3288703019) (lf 13624729743) (lf 134706483716275)) (node (node (lf 14161191059) (lf 136352327729216) (lf 14161191059) (lf 14161191059)) (lf 12416622741) (lf 188022394601494) (lf 139104664395965)) (node (lf 6107127819) (lf 1414163272303001642) (lf 139103322218715) (lf 3178809)) (node (lf 123708011454609) (lf 1679561) (lf 1908841) (lf 3482023))) (node (node (node (lf 11476787339) (lf 15033720928) (lf 11476787339) (lf 11476787339)) (lf 1392806) (lf 15101206729) (lf 112434676557187076642734132)) (node (node (lf 99516339626131) (lf 133055537627226) (lf 99516339626131) (lf 99516339626131)) (lf 135802102669479) (lf 123709622493337) (lf 3350935)) (node (lf 85837127663781805736230924) (lf 33539064504349) (lf 15101321435) (lf 3522881)) (node (lf 1384611) (lf 5973286983) (lf 7315742795) (lf 3219847)))) (node (node (node (node (lf 1335431) (lf 133050571571216) (lf 1335431) (lf 1335431)) (lf 15503646887) (lf 58829979607051) (lf 1135039063399366828)) (node (node (lf 9731956875) (lf 15369420854) (lf 9731956875) (lf 9731956875)) (lf 100617462112403) (lf 133605361361107) (lf 16577781943)) (node (node (lf 100065692762246) (lf 16644874360) (lf 100065692762246) (lf 100065692762246)) (lf 66524816023605) (lf 121510733439131) (lf 3359007)) (node (lf 2214830097) (lf 106115557073053) (lf 106993846205060452603936802) (lf 3490135))) (node (node (node (lf 13355835527) (lf 131951596797976) (lf 13355835527) (lf 13355835527)) (lf 15637749897) (lf 14832771277) (lf 16175169768)) (node (node (lf 1204243) (lf 133053390143546) (lf 1204243) (lf 1204243)) (lf 7852171315) (lf 14564368595) (lf 1121531563521933496)) (node (node (lf 7969822186296669536392) (lf 138554706460786) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136902151184565) (lf 51133398229021) (lf 3244331)) (node (lf 53328528744465) (lf 12953551032) (lf 128108608643271) (lf 3162467))) (node (node (node (lf 1006739467) (lf 136349911810076) (lf 1006739467) (lf 1006739467)) (lf 4094042157) (lf 114362766901390) (lf 1108019665060905138)) (node (node (lf 12013756563) (lf 15435874371) (lf 12013756563) (lf 12013756563)) (lf 9002857885867424759956) (lf 6510288981) (lf 139104597278908)) (node (lf 120407060603027) (lf 103916399648939) (lf 139103053766861) (lf 3326265)) (node (lf 1008911880453062800) (lf 1876173) (lf 132506789404873) (lf 3506547))) (node (node (node (lf 13624500363) (lf 868387) (lf 13624500363) (lf 13624500363)) (lf 11409866894) (lf 15101206673) (lf 139104664576213)) (node (node (lf 954862087519248530) (lf 15369764960) (lf 954862087519248530) (lf 954862087519248530)) (lf 828762948696850582) (lf 136904298930329) (lf 3383707)) (node (lf 121506572181645) (lf 68723570860061) (lf 53332555800657) (lf 3227973)) (node (lf 1482921) (lf 5436416009) (lf 7181459531) (lf 3441021)))) (node (node (node (node (lf 89070240874630) (lf 10200834072) (lf 89070240874630) (lf 89070240874630)) (lf 3288670247) (lf 119860459298954) (lf 925799)) (node (node (lf 1171595) (lf 133053121708086) (lf 1171595) (lf 1171595)) (lf 133602810945683) (lf 133055538430163) (lf 1693419988130267224)) (node (node (lf 101715094462613) (lf 131956831289446) (lf 101715094462613) (lf 101715094462613)) (lf 66524279021593) (lf 8191345281055680184474) (lf 3522847)) (node (lf 4362346521) (lf 139100905906333) (lf 827491) (lf 3391835))) (node (node (node (lf 7305658333200028598407) (lf 10940022812) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 58827831861259) (lf 14832738445) (lf 1990771)) (node (node (lf 1812127763) (lf 119859653066816) (lf 1812127763) (lf 1812127763)) (lf 4094074901) (lf 14832836821) (lf 2072701)) (node (lf 1946378259) (lf 136902151184537) (lf 68725987057741) (lf 3277107)) (node (lf 106113677893785) (lf 581699) (lf 128108608413863) (lf 3309929))) (node (node (node (lf 2885804043) (lf 12482723875) (lf 2885804043) (lf 2885804043)) (lf 12684992683) (lf 1712209) (lf 2007157)) (node (node (lf 1220629) (lf 16643981379) (lf 1220629) (lf 1220629)) (lf 1396146674501828646) (lf 6510288921) (lf 3162371)) (node (lf 120409073868947) (lf 103366643826842) (lf 123709890928797) (lf 3473723)) (node (lf 417827) (lf 6912811079) (lf 136905372803273) (lf 3252619))) (node (node (node (lf 42333143965709) (lf 16241279011) (lf 42333143965709) (lf 42333143965709)) (lf 62126769446953) (lf 132505178579089) (lf 139104933028021)) (node (node (lf 204823) (lf 133055940280416) (lf 204823) (lf 204823)) (lf 1107986675685179542) (lf 1117012018828214424) (lf 3277077)) (node (lf 8117288054694580748428) (lf 68723570745373) (lf 1585320401323032608) (lf 3162439)) (node (lf 1876149) (lf 14564270279) (lf 1941613) (lf 83572547584016)))) (node (node (node (node (lf 1543626759) (lf 105563317338136) (lf 1543626759) (lf 1543626759)) (lf 3288670217) (lf 5167996941) (lf 7584194665)) (node (node (lf 44533509398543) (lf 12482797626) (lf 44533509398543) (lf 44533509398543)) (lf 133603213598867) (lf 1744981) (lf 136905775554777)) (node (node (lf 119309428007063) (lf 16107044970) (lf 119309428007063) (lf 119309428007063)) (lf 136901614297269) (lf 1810525) (lf 3260709)) (node (lf 6510092321) (lf 9298023808193998979228) (lf 1876195) (lf 3244381))) (node (node (node (lf 40133852274697) (lf 10469531676) (lf 40133852274697) (lf 40133852274697)) (lf 102815948431499) (lf 14966988999) (lf 1666395641519685682)) (node (node (lf 5570453523) (lf 126456722931776) (lf 5570453523) (lf 5570453523)) (lf 12685058227) (lf 14832803989) (lf 1711436585662906428)) (node (lf 50031738724379) (lf 9150418326558640242840) (lf 105181121517887267174711324) (lf 3408183)) (node (lf 123708011454621) (lf 598083) (lf 1044962122311188646) (lf 3309933))) (node (node (node (lf 5033517067) (lf 1335363) (lf 5033517067) (lf 5033517067)) (lf 15906349229) (lf 62128917192721) (lf 68727597867093)) (node (node (lf 10182981059645553156114) (lf 15369715802) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 101717107957927) (lf 66526963769417) (lf 3260675)) (node (lf 1286173) (lf 35738222026805) (lf 139103053717661) (lf 3375425)) (node (lf 1466531) (lf 15503777927) (lf 8855486620552901755048) (lf 3449251))) (node (node (node (lf 112711552966797) (lf 16912449571) (lf 112711552966797) (lf 112711552966797)) (lf 63225610018867) (lf 132506252353681) (lf 9150688575524852891828)) (node (node (lf 3691175943) (lf 15436914790) (lf 3691175943) (lf 3691175943)) (lf 66524279136309) (lf 51133398278171) (lf 3424537)) (node (lf 8117414157133615890572) (lf 139101174472891) (lf 123709622460577) (lf 3162443)) (node (lf 56628540137479) (lf 15638077641) (lf 68727060930605) (lf 102264245534736))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 126453501706256) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 100616656707719) (lf 8560262142083443769480) (lf 132507057627309)) (node (node (lf 1140973575) (lf 119858981978166) (lf 1140973575) (lf 1140973575)) (lf 92487031301390908245950482) (lf 6107586579) (lf 16712130743)) (node (node (lf 83573018345606) (lf 16241279077) (lf 83573018345606) (lf 83573018345606)) (lf 66524279136297) (lf 1558295504352788506) (lf 3440925)) (node (lf 157231907782670) (lf 139100906021021) (lf 1013430876934635680) (lf 3359063))) (node (node (node (lf 11208302727) (lf 15369175064) (lf 11208302727) (lf 11208302727)) (lf 11342766217) (lf 14027432139) (lf 7583965233)) (node (node (lf 936836693155233932) (lf 126456320278586) (lf 936836693155233932) (lf 936836693155233932)) (lf 1482805) (lf 7852499029) (lf 136905641107641)) (node (node (lf 6789122479188201341064) (lf 136355548954736) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614297257) (lf 68725718605909) (lf 3309863)) (node (lf 53328528777233) (lf 1441187618644951072) (lf 7047274567) (lf 3490145))) (node (node (node (lf 900812294115631238) (lf 10469851164) (lf 900812294115631238) (lf 900812294115631238)) (lf 4094009387) (lf 14966939791) (lf 135805995212979)) (node (node (lf 10403111059) (lf 138551351017536) (lf 10403111059) (lf 10403111059)) (lf 16443187381) (lf 188022394503190) (lf 139104127525053)) (node (lf 6107389979) (lf 1414163272303001626) (lf 123709890977949) (lf 3211577)) (node (lf 864779649611399312) (lf 1745097) (lf 66528037642343) (lf 3359091))) (node (node (node (lf 13624270987) (lf 1876131) (lf 13624270987) (lf 13624270987)) (lf 11409866894) (lf 16174948553) (lf 139104933028083)) (node (node (lf 117108525670547) (lf 136354072559706) (lf 117108525670547) (lf 117108525670547)) (lf 135802102669463) (lf 136903762026649) (lf 3449251)) (node (lf 121506840682651) (lf 68723570860085) (lf 1843423) (lf 3547567)) (node (lf 1417379) (lf 7047028807) (lf 7315742763) (lf 3375485)))) (node (node (node (node (lf 1204363) (lf 136349106503696) (lf 1204363) (lf 1204363)) (lf 15503515783) (lf 12175328511995280900106) (lf 1080994217999302828)) (node (node (lf 9731956871) (lf 126456051843126) (lf 9731956871) (lf 9731956871)) (lf 133602945179827) (lf 120410819158163) (lf 1117028513516142774)) (node (node (lf 1253401) (lf 16912449637) (lf 1253401) (lf 1253401)) (lf 35737953443865) (lf 121510733373595) (lf 3408159)) (node (lf 4362346525) (lf 139101174472877) (lf 126459139874978) (lf 3539287))) (node (node (node (lf 11208417415) (lf 133051108442136) (lf 11208417415) (lf 11208417415)) (lf 1044936279962468488) (lf 15906513101) (lf 16175169744)) (node (node (lf 1543675923) (lf 136351925076026) (lf 1543675923) (lf 1543675923)) (lf 4094107701) (lf 14832804051) (lf 1121531563521802424)) (node (node (lf 7969822190145161576584) (lf 138555109113976) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136901614280857) (lf 68725718605853) (lf 3326251)) (node (lf 53330676293657) (lf 106115490054304) (lf 128108608643239) (lf 3342691))) (node (node (node (lf 2885787659) (lf 138548935098396) (lf 2885787659) (lf 2885787659)) (lf 3288702989) (lf 122059750981774) (lf 9076897096180008894642)) (node (node (lf 14161240211) (lf 868419) (lf 14161240211) (lf 14161240211)) (lf 1499191) (lf 5973385241) (lf 139104060407996)) (node (lf 102814874558603) (lf 103916399583387) (lf 121510733389981) (lf 3359035)) (node (lf 1008911880453030032) (lf 1876181) (lf 132506789404841) (lf 3539315))) (node (node (node (lf 7453250302387237781643) (lf 1335402) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 35737416605713) (lf 16174948497) (lf 139104664576181)) (node (node (lf 1237015) (lf 126458870415456) (lf 1237015) (lf 1237015)) (lf 1107986675685277862) (lf 136903761928345) (lf 3244303)) (node (lf 121508719730837) (lf 68723839311925) (lf 53332555800609) (lf 3260741)) (node (lf 1876137) (lf 7047159881) (lf 7181459499) (lf 3506557)))) (node (node (node (node (lf 1105927) (lf 10939990040) (lf 1105927) (lf 1105927)) (lf 3825541159) (lf 1679437) (lf 876647)) (node (node (lf 1171591) (lf 136351656640566) (lf 1171591) (lf 1171591)) (lf 102816619585683) (lf 119860996235410) (lf 1693419988130267192)) (node (node (lf 88520954929289) (lf 133056342933606) (lf 88520954929289) (lf 88520954929289)) (lf 94300641436780481642561560) (lf 999920078253867162) (lf 3178789)) (node (lf 6509830169) (lf 7084401006900703232156) (lf 860261) (lf 3440987))) (node (node (node (lf 13745036271623) (lf 100066027552796) (lf 13745036271623) (lf 13745036271623)) (lf 10994736873683535806474) (lf 15906480269) (lf 64329148424243)) (node (node (lf 5570224147) (lf 123158187999296) (lf 5570224147) (lf 5570224147)) (lf 7852236853) (lf 16443449557) (lf 68727329235005)) (node (lf 1946378251) (lf 136901614182553) (lf 53332555702301) (lf 3309875)) (node (lf 123705863938201) (lf 614467) (lf 135805189808295) (lf 3391851))) (node (node (node (lf 5033287691) (lf 12483584058) (lf 5033287691) (lf 5033287691)) (lf 11611234445) (lf 62128917192781) (lf 68727597867123)) (node (node (lf 15944596496403) (lf 16912449603) (lf 15944596496403) (lf 15944596496403)) (lf 1396146674501828630) (lf 8120901705) (lf 3187075)) (node (lf 120409073868939) (lf 103366643761306) (lf 139103322218701) (lf 3506491)) (node (lf 811043) (lf 12027736542807803314182) (lf 136905372803241) (lf 3375481))) (node (node (node (lf 86321394720907) (lf 16241680498) (lf 86321394720907) (lf 86321394720907)) (lf 62126769446929) (lf 132506252353737) (lf 139104664330421)) (node (node (lf 3691192343) (lf 136354475212896) (lf 3691192343) (lf 3691192343)) (lf 1107986125593821334) (lf 1117015867454455960) (lf 3293461)) (node (lf 8117414157133615939732) (lf 106115557187765) (lf 1585320401054597152) (lf 3211591)) (node (lf 1026919682631073954) (lf 15638012103) (lf 68727060930667) (lf 85771570872336)))) (node (node (node (node (lf 2617368583) (lf 10201096216) (lf 2617368583) (lf 2617368583)) (lf 7046832169) (lf 6241787981) (lf 7584194641)) (node (node (lf 114909770817679) (lf 119859250413626) (lf 114909770817679) (lf 114909770817679)) (lf 6863008549520194945170) (lf 6241820755) (lf 136905775456473)) (node (node (lf 101715094446217) (lf 16241279082) (lf 101715094446217) (lf 101715094446217)) (lf 106115288719529) (lf 53332555817045) (lf 3309861)) (node (lf 18143888220177) (lf 1581121) (lf 1908965) (lf 3318163))) (node (node (node (lf 84122371432583) (lf 119857237147676) (lf 84122371432583) (lf 84122371432583)) (lf 12550758539) (lf 14027382927) (lf 1666395090623021106)) (node (node (lf 10134659219) (lf 12885770304) (lf 10134659219) (lf 10134659219)) (lf 12148170901) (lf 16443416725) (lf 1711436585126035516)) (node (lf 3959644179) (lf 9150449853405299277976) (lf 105181121531399715324264476) (lf 3424567)) (node (lf 106113677861009) (lf 630857) (lf 9076843046387410583718) (lf 3342701))) (node (node (node (lf 10403029131) (lf 14630469667) (lf 10403029131) (lf 10403029131)) (lf 15906218125) (lf 15101206733) (lf 68727597867061)) (node (node (lf 86321931657363) (lf 126458467762266) (lf 86321931657363) (lf 86321931657363)) (lf 101717107957911) (lf 66526963769369) (lf 3285391)) (node (lf 85837127537679366701088780) (lf 35738222026797) (lf 139103053652125) (lf 3408193)) (node (lf 1859747) (lf 126457260597382) (lf 9150634525732254580904) (lf 3506553))) (node (node (node (lf 918828891648401546) (lf 16912769148) (lf 918828891648401546) (lf 918828891648401546)) (lf 63225878454323) (lf 1728595) (lf 9298262528114529304756)) (node (node (lf 188423) (lf 868453) (lf 188423) (lf 188423)) (lf 35737953558569) (lf 51133398212635) (lf 3490073)) (node (lf 1288047087359016974) (lf 103916399665309) (lf 1013431976714764496) (lf 3244363)) (node (lf 10847144904496058220550) (lf 14027399305) (lf 68726792233005) (lf 105562780467216))))) (node (node (node (node (node (lf 1138823) (lf 9664544784) (lf 1138823) (lf 1138823)) (lf 127005875314855) (lf 1663051) (lf 139104127393965)) (node (node (lf 1215980696489771014) (lf 123157516910646) (lf 1215980696489771014) (lf 1215980696489771014)) (lf 92487031319405306755432466) (lf 7718199315) (lf 16577880295)) (node (node (lf 100065759912082) (lf 16242221170) (lf 100065759912082) (lf 100065759912082)) (lf 66524279136281) (lf 122610379350227) (lf 3490077)) (node (lf 1318945) (lf 106115557138589) (lf 1859683) (lf 3408215))) (node (node (node (lf 10134610055) (lf 126454038577176) (lf 10134610055) (lf 10134610055)) (lf 15637749927) (lf 14832738507) (lf 132507057856721)) (node (node (lf 936836693155233928) (lf 12483117114) (lf 936836693155233928) (lf 936836693155233928)) (lf 3825639475) (lf 6241820693) (lf 136904835801273)) (node (node (lf 7969714099905612644488) (lf 138554572243056) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136901614297241) (lf 51133398294557) (lf 3326247)) (node (lf 53330676293661) (lf 106115557171361) (lf 6913024071) (lf 3514795))) (node (node (node (lf 900812294652502150) (lf 131951865233436) (lf 900812294652502150) (lf 900812294652502150)) (lf 3020251149) (lf 14966907023) (lf 1108019665061036242)) (node (node (lf 12013723795) (lf 14630469699) (lf 12013723795) (lf 12013723795)) (lf 12685058197) (lf 188021991850006) (lf 139104597410012)) (node (lf 85232590957988797898440714) (lf 1414163272302936090) (lf 139103053766869) (lf 3277113)) (node (lf 1008894837687255184) (lf 1876169) (lf 108807456308923179341512744) (lf 3391859))) (node (node (node (lf 11476885643) (lf 15435874339) (lf 11476885643) (lf 11476885643)) (lf 1392782) (lf 14027399313) (lf 136905641320661)) (node (node (lf 99516339658901) (lf 138553095848026) (lf 99516339658901) (lf 99516339658901)) (lf 100617327796375) (lf 136904298930377) (lf 3514795)) (node (lf 103914654638229) (lf 33539064438813) (lf 1827035) (lf 3178821)) (node (lf 1482915) (lf 5973352521) (lf 59930565173323) (lf 3391869)))) (node (node (node (node (lf 1335435) (lf 138548129792016) (lf 1335435) (lf 1335435)) (lf 8486322021408760414342) (lf 14698520779) (lf 1135037413527748780)) (node (node (lf 9731956871) (lf 12214681654) (lf 9731956871) (lf 9731956871)) (lf 102816485367955) (lf 133604958691475) (lf 2039929)) (node (node (lf 84628054252200188107210772) (lf 16913309820) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 66524816023593) (lf 122610245066907) (lf 3440927)) (node (lf 6509830173) (lf 139101174472861) (lf 1089997568963535010) (lf 3211609))) (node (node (node (lf 13355901063) (lf 136349643374616) (lf 13355901063) (lf 13355901063)) (lf 1400875) (lf 14027432077) (lf 16175136976)) (node (node (lf 1812111379) (lf 138550948364346) (lf 1812111379) (lf 1812111379)) (lf 3825639445) (lf 16443416787) (lf 1121531562716496056)) (node (lf 7969822190145161560200) (lf 106115288604825) (lf 68725987057749) (lf 3211569)) (node (lf 53330676293649) (lf 12953551008) (lf 135805324288199) (lf 3178857))) (node (node (node (lf 5033271307) (lf 12214255651) (lf 5033271307) (lf 5033271307)) (lf 7315267629) (lf 122059750949006) (lf 1099011914909499570)) (node (node (lf 14161436819) (lf 16107044931) (lf 14161436819) (lf 14161436819)) (lf 31339772796951) (lf 6510288969) (lf 2023647)) (node (lf 120407060603019) (lf 102816351084699) (lf 139103053766813) (lf 3391803)) (node (lf 319523) (lf 125358554317000) (lf 136904835915977) (lf 3309941))) (node (node (node (lf 15944059559947) (lf 16107044899) (lf 15944059559947) (lf 15944059559947)) (lf 62126769446957) (lf 132506252353741) (lf 134706483601589)) (node (node (lf 1677910035) (lf 15033253984) (lf 1677910035) (lf 1677910035)) (lf 1107986675685277846) (lf 1117015867454554312) (lf 3178773)) (node (lf 121508719730829) (lf 68723839311917) (lf 1585320401323098192) (lf 3293509)) (node (lf 1482925) (lf 7047028745) (lf 7181262891) (lf 3539325)))) (node (node (node (node (lf 1006706695) (lf 100065759117336) (lf 1006706695) (lf 1006706695)) (lf 7046766631) (lf 5436448843) (lf 201218144944230)) (node (node (lf 26939175854093) (lf 138550679928886) (lf 26939175854093) (lf 26939175854093)) (lf 133603213631667) (lf 133055135768722) (lf 1693419988130136120)) (node (node (lf 119307817394327) (lf 136354877866086) (lf 119307817394327) (lf 119307817394327)) (lf 106115288719541) (lf 999920078253801626) (lf 3195173)) (node (lf 4362346513) (lf 9298023808194401697964) (lf 893029) (lf 3490139))) (node (node (node (lf 40133315338247) (lf 102265050841116) (lf 40133315338247) (lf 40133315338247)) (lf 12550774955) (lf 14027415751) (lf 1666395641519816786)) (node (node (lf 3422773267) (lf 12885729344) (lf 3422773267) (lf 3422773267)) (lf 7852171285) (lf 14564368533) (lf 1711436585663037532)) (node (lf 3959660571) (lf 7084382990303170461848) (lf 68725987057693) (lf 3326259)) (node (lf 106113677893777) (lf 680003) (lf 1108013067185963206) (lf 3457387))) (node (node (node (lf 2885902347) (lf 12885426211) (lf 2885902347) (lf 2885902347)) (lf 15906218155) (lf 53331750395921) (lf 66528306159701)) (node (node (lf 46731190542357) (lf 123159932829786) (lf 46731190542357) (lf 46731190542357)) (lf 1396146674501730326) (lf 5973286937) (lf 3195139)) (node (lf 837755303000948874) (lf 102816283967642) (lf 123709890863261) (lf 3522875)) (node (lf 1368227) (lf 15503794375) (lf 132506789159081) (lf 3408249))) (node (node (node (lf 95118293082253) (lf 16643981347) (lf 95118293082253) (lf 95118293082253)) (lf 11216124826914660876304) (lf 123709085524113) (lf 9298276040563618513108)) (node (node (lf 3691175955) (lf 138553498501216) (lf 3691175955) (lf 3691175955)) (lf 1515577) (lf 1794139) (lf 3326229)) (node (lf 8117414157133615939724) (lf 106115557187757) (lf 123709890961617) (lf 3293511)) (node (lf 1368103) (lf 13490512009) (lf 68726792478765) (lf 10939924496)))) (node (node (node (node (lf 4764852231) (lf 119856968712216) (lf 4764852231) (lf 4764852231)) (lf 7046897705) (lf 7315529805) (lf 7584194609)) (node (node (lf 720655664502898824) (lf 123157785346106) (lf 720655664502898824) (lf 720655664502898824)) (lf 8929061901273753084066) (lf 7852433491) (lf 136905775456441)) (node (node (lf 119309428007061) (lf 16643981418) (lf 119309428007061) (lf 119309428007061)) (lf 106115288719513) (lf 53332555817037) (lf 3326245)) (node (lf 35736342732825) (lf 35738222010417) (lf 1941733) (lf 3375457))) (node (node (node (lf 92919001391241) (lf 123155772080156) (lf 92919001391241) (lf 92919001391241)) (lf 837764100167843978) (lf 14966988943) (lf 135806129692883)) (node (node (lf 10403094675) (lf 131954281152576) (lf 10403094675) (lf 10403094675)) (lf 16443154611) (lf 9003002018649834406036) (lf 139104664527069)) (node (lf 6107127827) (lf 1531963) (lf 123709890978005) (lf 3506487)) (node (lf 123705863905425) (lf 696393) (lf 1108013067185733798) (lf 3285391))) (node (node (node (lf 11476770955) (lf 14631067738) (lf 11476770955) (lf 11476770955)) (lf 11476983951) (lf 16174948557) (lf 112434528969722038816768052)) (node (node (lf 99516071190675) (lf 14630600794) (lf 99516071190675) (lf 99516071190675)) (lf 135802102669491) (lf 103972048137830297449857048) (lf 3293443)) (node (lf 85837127663781805736280084) (lf 35738222026781) (lf 8265136760400524181660) (lf 3440961)) (node (lf 434221) (lf 1646665) (lf 9150666052578913616040) (lf 3539321))) (node (node (node (lf 918828892453707914) (lf 102266795671606) (lf 918828892453707914) (lf 918828892453707914)) (lf 63225878470707) (lf 6107603027) (lf 9298276040562678857908)) (node (node (lf 450583) (lf 1876074) (lf 450583) (lf 450583)) (lf 35737953558553) (lf 1558296054712647754) (lf 3522841)) (node (lf 157232310468630) (lf 139100906021045) (lf 1013431976714764448) (lf 3342667)) (node (lf 12282306727) (lf 15638143177) (lf 110016382146554406048989228) (lf 119856431841296))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1132497c3f9079d 0x1c2a498c45107e2 0x24d63ad89338fe2 0x5140bf493782fe) (w 0x2394456819b1273 0x244230844c9277 0x1d8e3748762927b 0x1c441d286e70ec1)) (q (w 0x25060988352927f 0x1d7c4a1c7db0fb1 0x251e0a2889e928b 0x1f644a4c7db0f45) (w 0x252e34b85750fb3 0x1a4a4a6c19b0ae9 0x51445245c58b8a 0x24cc3cf494f91ba))) (q (q (w 0x254e3f887d492a3 0x1d324aac7f10f3d 0x1e7438e474d8fe2 0xf044abc1e10ede) (w 0x254e4a9873892b3 0x24ba4adc2f705dd 0xf0c209495d884a 0x118423383ce92bf)) (q (w 0x119e374871288c3 0x1c4e081820905e5 0x211a4b0c29706a1 0x24e24b1c8e10a46) (w 0x259e0cd896581fe 0x113a4b4c35f108d 0xd7c41e496b87a2 0x1854489496d8742)))) (q (q (q (w 0x6024b8c61112df 0x25d60cd8973828a 0x25de0cd81971001 0x25e60ed829b0025) (w 0x1cc24bdc46b089d 0xa1438a87318fc2 0xc04169497d83c2 0xfd42d985dc92ff)) (q (w 0x260e162867e9303 0x60a4a0c3591281 0x1b224c2c19501e2 0x1d6a4c3c25304ae) (w 0x262e1a189898e9a 0x22cc45a85431189 0x263e2e4862a931b 0x2572378c7d30de1))) (q (q (w 0x14542bf85810956 0x1daa4c8c5630a2e 0x264e1e0879b0fa6 0x17244cac20b0b71) (w 0x22fc44088bb0d0a 0xde445749979186 0xca40fa4999918a 0xe3c1c288989337)) (q (w 0x1fa43d049999332 0x11a42c1499d8fce 0x26861c28352933f 0x1e92375c6eb0fc9) (w 0x26963b089a38f4e 0x11d42c149a78ae6 0x1b96372873c9353 0x15ca385c6eb0e15))))) (q (q (q (q (w 0x1fa43ae473d92a2 0x53c00949ab8fce 0x1fc43c849ad8296 0x1d524d7c79f0f23) (w 0x1fa43a749b18dce 0x1e5a4d9c70d0e9f 0x26b444e49b19362 0x217c00949ad90aa)) (q (w 0x5440a4814d10bf 0x1e443f249ad935a 0x26de43e8012936b 0x4a42cc8590025) (w 0x215400949b990c6 0x26ee23183ce90ab 0x15fc2c185550aa2 0x26ee2a089ba937b))) (q (q (w 0xf3c2aa845d0b01 0x15944de84e909c6 0x15542a883ce937f 0x270e1c683ae9383) (w 0x145a4cdc32f1335 0x98a4e2c54b081e 0x26941d149c78416 0x272e46d89be9393)) (q (w 0x4a4e6c45d079d 0x1ce2432c3cf10ca 0x251434b49cf8fe2 0x274e4e7875a93a3) (w 0x1cfa4eac2790689 0x1c4416b89d78dce 0x167c2d086c693b3 0x27763ed878893b7)))) (q (q (q (w 0x278626289df8e1e 0x1f543c2c7f10f09 0x2796372870e93c7 0x4a4f3c0c50215) (w 0x82c17a485190a2 0x27ae2a583ce93d3 0x27b644384d11129 0x1f9a4f7c7850f3d)) (q (w 0x1b9c38847e78fd2 0x1c4611381f48dcf 0x221c45a830111e9 0x1d143f1871693e3) (w 0x21f44cd474583c2 0x27ce1bb837b121e 0x1c6c14386dd0e65 0x1c6e3b383c08dbb))) (q (q (w 0x27d60ec81db06a1 0x27de2cf85a10d91 0x7d24cdc9f51336 0x266c43ec90f10fa) (w 0x1c7a4cdc329065e 0x255a371c1e10dc6 0x1b4238fc3c1055e 0x18413549578d12)) (q (w 0xd4406582db0026 0x1ab24fac23706aa 0xddc1d549f98cca 0x1684334871093f7) (w 0x1c460eb86ad0d5e 0xd4a4fec5a10c91 0x19c1a849ff86f6 0x8f44dc4a0186a6)))))) (q (q (q (q (q (w 0x28163a7873a9407 0x1b42503c6650c91 0x11d44e04a098aca 0x28363f487929417) (w 0x28462808a0f8f0e 0x284e48c85c9124d 0x249a50ac4830a01 0x19943544a1788d2)) (q (w 0x18043164a198d02 0x80c2e685be9437 0x23dc4e181f4943b 0xec2431c86311d6) (w 0x5b40754a1f8382 0xf3a510c2c70976 0x288e2c08449084e 0x2882512c9e10305))) (q (q (w 0x10442884a21817a 0x28a610585be944f 0x2372515c20b04d5 0xd7c4264a2d8906) (w 0xd7c4214a2f86c2 0xd7c4554a31914a 0x95c1314a339092 0x11a451bc62d146b)) (q (w 0x24fe49f81829473 0x235a51dc2bd01d5 0x191a51ec83f0272 0x99a51fc59b0b42) (w 0x1772520c093047a 0x290e316862b07f6 0x291630a86131235 0x210a523c1ff04d1)))) (q (q (q (w 0x1aaa524c8a5026e 0x18ba525c59d0b42 0x235a526c3f907fe 0x293e41f88f70a5a) (w 0x101623285cb0809 0xcea528c3db089d 0x1f22529c1e903de 0x29563a887c98fb6)) (q (w 0x113c22884250825 0x295e31588f0884b 0x183a3f8c7f10f89 0x8a4317862b085a) (w 0x7bc19c4a5983da 0x26ac1d0433983d2 0x1fa439d49ab8d76 0x1bac3e24a5b8f8e))) (q (q (w 0x1f163ea86988dd7 0x183a52ec453089d 0xb041a9460f8b3e 0x1f9c3eb4a5f8572) (w 0xe844c4834494c3 0x29963f086d294c7 0x299e0f080050e2a 0x1a5a534c6570d2d)) (q (w 0x1fa43e34a6b89ba 0x29b625b80ea8f8f 0x12537c4010089 0xf72369c6d50da6) (w 0x254c34c46d587e2 0x1b542264a7185ae 0xd641d046d588a2 0xbfc180882e94e7))))) (q (q (q (q (w 0x29de4c4834694eb 0x7a40f583990755 0x29ee23283ce94f3 0x1aea374c6e90ead) (w 0xc1c53547578caa 0x7742cd858e94d7 0x29fe3a687e494fb 0x1a62540c3010749)) (q (w 0x8bc1354a838fb2 0xd643654a8583ee 0x28141694a878ca6 0x221c34288f4940b) (w 0x1a24345858e9513 0x27ae2a389ea8b1f 0x1b2a545c4b50cf5 0x1452546c51b0ca6))) (q (q (w 0x1f0c3db4a8f82a6 0x1b3416486c68f6f 0x2a4612b82668f87 0x9aa549c25304cd) (w 0x9fc1a24a9580ce 0x1ed63f487b4952f 0xeaa54cc4af092d 0x11942274a9b863a)) (q (w 0x2a7e2e58628953b 0x1b32550c5f30c51 0x1f843c04aa38972 0x194c34b47818ece) (w 0x1dee3f0877a954b 0x160c4ddc53f1375 0x15f2553c6cf0afe 0x170c34c4aa988d2)))) (q (q (q (w 0x2ab61bd86ca9557 0x8b2557c6710d95 0xb5a116c3f707ea 0xc1c4614ab183ee) (w 0x2ad61eb85b69567 0x20e255bc541079d 0x12cc1e74ab986d6 0x2af625a83ce9577)) (q (w 0xf3a55fc4e7079d 0x7a419e4ac187e6 0x1abc162867c9587 0x14fc55b4ac58d52) (w 0x2b1e26c8696956f 0x2732564c27906ad 0x11a422449cd88c6 0x205640a80129597))) (q (q (w 0x2b361d882c1075d 0xf040028a650ecd 0x35401d80350ecf 0x674087811101ae) (w 0x1b0c164867e806b 0x3560f180128077 0x2b1206bc475079d 0x15fa0cec6a90b42)) (q (w 0xf2427985830856 0xa5c1ab41e38786 0x29961bb835488eb 0x2b3e2c083f90afd) (w 0xf72568c4b50d8d 0x166c2c6422d845a 0x27264e485708b1b 0xbd2569c45b0ae9))))))) (q (q (q (q (q (q (w 0x191a56ac2970d12 0x1a044fc4ad78972 0x2b662a186ca93f3 0x2b6e35482290d59) (w 0x15c236ec6dd03c1 0x2b7e0bf8add92a2 0x2b8628c84270a29 0x1942571c0f302fd)) (q (w 0xa2c1774ae5852e 0x2b9e3f4870c8517 0x65c1a289b30301 0xc4c0884ae986c2) (w 0x26cc1a34aeb8072 0xb544f2818295db 0x2bc61b883a095df 0x1a4a4e8c9d10741))) (q (q (w 0x16dc32385c30ca6 0x2b2e2b28aca95e7 0x15d257ac5c90c5d 0xeb257bc4c513de) (w 0x2b9c3c94af98366 0x51428189390f27 0x2bee34186aa95cf 0x2bf627484e3079d)) (q (w 0x1a6457fc5c30c5d 0x2afa581c3111603 0x11bc06b4abf89c2 0x4c11c81f481af) (w 0xd42582c20d0406 0x15d2583c2bf0592 0x2c2e0c08b0992a2 0x2782586c13702fd)))) (q (q (q (w 0x2c3e57180f309a6 0x2c463f9818b1021 0x1132589c5210a05 0x15c258ac06900c2) (w 0x1dfa58bc501135e 0x1420686e10eb2 0x2c6e14b86489633 0xb524ebc9d70f15)) (q (w 0x2c7e0bf8b1d93ca 0x1e263c489490ae1 0x130c4a4c9df0305 0x2c26584817e9643) (w 0x3fc4f0c9e102fd 0x2c961bc8af89647 0x2be23b8c7710781 0x255439c4b27871e))) (q (q (w 0x255604081828e73 0x1b42594c1c1137d 0x189c3544b2b8d02 0x2cbe4ce86b6965b) (w 0x2cc607a81ad15ed 0x160a3c5c7a70f15 0x1d8c5784b33837e 0x1d943a04b358f52)) (q (w 0x113401584488e83 0x2ce61b58344966f 0x1e943d387ed0d79 0x2cee3a082d88f4b) (w 0x2cf62248b3707b9 0x15f259fc3dd0895 0x26bc2b94b418992 0x2d1607f817e9687))))) (q (q (q (q (w 0x2d1e218842d0af9 0x19843b7879d0f9d 0x27742614b498782 0xbba5a6c7a31697) (w 0x88c3574b4f8192 0x16e25a8c5d10b72 0x1dac1e04b53840e 0x2d5616483528ed7)) (q (w 0x1b1a5abc5c90d51 0x89c2ed4b598cca 0x1aea5aec6af16b7 0xa343254b5f8ca6) (w 0x5142814b618cd2 0x1dbe3b783c096c7 0x191c32882bf0cfd 0x2d9e3ec869296cb))) (q (q (w 0xf025b4c5670da1 0x1e5a3c0c4890f02 0x55428c47978f4e 0x2db607f82d496d7) (w 0x1b1a5b7c0e9097d 0x2cd42b84b718a8e 0x2dce4a283a0966b 0x2dd633585510d8d)) (q (w 0x160a5bbc3590755 0x1b3c5bcc5810966 0x2df61bc835296f7 0x18aa5bfc2290755) (w 0x15945544b818b86 0x2e0e34386d09553 0x1aea5c2c4530ae9 0x17243144b8794fe)))) (q (q (q (w 0xbbc01682ec9713 0x2e3619086ac9717 0x163251dc0c11475 0x76c151458d83ba) (w 0x19de2d086768547 0x19f233dc5a10cf5 0x7742c8467d8b42 0xa860ed82a08b23)) (q (w 0x83a11fc1d9047d 0x16744c0420f83ae 0x19e62d086789303 0xa7214fc1db053d) (w 0x16844c1429d83b6 0x19fe2d0867e9307 0x176a306c59f0c19 0x16742ef45db8b3a))) (q (q (w 0x18262cf86088bbf 0x1772305c59f0c15 0x159c4e245dd8b3a 0x28a63458a28938b) (w 0x163a545c5a11515 0x1a24572458f83ba 0xee25c803a95cb 0x8d25abc68316ad)) (q (w 0x16542e3423583a2 0x19862cc86608b8f 0x198a206c3b50819 0x166432f46638b32) (w 0xa1e0e982868cbf 0xa0a142c1d30509 0x165c2ff428383a6 0x12261db84888bff)))))) (q (q (q (q (q (w 0xf520fec1cf03f9 0x7542c543d58766 0x10161eb840483ab 0x266a2c5c567144d) (w 0x15944de499b93e6 0x1c463408710937b 0x25f24f9c68316a1 0x764582497d83a6)) (q (w 0x2c161da8b18944f 0x288a4fac1e513e9 0x134c5984a238aca 0x1b7e36f80049633) (w 0x12370c6e10009 0x1b6400246d78dae 0x1636d80048db3 0x78236dc71503c1))) (q (q (w 0x1c640f047158e2e 0x78638e81e08e2f 0xf02110c7290441 0x1db41e047198ed2) (w 0x185e3e086168783 0x1bea381c7e90e05 0x1e9c37e46fb8fb6 0x1c1e3d387068dfb)) (q (w 0x1c2237fc7650dfd 0x1f843d547098eca 0x1ca63f087728e3b 0x1b5a390c7e10e41) (w 0x1f8c38a46d78fc6 0x1c663f187188e2b 0x1c5a36cc7d30db1 0x1f4c3b547178fa6)))) (q (q (q (w 0x1c8e3df87228ecb 0xf02002c7bf0009 0x1e7437a43c18f7e 0x1da63ce87768deb) (w 0x1dba36fc79d0dbd 0x1d6437b476b8f3a 0x1c9e3ac87268def 0x1cda396c7590e59)) (q (w 0x1d643a547378eb2 0x1b863ac86e08e97 0x4a0ebc1d70025 0x77400941e783ce) (w 0x7660ec801283bb 0x4a0edc1db0025 0x216c00941e583ca 0x1db643480128eb3))) (q (q (w 0x4a3b7c8750025 0x20cc009477390e2 0x1e7643c80128eef 0x4a3d3c86d0025) (w 0x2c0fa40138fee 0x3e00781f48017 0x752008c01103e9 0x16420eac5930772)) (q (w 0x89c4c041f58b36 0xee2d0803a8b23 0x18ba3d5c195161d 0x1efe30781e90bba) (w 0x76a3e0c13b1671 0x2b8a3e9c00f0016 0xd7c1d047db828a 0x1f8e218862c8fc3))))) (q (q (q (q (w 0x1fa624a80cf0c91 0x1cd23fbc7930301 0x278c26147358dbe 0x103c59e48338d2e) (w 0x21a64a1869890b7 0x2b5a436c1391689 0x12bc3284871895a 0x19420948758c92)) (q (w 0x183243cc44f0892 0x2b5e365898184b6 0x2d5a587c36f0dc5 0xe2c1d74b318cce) (w 0x1c2e38586bc9673 0x2d461b083110741 0x12525c7c4d91605 0x6e42c04b918192))) (q (q (w 0x1a625c9c55708e2 0x192a4a2c3a5128a 0x2e5e13c8b9588fa 0x2b8a5ccc0810301) (w 0x9e44ad4b9b8272 0x2e76186897c92b7 0x2d2e38784d91695 0x2cc25cfc2f716ed)) (q (w 0xd641d74ba189c2 0x2e964da85009747 0x1b42419c0f51065 0x1e4c2804ba78d06) (w 0x4ec5d286ba9753 0x179c35b4ba586d6 0x179e3f384ff0c6e 0x19400383dd089d)))) (q (q (q (w 0x2cf45d6c4131757 0x2ec625786ca975f 0x1b2a5d9c27f163d 0x3cc5a54bb5870a) (w 0x2ede07a84c29697 0x20ca5dcc02903ad 0x2a1c34b4833860e 0x1e143b187d50742)) (q (w 0x1a2c3684a878f1a 0x17fc3b587ba9777 0x171a5dfc251177b 0x18da3d8c7150f62) (w 0x2044b54bc18b4e 0xb5431a869692d7 0x2f160c88ae29787 0x2f1e38789431605))) (q (q (w 0xeba5d2c52d1749 0x1de41ea4bc986ee 0x2f36098817e9797 0x19c456bcad70d8d) (w 0x2f4633886c6979f 0xbdc5e9c6530d59 0x14b42804bd58d76 0xb2433d4bd78272)) (q (w 0x18b25ecc6c70d9a 0x87c2e34bdb8856 0x156c2ae83ce843f 0x2b462598ad097bb) (w 0x6b41d04bdf97b2 0x2f8e1c783ae97c3 0x2a823dcc7b90bfd 0x2a8634986b70b86)))))))) (q (q (q (q (q (q (q (w 0x140a5f2c2bf06a5 0x14025f3c1390fee 0x75431c4be988fa 0xfd41f8862897d7) (w 0x18b41fd862a97db 0x1a64158866097df 0x87c34b46618d26 0x6dc1d7421f8d26)) (q (w 0x1d943cd853a97e3 0x2fce4ce85708a77 0x26942b84bf58d76 0x1c940fe4bf78742) (w 0x17041fa85b897f3 0x2ff65a6857097f7 0xd5c1aa82bb0541 0x300639e817e97ff))) (q (q (w 0x125a601c14d06a9 0x1602602c517019a 0x4c44ea4c0781ae 0x1312604c5150c96) (w 0x28840974c0b81e6 0x18ba510c3ad025a 0x250c5504c0d8b96 0x18045ec4aa18fce)) (q (w 0x1a2414b82ec981f 0x4bc05e80ea9823 0x15241e74c13825a 0x194c57d4c158a9a) (w 0x1f9c1d086bb05ee 0x15cc3d487a10ec6 0x8d260bcaf508a6 0x305a395c7170e56)))) (q (q (q (w 0xc841d54c178b92 0x1e963d285729833 0x1ab260dc6010d8d 0x174c1e74c1d8992) (w 0x30862e785b6983f 0x13b627684e5079d 0x2b12611c3330761 0x17243418b570972)) (q (w 0x12cc215892e958b 0x30166028510925f 0x1452612c3610741 0xd841d14c278296) (w 0x19cc18d86aa9853 0x19cc1bf86ca9857 0xd5406582a0985b 0x3cc57b4c2f86a2))) (q (q (w 0xa5417a4c31832a 0x30d618d86ac9867 0x1b3261bc2c90cf9 0x17543154c398726) (w 0x30f6229862e9877 0x30d634086691869 0x1b2a61fc4910ca1 0x2e0c2c64c4184b6)) (q (w 0x5fa621c6810c8e 0x10ac1e74c4581e2 0x312614b8352988f 0x312e33482910c95) (w 0x1b22626c6810d51 0x1fa43234c4f8c06 0x11241f98b3c8fd3 0x314e49786c698a3))))) (q (q (q (q (w 0xf5262ac40f1809 0x1b845828779077a 0x140401080590166 0x2ce26184c109fe) (w 0x9de13b87150e5d 0xef638d877b0819 0xf3a397c4d3176d 0xf2462a477b979e)) (q (w 0x27ac5e883ce976f 0x2f4615f8b54979f 0xf5262bcc150a2d 0x316626184c10042) (w 0x1954349861b0d6d 0x2ce24180b298b7 0x2a863d08aa10f45 0x18c2264c5d8ae2))) (q (q (w 0x1f9c4a18c5a98bf 0x316e2b787a10f46 0x188e34c86230749 0x157a3ecc7d90ae1) (w 0x9cc3714c61878a 0xdec1a8426f84de 0x1adc530869298c7 0x195462d861d0c42)) (q (w 0x316e31a82d494c3 0x197a632c0ff0305 0x2aea633c76b0f9e 0x119c49c4c69884e) (w 0xad42508c6698d7 0x31b633386468943 0x128635e84a10d6d 0x18ba53dc45f14f5)))) (q (q (q (w 0xf3c2328c6f8ba6 0xf0c1e484ee98e3 0x18b421487be98e7 0x31d62e6862a8f7f) (w 0xd5a55ac5cb1569 0x1e440594c778536 0x2ce2b8879f0f0a 0xa0a3fbc7f70a01)) (q (w 0x1dac3e742838e66 0x2a9617b8aa498f3 0x15d263dc46712a9 0x110c2894c7d89a2) (w 0x32061e88a5c98ff 0x309a641c567174d 0xf6c2df4c278922 0x2d9e5b38574990b))) (q (q (w 0x303a643c78b0f95 0xcd43574c0f8792 0x3082644c6830ba2 0x10b44c04c2187ae) (w 0x18324c0c6cb0d8e 0xad434a4c8b8792 0x120c26142b58742 0x323e24184c0991b)) (q (w 0xd4a648c65513a1 0x120c5904c9392f2 0x283c2634c9581e6 0xf445654c9789fe) (w 0x26c64d883469933 0x21e264dc5411809 0x327e1e18c9d87e6 0x1ab2650c6871411)))))) (q (q (q (q (q (w 0x19cc3654ca38ce6 0x160427389c0994b 0x3c457744e78b06 0x32a633686ca994f) (w 0x18a2655c6270d8d 0x2afa656c3cf0862 0xcc43574caf88ba 0x32ce2a18aa89963)) (q (w 0x1ab41d684b9186d 0x32de25a867c996b 0x1a143684cb98d56 0x32f629b8bf49977) (w 0x32fe29b81a517e9 0x1aba660c13b0a01 0x3240eb4cc38d0a 0x8f41aa4cc5805a))) (q (q (w 0x1084251871e998f 0x5840af8219049a 0x1c7e29b8b348947 0x225259ac7830911) (w 0xdac35e4cc98622 0x13741888bf69997 0x4f40a086e097ef 0xac615886ba999b)) (q (w 0x30a2667c36d0742 0xf3a53bc36114ee 0xe82668c5570aa6 0xd5a669c35b0612) (w 0x223266ac3550576 0x214266bc88f0c2a 0x33664458011001e 0x224266dc6550c6d)))) (q (q (q (w 0x337644786110c5e 0x223a66fc3f907fe 0x3362670c8910c22 0x180c36581cb0712) (w 0xbdc44b812515a2 0x250c34986990caa 0x52c06281810e1e 0x12ac43c85150262)) (q (w 0x31cc25984b7096a 0x221c0cc84ef09ea 0x19442880810992 0x22542e187f90892) (w 0x33742e680450b92 0x18444488615111a 0x113c04a809119be 0x288a671c893111e))) (q (q (w 0x10a43164a2396f6 0x337c44583cf16f7 0x98a672c6111122 0x21e428a8153047e) (w 0x15e467283c90956 0x222c2d88a391446 0x19404a885119be 0x224466e844f0892)) (q (w 0x223c30a888d0c22 0x22345c186d119c6 0x112a2bcc88f0c2a 0x172466e4a238852) (w 0x2234308889118e6 0x223c2bc85650c2a 0x104c035826699c7 0x11162b3844519cb))))) (q (q (q (q (w 0x16b41498a3719b1 0x24c66e88510b9a 0x191c222844b012a 0x223430888910c96) (w 0x1116367888f0c2a 0x28de32a852118b9 0x31760a28523162d 0xdfc1c8887f106a)) (q (w 0x225c30186cb19b2 0x1fe43168199146e 0x33942254cdd8122 0x1734106889519ba) (w 0x120c2db85c10b92 0x12ac222889303ea 0x338c1e784b3096a 0x15942b38887110a))) (q (q (w 0x224444685790d9e 0x222c44786110c2a 0x3362222ccdf0992 0x96c19785798016) (w 0xebc1c3862d0762 0x63c40b8881106a 0x61c44581950336 0x98a51bca3719bb)) (q (w 0x33963688ce38b62 0x339e25a84ab0c8d 0x1412674c08d04d1 0x2142675c483160a) (w 0xaec66c4ced812a 0x16fc0fa820d0c96 0x492677ca1d0b6e 0xb041c883890396)))) (q (q (q (w 0x834076804519b2 0x120c2dd84c30406 0x1a1c27a889303ea 0x189c3018cef0d06) (w 0x22344978ad10d96 0x12ac25a84b70c2a 0x222c66f845f079e 0x6642ba879f0f0a)) (q (w 0x221c264846d0ff2 0x2244222845308d2 0x1a4a27ac88f0c22 0x170c2e488950caa) (w 0x224444981f50b6e 0x223c30a888d0c22 0x33be2f7834899b3 0x9a2678c14516c6))) (q (q (w 0x289c1334cf38b5a 0x33d64458cf30b7e 0xa6c67a809319d9 0x9e4678887f0522) (w 0x223466c8ce70c96 0xf3c25584b50c2a 0x1ba44458cdf08be 0x250c27a88970a42)) (q (w 0x1ea43cf87910f46 0x1fe40cc84530aea 0x2244234888708da 0x132444784450c22) (w 0x1adc2f0863699db 0x225444986550906 0x148467686830d0e 0x1fc43f384f5112e))))))) (q (q (q (q (q (q (w 0x6642ba879f0f42 0x185444684530992 0x11b43fc8469110e 0x223c22286111122) (w 0x16dc62181f489eb 0x16fa2f0c5c90d06 0x33b61068c4399e6 0x192c21c80cb10a2)) (q (w 0x159c57985110a2a 0x225c3138ad095e7 0x2bcc0fa8cd90b6e 0x6642ba87a31286) (w 0x221c264846d0ff2 0x178444a845308d2 0x12ac27a88850ace 0x337c22f83cf096a))) (q (q (w 0x18444488615111a 0x222c222892f111e 0x2bce2d882688bc3 0x8fc548ca910c55) (w 0x834428826702a6 0x7d421c8af30b76 0x178434385110a2a 0x12ac27a88850ace)) (q (w 0x223466f845f079e 0x223c30888910c2a 0x11164458445125e 0x10442f0c09308a1) (w 0x22142b3844519b3 0x12ac2c5444589ea 0x24bc66f845f079e 0x222c0498567089a)))) (q (q (q (w 0x12ac24a44f599c2 0x9ac2da86d08b17 0x1b442da826899e3 0x223a679c093088a) (w 0x33cc66b4cf58c2a 0x33de57a84ee99e7 0x339c4494cf999be 0x225c3178a370b56)) (q (w 0x28de36784450992 0x13e467385870be1 0x130464785711126 0x1d543db878b1346) (w 0x17cc1ac83470ea6 0x225451b8ad10d96 0x33e425984b509ca 0x21fc0a287ab102e))) (q (q (w 0x99c117823d111e 0x22141e884c919ba 0x10ec59f86cf09ea 0x1114049800719be) (w 0x33846798565110e 0x1ac678844489eb 0x11044478615111a 0x1106222809309ea)) (q (w 0x220227ac5210add 0x13e644a881716a2 0x205a3a9c9ef1299 0x13244458afd1816) (w 0xf3a3dbc44507a2 0x277c571494d9936 0x14540c381310f6e 0x12cc25588170b02))))) (q (q (q (q (w 0x337c44583cf15fa 0x184444884690ace 0x124428847b7911e 0xf242078541129a) (w 0x214466f888b0f6e 0x223c30a888d07b6 0x1ede2b38441088a 0x224a4a6c5e50d71)) (q (w 0x15c43268aa10caa 0x18bc29b85af0b56 0x16cc13245ab912e 0x2b44301823f0c5e) (w 0x205c27688950b56 0x32c41a87ab031e 0x132428a81310296 0x2144308889107a2))) (q (q (w 0x223c30a888d07b6 0x1edc44385670882 0x12d422284370886 0x337c20783cf0956) (w 0xf3c2558a8f1116 0x214466f888b081e 0x223c30a888d07b6 0x9962b38441088a)) (q (w 0x144628b80cd0a21 0x22341ed885104ca 0x1104222888f0c2a 0x24bc67b42658ace) (w 0x222c3db82650966 0x2234308889119be 0x2e3a132c88f0c2a 0xe4436544418faa)))) (q (q (q (w 0x9a422386d08b57 0x223431785af0b66 0x223c30888910c2a 0x10ec36847b7888a) (w 0x1e1464788930d0e 0x221c22984f50f3e 0x1324308889108d2 0x11141e88265110a)) (q (w 0x225c4478615111a 0x22045f1883489eb 0x15d40c381af034a 0x224c64787850f3e) (w 0x221c3fc84f51706 0x114c21d846908da 0x184444883d10992 0x11144478615111a))) (q (q (w 0x28920d2c265110a 0x6943db426581e6 0x111610185b8834b 0x1b3c25984ab0a29) (w 0x1ede2558b9089eb 0x28962c6864f0d19 0x13024d7c9af09fd 0x198251bc505141e)) (q (w 0x222c2bc466198f2 0x2a8623585808af3 0xeb2568c32f0761 0x2d461c38b3f8652) (w 0x2b025c7c29b06a5 0x1b3c226844f084e 0x2e465c98afc9583 0x27b2605c14902e9)))))) (q (q (q (q (q (w 0xe1c1d64c798d06 0x337604882689937 0x337e1c583870af1 0x2cf2605c0e31815) (w 0x33c636785af07ea 0x1922679c227041d 0x98a67bc2910cd2 0x32c1a84cf98406)) (q (w 0x96403e4cfb86aa 0x15e267ec17302ea 0x60267fc329065e 0xf5c1e74d018272) (w 0x34164f585149a07 0xb5a683c4650891 0x194c17b863714b6 0x29c2684c6a90d5e))) (q (q (w 0x16dc2e085c303ee 0x34360f48a429a17 0x311a687c0c703b5 0x311e28c8517095a) (w 0xbca688c23d17fd 0x75c1354d138416 0x68c1d14d1583b2 0x28141a241a386be)) (q (w 0x345e1ff85be940b 0x114422683f1188d 0x1b24218855e9a33 0x9fc31d4d1b8d96) (w 0x347e525890a9a3b 0x30da690c27f05a5 0xac2e04c378d86 0x195434a402b8052)))) (q (q (q (w 0x12b428b4d239286 0x23ca24bcb6b092e 0xf6454e4d258c96 0xf3c2458d04953b) (w 0x18bc1fa844e9a4f 0x2ec46824d2988ca 0x16e25d8c3c50a8e 0x154c4e64d2b8b92)) (q (w 0x345a697c5831a5b 0x181c3664d1787ae 0x34c61eb89c08c0f 0xf72699c3f507b9) (w 0x174c3144d3587e6 0x34e607f84c29a6f 0x1ff269dc371107d 0x211a69ec8b50332))) (q (q (w 0x15c269fc8a9026e 0x25dc69e4d418a6e 0x34f60c380a912ef 0x1dba6a1c0ff15dd) (w 0x3516483800f0016 0x351e1318253047d 0x2c6a4c1d904c5 0x3c00581d7001e)) (q (w 0x3c00588549a97 0x134458b4d4d9146 0x98c0308bb89a9f 0x33ec11b8bb984ce) (w 0x354611b8355046e 0x7626a6c0111a99 0x33ec5dc4d53847a 0x352e0088d4a9aab))))) (q (q (q (q (w 0x19ea6aacd5506a9 0x355e36686c90972 0x2c6acc01110b1 0x356e45c8237047a) (w 0x22e4005800f1ab1 0x192443a89829ab3 0x18bc216860e9abb 0x19545d24d5f8c56)) (q (w 0x1f663ec8696974b 0x35861ab825306a5 0x17026b1c0cf0a31 0xb041a84d658d16) (w 0x35a611182629acf 0x353a6b5c3d10b81 0xe0c6174d4f8906 0x35be25684949adb))) (q (q (w 0x95c551caa30cf5 0x31043634d71930e 0x35ce3018d0c9883 0x35d611b8a9306a9) (w 0x19e26b3c2b91acd 0x148c4264aa39546 0x35c3174d778a42 0x227c29188369af3)) (q (w 0x35f629188349af7 0x155c2c0842f02f5 0x297c15083529aff 0x20f429b88e69b03) (w 0x19943644d779aee 0x1e263c48c8c9b07 0x1fa3d7c7210f5d 0x361604f80a7085e)))) (q (q (q (w 0x29b60968a6d0249 0x18326c3c3750759 0x362636586c90862 0x28926c5c37f06a1) (w 0x194c5ca4a258d0e 0x1a1c0fa85ba972b 0x293e6bb8a4e9b1b 0x16326c7c3310761)) (q (w 0x193c6c8c64b0d0e 0x36226c9cb8f019a 0x142c6b74d95858a 0x9a26cbc64f1adf) (w 0xae0158d99841a 0x11c62388477079d 0x366e013802d04d1 0xbcc1768d9d9a1e))) (q (q (w 0x27ac2af4d9f8d9e 0x12e45ee842b1382 0x95c36689871b43 0xffc5ad4da384a6) (w 0x2d726d2c6ab0d5a 0x369433e84b5078a 0x2c1c033835296bb 0x8fa583c2bf0592)) (q (w 0x35a46d3c26900c6 0xeaa6d4c22303d2 0x35c6064dab86f6 0x36843664dad878a) (w 0x180c5f74da18d92 0x36c62d682629b5f 0x18ba6d9c08104cd 0x29ec3174db58baa))))))))) (q (q (q (q (q (q (q (q (w 0x36e61928cc29b6f 0x145223cc479079d 0xffc2ef4dbb82a2 0x11126dec6a70452) (w 0x17343174dbf8ba2 0x370e10182689b83 0x33ca419c4d91065 0x371600480c905de)) (q (w 0x11ac6e3c0910899 0xc841764dc98aca 0x37362418c969b97 0x373e44a84d9102d) (w 0x330a6e8c3fb0bbd 0x13644104dd38642 0x134c47a4dd589a2 0xec26ebcdd5105e))) (q (q (w 0xafc1764dd9863a 0x1bae37586b89bb7 0x23bc6eec4d31051 0x20b426988f29bbf) (w 0x378e1c683aa9bc3 0xa8a031c06304c5 0xa8e17982ed018e 0x96c131820b1485)) (q (w 0x9a26f2c1e904a6 0x2bf44d4406380c6 0x321c31e4de78786 0x9a2643c483191a) (w 0x17546af4de9844e 0x31160c48c449bd7 0x37b626486af1bad 0x166c2c682031a95)))) (q (q (q (w 0x167427886a89bdf 0x37c61e385a1079a 0xd4c1aa823d1a1d 0x146c28a8a4e9be7) (w 0x1dfe396877e9beb 0x37de19983790759 0x4ba4c8c5451321 0x19d41e74df981ce)) (q (w 0xffc201812e9bf7 0xf242784dfd8bba 0x166c2c74dff8786 0x30de25c8c368b1f) (w 0x30aa5adc59d16b5 0x1a0c6104c2b8d0a 0x33fe18f8cfe9843 0x2b425a8c1b316a1))) (q (q (w 0x1a2c63c4e01837a 0x281e3408a0698f3 0x2d826fbc1b31bed 0x19ac5b84b618d0a) (w 0x302e1be8c0a96e3 0x34da3e9c0110fa5 0x1a145c64e0388ca 0x35ce0f88d72971b)) (q (w 0x327a5cdc1891735 0x28fc5b24c9f87f2 0x2d962cc8c66947f 0xef2618c4d31861) (w 0x12cc56043bd876a 0x2ec61e68bb09583 0x37aa633ca4b1b49 0xf0c42d4da583d2))))) (q (q (q (q (w 0x34662b38d1890b7 0x41e08380090211 0x364a084c68119ed 0x24bc5604cf78536) (w 0x34360f88d0c9583 0x216a688c00d1a21 0x6b45fb485b8ace 0x364e12b860c97ef)) (q (w 0x21e36c86ed010d 0x1436034850d0825 0x1922376c8a31a99 0x1452451c8750cfe) (w 0x294c1d54d4d8a36 0xc42d98cf29c0b 0x38261c483aa9c0f 0x95c11f4e0b862e))) (q (q (w 0xeaa706c26300c6 0x38466a58e0f862e 0x384e18e83171a95 0x9a270ac3c30c1d) (w 0x38343154e1783ee 0x18aa70cc1f70b86 0x290a70dc59d0b3e 0x177270ec20b03fe)) (q (w 0x82c6334e159c2a 0x1ac36a4e1f8d0a 0xf442038a369c43 0x19c5dc4e23889a) (w 0x16e45fd85de9c4b 0x170c1e88a289c4f 0x32fe32a8cbe9c53 0x1aaa171c2e30da1)))) (q (q (q (w 0xafc1774e2b8592 0x344a716c6850d56 0xdac3ab4d138d16 0x38c60088d149c5f) (w 0x2c00780110f39 0x323446b4e339216 0x1b4271bc8f31c6b 0x56271ccacb19e2)) (q (w 0x26d435d4e3b818a 0x100c02349b597ae 0x11b423481c69c7b 0x390621a807e9c7f) (w 0x352a721c0910145 0xd4a722c37706ea 0xa5c6ae4e47818a 0x180c5518c4e9c93))) (q (q (w 0xdce1b981e09547 0x384e1d38d511c25 0x384e7098e45075d 0x242c4838655121d) (w 0x26dc32a8d44921f 0x2c00780110f3a 0x440ee490f921e 0x392e2cd800b001e)) (q (w 0x3936345820b1c4d 0x75a727c2890fa5 0x19544914e518022 0x14b44724e53924e) (w 0x195444a4e559096 0x396619883aa9caf 0x314272dc0f31919 0xd4a72ec5650af6)))))) (q (q (q (q (q (w 0x14626b1c1531ac6 0x4cc3704e5f8ace 0x1bc0b04e61826a 0x61c1d8405980b2) (w 0x3996344864a9cc7 0xa5c608802d05dd 0x399e11b82629823 0x32326cac1ef1b29)) (q (w 0x322c33d4e6989b2 0x412645cd891aae 0x1845494e6b89d6 0xd5a736c35106ae) (w 0x38546af4e6f818a 0x39c610582ec9c2b 0x11f46a64e738d16 0xbcc1038e4e9ceb))) (q (q (w 0x1aea73bc68b05de 0x18ba5cac501172a 0x26743ab4e799c7e 0x11a4317499d8ae2) (w 0x39f60a98bb89cf7 0x174457d8cb70d5d 0x287a65bc3310d06 0x3d45384a1f865e)) (q (w 0xb52538c30709b2 0x1bac31c4e7f84fe 0x359c6b48e4a8dd7 0xc6c1928e4a9d03) (w 0x3a161bf83529d07 0x20525aacb551635 0x2c412800f0022 0x2c3d34e87904a)))) (q (q (q (w 0x3a2647f8011001e 0xc8c745c1ff05e5 0x8dc67d4e8d8d9e 0x4400581d89d1f) (w 0x3a4e09b883c9d23 0x352274ac18112e6 0x386c0054d4983ae 0x3a5e1d5838d0712)) (q (w 0xe246a48e1b001d 0x352674b83ab071a 0xe346a48e1b0021 0x1c3a6a4c3ab0712) (w 0x19943554e978f92 0x13b43584e998d02 0x18bc22f862b0d82 0x363c0f6838f038e))) (q (q (w 0x3a6e6a485d50756 0x3a6c0de838f1cf1 0xeac6a485d51b1e 0x3a4e0a28e929cf3) (w 0x1ac274dc6151149 0x18ac31786c10af6 0x35242ea8d8f1cf2 0x180c6a5457b8756)) (q (w 0xcc4195859f1a93 0xdec3644e798af6 0x3a7e70d8d4a9d3b 0x3a862bd83310656) (w 0x98a751c20f00c5 0x313a752c1f7045e 0xe342bd862b0d46 0x26e22bdce791d42))))) (q (q (q (q (w 0x39e600780110016 0x5ec0ba805d00f9 0xa411f826680bb 0x4e441b4ea1800e) (w 0x3aa607988189d4f 0x3aae07f80f3102d 0x3ab60c881951001 0x39e2757c00f0025)) (q (w 0x2c3b64e7991d6 0x3ac647d800f0022 0x18ba6a2c0111a89 0x3fc16b4eb388da) (w 0xbfc0c983a09d6b 0x3ae62e88cb09d6f 0x23bc75dc61111e1 0x39c63678e709d7b))) (q (q (w 0xb245838e4703ad 0xb1417682ef005a 0x2f5a583c2bf0d9e 0x12d433b4ebf8f26) (w 0x34762418d1c8cef 0xa1432f87370fa1 0x153c36547378556 0x15c43298c1c9d83)) (q (w 0x16743544c1d8d76 0x155c57e4ec38b42 0x3b1e0c988269d8b 0x3b261a882db04c5) (w 0x26d61b8852d1369 0x2b0a732c2971cc9 0x26c42814ac383de 0x3b2e04082689363)))) (q (q (q (w 0x9a251ac20b1469 0x14bc3b54ecd8402 0x2c3e1b68b0e9d9f 0x1dc2768c25b1aa9) (w 0x3b3a297c5330a5e 0x18cc1514ecf8a66 0x3b5614783529da7 0x3b5e2dc8de91c4d)) (q (w 0x3b6618282fb0dc5 0x2d8a736c23d1cd9 0x23c5284edb880e 0x3b7e04982669dbb) (w 0x9a2770c09504d1 0x602771c0950412 0x5043694ee5999a 0x3ba62e48afa9dcf))) (q (q (w 0x1ee2775c4eb0d59 0x95c6af47b98e2e 0x11ac2c14eed931e 0x2e465c88eef8aca) (w 0x1ebe0fe87af0b8d 0x3bc632888750929 0x140a779c1f705b1 0x18ba2f4c6bd0bd2)) (q (w 0x2e8406b4ef58b5a 0x1f9c5068b949def 0x3be66d38cf8972b 0x2a9a77dc45d10b5) (w 0x98a553c1c115fa 0x11a457a4efd83ee 0xf242a08c549dff 0x7dc13045418ac6))))))) (q (q (q (q (q (q (w 0xcac35642618102 0xbfc16a4c558cd2 0x3c0e07d86d29e03 0x1d9a782c45d15f9) (w 0x12a4056801b07ce 0x15cc35d84210096 0x57c0c0817f0ae2 0x1b9c4d187e502c2)) (q (w 0xd143aa874d0e0e 0x12e1b581370a6e 0x3c1e0a285211801 0x3c2615d82b90755) (w 0x180c3668bef17b9 0x9a422385c09e17 0x100c1fe862e9e1b 0x3c4657e857e9e1f))) (q (q (w 0x4a4092802514dd 0x18b2789c2c1058e 0x2fbc4f54f1581ae 0x3c660148cf29e2f) (w 0x18e278dc9cd0af9 0x127c3314f1d8bda 0x172c232862e8cc7 0xcd42ea86b09e3f)) (q (w 0x3a9675283429e43 0x3c8e15d82bf0d95 0x35e2792c5630a29 0x13842bf4f278ba6) (w 0x114c5814f29980e 0x160427184709e57 0x19943654f2d8afe 0x1d6c3a68a969e5f)))) (q (q (q (w 0x3cce35f86a89e63 0x3cd63d486e9152d 0x7dc6d3cda704c5 0x3ce60fb8e0c9e6f) (w 0x18b45268431079d 0x3b9e09e8ee69e77 0x267a07bc0f71e05 0xcac1d6499f8aca)) (q (w 0x273455f85829e07 0x2afa79ec5530aae 0x3cfe2c085830aae 0x29ea7a0c71d03a9) (w 0x198c31e4f438ce2 0x1c743e881d50c72 0xa720eac6db0dc6 0x19ac3654663819e))) (q (q (w 0x1f460e18aa08e3b 0x365a79dc4b31e75 0x2e526cbc64f019a 0x9a27a2c521028a) (w 0x27547a24f478416 0x181460f49d5828a 0x11e2302c62d0c5e 0x11e6302847388e6)) (q (w 0x367260fc0770149 0x82c68982ed00c6 0x319c15f8b5c9b3b 0x3d2621f82689e8b) (w 0x1b2263dcc7b04d1 0x367a7a5c2c50582 0x3d360ff8d9f80c6 0x2f727a7c1ff1b4d))))) (q (q (q (q (w 0x27e474c8f2f07fe 0x1a2c1148b529ea3 0xaec16082ec96a7 0xe8417b8d9c9ea7) (w 0xf3a7aac68b06c2 0x180c3154f578bae 0x3d6e0ff82a29eb3 0x3cb27aecabf0afd)) (q (w 0xc646fc4f2d837e 0x25c452289109bf3 0x3d8618083a09ebf 0xa1a7b1c3011069) (w 0x148447247358e6a 0x1ad434b4f65925a 0x245a7b3c7d50742 0x8dc6af4f698c2a))) (q (q (w 0x18ee241863a9ed7 0x1db63b686150f4d 0x300a104c2091b3d 0x1b3c3894c03847a) (w 0x1ad635a85708e27 0x2c00781d705e9 0x3db63678e4f0022 0x3dbe4228611108d)) (q (w 0x51e36c8701028d 0x1b664218613108d 0xd52380c5ad1abd 0x247a7b8c25b04ae) (w 0x1b3c60e4f738c2a 0x24cc3cf870d0fce 0xecc1db84c6983b 0x3dde0408e169eeb)))) (q (q (q (w 0x2de0e980b70e69 0x238239ac0951b31 0x11642974d998c22 0x9c41d244598aea) (w 0x3dee07f8b1e9ef3 0x20d27bec5210d75 0x1e1469c4f7f81fe 0x3e0e12d898e9f03)) (q (w 0x31927c2c56711cd 0x184445f4f8795ba 0x3e2e04a826a9f13 0x3192779c6e51de5) (w 0x13442b84f8d8102 0x3e4620180449f1f 0x249256fc13915bd 0x15cc2b8845b09a2))) (q (q (w 0x3e562e885be9f27 0x1aac25983ff09e1 0x14843c44f978d5a 0x3e6e2368db49f33) (w 0x99a7cec23704cd 0x332440b40898112 0x2acc40d4cc994ea 0x1b3c5c54a7594ea)) (q (w 0x2e2e0078e909567 0x3a46339832d0d59 0x1b3c7614f9f8d9e 0x3e8e33287e89f43) (w 0x2b76436852315b9 0x3e96008800f02b1 0x39e27d3c62d11c1 0xf527d4c38306fe)))))) (q (q (q (q (q (w 0xf446474fab8eea 0xc8c18c8f6c9f5b 0x2b7a7d7c6cf05de 0x241c6a24adf8a46) (w 0x203418087f89a8b 0x3ece2eb862e9f63 0x3c7dac1d705d9 0x157c4ed4fb78016)) (q (w 0x245a1e5c3cb079a 0x14843ff4fb99ee6 0x17244784fbb901e 0x3efe03081589f7b) (w 0x3f06423813911c1 0xd5a5f2c37d17c9 0x1dc27d2cb8b1f4a 0x3eba298c5350a62))) (q (q (w 0x3e1c0d245359c9e 0x81c1514f878992 0x16642ca86929f5f 0x3f162e486ae9f87) (w 0x2efa7e3c0ff1109 0x1aee35b86bb083e 0x1ab259dcb3b0f19 0x8ec1aa4bbf97ca)) (q (w 0x1c00481588477 0x3e963e98fa49f93 0x3aba11dc3810475 0x1f4a757c00b0022) (w 0x11b460f4fcb857e 0x3f3e0a2887e9f9b 0x1aba7e8c6710d59 0x15743034fd38baa)))) (q (q (q (w 0x1f4c7db46078726 0xe440ba4fb78d9e 0x76c7da40e781ce 0x3f562eb8eb29f6b) (w 0x3f5e0a681491371 0x1b3c17781011de1 0x28603a80a09fb3 0x3f4e36783351fa5)) (q (w 0x3f6e19686690d59 0x3f7618084d10d31 0x12ee25984bb024d 0x38ca7b1cf631095) (w 0x1dca7efc5790602 0x3f86007800b0022 0x3f8e13f84830c79 0x21bc48088cf12b1))) (q (q (w 0x18ac12d8d5e92b3 0x248429088de9fcb 0xe5c12c81729fcf 0x191c33186489fd3) (w 0x266441c4feb8d9e 0x1d163a283149333 0x35aa7f6c6690d55 0x12043b34d6b83ee)) (q (w 0x3fc60c788389fdf 0x2e227f9c5231071 0x96c3154b898c02 0x50c20585049feb) (w 0x3fde14c81da8817 0x20da7fcc14d10b1 0xe345514ffb831e 0xd5c1bb8b8a9ffb))))) (q (q (q (q (w 0x15ec48f4fff86a6 0x392a800c9211236 0x3402801c38d0712 0x1fd239ec5230e7a) (w 0x38ca802c18f0332 0x3622803c38d0712 0x49a804c1ef0712 0x6f41d7500b805a)) (q (w 0x403e3e98ef0a01b 0x1b3c15d82c90c91 0x404e4b988aea023 0x3eda59fc389167d) (w 0x6f41d84fb78022 0x405e0c78b0ca02b 0x75a80cc18b107d 0xbbc1768ab30202))) (q (q (w 0x63c56e4ab38d9e 0x7bc3368d8895bb 0xd4c5008158a037 0x407e7cb86caa03b) (w 0x40860cd81951035 0x403e0088e4b201d 0x44007800b10bd 0x174474c82a290bf)) (q (w 0x2042151c6cf040e 0x3f82811c195031e 0x5144564fe19206 0x236c42f502591ca) (w 0x236e18d8ca290bf 0x24b2631cb8b18c5 0x20c2651c83109ba 0x6dc6c7502789a6)))) (q (q (q (w 0x6640ca87f2a053 0x40b62698826a057 0x281a817cd1f0fa5 0xe2480190318fa6) (w 0x400e3328f2f1882 0x27e467385d909e1 0x7bc7fe45d99d32 0x32344ef89389ffb)) (q (w 0x404e80988e6a067 0x40d6457814511cd 0x18ba81bc1b71671 0x12c42545b38b66) (w 0x234c43b8909125a 0x1a2c7d75039915a 0x2c7284faf83d6 0x19946334e51801e))) (q (q (w 0x35ee6bd889ca077 0x40f60f485cd1abd 0x40144018b511d5d 0x4e444e4eaf8332) (w 0x404145503f906e 0x212c0c790388517 0x2c3449c883ca083 0x41160a48814a087)) (q (w 0x2062823c4d31055 0x173c278504989a6 0x3fd67fa83aea097 0x1432580c4531601) (w 0x8ac71e450d884e 0x390612e8e409c7b 0x3ae26e5c6851b95 0x53411d4eb98d06)))))))) (q (q (q (q (q (q (q (w 0x36b61e38dac8477 0x1f426cac2c11b29 0x15ec7fe47d18aca 0x368e0f88da29ffb) (w 0x391a716c31b1c59 0x7ac65b4e47818e 0x2d561448b54996f 0x290a789c1eb1e25)) (q (w 0x7bc5514a439c36 0x2ef62cb8bbc9547 0x3c9a3dcc5970f71 0x6c45c84f27878a) (w 0xa8e19282a29723 0x12a81dc6812075 0x159479e404b831e 0x18160f886049e7b))) (q (q (w 0x2d7223cc1f108f1 0x292c7a24b5d9496 0x3c2e0f88f0a9e8b 0x1982826c57b1bd5) (w 0x1a2460846619f86 0x2c6e3448b1a9823 0x312a4cac68b1329 0xf1c6f34c4b8d02)) (q (w 0x2d563448b549bcf 0x37126cec68b1b39 0x1a247244dc5819e 0xa8e0f582a29c93) (w 0x2b7a79dce1b1e75 0x69c38f4adf831e 0x1c7e0c7873c834f 0x26da39ec3931e15)))) (q (q (q (w 0x1ddc009879d197e 0x394c56349b78ede 0x2e2a65fc82b124a 0x1f4c6314f0b84ae) (w 0x413e5ed855e98c7 0x18b2828c6c90972 0x1ba41a250538c06 0x415e2fa88eea0ab)) (q (w 0x179e50687c70bcd 0xd4282cc0f31619 0x2de427942df85be 0x64440f44f38b06) (w 0x6443fa4b798ffe 0x41760c48846a0b7 0x417e1bb83751c65 0x41861bb83751a89))) (q (q (w 0x25762c0895d1809 0x416a602cafd0b05 0x301a588cb110312 0x13ca271c57f09c6) (w 0x78e0f18583193a 0x1602603c4d91051 0x13444db4c9d8a86 0x3d7a4dbc9b90f3a)) (q (w 0x245a82dc6d10d16 0x419649290638c26 0x247a833c29503b5 0x41ae49290698c22) (w 0x41b6478861311d9 0xa0a837c4d1113d 0xb7c3684283800a 0x386c6a5825705bf))))) (q (q (q (q (w 0x2a6c1d583171486 0xc7c1d55071a0b6 0x248430a8918a0e7 0x41de04881c6a0eb) (w 0x204c40e8ccd08b1 0x3f441087f31046 0x60435b8ea901e6 0x119c3f389a30306)) (q (w 0x1a5c3ef87d70fba 0x247430a891488b3 0x41d432a8458922b 0x41dc0db8fb9122a) (w 0x17cc12b82670102 0xc5c5218e1b1a96 0x61c83883ab05ee 0x416c8398dd71536))) (q (q (w 0x1c2c83a44599776 0x41406481831bea 0x18b417585f301da 0x274046834b069a) (w 0x7fc52382630102 0x61c70d81c71c8a 0xde41d3835920b6 0x4044db409d88b2)) (q (w 0x18c1a582eb1b36 0x386c72281ff04c6 0xde41d38359037a 0x1c2c5dd809c8e17) (w 0x290a04ec45920b6 0x290c12d870b9c2a 0xe9c04e8a79136f 0x352a6fad05b08b2)))) (q (q (q (w 0xe1c1c58e159e9e 0x2745dd8e1b1bea 0x26da04ed05b08b2 0x3c3c02244599776) (w 0x116653c8458936f 0x383c6a5823705bd 0xb7e70d8a9b0756 0x8b45658e3f0f7d)) (q (w 0x175c1a582eb1b36 0x2eec0ff8d5f04c6 0xb7c1d383771c8a 0x8b670d81c10376) (w 0x383c6a582e31471 0x27470d8a9b0756 0x34cc31742dfa0b6 0xb7c1d3845885c7))) (q (q (w 0x416c04e81bb045a 0x8b618f83b0813b 0x200216fc379075d 0x3d7a22cd0052032) (w 0x184c7584df5938e 0x3c3e7f08e4d1c1f 0x3a7e6ec8acd1d3d 0x3a7c0f88de5075d)) (q (w 0x2764ab809d20b6 0x229441390591085 0x3d3e26888f69bcb 0x351a80cd05d1055) (w 0x89c6d34d4780c6 0x3a6e74d88a6a0b3 0x417642186151089 0x41c646e861511bd)))))) (q (q (q (q (q (w 0x1baa839c189107d 0xd1a375c6550b12 0x23d283cc267045e 0x7ac7ad5039a072) (w 0x41ee1c583aa9eb7 0xd12530c52114c1 0x41fe1b5907d826e 0x420641681891091)) (q (w 0x38ba64dc3171935 0x35cc7084e2f8a5a 0xdec4fb8f5f1536 0x134473c4e11813a) (w 0x134447850839c66 0x41bc4565085924a 0x422629188e4a10f 0x35cc70d8e0b1c29))) (q (q (w 0x2eec04e8e111ebe 0x38461e88c30813b 0x37ca70ac19915a5 0x4236082908b818a) (w 0x1694434508f9b36 0x6ac3fe48698e1e 0x22ec30988bea123 0x16345aa88a2a127)) (q (w 0x3df25aac2970d12 0x315a5f9c52117e6 0x1b0c28b414f829e 0x16340358b1b1de2) (w 0x1e22361c35306ae 0xa5c3614b1b8a46 0x5247fc46c38d12 0x1b0a62bc18f1072)))) (q (q (q (w 0xa540ec46c3801a 0x2ff27bec35506a6 0x146428b847d0a36 0x3fe6848881a97fb) (w 0x140c280849f0779 0x2e163cf8b84a123 0x14141e88791089e 0x425636a8407146e)) (q (w 0x1e8c3b189430c45 0x18844a246238f52 0x188e31185750c4a 0x3fc24a2cff31165) (w 0x153c28a4ff18336 0x425e0cd88ba9fe7 0x3df284cc19b10b1 0x29bc092509b870a))) (q (q (w 0x66c62b4a6f8252 0x41e6374907898af 0x427657188690f55 0x30fe3448299187d) (w 0x22f2361c6c316a9 0x353a5aac8bb0c2a 0x245482e85230272 0x101c2f04d4f8d86)) (q (w 0x1e4464784ff07a2 0x120c2b8879f0f0a 0x41d41c28c02a13f 0x2454268909f0a42) (w 0x1b0e8388d4f0d86 0x317a6a7c1cb024d 0x169c4884c5f80d6 0x1fc42f38c8f0c6e))))) (q (q (q (q (w 0x15c43cf87a10f0a 0x245429086550906 0x2c5a850c4d120ea 0x245482e84830272) (w 0x428c291905ca147 0x134436190a12136 0x3de2361d07112ae 0x250c7954f79861e)) (q (w 0x24e40a2870f1612 0x428e30a88289e57 0x2dee43c8b7b0891 0x15d42298c8f07a2) (w 0x1c3c49989dd0f3e 0x51484a808112e6 0x3d7c74d89150906 0x26aa361c6c309a2))) (q (q (w 0xc4484e50a586c2 0x1b0e4ab86c2a13b 0x41c2853c1ff04c5 0x331c7be46c38d86) (w 0x3df604e8b54998f 0x125e0068411092d 0x8dc17581ff0e15 0x324648835705ee)) (q (w 0x14543b68915052a 0x331c1ac8f5f1efa 0x195448a50a98d86 0xd64854851b17ea) (w 0x1b0c24b9075198e 0x42ae30a8eb0a153 0x2454856c99d20e9 0x42a626890a8a15f)))) (q (q (q (w 0x3eca78bc6c51e2d 0x3c5a7d9c3cf14f6 0x3ecc00850b19c36 0x303c4ed876d091a) (w 0xdfc24b90b10a2a 0x1b0c8548d73198e 0xffc09544979ebe 0xf3c53d862f0806)) (q (w 0x3ece064848d0186 0x20a420784110f4e 0x1db2854c61511fe 0x209c20784111f66) (w 0x145428b90a911f6 0x324428d82f70622 0x245474d8361215e 0x6c40944fb3a0ea))) (q (q (w 0x3ece7d98b54a153 0x3eca5a7c0cf169d 0x2747af86c3092e 0x3b943bc4fb389a2) (w 0x1de62278c590102 0xf441d98867114a 0x11f426184c10042 0x2440e58f129dcb)) (q (w 0x29ec744844f0722 0x1b2c175848d214e 0xbdc414876d047e 0x3cc208865304f2) (w 0x169431b863d0d32 0x11f44ed86150b4e 0x1de2789c3d101da 0x12341e78a7b07be))))))) (q (q (q (q (q (q (w 0x3c4c43384110eda 0x13041d983d10042 0x1e143f889430986 0x1ea43cf87a308ce) (w 0x145423e89db0a2e 0x4dc29d40219d36 0x20425284670302 0x3c4c22786370fbe)) (q (w 0x130c26083d10b4e 0x3a6c23e86b309ee 0x1de630a88cd11fa 0x3c4e1f983f70255) (w 0x24452689b70255 0x20a44dbcf13089e 0x1f12857c2f70622 0x13043bc85a50fe2))) (q (q (w 0xf3c1ef90af150e 0x32424680c3214e 0x1854208876d047e 0x145423e89db0a2e) (w 0x129410f477996aa 0x1c3c38c87b31286 0x316477287750ed2 0x129647c88cb08fa)) (q (w 0xbdc18889b7104d 0xf3c1ef84a5150e 0x32424680c3214e 0x1de4208876d047e) (w 0x15c42ba8453083a 0x15a45aa89150042 0x145c28a84d10c32 0x125c04e8c0f13b6)))) (q (q (q (w 0x1b0c7af8fb31ae6 0x34c09b815e8043 0x7fc1748d4b0596 0x27ac5f786bf1c1a) (w 0xd7c1d082f71c36 0x2d5474d905d2162 0x1c243b1854f0da2 0x8428d85710f52)) (q (w 0x125c7d98d7309a2 0x255c3618f5f013a 0xba653d84488043 0x1db224bd0a120e1) (w 0x20e2252c15302aa 0x3892361c8c50a6e 0x28bc65e4769801a 0x3a6c5aa905d0caa))) (q (q (w 0x1db40a5891520ea 0x125c26884a50ed2 0x267224bc021013a 0x90c4be477989a2) (w 0x26de1b5899c8f8b 0x245482e8523213d 0x843b6814d20e2 0x148c2418b16997b)) (q (w 0x41c448a905d1c4b 0x840988cbd0292 0x129601084a509a2 0x2dea65ec0610da9) (w 0x119c4b94ee585c6 0x3b9422985750f52 0x3a6c24190950102 0x13440989071122a))))) (q (q (q (q (w 0x3b967af8021094a 0x32f27d9c1cd00b9 0x2e64133406980d2 0x32f62b887a908ce) (w 0x18ba84acf1307b9 0x113c04881cb1bfa 0x20a26fec319212a 0x379284ac615213a)) (q (w 0x37f484a8827178e 0x4405f80c50ad2 0x52c65e851b13b6 0x429c098809d16aa) (w 0x129424b8d73047e 0x84034876d1ebe 0x10e41334de59dca 0x32f428d85111bca))) (q (q (w 0x35cc034876d047e 0x12947af80210262 0x255c26884971dca 0x32c06686508043) (w 0x6bc0d687f2892f 0x129625583ce835f 0x86010819b1ef9 0x22e265ec04107b9)) (q (w 0x121c7f74de58336 0xe844ad83449bfb 0x2afa4adc7610eaa 0x6ec5f14ee5881e) (w 0x3fbe11e83569efb 0x7bc12d8a8b15b1 0x18ba545c54317be 0x2d4c7d74ad98b3a)))) (q (q (q (w 0x295652a8a9697bf 0x104a7d7ceab05ad 0x19544d55095800e 0x12e4326509d86e2) (w 0x240c1e7464d895a 0x2896512864aa13f 0x49c09682c301d5 0x29d653a888081d7)) (q (w 0x18b2850c3071051 0x6343fa50af9c1a 0x51428047f5832e 0x42ce49c87932163) (w 0x3ab68158ead1041 0x23bc815c19b1179 0x42de0cd88b2a16b 0x20f2781c3871e05))) (q (q (w 0x62440d50b9831a 0x64c40850bb9072 0x4ec1b589b0a17b 0x3adc07889369363) (w 0x42fe3348b56926f 0x6bc41081a91001 0x6be85b88d68353 0x39e23f1c42b0fc5)) (q (w 0x17546dc50b7959a 0x430e23b8582a183 0x1c344eac74f13a9 0x431e0dd8f3ea18b) (w 0x23c285ec18d2179 0x11dc5995057a0ae 0x22d40c6883e9667 0x27640bf4ff19fe2)))))) (q (q (q (q (q (w 0x31861e18c60a193 0x1ea2865c30b0db5 0x3fe445a5055a0aa 0x70c86141a98352) (w 0x430e0c383ae9ff3 0x22fa866c1450689 0x2e5c280496992d2 0x1ea43748145219a)) (q (w 0x42ea5cbc79f0f22 0x4e462250bba17a 0xa4411b87d2a19b 0x324e6018c92a19f) (w 0x433e1aa90cf06a5 0x2ee2674c20d19d1 0x43460a6814903b2 0x3124033814903b1))) (q (q (w 0x5240ee50d392c2 0x3e561018f94a1ab 0x25e40a481d906a1 0x4352649cc031926) (w 0x415c47b50d5829a 0x8ee11d800ea0af 0x355286bc1b30675 0x23d286cc3a106b2)) (q (w 0x66c44350db8336 0x40c67259030a1bb 0x38be7178a7f0f81 0x29fe1a28a7f0ead) (w 0x1d040c1826105ad 0x9e4531426188ce 0x82c68982f505ee 0x393c6b382ee94c7)))) (q (q (q (w 0x35a417950df9eda 0x2eb286fd0df03fe 0x11a43168b3d0852 0x438e3c98502a1c3) (w 0x1b1a872ca0d0a05 0x175465850e7965a 0x7ac2ea83311972 0x2b647724cb18af6)) (q (w 0x3b962b1846918a2 0x3c9a4d8c52d1361 0x131a874c6811d86 0x2afc87449df93be) (w 0x150c3f4859b1382 0x1a0433285510aaa 0x31563408c54a1d3 0x43ae1338029041d))) (q (q (w 0x2ea2876cab70af9 0x352a877c4830272 0x99a878c3310656 0x3a9a879c2631e32) (w 0x30ba753c17f1272 0x43d66d5837b0656 0x36ac1bd89f721e1 0xcda87ad0f5046e)) (q (w 0x11bc5c450f7858a 0x25cc49a8c2488df 0xe8417b8d9c9713 0x36f421e857ca1f3) (w 0x43ee18686e29b7b 0x43f618d8ddb0d59 0x68c87fc9350301 0x1dc0e45101826e))))) (q (q (q (q (w 0x9740bc40a38146 0x440e09b81808393 0x376e18d8ddb1dd1 0x4416003800d0209) (w 0x441e24e80b90ecd 0x129e25380af0ecd 0x2d5a051c0a3014d 0x159c47147678ce2)) (q (w 0x43c057817ea213 0xca46a240af81de 0x2ce41d8910b865e 0x23040c3818f1092) (w 0x24bc054510d8336 0x654416510f824e 0x3fe4668510da21a 0x3cec2c051118afe))) (q (q (w 0x2a40b783aea227 0x2afc27985810802 0x23cc5c981872222 0x23cc2358907221a) (w 0x644405416fa21a 0x5be840882d02de 0x62c405910f1e59 0xebc12c838b1092)) (q (w 0x61c483811f0246 0x398c885910d11e6 0x3bbc405425982de 0x61c1c588490316) (w 0x442c12c84f3875e 0x443447981871cc6 0x46c279425982de 0x443447981872216)))) (q (q (q (w 0x61c1d8825902de 0x5bc0cb88c082df 0x22c05042599016 0x6345c888488143) (w 0x230488688f3120e 0x224a12cc25902de 0x64c41644f38602 0x5be0b788c104b2)) (q (w 0x15c212cc401008d 0x111c134508189ba 0x44561098b0ea223 0x13fa88bc1531d09) (w 0x323445951198a42 0x447623e8e64a237 0x447e7c5809303b5 0x206a890c2951cdd))) (q (q (w 0xb9c13151238322 0x19544f18ac6a24b 0x1a1c2e04e699cd2 0x4476329911ca24f) (w 0x2b1a6b2c20b1ac9 0xc6417751298caa 0x277c0c2512b8d9e 0xb646b584c6a25b)) (q (w 0x35ae36786e513ba 0x1b3c23e84831a49 0x44be21f82669a4b 0x9fc898c1371ef5) (w 0x44d613f8f7aa267 0x3f4a89bc9d70989 0x1e2c647513989da 0x51409c8998a277)))))))))) (q (q (q (q (q (q (q (w 0x44f624185049333 0x347289fc2c10d95 0x1e4c2824a5594aa 0x3c0058e30a283) (w 0x1c0498e209c63 0x34c443c4e21847e 0x450e6b38c2e9a63 0x451635886271b41)) (q (w 0x2eba875d0eb04c5 0x2bd431786010ba6 0x1a043254baf8c5a 0x264c29e51478cca) (w 0x26cc5a2499389ae 0x380c2e98f32a293 0x43ca799cec313d6 0x24c036514b9c42))) (q (q (w 0x1b62088b1518be 0x21e258ac6810c8d 0x4254628514d87ea 0x2892628c8791a6a) (w 0x163e327864b0b1e 0x9261288249068d 0x303a128ccc914e9 0x1a047d14a258aaa)) (q (w 0x34d613f8a0494eb 0x3e8e2ac81b90afd 0x22d261cc6031871 0x27ca84ad0210326) (w 0x27ce2ea8a1903ea 0x3a24339913f0d61 0x45044b9514f8c4e 0x32ac3585151828a)))) (q (q (q (w 0x168453d8af49957 0x1db23b3cb570ece 0x19cc008800f0016 0x18a435486031b6a) (w 0x2b646a4462995b2 0x352631686290baa 0x36060048fc91b01 0x24548388a0d1429)) (q (w 0x4c404081830e1a 0xd4c1348eab2176 0x16343268d81041e 0x3ccc5ee89c11a36) (w 0x174c56c8c2d0a36 0xae474886290baa 0x19cc356831b0582 0x83c857864d9a92))) (q (q (w 0x19cc356831b0baa 0x18a26c0c6291a92 0x19cc356831b21e6 0x35240f7864d047e) (w 0x19364f586ca8c53 0x18a66c080070c51 0x35267498aed2085 0x2ebe31486cf175d)) (q (w 0x2eba6c0c0110ed9 0x380c5e74baf8ece 0x8fc87986b09c07 0x2b640058c2d0582) (w 0x180c3388db50d96 0x79c24684be9e67 0x3ccc6c084bf858e 0x104433886cb1b6a))))) (q (q (q (q (w 0x1b3c59e83cf13d6 0x216c70186030d0a 0x2ebc6378ad90c52 0x368c89746298ece) (w 0x1d844d185731cf2 0x119423484530742 0x2a4c6ac4baf86b2 0x11b42348977175e)) (q (w 0x3684363851b087e 0x1ab459682f71e96 0x3e8453d867115b6 0x2c12596c4650d9e) (w 0x20c03980ad0c2a 0x5840af8b630036 0x28f444f8ea71a02 0x235c476883f1002))) (q (q (w 0x268c2b988611f52 0x1d8449987910e06 0x2d541d0875b0eba 0x3b0c5e7835912ee) (w 0x11a422f846508a6 0x2b63b3862908da 0x3fc45989991801 0x22e445a8881179e)) (q (w 0x3a4c54b49998d66 0x23ac44f88f3179e 0x268c2b98fa91512 0xe843ad87610e9a) (w 0x2b434086851332 0x117c23284530d1e 0x18a4236846912ee 0x42ac8a740ad86b2)))) (q (q (q (w 0xe82362c6030d8a 0xe4c6ac8e79134e 0x1b141ac8453015a 0x18a4234846d12ee) (w 0x185474440ad8ece 0x2a261c989999d62 0xe5470d8bcf1f49 0x43ca1cac45f08ca)) (q (w 0x18ac33886ad0d0a 0xe540f8825314f6 0x23ba1cac6c51512 0xbdc1ca46c58c2a) (w 0x2b63b38629015a 0x22d444f87e1107d 0x7c43018da0872b 0x2aba4ccc99908ca))) (q (q (w 0x2a262328a7b17ba 0x1d9c31480ad1331 0x41748779070815b 0x9a40408183122a) (w 0x25dc2328a890c9a 0x88c50c846d08d2 0x175435883351d56 0x43040f68a7b0ce2)) (q (w 0x9a449989549333 0x2abe5aa83a10eb6 0xcd4755899906b2 0x19c435882f70446) (w 0x7b42ea90c114f6 0x11b42348977015a 0x2272056c7670c52 0x1a148a549999d4e)))))) (q (q (q (q (q (w 0xb041bf86ad0d62 0x1ac60f78673165a 0x297c4ccd0431331 0x1ea42338c010262) (w 0x23b2596c4530ae6 0x3aac5968baf8d8a 0x19348a2832d0636 0x7cc33986b11512)) (q (w 0x11a44bb8465015a 0x2b6314876708da 0x24da358c5a11e85 0x22d44438821147a) (w 0xcd47558aae9513 0x310417b8d4b0446 0xd64236846912ee 0x1ac43658cab0582))) (q (q (w 0x1a148734aaf8a36 0x276c28d86b1155e 0x18a43b380ad0a36 0x18a634288da815b) (w 0x3d32358c193126d 0x3cc2614767864a 0x9e47bd48db89b2 0x2aae1838aaa926f)) (q (w 0x1dfe206877f0469 0x1414122805b0832 0x1e5c1a483452162 0x18f43e687cb0dd2) (w 0x14b45ca4aaf828a 0x2f3e0c98ae2965b 0x1d8c23383a11282 0xaec32549418326)))) (q (q (q (w 0xeaa655c6cf0592 0xde45f84d5986ea 0x368e236862c9b03 0x236046803d014d) (w 0x138a701cad11c89 0x15c2271cde719a2 0xcbc5924de78a42 0x38ae1608e2a9e67)) (q (w 0x3d0e11b83771aa9 0x1aba7d0c32b1fd9 0x35427f6c6a921ee 0x143c24a50ab9f06) (w 0xd4c3288875019a 0x340a287c2912022 0x1184226844f081e 0x2cce2748b329a07))) (q (q (w 0x297a873cf2d1382 0x35c48a150ef8262 0x2ede2b38bb69ae3 0x36227c5c20d1f15) (w 0x44be0f790f78ce6 0x9a4317843d0b75 0x355a8a2c5cd0406 0x36b44e04f4b9e96)) (q (w 0x452c1628aaca297 0x454e2da8450a29f 0x45562c8843b0c5d 0x1ec28abc25f1aa9) (w 0x3b446af421d843a 0x6d427147b18c56 0x433c6b7858e89c7 0x35be67b81eb0522))))) (q (q (q (q (w 0x3982766c0951d99 0x3b460c0818301f6 0x12528acc3831aa1 0x456e256850b019a) (w 0x457635e85e30a05 0xeaa3d8cf6b0f61 0xdf46a5515f8652 0x1a4468e51618702)) (q (w 0x1d0407f8d391cfe 0x1e543e489dd0f32 0xf0c8a647958906 0x33c456547c98d9e) (w 0x2cf42138baca29b 0x109c2244bad8d9e 0x25b64b688b2884f 0x458e26584cf0ee1))) (q (q (w 0x32328b2c7d51605 0x27be269857513de 0x299a8b3cde91ba1 0x86c00b824b0566) (w 0x4441d280af021e 0x9c486551698306 0x432e1d183a104da 0x113c8b5c3f318d1)) (q (w 0x45ac2c1516d889a 0x45ae226844f0b02 0x150c4708fc10a05 0x1c34506916f8a36) (w 0x27a634589e8a2e3 0x3d7a8b9c18d0fc1 0xe0c7f051758416 0x634423517786fe)))) (q (q (q (w 0x5240a68772a2f3 0x37d611e8df4a2f7 0x37d414a8ee10ee5 0xc8c7f04df5a2ea) (w 0x3654645517d8632 0x45fe4f48f5e9b2b 0x45a41d04df59bea 0xf4426c8264a2d3)) (q (w 0x3d7c13485bf0102 0xc7411488bf0326 0x37d417082e51fc2 0xb96492917d1056) (w 0xb048be908f1be9 0xc947f042e585ca 0xb8473382e50636 0x2ee41ab42e19bea))) (q (q (w 0x37d48928df52242 0xb847388f5e85cb 0xb8682d82e50696 0x9c3b981012119) (w 0xb841348df5047a 0x330a170d17505ca 0x120c5a542e59972 0x32e685c88b29697)) (q (w 0x11ac048916d1ddd 0x159423585810aca 0x323c7e384c49beb 0x22b41808898a11f) (w 0x449609c8844a173 0x25b644e8cb912d9 0x45d6449816f18c9 0x45f647081451151))))))) (q (q (q (q (w 0x3f128c0d0211169 0x18544764fc58d06 0x14528c2c6872307 0x190431f83530076) (w 0x43aa01dc6810d9e 0x338c52b463f8d0a 0x3aea320c8ef0c22 0x190431f88ef1486)) (q (w 0x18fe129825b03d2 0x20fc1d590d7075d 0x7bc1b0836b116a 0x295e345868303d2) (w 0x20fa86bc6832305 0xcec0c381b32262 0x7bc1d583af05ee 0xd0a898c88703d2))) (q (q (w 0x25363a787e7129a 0x1cec34a8e1912fd 0x22d44f8894d0fae 0x9fc32a8a572262) (w 0x1a2c551888711ee 0x185430888ed11e2 0x18cc47790d711ea 0x190231fc63f067e)) (q (w 0x2ebc3458c2f04b6 0x18fc44f863303de 0x18fe31f889f046e 0x23bc31f918511e5) (w 0x190675f90cc8c7f 0x35624bfc9b320fd 0xddc7644a57862e 0x39fa6acc9fb046e)))) (q (w 0x3afe2628e1993ae 0x435e26c8ec981ea 0x54c248803b0b1d 0x39fc4e98c24a263) (w 0x461e1ad81e0a30b 0x20b449484ed1f89 0x241c17b82ff0602 0x2313)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(16,74961887318280646809296993),(21,135255434215559),(26,3122240455364105195389349438561857214248787978),(29,9113795087926585417882),(37,309515236545801054768156917789),(44,703177750375228977241928114187),(46,544755279439118145865691332752),(49,1360011),(52,1035949970488909958),(54,999919527759282315),(67,19948530483311984024567814),(68,11409694859),(70,936836693692129415),(78,136354341593271),(80,7674566196924947456136),(81,554660008826799254484510949512),(86,1139547611097399488),(87,86448526675474819022266387),(89,19109802627395240610011181248663535648),(91,282270278373146871828672757766),(106,92918531571846),(107,1085492869623087313),(115,76472675473257231524511897),(117,534854175943384603354314457224),(123,14351864157160289263626),(131,12215058583),(132,1121529913046163637),(163,1825580289944514897476308764278790),(167,68916963058801972490772619),(183,133055806062625),(206,76171514222288910174322900),(209,11806208973588706598929),(210,14564114486),(211,4612122915974116999197),(212,1008911879848984609),(215,1008926176184057889),(228,71636972226331059042861204),(234,4125806661722910743014263376384913609589063714),(235,91819019944070),(236,94018043199622),(237,98416089710726),(238,124804368777350),(240,14905419600110310195234),(241,74961702850859156133642392),(242,95117554827398),(243,99515601338502),(250,1982691),(254,1324114368224616454),(260,122607896027271),(263,1035927981128999046),(270,2271889873848535090615370587144226),(271,931039717331005828323848421448),(272,124523196595302106745061384),(278,106115154313369),(282,1342130966025822218),(285,8412557569709195894923),(287,102266125508746),(292,1414190210337841178),(296,1116998272919207993),(300,977373488317800582),(304,15975646010559141511190),(306,396355252263264270),(311,123616834470152191827386402),(315,277328793864097631546246447120),(321,1338782651207984607975840436797446),(322,11289920813158069854226),(323,11289920815357093109778),(325,9076626847213997465747),(334,837769598330101906),(335,1089973376620331187),(336,1089971177462849682),(337,76473745609628124609700009),(344,14020088496554242416693),(346,931027628072755612994962366496),(367,106115422748829),(368,131953946189936),(369,1085493967993757830),(370,623997044508990752145905475764),(372,8892357586303063769286),(412,1116998273120780461),(441,1000293334364073782189368819741),(458,792349332072929274772731658272),(478,32040223946946570214768650),(480,14794739153262386675778),(485,1139536614840287388),(490,1468229558448218118),(514,1085494518286459016),(517,1558304301049856011),(518,1486246156249423882),(530,999918977332396170),(531,999920627271442630),(544,15201202598604196814873),(546,1108013067185963177),(556,123155772473377),(560,125358554357905),(563,3547423),(567,9335174030110903509197),(568,1026944424327389329),(569,1085492868750647441),(570,1094477526070542490),(572,1121528812594897041),(580,12470512453668838203410),(587,1108019114163789971),(592,517249969341432039186687935647780430217282),(593,212523165492200682788326650029407069528578917757329434),(594,1026940026213728456),(595,16617236399593237087901235419493253126),(605,8154420235271450837128),(607,4949452703104951727475511396483206),(625,8892357587953001930905),(627,76473745596118427655340192),(630,1121521666105114777),(633,8929043853335708835897),(634,1112509519048122522),(636,6490985149463174725240367836741664),(646,14832722075),(647,9076892583234331173045),(648,999920078253801619),(663,123315045737123898500644930),(664,123314123386407213708361757),(666,564568062428483457798947152022),(669,2515266406971510306941989988876316),(672,133056008249549),(700,819754099772031030),(701,139104932995265),(709,119861331779730),(710,1884387),(711,1117026864315646130),(712,136355079839911),(725,1139544860908757149),(729,1085494517749571751),(738,13872496542763753201752),(739,13282160193960348811304),(748,5132066198221340778491744863199384),(749,1080992019110232232),(750,1117020816129196200),(751,1117024664621220008),(752,122059348295819),(755,1032479775976032704315389599826),(756,7708172341677700124820318760296474),(767,13429734148749316948012),(770,1121528812595183789),(771,139101979648157),(772,138554573168844),(773,138554573168812),(774,131957301805228),(775,138554371571884),(779,222108865871974),(785,36574175444400737622622240),(788,1139547609419407541),(797,1666395641519759410),(799,135804719833184),(800,4612095891077146583065),(806,9335151504965135564988),(815,13724918087124272185396),(816,62476231120297846563851675032787419202),(817,950361788171845811),(827,1135043461982863577),(828,1135043461982863540),(829,1117027414004367540),(830,1135041812513849524),(831,1135043461982617780),(856,292766964819116057),(858,106390084339080283384422432),(861,517249969260297448407461202620828797698114),(865,9298023790046486437952),(866,15033229408),(873,14351864145614343323654),(874,1035949973643051142),(875,14499438098204019736582),(876,131956831649820),(877,14315123789751604543522),(878,2312442300355490579888528234397714),(879,14942159955973048975366),(880,15089733908562725388294),(881,15089887040847405711394),(882,3449143),(883,3514655),(884,3547451),(885,309521584070625995801053593650),(886,837768498281513018),(888,3252501),(890,3318037),(891,3350805),(893,3449113),(894,3514649),(895,3547417),(896,9298244507668638433447),(897,3416349),(899,3514653),(900,3547421),(901,9298276038363789492392),(904,9187573042176412975271),(905,1004403884255551623),(906,14499591230488700059682),(907,14647165183078376472610),(908,14499591248083033849922),(909,14315123807345938333762),(910,1139544311153205436),(911,436899197002948622),(912,3186983),(913,3285287),(915,3350823),(916,3187015),(917,262473513392650549699564290058),(918,3350827),(919,1540284404378034201),(920,3186995),(922,1892487),(923,36272091640008663909163026),(924,2892087),(926,139104395567261),(928,3547447),(930,2434136759790973803798492227059736),(933,3350841),(934,3383611),(935,3416379),(937,1544788004408262721),(939,14020088512500852293692),(940,80273610948675),(945,3547457),(946,14647165200672710262850),(947,136904164434089),(948,1269899),(949,14942313105852063088706),(950,126453636219014),(951,1089951383434608754),(952,15052993570294320398402),(953,1080944184179867760),(955,702641815480746012),(956,37783396492990289057120288),(957,76473745650163272316977352),(959,3911052058432744284170),(960,2312442310028077872559061452996626),(962,3383639),(964,34760196396652087828807702),(965,3514711),(968,3383643),(969,2842911),(970,12802585385937366638647),(971,3514715),(974,1116972981198831736),(978,37782916796576829731733536),(979,80273610948714),(981,53331011780633),(983,33853797224871842992676870),(984,138554640236731),(986,3416427),(987,119861331779735),(988,277331515939561726010775109666),(991,76171477306276165937881288),(992,11585118278274758623261),(993,139104060407989),(994,2312442299146564760276648040136722),(995,3416435),(996,1112517215696584905),(1000,123709823656081),(1001,1026919683100868776),(1004,36574286124867380446691360),(1005,1288079525166710809),(1008,11806208973589243494429),(1009,16175046861),(1011,3416445),(1012,9076897096180008960212),(1016,3383667),(1018,85771571175457),(1019,3394610782210772647950),(1034,684627416971264024),(1049,544999332089618457),(1064,819735405792378934),(1066,837749804301860922),(1068,864771402066083904),(1069,126458535739597),(1071,981883686357368922),(1073,67706967152371988312326240),(1074,7822338331537795268742),(1076,10588976090494949449784),(1078,1288079524898275357),(1080,1108019114164330709),(1082,1108019114164265138),(1084,999918978003992774),(1086,1135006073687965820),(1105,76171477328801312108085426),(1133,188024609194009),(1159,76171477310752275358351477),(1162,16242229362),(1175,125359158403281),(1176,122059348320398),(1177,3383583),(1178,2629919),(1179,806175123316146202),(1180,1288079525166710806),(1181,708176663915671775896394014742),(1182,122059549655185),(1183,2398328957551801188366),(1184,15975722638823687389209),(1185,3449209),(1186,8043645193034236928064),(1187,1008908577555570715),(1188,188568391827470),(1189,36574286124865180886564896),(1190,126035128903319903525101618),(1191,1035947773545725979),(1192,2892063),(1193,3088695),(1194,157239759601686),(1195,16309272759),(1196,594245071879327059109264850984),(1197,8681480432176133911903036615426074),(1198,4908907692751887074604536039112864),(1199,119860392173706),(1200,1094478076094898346),(1201,8855419025868775497821),(1202,1288079525166899232),(1203,10551974509357860085815),(1204,8855301932278463569979),(1205,122059749908495),(1206,96722109214379864847237176),(1207,131956831289451),(1208,16108011627),(1209,1288079525166710798),(1210,10551974509357860085774),(1211,123158188392481),(1212,1094477525801844870),(1213,1013431975237787790),(1214,282280554095039643588122443794),(1215,1292601816491900957),(1216,1139544862251253969),(1217,1135043461982617785),(1218,1288082823433101326),(1219,139104596893867),(1220,2629947),(1221,1445688469694595114),(1222,8154325639884241059904),(1223,136905372827879),(1224,8412728727934975844506),(1225,20605062413339159549049246343288291353),(1226,127558852821175),(1227,68311392898444387619962934),(1228,10552519497145680920598),(1229,7121285487298574753916),(1230,309521584070576447957808676896),(1231,132506252411040),(1232,1139513522008596634),(1233,3514721),(1234,2892097),(1235,1445708812874547232),(1236,8892344075504450085024),(1237,37783211921949166198521888),(1238,707150362641645626),(1239,1589821252104241226),(1240,4612095886679368613917),(1241,2580767),(1242,4612208486017445404701),(1243,2535600816706162261670368614023197),(1244,1008886590141939808),(1245,1026944424931451089),(1246,1139536065151565984),(1247,1139536065151107225),(1248,1139536065151606984),(1249,139101174341792),(1250,139102919434394),(1251,15503646890),(1252,29319845722916825407553568),(1253,9335065931070697578586),(1254,125359426797777),(1255,3383607),(1256,36574286084320138514333728),(1257,2629943),(1258,1032516350667594072068798775355),(1259,2810167),(1260,1292563883072208918),(1261,16980418780),(1262,3449175),(1263,157785422086166),(1264,396355252263272470),(1265,3088727),(1266,2547999),(1267,100065961238662),(1268,127005875388566),(1269,1139536064883155144),(1270,1117015865104736310),(1271,34760196392142437129330710),(1272,9150593972441799458873),(1273,9335174030110903435433),(1274,6936818046562217599110),(1275,16980418748),(1276,1139547611231617208),(1277,106115422945453),(1278,1108019114365698226),(1279,1139516821147631770),(1280,103366643826827),(1281,8264983612170240573536),(1282,18136064262251954405949466),(1283,1139547611231699122),(1284,2015457),(1285,9335137994166656278737),(1286,3416411),(1287,2842967),(1288,1544785255830536218),(1289,9298280537558256320614),(1290,1558308699163549722),(1291,1135030815182258288),(1292,1139547611231748312),(1293,139104395854029),(1294,1108018014988058793),(1295,123708011520153),(1296,66801121396443998319747208),(1297,1067467474655035534),(1298,9335169527061703041229),(1299,8523422681736376803474),(1300,127558852591799),(1301,127005875323022),(1302,1035947768780996691),(1303,1134992872366907451),(1304,8486340029205837258813),(1305,8929061886975671803965),(1306,130307631538349),(1307,3357703783267290365978),(1308,132506252058790),(1309,116560246309013),(1310,1008926173768187931),(1311,76171477328801312108347602),(1312,1532043),(1313,1117025214578606248),(1314,1966183),(1315,12282306702),(1316,1035930179346415643),(1317,136905708314808),(1318,16175014089),(1319,1135030266030686301),(1320,1040453573673074823),(1321,1116994424628682904),(1322,35063091929821754662772762),(1323,106115422937269),(1324,1135039609665061033),(1325,3039543),(1326,122059079401553),(1327,102816753819802),(1328,37783396492999085485940824),(1329,4990044746110351333336389907644442),(1330,869297544030929050),(1331,2028404384168011861222355525255174),(1332,13872496542212319518776),(1333,13872496542762679066649),(1334,455616342022563348727372857480),(1335,455612715245090992391564951686),(1336,544992733207773209),(1337,1441255788969918496),(1338,9335174031210079535316),(1339,37781330205425513064038426),(1340,9298028310144627318940),(1341,132506453704913),(1342,16242229475),(1343,309521584070553912365539541018),(1344,11806461178466844147744),(1345,1589837195895308344),(1346,9529810983),(1347,849303339624973870246088081440),(1348,4543799551110257259754182165364768),(1349,76473708765680674818171053),(1350,139100838338653),(1351,8191345281055680061587),(1352,132506721820814),(1353,12684992654),(1354,91269868142731),(1355,11585073225236054728730),(1356,134706416476306),(1357,106115490046121),(1358,1085489569477017735),(1359,1085497268072218825),(1360,1013431976714305681),(1361,9335169527061702738093),(1362,1693488162481840216),(1363,74659582089931289467035801),(1364,132506252443864),(1365,13873000948669119651865),(1366,1139544860908855483),(1367,34760528465067011962527794),(1368,1396207697464320022),(1369,8228076619823156764810),(1370,1108018014988288201),(1371,1026944424931451080),(1372,7084252354570109820987),(1373,1026942225639637192),(1374,1103507267595632840),(1375,1121521666642092236),(1376,1112514467118915726),(1377,1116998273120706712),(1378,623997044361412295409798979800),(1379,1693419988129873945),(1380,102815746965555),(1381,132506252296390),(1382,12953493664),(1383,1013431976714641568),(1384,106114214789273),(1385,12987016787981636993041),(1386,1094477526070509718),(1387,1139544862251253964),(1388,16175112400),(1389,1121531563521802409),(1390,436899197540032541),(1391,436899197539819542),(1392,999919527894032538),(1393,157232310468633),(1394,1094498968359362743),(1395,3394610777814538125334),(1396,37781330205426611501801486),(1397,693282995252667918627511648273),(1398,1292566082363932698),(1399,2066283061724913516558),(1400,11806479192865420607517),(1401,135805324288142),(1402,136905372786896),(1403,3579064711052024610838),(1404,869298094524833945),(1405,1121530463204991160),(1406,1026944424662892697),(1407,16174940265),(1408,13873036977466138828856),(1409,113647919311233919278915609),(1410,32039338462675541940060166),(1411,1103504516803125429),(1412,3579064711049474424854),(1413,3579064711049474424846),(1414,1288061931168702486),(1415,123617277192009961460531234),(1416,85772108693537),(1417,12765709902292852490266),(1418,1121530463943147730),(1419,29319845736440270149648410),(1420,3579028676757112152089),(1421,34760196392146835175874582),(1422,1292563883072307222),(1423,2066283061724913549334),(1424,396361849333006350),(1425,396355253806825498),(1426,869297544769020057),(1427,1139516820946133145),(1428,1139536065151377561),(1429,16712098014),(1430,8458373944670886119360202346307610),(1431,1589839395724034140),(1432,9187573055923462799573),(1433,1013431975439179921),(1434,14757908718808822603794),(1435,122059750981767),(1436,106114483224733),(1437,1544764912113598486),(1438,1035949974046195912),(1439,1139516820744831129),(1440,1013431976714698841),(1441,1562802403186180128),(1442,157233854021658),(1443,1067476821644869837),(1444,2515308503280075497729613917339700),(1445,1292599621227077657),(1446,194069708554262),(1447,1108001519159402643),(1448,106115020071065),(1449,1040455771153162409),(1450,15436611648),(1451,1121530463808970968),(1452,1139547611231781084),(1453,1080992019110232231),(1454,5111783788617652277633343510970535),(1455,1711502556964552764),(1456,1121529911972389045),(1457,1558296054712582203),(1458,297140974714950986839901093940),(1459,36574286156395326617550880),(1460,2015451),(1461,8191340772507713495179),(1462,170428060852274),(1463,73752592536779443454320793),(1464,1139544312226996437),(1465,1697892797673570336),(1466,1139544312227045589),(1467,12953518141),(1468,981868291314892833),(1469,1085489570618409158),(1470,869297544366366874),(1471,128106058186921),(1472,16175169641),(1473,16309346526),(1474,1855597951952027680),(1475,1418702609883824188),(1476,37782289463144991978422286),(1477,1026919682631098536),(1478,1121530462130938039),(1479,1094478076094660755),(1480,8412728729584041926801),(1481,1013431975707648145),(1482,8458373944670886119360754182750234),(1483,874060025676490307036380627003),(1484,157239759601690),(1485,157236269916185),(1486,18943527341844850648433164718503567378),(1487,12952510521),(1488,9187573055923462873301),(1489,12953321533),(1490,37783396492986989851140125),(1491,16711999710),(1492,1292583676697788442),(1493,8486502187386504020107),(1494,9113727521837480018120),(1495,15436873824),(1496,9335052420825128337562),(1497,34758794281953104350101526),(1498,1139544860908806301),(1499,133055672705229),(1500,11409776786),(1501,15503966391),(1502,277331515939597768003812868140),(1503,616568496471861390734070620314),(1504,13651113095330674655303),(1505,7626953570371634206016490371997718),(1506,157231907807249),(1507,86749319824808420141703193),(1508,106115422855328),(1509,1837524727892598790),(1510,157240564908054),(1511,157234525061145),(1512,134702725243034),(1513,1121531561642492021),(1514,940909694565930950099722534969),(1515,1558314196654506013),(1516,9335169527061367455956),(1517,132506990649549),(1518,1139536064882999453),(1519,8929264587446643253417),(1520,11806353092076122865689),(1521,139101174235293),(1522,1103484725190959258),(1523,3394610777812726161422),(1524,1558361475721682970),(1525,111838699131638170830815282),(1526,132506990485703),(1527,16175169737),(1528,106115489833105),(1529,37783211944481459865616416),(1530,37783211944482009621430304),(1531,4464548965583463874585),(1532,1819510327235371014),(1533,1108012517094400166),(1534,549711573584510956456020017174),(1535,8929066404872709161106),(1536,3579082725447983906838),(1537,103366643654795),(1538,68917073752780512433537177),(1539,83571004751961),(1540,52177188911508635928551162068634927163),(1541,8117409665079062012051),(1542,132506654998729),(1543,9335169527061703000269),(1544,1094477526137757831),(1545,534854176828936409132123234440),(1546,1026942225773822109),(1547,5050916748228279694518374927663136),(1548,136902151209143),(1549,1139544862318362829),(1550,5821668117791996939387748397580320),(1551,7674624745370176069774),(1552,136904701657289),(1553,136902150979737),(1554,11806479192865622130720),(1555,8966117539901095518355),(1556,11806479192865622065184),(1557,1139547610493149365),(1558,1139547609687875765),(1559,8929070911221921120426),(1560,53331683229721),(1561,9076640358011872919699),(1562,1121529912375042229),(1563,134706416558269),(1564,1139543211641249949),(1565,136905372827817),(1566,16175136849),(1567,1094498968963309715),(1568,139104597278893),(1569,9076838540586880647310),(1570,1288059731944095769),(1571,68916963058805820916039834),(1572,1094478076094898330),(1573,1121529911972421813),(1574,1121530463943196888),(1575,1139544862318100653),(1576,8486502192885001748684),(1577,9335151509363786195153),(1578,1121529912375124149),(1579,7084391982655930638369),(1580,12619041175976855355464),(1581,93696068076206599713513494),(1582,29319808829438023770046493),(1583,122059750727819),(1584,1008927827197239452),(1585,76472970675220451356410024),(1586,157233854021646),(1587,75264709168105197135134887),(1588,1026942225639629000),(1589,1950108670390173718),(1590,9187586567821520969938),(1591,136905372598473),(1592,1121528813668958412),(1593,136354476007629),(1594,132506990731433),(1595,1094477525197996179),(1596,1112516116586635318),(1597,238055407747094),(1598,1585333595798110240),(1599,67103500542408131869884559),(1600,122055320805447),(1601,16711999707),(1602,1108013067185471623),(1603,4243192539750364233750),(1604,1121523315305160857),(1605,76473708765688919074701484),(1606,1540294300586934294),(1607,1540294300586934342),(1608,309521584070535900715876286496),(1609,1094478076094685318),(1610,4243161012899946897422),(1611,3394610782213591580694),(1612,132506252296263),(1613,869295345544462493),(1614,9335065933273680707744),(1615,122060422193353),(1616,16309346529),(1617,9298275989428407902297),(1618,1139547609687883957),(1619,2066283061724913541134),(1620,1139544311153000629),(1621,1094497319091937461),(1622,72846340947973834312122568),(1623,1121521666642092241),(1624,9187586567272771625129),(1625,1139543211977171160),(1626,5111783788617652192057254613549216),(1627,9298280542513239957673),(1628,981890282352754721),(1629,16711925943),(1630,8486398574354611904646),(1631,931007081019916751983505965112),(1632,12765561280206010277917),(1633,1121523865061097655),(1634,116009685147786),(1635,846779546565034118),(1636,1116992773347090489),(1637,14020088505352482938909),(1638,15089733922307694616582),(1639,114859759342597481028821024),(1640,1026944424931295389),(1641,11806208973589042167833),(1642,102816485294234),(1643,15436529718),(1644,122060489146507),(1645,13651153631026661310546),(1646,1360017),(1647,7121294492848293650486),(1648,16107618358),(1649,135805324288170),(1650,128108608602282),(1651,1108019114164297941),(1652,15503335559),(1653,57491443557272825640143496269403340806),(1654,9076838540586880450695),(1655,11585037204685372932122),(1656,1112517215025447111),(1657,1049465169229701254),(1658,12214657078),(1659,1099011912359174291),(1660,15503540393),(1661,103366643761299),(1662,544755278406032920444406988938),(1663,869296444452053046),(1664,1288079523354746894),(1665,69823878797961974422577294),(1666,76472970805842434749694106),(1667,1085489569544609990),(1668,41377211416037469320923458104017076246),(1669,4990044759108075033841701747089430),(1670,1117025214578606253),(1671,98416425255046),(1672,1089973926375932043),(1673,127005942538390),(1674,80273879416966),(1675,1108012516490420390),(1676,1026941125120966798),(1677,76473561110659443088392348),(1678,13651113095329869160503),(1679,135255299653752),(1680,11437499272096421175334),(1681,15532721526545035624504),(1682,73752740142237981417889875),(1683,626471110534659224960367132826),(1684,132506050961550),(1685,9187586566722344992934),(1686,1026944424931369117),(1687,68917073752787660064424093),(1688,5132021626939096215733318169788620),(1689,128108541304966),(1690,34758831188952601950732314),(1691,1121528814205796553),(1692,188022394601527),(1693,8264843975289668640829),(1694,8265078199306884808737),(1695,1080966175620202523),(1696,12987070831177165439005),(1697,252231819058216974),(1698,1089970077414260850),(1699,12685099174),(1700,65892212823396703455674390),(1701,125356406571176),(1702,999919527893614685),(1703,4543794599349140874029354768793736),(1704,12617998509),(1705,102815814008966),(1706,12617998506),(1707,9335169527061367193780),(1708,106115422937261),(1709,7084391996402309595200),(1710,76171477328801312108126386),(1711,138554640236716),(1712,102816283992218),(1713,8191340768108727459987),(1714,127008761233591),(1715,102816753819818),(1716,12416532649),(1717,1042415336883305605417190965270),(1718,76473487157030168680571050),(1719,614092012926689670776158118069),(1720,5132063721130307070606631761248429),(1721,1139547061341700269),(1722,102815948292238),(1723,1135026963334570077),(1724,1085495068847775956),(1725,8265123232005697019962),(1726,6715317457704702402614),(1727,68010268631032906560807060),(1728,106115422724241),(1729,1139547611231781052),(1730,51989713904173907562283144),(1731,869297544769216672),(1732,1139544862250991788),(1733,1139513522210095274),(1734,1112516666813104294),(1735,136902151053472),(1736,1099011914976608434),(1737,131957301805227),(1738,76473708765688919074742444),(1739,9003105606939358675099),(1740,131956025942106),(1741,1237127),(1742,15503655095),(1743,122607896027302),(1744,9335115476167445512380),(1745,16175169681),(1746,138555177181353),(1747,12483657894),(1748,12483764393),(1749,139101174456504),(1750,132506655137993),(1751,139104395796653),(1752,128108608643242),(1753,1392655),(1754,136905372598441),(1755,132506722271444),(1756,1121523865061089449),(1757,8191345281055680061597),(1758,594281647088009837347215974543),(1759,1121531562649469097),(1760,132506654998697),(1761,15503532174),(1762,74357535124981968016826515),(1763,122059750981777),(1764,15101149329),(1765,1121502422369714342),(1766,4243165518151660650518),(1767,1116992773347287094),(1768,1117024664621293736),(1769,1121523865061171383),(1770,123155503849561),(1771,136354475475033),(1772,106115154387104),(1773,75264709154589447296557222),(1774,83569998045273),(1775,123155503726681),(1776,1089994265327452249),(1777,139101174431917),(1778,125906967076897),(1779,12987070831177367224352),(1780,15637749902),(1781,1135044011469668521),(1782,9076843042536300937305),(1783,124806650757287),(1784,1121531562515234968),(1785,846779544618852486),(1786,125359426371729),(1787,1121502422637977753),(1788,65288746582760457151651976),(1789,9335156008563756302517),(1790,2332724717515814161207132285911046),(1791,123159866613912),(1792,106114214731921),(1793,8412584596256037535897),(1794,9150454358654328348824),(1795,128106460790951),(1796,139101174431925),(1797,139101174423733),(1798,15906324646),(1799,1035926881885814897),(1800,109407917178905),(1801,8412584595156391878824),(1802,1585329197751664657),(1803,1163303),(1804,12654984380961251581974),(1805,1974501),(1806,9150670557827808288935),(1807,9187577558970179969191),(1808,1035949972569555115),(1809,549708248927772505289469345818),(1810,34760196392146835175874586),(1811,74962477695182193261084838),(1812,127005874790471),(1813,1121531562716274869),(1814,1121523862846480534),(1815,37783396492986988307562525),(1816,1026919682631073934),(1817,1116991675178483832),(1818,103371422700243763445039126),(1819,103372086810108639601950742),(1820,8892380105951139201226),(1821,981870491076845706),(1822,128103306305670),(1823,1085482419967197336),(1824,130302598029450),(1825,114358941221000),(1826,1026926830597660840),(1827,103366643605651),(1828,76171477315281164759933111),(1829,124806650757288),(1830,9150666051479267631272),(1831,8412557571359201657000),(1832,1026919682631073959),(1833,9298249016208954138736),(1834,9150566931049000927325),(1835,9150404784419448447030),(1836,136902151209129),(1837,1540294300586934297),(1838,1035951623917617313),(1839,120410617757850),(1840,15089733908563463725062),(1841,12953518113),(1842,1099011913835569335),(1843,12550774950),(1844,37783396492986988106031126),(1845,9187491977930661314694),(1846,102816283992203),(1847,842270998262898835),(1848,1040454121818611890),(1849,127005942538418),(1850,999919524135018579),(1851,69823878640316744065187990),(1852,1008905284121591904),(1853,16175136993),(1854,120409073991835),(1855,11437499272096421175318),(1856,1022419932166848682),(1857,1121521114201645228),(1858,1139513522210095258),(1859,810742502202212376),(1860,98967590600810),(1861,1107986675685204118),(1862,1004403333560213654),(1863,103366643785875),(1864,9335174032858675585177),(1865,119857236893723),(1866,10552519480646496944142),(1867,3039519),(1868,1139547611231748280),(1869,15436562490),(1870,1139544861982597307),(1871,1085473625350701216),(1872,102266125475975),(1873,1035927981128769670),(1874,1414163272303001639),(1875,10552375365460568571926),(1876,102264782405655),(1877,12215058455),(1878,123155504037921),(1879,58337017233056073467568161),(1880,1035926881885814886),(1881,16175136913),(1882,170428060852262),(1883,1441187618913443865),(1884,1121523315305357481),(1885,131956428595296),(1886,16107962464),(1887,34759864256161974921388054),(1888,1139544860841705629),(1889,136905708314840),(1890,8412728729038312677529),(1891,1035911484024561697),(1892,34759864256161974921388057),(1893,1359887),(1894,1384583),(1895,122408351372412926619615298),(1896,1012721392766761445256486690830),(1897,74355800923858063028699251),(1898,846779546430816403),(1899,74962477695182193261068430),(1900,123617129618052973334986786),(1901,1558357077675171899),(1902,1040453573673099399),(1903,1392779),(1904,1360007),(1905,1499271),(1906,9187564042676491477209),(1907,14351864159359312551942),(1908,1121530463808970936),(1909,9187586568371209437337),(1910,9298280541963551563947),(1911,123709554950289),(1912,9076892583233995554962),(1913,1896107256035295254),(1914,1085494519024713895),(1915,75264598474125008059506897),(1916,1040433780048076966),(1917,126458938482893),(1918,1392679),(1919,136905372786913),(1920,11437274089915626496022),(1921,1121502422235349149),(1922,1026944424662933657),(1923,37782510941179011878092822),(1924,12953493683),(1925,1067478468093370536),(1926,1108012517094580390),(1927,74962256271176522597236904),(1928,68917073752787109503303833),(1929,7416487435122425118868),(1930,1085497267871031508),(1931,9335137994166387826877),(1932,1049465169229701263),(1933,8412728729588270301396),(1934,13651113095330942828587),(1935,16175128777),(1936,9187577559522083152025),(1937,139102986346675),(1938,1013430877135978650),(1939,1121528813669064905),(1940,75264524628598619127906464),(1941,40045447784770506454028214838906527766),(1942,8412728729588269785233),(1943,1139547611231649980),(1944,11843327642267988451354),(1945,869297543762387097),(1946,13023919262985399754778),(1947,12483657767),(1948,15906324519),(1949,132505983983824),(1950,9187505493132287672477),(1951,75264044999740253589995677),(1952,213862125977699),(1953,12953542829),(1954,5111783788617652277633343510962343),(1955,15503646862),(1956,14966988966),(1957,9335169527061367193785),(1958,122607896027305),(1959,1135030259722166361),(1960,76473745663674069051441309),(1961,1107989424464371878),(1962,96722588789159843437436960),(1963,8892380107599735521449),(1964,139104396050605),(1965,9076888057641853968553),(1966,75264044999740254395662496),(1967,1966310),(1968,11806461178467179749408),(1969,9150404801458388541468),(1970,9298276025712023183453),(1971,8357145076113027251948350610014240),(1972,136354877866091),(1973,1135039612819300523),(1974,564568062428483462197262221462),(1975,16107405340),(1976,130304678666394),(1977,16643981415),(1978,22951780374),(1979,319503),(1980,11806461178465904492561),(1981,252231819058216986),(1982,139103321989277),(1983,100066027339799),(1984,227055057387575),(1985,1121528813870096557),(1986,138553431392346),(1987,8006706636454615056398),(1988,131954281111616),(1989,15503540359),(1990,157239759790112),(1991,1585333595798208544),(1992,1049431081818857606),(1993,106394622792065170368888849),(1994,1121531562649239721),(1995,75264709168096400438132888),(1996,37783175050993312446283798),(1997,136905372278929),(1998,12550774926),(1999,9335174020214291865753),(2000,9187586567821923459253),(2001,9335065933273478963345),(2002,68916815340722098231640220),(2003,1062969372786425946),(2004,9335061411529963667552),(2005,1765467133854670854),(2006,1540340481685938264),(2007,11437801064398745690150),(2008,9150404794861318774800),(2009,37222846517228019213326997614924824720),(2010,9076626847211648532614),(2011,68916999794653686249390248),(2012,16644882552),(2013,9298140877039728304144),(2014,9187528014429160341600),(2015,981870491076804751),(2016,1080983767806246939),(2017,206716307021912),(2018,1121528813870317752),(2019,119858981978135),(2020,119857237680263),(2021,1103507265045233832),(2022,8892109854235006476430),(2023,837769592356388891),(2024,9335174032858675847352),(2025,9187564038827596390553),(2026,132504641413265),(2027,8264983604474263158880),(2028,601707171629732782909924196505),(2029,9187586567820849619097),(2030,13872496536165609381943),(2031,74960116241692341310070841),(2032,1080962878159519856),(2033,13651108582384392953911),(2034,138554640236733),(2035,1135026959979126877),(2036,41875144472763757057525538908229812372),(2037,73753441132048326315131060),(2038,616568497062287809880083726488),(2039,102816283836555),(2040,123158188490785),(2041,9335052420824926757018),(2042,1085495066498539680),(2043,1094475326778589318),(2044,8302034751047320739985),(2045,837755299107913761),(2046,1139543762806513837),(2047,68915893003518413156712602),(2048,869262905857409130),(2049,76473745663674071198998696),(2050,85771571437601),(2051,9335169500120178032760),(2052,1139544862251032757),(2053,65288156192370657376403591),(2054,106115489800337),(2055,74357904050860090975420584),(2056,1094498969231794357),(2057,86447494243346117275418638),(2058,106115221364881),(2059,1288082823701569558),(2060,1080949682677350433),(2061,1139544312495177909),(2062,8043627195683594010770),(2063,626472924587570515497180397720),(2064,105563317608481),(2065,85772108308513),(2066,1117012566838542363),(2067,1134990677303369817),(2068,1121502421430018193),(2069,105560230600737),(2070,1035911484024823897),(2071,74355727118865170120900728),(2072,76473745663674068514472104),(2073,4243161012901758894102),(2074,1135026965348057115),(2075,106114483200145),(2076,623996741465626865880520867872),(2077,76473745663680668939780263),(2078,138554640228521),(2079,981886983817609243),(2080,76171477058537498595827762),(2081,10552519480646496944150),(2082,56523075042764573104979992),(2083,1080947480969617497),(2084,837753100084912186),(2085,75264229494203688565768344),(2086,1121528811319820457),(2087,72846488503912025881739420),(2088,626470506366906331124838400156),(2089,139104395853997),(2090,1589803657770450970),(2091,1135039062525976672),(2092,128105588293801),(2093,16107946167),(2094,15436316700),(2095,9150454359204419666040),(2096,8929093430319905046642),(2097,136354877866097),(2098,136355549855864),(2099,842273747645841542),(2100,16643981425),(2101,16644964472),(2102,131956832206944),(2103,1008908579233275962),(2104,15436824666),(2105,1008892084880678937),(2106,16913318012),(2107,1008894837687255183),(2108,1950136708004012058),(2109,106115221528733),(2110,1414163272303001629),(2111,1414199006430904349),(2112,12987052816778924392473),(2113,9150593965844059193433),(2114,1117024664016519257),(2115,1117015865373171770),(2116,9150566911255912357917),(2117,846779544417493126),(2118,846779544484634758),(2119,12618554831199376441414),(2120,57491484122094753617131020108429475850),(2121,131956831944768),(2122,1008911879848075289),(2123,1035933474257379361),(2124,7084207325725359611937),(2125,76471457997153916479946886),(2126,309521584070553915114117136413),(2127,1080980472493310064),(2128,684613670927802423),(2129,10201391128),(2130,37783211921949166131413024),(2131,12282314921),(2132,65288783368158364753363089),(2133,1121528813870080173),(2134,5111736709112541453140393948839968),(2135,132505111314598),(2136,1558296054712647739),(2137,3394610782212584636438),(2138,123158188081185),(2139,8265010634319237218400),(2140,9150449853946866901047),(2141,105563586494497),(2142,85772108046369),(2143,9187573055923462799541),(2144,1121528812863414441),(2145,12953550881),(2146,710651940453395200595026477115),(2147,75264044999740253590266013),(2148,2066283055127843782678),(2149,7870367244415686452791706793541649),(2150,1288079524898250777),(2151,8966144543904526303386),(2152,102814874558598),(2153,8965964399369407144070),(2154,1022419930287661190),(2155,36574249109763898999234585),(2156,11806758473767282212896),(2157,1117015860943790113),(2158,1008906376451637281),(2159,609135416328215259734963732630),(2160,8892366595152257171656),(2161,1292583676697722906),(2162,1878051628255887386),(2163,9335079445722031136913),(2164,9335174031211086225629),(2165,126456052400296),(2166,68917073752786560553189576),(2167,102816753819675),(2168,1121521664494346412),(2169,128108541165738),(2170,9335174030658108874934),(2171,9335174029558261653676),(2172,11806956639297712128032),(2173,1012665177679264893948108488729),(2174,9187586552975228051622),(2175,176473763954702),(2176,19647221500728798062190606),(2177,1288061931168702478),(2178,10201784459),(2179,16617236416925606785221221818539524102),(2180,133055873171546),(2181,8929093428119875035250),(2182,133048558166049),(2183,4624936607492623158634518515122312),(2184,14966907046),(2185,8892344075504517251232),(2186,1012672734756945604285275889698),(2187,9335038892431912616083),(2188,12765709902292852555850),(2189,103371201222221288081719318),(2190,1094477526070108243),(2191,806237802928947343),(2192,842273747041968275),(2193,864774695634083857),(2194,85769021251611),(2195,1094501718212264102),(2196,13872514559911175585817),(2197,8228072115124017766550),(2198,369333654096363534),(2199,1139547611030061237),(2200,74962514602174539875369107),(2201,4243016880121228558365),(2202,4243016880121228558362),(2203,170979964272662),(2204,75264524628597518407901337),(2205,1932107468168167494),(2206,1558308699096301594),(2207,1139544860908789941),(2208,1292583126337929242),(2209,8929070911222122463402),(2210,132506655146153),(2211,1139547611231568050),(2212,173176772624410),(2213,9335137995816125079773),(2214,9113777068030920622282),(2215,5132046386646686982009633929371829),(2216,3357676757270472687630),(2217,9113732025985789124750),(2218,1117025213705937063),(2219,103366643736719),(2220,16980074669),(2221,14832787611),(2222,940939006552453628518105317402),(2223,106115490029721),(2224,1026924631440031901),(2225,15052993577442018426946),(2226,124528251687765581851271193),(2227,1117024664621293710),(2228,29233222134314316329596799643072931738253458063370),(2229,8412728729587464536206),(2230,8412715218239430983822),(2231,856730980599024362328742035530),(2232,710654055963349489890645377098),(2233,1441187618846343197),(2234,10552627603329692614670),(2235,9335133469124001595504),(2236,1080949679992610849),(2237,8855279414832968810608),(2238,1080983769819512859),(2239,131953677713558),(2240,1008911879848329249),(2241,126458870456416),(2242,309519768837001462063827255318),(2243,1000285777286429109445917474850),(2244,599235825318070393513273925687)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2452350,get4 s2452350 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2452350 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3efa8c5c6111239 0x64c6534fbf8196 0x100455d518d85fe 0x1cba200c1250252) (w 0x6f40544abb8f0a 0x3fc4ef8c64a31f 0x36743098918a323 0x1c7c5b488e6a327)) (q (w 0x99c316808108a6 0x464c49351958d12 0x21340e088f7232a 0x94c18f838b0762) (w 0x24bc79d519384b6 0xb9634282e49e77 0x419a8cac2e700c5 0x208216ec2dd0412))) (q (q (w 0x32ea810d021212a 0x6e47ae42dd85ba 0x23c27aeccd11726 0x465416e5047a08e) (w 0x13862708fd085bb 0x23aa69dcd3b1169 0x17541724fd19bca 0x39dc7a25095864a)) (q (w 0x1f4c192909505e6 0xb7414482970d0a 0x292c1938df09cef 0x2a6c3e94a4b8d0a) (w 0x3564144837b13ee 0x3d1630988fa9be3 0xd2c8538e1b1c89 0x3a242fa86eaa12b)))) (q (q (q (w 0x392c8178e4d11f6 0x1b3c3e9887d1a8a 0xa5c17090a704f2 0xd641a590950512) (w 0x17d66f88d590756 0x1fc431c858911fd 0x137447d86970faa 0x243c743859d0b72)) (q (w 0x35147258e791c66 0xb6c18f831d0fa6 0x9e436785f505ee 0x37c46ac8289052e) (w 0xc8468f8e768b13 0x35646f885890d1e 0x7fc7db45898d9e 0x347c2fac9fb14ae))) (q (q (w 0x16246e586cf0d1e 0x17d417646398642 0x3d7a2fac5890d9e 0x3a744fd81ed0e16) (w 0x17d473885a10b3e 0x240a2c4c6390b12 0x265447d8e1b0c26 0x384a2cdc59b0b3a)) (q (w 0x16262c4859b063a 0x1f622cdcde31f6d 0x430c2cd82f70ca6 0x382c2cd831f1bae) (w 0x2a6c36486cd0a36 0x141c3f4459b93ee 0x141e36788710c8e 0xc760ff831d1b3d))))) (q (q (q (q (w 0xc746a585670795 0x166c1c6838f0712 0xe2418e8d4a8797 0x352a2cdc59f071a) (w 0x166c2cf8a9b1c16 0x180c7af459b8796 0xf2c2cd85f5946a 0x159c3ed88e48797)) (q (w 0x166e2b887a908ce 0x270c0c38589115a 0x375c1e5851b105e 0xc7c1c685f50d9a) (w 0x382c71945f59bc6 0x17d62fa83cb1536 0xf2c2fa831d200d 0x17d62b388e48797))) (q (q (w 0x326c6ec8b391c65 0x20bc6eb859a8c73 0x148431c81870366 0x24b42c488ad0bea) (w 0x11fc1de459b8796 0x2b7c30a83e708ae 0x245c6008ae72166 0xbbc738804901da)) (q (w 0x71c13c831f1566 0x148448486cf2082 0x17d42cd884b0276 0x162445683cb125a) (w 0x1cda024c80d030e 0x2fd405d849f0c6a 0x18e61b5852118ba 0x1240de90391bae)))) (q (q (q (w 0x166c42582cd030e 0x22b41e5892d0bea 0x8b46eb40498b12 0x350431c90548dd7) (w 0x24b41b582cd0dd6 0x1624456884b0276 0x166c4258049031e 0x8b2024c3cb0bea)) (q (w 0x3c3a116d023030e 0x326c59c8e9f1c96 0x61c6ec822d0b37 0x166e6ec859a8beb) (w 0x15c43d484670fb5 0x383a31cce8709ba 0x167470d8903132a 0x148431c831f1f6e))) (q (q (w 0xc74376887d1c96 0xa343e088488c73 0x3b40bf46eb84f2 0x119c37486eb05de) (w 0x15c458b87a90906 0x51418b86cf09a2 0x24ac146912a8dd7 0x2c5c56f848301da)) (q (w 0x5143758f4f109a 0x1bae1e5804916a2 0x3b439bcf0905dd 0x119c18b86cf1272) (w 0x1246ea85710f52 0x195431d46eb8dd6 0x1f6e1c383aa8f83 0x1242fa86eb0c71)))))) (q (q (q (q (q (w 0x293a375c5890796 0xc5c27b86eb0fb6 0xf2c02485f50c72 0xc5c3ed46eb8b12) (w 0xf2c02485f50c72 0x3b44cc47db8b12 0x1624367828d05de 0x120c455487d862e)) (q (w 0x1f6c41b8bd710fa 0x1ea4233863909ee 0x14842b8879f0f22 0x1242fa86eb115e) (w 0x1bac84385890796 0x134402446398b12 0x78437a80da8dd7 0x43c32d865d090a))) (q (q (w 0x3aa456388db15d6 0x6cc17b87fb1032 0x56c2cd907b206e 0x1bfc42988a10482) (w 0x1e8c4a187850f52 0x22bc29085710f3e 0x2e6c40c41e18bea 0x2e540498ff68b37)) (q (w 0x1c4c1d583591526 0x120c455859b063e 0x78441b813917ae 0x1ea423387a10d9e) (w 0x1bac2b8879f0f22 0x17d431c88af0a42 0x7862c483cb0092 0x82c12b8e1d1ebd)))) (q (q (q (w 0xc7e0f8826904ce 0x166e499879f1f1d 0xc7c024808112e6 0x15d458089268dd7) (w 0x328c4a1879f15a6 0x1c3c49982f71f76 0x404c83d90370366 0x16243758521149e)) (q (w 0x20427b80490796 0x35dc375431f863e 0x18e40f0831f1672 0x7861e584f70bea) (w 0x237c308843f1f4d 0x41c451a820b04d2 0x61c59c822c863f 0x7842b3831e845b))) (q (q (w 0x30748c98b5c863f 0x10fc52781c70c5a 0x7bc36785670122 0x96c1ac83b120f6) (w 0xc846f1822d1526 0x306412982630416 0x440c42643cb863e 0x3e446e945f5915e)) (q (w 0x28ec17384c90256 0x194c3338fd917ea 0x18b470f8b5d0b1a 0x24421f8a4f038e) (w 0x20410585f50ace 0x96c549822d04c6 0xec4104835904a6 0xc8460c8de320f6))))) (q (q (q (q (w 0x7a40f785890d9e 0x3cc0c1422d8796 0x3872173c567103e 0xf2e134826704ae) (w 0x23c2116c22d063d 0x23b421f862d0c26 0x30646ce825b1526 0x3af218fc22d0642)) (q (w 0x7c41e545f5845a 0x18e621f862c8797 0xc7e18f85f50796 0x8b418f8a35175d) (w 0x18b408b8e3e845b 0x1b3c6338b8d1d3e 0x39c45d7431f845a 0xc7473c83170576))) (q (q (w 0x39e418b83ab045a 0x1cda1e5c22d063a 0x42ca2fac3170d9e 0x3502375c4830a42) (w 0x159c82146f589a2 0x35042b3883c8e27 0x134438989330f3e 0x159c44e47139f0a)) (q (w 0x1240f081870e26 0xeac1c383cb0b12 0xc5c2fa80ed1c16 0xc7c3138e428093) (w 0xf2403f86cf18ce 0x96427881c7220a 0x319c5c685d3022e 0x7ac11680491c56)))) (q (q (q (w 0x3d4c1c382090bea 0xc5c1d582c90d9e 0xc5c1d883171b3a 0xc845258fb68093) (w 0x217a104c049045a 0x8b40f0831d0ace 0x822024c0490796 0x2bd2024c049063a)) (q (w 0x2e2a0f0c1f11dee 0x3ba2104c22314be 0x330a116c31b0cd2 0xec212cc32709d6) (w 0x3d426243178386 0x43c41d5431d89a6 0x99c722831f846e 0x19c51580688643))) (q (q (w 0x1b3c342809c80cf 0x25fc58640698da2 0x160464f89c0813b 0x11a456c89bd193a) (w 0x1626048844e8797 0x12603485650091 0x391a034c2dd05e5 0x27f216ed12104a6)) (q (w 0x11d412982091c96 0xb0411182970d12 0x604596870c8beb 0xe8441c88b3118a) (w 0x17d46244713a1fe 0xa5c34482ef05ea 0x1cde2a58bb68beb 0x35e23edc1ef1ad9))))))) (q (q (q (q (q (q (w 0x1f6c306487d9eae 0x250c7ee490f9b26 0xf14338864c92ff 0x1a1403482ec937b) (w 0x27f63418dbe80d3 0x1a251dc56321cd 0x2572102c205064a 0x3c2a4aec57f096a)) (q (w 0x3fcc7f8459f8b3e 0x295e23e8f809497 0x1ff254dc32f0751 0x2ace3fa88390316) (w 0x2c52575c6831f29 0x15ec0564b158cca 0x2a6e0de8a9a96bb 0xa2a5c6c3c71e4d))) (q (q (w 0x152c607428b8632 0x303e2b18c9c8a97 0x26f23e4c3fb0f91 0x7b489c43cd879a) (w 0x306634290fc937b 0x143a633c6851bb5 0x6fc6fa450f8d9e 0x326e70d8f3a837f)) (q (w 0x2cf21e5c5650795 0x27dc6d04b3d9756 0x327636790de9757 0x44020e8c1d10e55) (w 0x165410e472b831a 0x330e18390d6843b 0x1822033c06100cd 0xb2425f4609921e)))) (q (q (q (w 0x243e1db9106897f 0x176268fc3b71bf9 0xe0c6b845d98d02 0x35b62cc90909ab3) (w 0x826b8c6811f41 0x159c03640218d1e 0x35de0f4904c80db 0x19a6bcc29b2261)) (q (w 0x1b3c7864067800e 0x35660f78d589b43 0x4382531c68b14c5 0xf442634dbf8aca) (w 0x374e2e48d5e9b97 0x193a6ecc25b0c1d 0x163201dc6510076 0x2a1c26146518ba2))) (q (q (w 0x365c8ad8d909bb7 0x36461bd8353155a 0x392a6cbc4d10fb1 0x3fba6f8c38306fe) (w 0x10c46c14df582aa 0x173c6f883cf0d96 0x30026fec6650ba2 0x26947c74e0b88a6)) (q (w 0x384e6f886ca9c1f 0x387e028801d016d 0x20fa738c0b10db9 0x95c5214e778276) (w 0x32a61c48ca89d3b 0x318a74fca93075d 0x20b2631c37b13ee 0x20f277bc80b178a))))) (q (q (q (q (w 0x3e0c6e94f0b8316 0x3c3621f86d09ba7 0x134c8138521103d 0x2082787c5750ae6) (w 0x1f4a793d02320e6 0x2a0c6f34f3b9e46 0xd8486289749eaf 0x20c4535889692eb)) (q (w 0x5d27c0c8f7125a 0x6f40224f859fd2 0x2ce27cac12b0252 0xe146494fa18366) (w 0x3a4c5768e949f4f 0x3a5481f81809f77 0x3fa607890c89d2b 0x21fa7f7d0db1185))) (q (q (w 0xc044924ff7a172 0x19fa803c891117e 0x61c59c5013896a 0x3cbc12d8b58a05f) (w 0x40e61808c2496b3 0x29b2826c3610d61 0x37bc77c4a6d8396 0x22d26f7c1e90b1a)) (q (w 0x19b44964ef9a09a 0x4c45f4504d8cd2 0x415667b901c97d3 0x4152839c29106ea) (w 0x415614882c50582 0x28bc41b8371115d 0x16ae33685aa945f 0x42464189165124d)))) (q (q (q (w 0x1162135d11f04d5 0xdca84acead16a2 0x2048964373855a 0x2b2c23483d1089a) (w 0x53e208814ea173 0x431616c89d7098d 0x29f431e827913d1 0x223253ec6330b0e)) (q (w 0x10c60950d781fe 0x12cc4978cac8087 0x61c56889769827 0x3f6e3408fda995b) (w 0x19b479184a50c95 0x4443a8864894b 0x3c3e9800b1c96 0x93c36d44a5894a))) (q (q (w 0xe8410c86bd199e 0x90c0e848658746 0xd141a1805721b7 0x128e1f384a280af) (w 0x1b8c06c824d02c5 0x9361e087710de6 0x2f741e786010d99 0x32b66568eaca1bf)) (q (w 0x3cfe79f84771eb9 0x3bbc7968b3318d1 0x2af2634c5651b92 0x2af62ac8fa3159e) (w 0x1312567cee521d9 0x304c5624f5d9d56 0x9fc7174ac58b92 0x3e8e24188329c5f)))))) (q (q (q (q (q (w 0x3bae34283271dd5 0x427a870d0f31cf5 0x15542a889c11e8a 0x2e6c09c90e29e8b) (w 0x427e46e8843104e 0x20ac8b787931735 0x427c309884711c2 0x146c6e48b33080e)) (q (w 0x3d142b285430ab2 0x427e85188268f27 0x2b644e083f51cf5 0x210a56ccf5f08d2) (w 0x21e25f3c8dd17ce 0x150c2aa856508d2 0x45c468050e395b2 0x2f9c309884711c2))) (q (q (w 0x101c2a185590a36 0x118c22780810892 0x438c2b28ad91e8a 0x61c4df8b1095b3) (w 0x3d143c983c715b2 0x27023c9c55921c6 0x7b41978afd0086 0x15542a8855903d6)) (q (w 0x22a430888a68087 0x223c540891e83db 0x391c80e4551917a 0xd547df83509503) (w 0x2f9e0c683a495b3 0x3d1609c8145106d 0x3efe2ac88411381 0x211281fce93207d)))) (q (q (q (w 0x5fa871c8070316 0x43b62418ba99752 0x3f1287ec66515b5 0x6347bf50ff89d6) (w 0x2a5a74ace95030a 0x1c343a78e7f173e 0x22ca5cfc70f0dca 0xbb27bfc81f05fe)) (q (w 0x65c3fc510183fe 0x65c3ff51059102 0x3f3c44251079166 0x447e10380689f9f) (w 0x44fa890c4c91bcd 0x128c2b85131858a 0x1e7c1d183a10ae6 0x1c3449987030eb6))) (q (q (w 0x6c043513986be 0x15cc0278099016a 0x268c0b0850116c6 0x3b44ad87070f2e) (w 0x1b3c89c89991a02 0x13e1af813b09ee 0x13a04cc6cf1411 0x239404c88f50a46)) (q (w 0x230c484887711a6 0x159c42588ad0092 0x13c5a28894809f 0x13e42588ad026e) (w 0x120c6468a0f1981 0x2d674685348133 0x130a29ac32b1b0d 0x2d8e3c289cf18b6))))) (q (q (q (q (w 0x316e4c7842d15e9 0x43f476182c12061 0x27a2660cf2f13f2 0x1c726c3c299018a) (w 0x96c73c471d8ab6 0x3dec4434e8d8582 0x40c61f584a69d87 0x2ada5c3cb87068d)) (q (w 0x2d646604b339666 0x3e461158f909983 0x44fe45f81971011 0x22e43fe84e32245) (w 0x1fcc40184e2a247 0x448e8918193032e 0x45be24187952161 0x402a8b8c6551a39))) (q (q (w 0x184445e500b807a 0x120c0a28504a327 0x1247718858a32b 0x46662558126a32f) (w 0x3cea8cdcbcf1051 0x134426049db93b6 0x20343e0880e9e77 0x31f447647c18ffe)) (q (w 0x8a4727480f922e 0xbce2ce82f305ea 0x20ba17acb0911e5 0x20ba72dc8e51cb6) (w 0x2f3c415519d8326 0x24d449c519fa2fa 0x132481951a1984a 0x469653d8b7aa347)))) (q (q (q (w 0x17d2258c4b12331 0x2b9477880cd0192 0x145a066c2970d12 0x33cc031406780ce) (w 0x94c11f8d5f000e 0x2b961d58da521d6 0x22e645c818d1081 0x42ec7f881bf1565)) (q (w 0x33ce02488b99172 0x31a2873c56521cd 0x42f43fa8841030e 0x389a3fac39d1fe2) (w 0x83a85ec5b90452 0x466601282250042 0x3d9a201c4030b7d 0x3d9e3c687850ec6))) (q (q (w 0x3c162c08f050afd 0x1e9630f86250f49 0x22f24d2c9a51849 0x34aa8d3c80704ea) (w 0x24e28d4ce511c96 0xe2c00851ab81e2 0x40b447651ad870e 0x46be1468ef0a05b)) (q (w 0x46c61298f8321e5 0x7a411b90ab21d5 0x294c0d98ad8a367 0x27ec1bb82672366) (w 0x1246af82371792 0x39148af8d4aa367 0x380c1d751b59c36 0x2b6656c82669c07)))))))) (q (q (q (q (q (q (q (w 0x380c0d9823706ee 0x23ba8dbc4f71c36 0x140c22985e30ae6 0x41742f981390c5a) (w 0x28343f3879f0d7a 0x1acc527870d1266 0x340482e51b989ee 0xeac04083592372)) (q (w 0x46d481e82291bd2 0x380c0c381b3236e 0x1acc27b91b31c36 0x4c4755817ea36f) (w 0x214407882d6a373 0x46ee0fb820d102a 0x3f5c40a90810f39 0x46ec13480950292))) (q (q (w 0x1c3c49986e50f3e 0x1c2c17b81492372 0x280a40ac22914a6 0x52440a85210e6a) (w 0x1c2c5be83511806 0x46dc19d8f0914a6 0xde41d582290092 0x205635984f72366)) (q (w 0x365a7abc4dd1ead 0x3d5c41690818caa 0x20540e351b98a42 0x43aa40ac187236e) (w 0x36942e48e45063e 0x46cc70d8049102a 0x352a18fc6b309ee 0xec45668bc90452)))) (q (q (q (w 0x348c47948159c36 0x280c6228cf70e1e 0x221c41088f5147a 0x120c3204a03907e) (w 0x20bc44a884b1252 0x7dc8644bc9a372 0x28f450180f104c6 0x41cc5e488871042)) (q (w 0x352c38582c519d2 0x170c70d804921e2 0xc7c0de8d81030e 0x8a440a83a705ee) (w 0x280e35984f72366 0x8dc52985c921e5 0xc7c0de80491406 0x1acc27b91b3102a))) (q (q (w 0x39140488de89407 0x205418f8a030756 0x386c27b86b32366 0x1c2c1138062863f) (w 0x280e8798253047e 0x221c4108a7111e9 0x1c342f790e49793 0x338c7864d239f76)) (q (w 0x2a4c12d82530c5a 0xc7c1d58fe51406 0x25ca6c0c6b30092 0x1782691c4f71a46) (w 0x16b411f806b2022 0x20413482671c0e 0x23d471788f31a46 0xd64477883f110e))))) (q (q (q (q (w 0x51427b86b3149e 0x99c040871e9a47 0xd1c2f4822f108a 0x1e8437487910fce) (w 0x348c2b987a90f3e 0x1acc5278359028a 0x3fc6004d2389ee 0x348c43f889f1e8a)) (q (w 0x348e27b86b3149e 0x206426480ed1f29 0x20dc8668de71d4e 0x3d16024887f113e) (w 0x8bc133808112e5 0x268c7a28145068e 0x1fbc3f684670dd2 0x18b475085f30d7a))) (q (q (w 0xd646918453215e 0xb1c2e583b1030e 0x36046a58387149e 0x3f94501903d1c36) (w 0x1acc1d58049063e 0x1c7514a0389ee 0x17248d890eb047e 0xeac7f28a031b4a)) (q (w 0x280e18f80490d66 0x221c41081451fd1 0x3c1c74d4d23913e 0xbdc0fb8eab1a46) (w 0xebc0c38333063e 0x95c31684532362 0x43c402485c921e6 0x9a2691ca031c36)))) (q (q (q (w 0x95c3168d231e1a 0x1724878869f21e6 0x280e5018e1b0092 0x245a691ce9d21e5) (w 0x360630a82630416 0x60c0bf80851dcd 0x3a8e1c289609d3b 0x2c72786c6111245)) (q (w 0x2c760788c45060e 0x24a27a2c15116f9 0x444c4cf4f9589a2 0x41ce5dd88929fd3) (w 0x24c48a8a2b0215 0x1dbc6878e6ea19b 0x8f400690cc9cdf 0x5fa737ce6f219b))) (q (q (w 0xb5446881831c3e 0x1d6c49989cf05ae 0x230415283010742 0x224c8308d451252) (w 0x1b445dd91450d06 0xd6448a86111246 0x31473782371be6 0x3b40b790cd0ede)) (q (w 0x366c48e81f5067e 0x39be18382d69c3f 0x822866d0f30c5d 0x451449150e5846e) (w 0x7d448e8d450c22 0x26cc8815113846e 0x3fc58651b1a0fe 0xd1c44987550dce)))))) (q (q (q (q (q (w 0x99c134822f0416 0x245409b836b030e 0x46ce455892b1092 0x8d42ff872d0f79) (w 0x91c02680730bca 0xd211ac1610d7a 0x20b4264830701e2 0x70455482331252)) (q (w 0x23cc48e89151dfe 0x8d428d85390a6e 0x244405918b1246 0x1c0c48288d110e6) (w 0xd1c38786fb0fce 0xdac09b870d0e9e 0x20402488932206 0xd60c3892b1092))) (q (q (w 0x245418085c91251 0x2ac491897d1cf6 0x202c0e5876f04ea 0xa9c10c80910126) (w 0x23041d183a10486 0x8bc1318029006a 0x24cc3a7875b068e 0x20488191b10e1a)) (q (w 0x61c48281372366 0x24ac455884906d6 0xd62d9844e8053 0x91c02680730efd) (w 0x28340b083470a06 0xa2026c7030e9e 0x241c6a28e451bc6 0x137435a4073874e)))) (q (q (q (w 0x20b40dd88f314d6 0x43c488583af1252 0x212402483ab1126 0xd641b0836b1182) (w 0x1d3c4a1879f068e 0x241c386870f1266 0x15940e08f048467 0x91e0dd8028846b)) (q (w 0x241c3e882351ded 0xc0c0fc8220854f 0xdc378871701b2 0xadc6b6877d160a) (w 0x57c02c840d090a 0x126c42485030a02 0x273466888e31016 0x21cc23189bb08d6))) (q (q (w 0xde28d8907120a 0x1662b2916d0b05 0x187c2fc861b006d 0x11a449186110bf6) (w 0x1af45c38b9900b2 0x224c48382a70a36 0x1acc19f82470092 0x1d543cb86e70e0e)) (q (w 0x2e8c1a3874d0fca 0xde359833f048e 0x462c491846922d5 0x299a0fcc565120e) (w 0x9b400d808301de 0x202c0c0817f19a6 0xa40da81b9105a 0xcfc48288d110e6))))) (q (q (q (q (w 0x3be5cc81f88037 0x46241808c5b1251 0x3ba0fccd9d1126 0x1d6c1d082190036) (w 0xd1c3aa874d0dce 0xdc4608a7706c2 0x3ce4864401b8d66 0x20b419d80f1131e)) (q (w 0x7a483d8fa105ee 0xcfc5cc823303de 0x462c49180491126 0x95c4c7833a806f) (w 0x1240f7907b1f42 0x3bc1198b4481df 0xdc13482670406 0x462c49180491126))) (q (q (w 0x2a4c3738b98806f 0x2b341a383990eaa 0x2124014836b075e 0x2454359833f006e) (w 0x3be8c58922806f 0x263c10584f31251 0x4622110c257122a 0x17c036889308be)) (q (w 0x17e48a823f0416 0x105c12785e30f71 0x148466785730d7a 0x1b61d082191626) (w 0x884036805f11c5 0x9a413380ef0c32 0x1d6c3f28b990742 0x1d3437387971346)))) (q (q (q (w 0x29dc1b083470eaa 0x6c47980371182 0x2da200dc33f10e6 0x18bc85789150b62) (w 0xbdc0fc8914806f 0x1b9c5a2405f8742 0x17c46080491126 0x1b601a826880bf)) (q (w 0x1d543a6875b00bd 0x2d14449405f868e 0x24540fcc20b01df 0x7e41344221a15e) (w 0x3e520fcc9151732 0x23cc2ba84c916ba 0x1b2a119c45308d2 0x35141e78bdd0cea))) (q (q (w 0x180c30082270b96 0x18b431790af122a 0x7e4499879f0466 0x7e61ac89071466) (w 0x1c3c88586e51f5d 0x42bc110905303ee 0xeac17b80491126 0x3be02480ee8443)) (q (w 0x3bc499879f0465 0xd640fc88c10442 0x24ac19f805f01df 0x39cc449401b8036) (w 0x18b202fc2f72312 0x41620fccbef1756 0x1a14177422183d2 0x146c8984233864e))))))) (q (q (q (q (q (q (w 0x21248b088aa848f 0xa9e4838139028a 0x444c39a828f0edd 0x29041aa8353122a) (w 0xe6688989148607 0xdf41cc8cf91229 0x21240988303054e 0x44240a288ab0272)) (q (w 0x147c1f08660854f 0x27845848de70a3a 0x24a42e184d11f1e 0x44344688af50c5e) (w 0x24ac5938848881b 0x14842918de11182 0x117c60082f500be 0xb6413c840d08a6))) (q (q (w 0xbdc4a186e50f3e 0x2d14864870f1266 0x82c491889301fe 0x24746d0861103ee) (w 0x23cc471910d03ea 0x245415385650ace 0x24a41968fc480bf 0x15a42648de109a2)) (q (w 0xbd615c89e8854f 0x13ce228806b0849 0x45d229cc05f0da1 0x17c13385b38102) (w 0x17ee3418f948bf3 0x2b4230fc5c91dd9 0x1a2c61946b58366 0x381c22746f18416)))) (q (q (q (w 0x17c2d9470784d2 0x1c5e8a982688b67 0x3512396c7070c5d 0x82c085477d959a) (w 0x1dfe39a800d00c6 0x305408b81150809 0x94c12a817902e2 0x1dfc3b7823f01ba)) (q (w 0x4dc0a2884911c6 0x241c70f88ab0036 0x245439a805f02de 0x8bc48e86111246) (w 0x172c2328630822b 0x5140bc88e3182a 0x6c129825704aa 0x5bc48388ab047e))) (q (q (w 0xc0a318c22f00be 0x241c06e863122c2 0x24743088923228a 0x245439a876f03ea) (w 0xa9c5a686f48607 0x224c23e892901fe 0x27a4068892b0c3e 0xe6414780df1d0a)) (q (w 0x1844491805f02de 0x1cd43b78115123a 0x4561818849122a 0x45445581370035) (w 0x17c0b783031092 0x8bc48e86111246 0x3fc1538af6822b 0x114c228889307a2))))) (q (q (q (q (w 0x317c0358a270416 0x45400680630126 0x245402f816f120e 0x45648e86111246) (w 0x1ac2298e1108a1 0x1ae02f809318be 0x13cc00284f71669 0x16cc69c801f0106)) (q (w 0x119c3c288930306 0xf443d4879f1aca 0x30c42ba849b1016 0x21cc2298a7b08da) (w 0x17c0b7890711a2 0x1844491891503ea 0x1b2153c0f3123a 0x2474308892300be))) (q (q (w 0x2aac449406d922a 0xf444a18d650b76 0x97c0c182650e1e 0x2bd4494806d0102) (w 0x5bc6f080f3054e 0x248c0fa856900be 0x1dbc055891d0c22 0x245439a882d00d6)) (q (w 0x10f42db406b822a 0x1b63418af50b92 0x17e431789331709 0x82c29c85fb0b62) (w 0x1844491806b04c6 0x17c0b7891d122a 0x45621c90cc80d7 0x10741f0840d0f01)))) (q (q (q (w 0x15c4262849d08a6 0x14e42fd8d390aea 0x1e7c48e86111246 0x1c3c499894313ba) (w 0x27a44498b4501fe 0x1dbc05580c50196 0x5bc48288d10e6a 0x1ac3b4813100be)) (q (w 0xf5c683406b922a 0x1314640857484cb 0x1c3c49989dd0f3e 0x1d6c4998964854f) (w 0x17c0b783010742 0xe240148acc8607 0x326c4d48cd0881b 0x11a42d9870689e7))) (q (q (w 0x184449989231cf6 0x23cc02f8eb70eb6 0x14e6449891d00d6 0x2c3449184e31091) (w 0x5bc48389332316 0x17e603588f300be 0xc0449490ff1e19 0x17e43ad8c2505ee)) (q (w 0x224c07f8539105a 0x1ac479805f02de 0x3c3229cc361123a 0x98c031823f1472) (w 0x1ac47985390416 0xc0a29cc33f123a 0x17c0b7814501de 0x24a429c892b067e)))))) (q (q (q (q (q (w 0x23cc8c589231dfe 0x11a401b40ef80d6 0x1ac47980ef11c6 0x41cc8c58923067e) (w 0xad436e403780be 0x9c413689430eb6 0x24fc405870f1266 0x20404885b315de)) (q (w 0x224c38380ff0602 0x170c3b780ab0de2 0x39ec39a8a4108d2 0x387c0b7890510e6) (w 0x24a402f80371156 0x3c3403588f31dfe 0x10340394037923a 0xec41d58e450376))) (q (q (w 0x1ce03588f3120e 0x241c09b90e51155 0x2ce43be40ef8262 0x99c07788490376) (w 0x1cfc37391750102 0x1cc17b8eb52192 0x17c0b781f70406 0x224c07f806b11e6)) (q (w 0x3be01b88c10092 0xebc11f903d20c1 0x3df40dd8b391e1a 0x23cc01b88c1123a) (w 0x3bc031826300d6 0x1ccc39181fc856b 0x202c14380230072 0x70c05d84c50222)))) (q (q (q (w 0xa9456688db09b2 0x351419f8929105a 0x241c11f90f12216 0x1ac47985a302de) (w 0x277437d806304c6 0x224c07f82d51d6a 0x2048ba870f0dca 0x17c02480ef04d2)) (q (w 0xe601b88c100e6 0x17042dc89c11b79 0x294c00d868317f6 0x22ac01481c1026e) (w 0xe41298237075e 0x17c0b7890700e6 0xdc460804903ea 0x8bc134806b11e6))) (q (q (w 0xad442480ef04c6 0x7a41cc823e8037 0x3bc031826303d6 0x1cc17b801a8053) (w 0x6e01b88c10052 0x2452014c1c11809 0x10f4316401b8036 0x367410590bd1aca)) (q (w 0x265a01bc1f50d16 0xdc01cc68f0c22 0x7d445e85a3059a 0xde1058e0d0092) (w 0x22f42d182cd0071 0x9a201cc04903ea 0x37ca01bc20b006e 0xd2c1a782f31b36))))) (q (q (q (q (w 0x82c3458037046e 0x422a01bc1f5132a 0x8f46ad81e71ea6 0x404561405f8092) (w 0x18c024823f03ca 0x39cc0178b5300be 0x7d46b2803713d2 0x98c01c868b0416)) (q (w 0x1248c940378416 0x2bd421e8a288073 0x38a4262405f8b92 0x17c46184d90d32) (w 0x250c4ee8039117e 0x206c0c881830e1e 0x39cc076810105ee 0x24c42c829913d2))) (q (q (w 0x1ff401b8049012a 0x3e2445e40398092 0x82c01c826880bf 0xe41058eca8073) (w 0xe5a01cc20b19ba 0x4ec41c40639f06 0x1ce650801a80d7 0x357a05dc2210c5d)) (q (w 0x3be0248fe51c0a 0x5be25c84ad0c95 0x30920e1c5590afd 0x1a215ac36117aa) (w 0x3a9469042f38416 0xc0e13f87410dd2 0x1c6a1ccc37d1c8d 0x2082206c51d0a3e)))) (q (q (q (w 0x3c0c743443d8336 0x6a29cd029206e 0x451464545b393aa 0x17e60fa8d590676) (w 0x17ee41586111051 0x36da023c0471c85 0xb14335833b0452 0x3d0c87880491b22)) (q (w 0x35541a783ab13ee 0x2b4c492463186f6 0x375c56388f5101a 0x24cc3cf870f1286) (w 0x15945c18f5e8de3 0x362432982f70de2 0x27dc7a190f10c62 0xebc0c3817d0756))) (q (q (w 0x3aac040813106f6 0x18c42fd80910092 0x27fc770897882fb 0x355411e825f02fa) (w 0x19b46c8417d86f6 0x824111834f18c6 0x9a2104c37b13ee 0x3d0c6aa820902fa)) (q (w 0x3d0c4cd837b0756 0x5f61bd83ab0d66 0x8a41118f490c5d 0x3f2471f80468413) (w 0x5946308e41038e 0x8246318a5f2262 0xeac4cd83af0ace 0x1c5a023c6b306f6))))))))) (q (q (q (q (q (q (q (q (w 0x2ab4286816520ee 0x1a342fc8a5f058a 0x3d2c1d780470da2 0x365411e86b31336) (w 0xeac02490f52286 0x318a023c37b02fa 0x2824114868d229e 0x36544fb80471cf6)) (q (w 0x5f41d5804921ea 0x8dc3ed404786f6 0x11e024817d008e 0x596406819911e9) (w 0x22420bec6830b71 0x34c2104c82b01ea 0x2392286c5430aca 0x131c241881f09b2))) (q (q (w 0x3d471b45f9898a 0x1a6447a46319042 0x250c3cf85c30ae2 0x1c3c49981f70b76) (w 0x2c8c5a290c907a2 0x273c37c46f19e4e 0x1c5e5c1801a8e0f 0x3c922d0c5a11f95)) (q (w 0x11a47f447238a86 0x11a422647338aca 0x1dbe5cf817e8ed3 0x17741e283f52349) (w 0x1776336900887eb 0x9f61b1827d0689 0x60a1b1d1470035 0x20547f2477d93b2)))) (q (q (q (w 0x10a45654781875e 0x1b423dec60f0f73 0x21d400d480b8b62 0x20b6595801a902b) (w 0x1c3c3728efd05ad 0xeaa424c049112a 0x212417b8cf920be 0x2824234914c9093)) (q (w 0x357c281831f080e 0x54c4928e5511ca 0x247c0ec86110292 0x21244968237047a) (w 0x1c345068131008e 0x31a440648498e6a 0x63c0c5882f11ea 0x212c48581870312))) (q (q (w 0x96c70e8a4490e7 0x21d667d890b193a 0x894264812b1bad 0x22541078add1ad2) (w 0x242d1826310ea 0x93243ac56511ea 0xe8420d82af0432 0x5840af85030746)) (q (w 0x1c0c506875b1186 0x132c38689331092 0x3fc5a284d3099e 0x245c4f4889515ba) (w 0x21dc48488d310ea 0x32c06280ab0262 0x33ec1ac8873017e 0x212c2b288f50a46))))) (q (q (q (q (w 0x9360a988e50292 0x101c29190b911e9 0x1c5c241913d1752 0x283448f8611124a) (w 0x225407f8b450e1a 0x9347b9891713d2 0x54c42588e510e6 0x4c406280cb0292)) (q (w 0x7dc56482d8849b 0x1c3c12686e504c6 0x24c04a89550f3a 0x247a20dc89504ce) (w 0x20ba20dc41b1b02 0x25540c38191024a 0x3fc16c873f0dce 0xd5c13c8d0f0182))) (q (q (w 0x7dc048880d1ad2 0x2543ce824d044a 0x7fc44a8edf04ce 0x3fc20d412584c6) (w 0x38cc44a838110e6 0x33ec1ab8cd5052a 0x792112c125049a 0x38cc5498edf012a)) (q (w 0x8940928cd506aa 0x6a092c2251772 0x1a1c7b4422598ee 0x111c48f824d8da2) (w 0x41341bf8cf68837 0x133c2504503925a 0x102428185211bce 0x161c5c585f30be2)))) (q (q (q (w 0x1e7c8938a1d0c5a 0x245c49287b50fce 0x1854308870d1266 0x242c48488d312aa) (w 0x49412f8237045e 0x23d421f86cf0c66 0x159c472856502ca 0x2543ce841b049a)) (q (w 0x106e48f80910126 0x3b407f8c331129 0x247c12686cf0836 0x2543ce812504be) (w 0xc645c5424d8126 0x20bc14a82eb0646 0x242c07f80f3112a 0x49412f823701da))) (q (q (w 0x106e04980950f3a 0x184448b91451249 0x11a471c45038c2a 0x2bf4659860e8be3) (w 0x17c4221842910f2 0x242c2348e7b0c5a 0x21e488b860e8be3 0x110c21c862d0852)) (q (w 0x1f8c2b047b5851e 0x14447429161091a 0xa3c0a98d630a32 0x146c3e18f648fc7) (w 0x16ec22986270ae6 0x120c26383d10892 0x23d43f1862791ca 0x36843da801b0be2)))))) (q (q (q (q (q (w 0x185448b8611124a 0x242c48f85031716 0x2543ce824d03ea 0x49411b825f0126) (w 0x24cc3cf870f13ba 0x2bc22f8c41b12aa 0xbac42588c304a2 0x458482f80c9125a)) (q (w 0x358c28c8e8514be 0xbae147890b02a6 0x189c2fc8c9911e9 0x1d6c3cf85f105d6) (w 0x2554387893313ba 0x24946d087b50036 0x2e2c30a89170c22 0x242c48f841b0a06))) (q (q (w 0x2543ce824d03ea 0x49411b825f0126 0x5942798c0a85d7 0x3684175818710e6) (w 0x18543088917124a 0x7d42818b8b04be 0x24c04a879d049a 0x49411b891f0122)) (q (w 0x155428641659216 0x114c57a88c2849b 0x3fc56e8c0109a2 0x22cc4a288810272) (w 0x2d542b388bf0072 0x20e445c88bd0c22 0x4572175c565116a 0x354220dca0d0fce)))) (q (q (q (w 0x3c9a279ce4b1be2 0x140e0c391811672 0x14e22f8c43d1035 0x61c8118ead032a) (w 0x65c45d45398ad2 0x402c1074627900a 0x1f0e8cf88be8f6b 0x1723f1d03f1d29)) (q (w 0xb0c160817b085e 0x65c0c987f28587 0x176074805c885f 0x1f7c46d911d158d) (w 0x6c14b89410f1a 0x5141b083449093 0x9fc17c805690eb 0xc8c7a640578432))) (q (q (w 0x1a26344801a9127 0x6a340c6810035 0xa4400d428d851a 0xa4e149801a8523) (w 0x6a334c6690035 0x19b400d466f8cde 0x1926324801a8cdb 0x6a323c6470035)) (q (w 0x193c00d464b8c96 0x19ee319867a8c9f 0x6a33ec6330cf9 0x18cc0fa48ab92f2) (w 0x190e321801a83eb 0x6a150c6330541 0x19ac00d46658cca 0x122e245801a8cd7))))) (q (q (q (q (w 0x124a247c48f0035 0x18cc24c44938c66 0x1246248801a8933 0x6a322c6450035) (w 0x18cc34646878d0e 0xa5e14b801a8d1b 0xa7a33cc6330cf1 0x199c00d429f8c66)) (q (w 0xa6e14d801a8ccf 0x6a14cc2990035 0x18cc54c47118e22 0x676319819c9183) (w 0x6a468ca3f0035 0x2b5400d48db92ae 0x23ce5b0801a91c7 0x2f62482cb750035))) (q (q (w 0x2cc400d49078c66 0x24565d0801a9217 0x6a438c8710035 0x302400d491d96e2) (w 0x1fa63f4801a9247 0x6a494cc350035 0x309c00d492b99ce 0x255e3198cb492ab)) (q (w 0x6a084c1090035 0x18cc68849799a4e 0x26563198c3692fb 0x6a4cbcb8f0035) (w 0x357400d499b99ee 0x2756503801a9353 0x6a4ecce490035 0x18cc55148a39146)))) (q (q (q (w 0x289e3198e52940f 0x6a514cc110035 0x360c00d496192c2 0x28e63198d569467) (w 0x32da51fc6331915 0x399400d4a678c66 0x2a6674c801a94ef 0x6a551cc4b0035)) (q (w 0x27e400d4aab9e5e 0x2b0e7a8801a93f3 0x6a564cef10035 0x18cc2a04acb972a) (w 0x2b563198c2e8a83 0x6a578cfd90035 0x404400d4b2b9fd6 0x2cd680d801a9663))) (q (q (w 0x3ff25a6c633197d 0x400c00d4b538c66 0x17662ec801a96c3 0x3d6a5b8d03b0035) (w 0x30fc00d4b758c66 0x152e319854a9707 0x2f7a545c6331515 0x125c00d4b858c66)) (q (w 0x2e1e649801a892f 0x6a5c7d0d30035 0x433c00d4b95972e 0x2e6685f801a972f) (w 0x28925cfc6331961 0x11d400d4a258c66 0x2e86807801a88eb 0x6a5d1c6332285))))))) (q (q (q (q (q (q (w 0x2c5400d4a7594ea 0x163e2c7801a962b 0x6a50cca190035 0x315400d4baba1d2) (w 0x143e287801a97ab 0x6a5eccd710035 0x35bc00d4bdf9af2 0x3016624801a97f7)) (q (w 0x2eda604ccab0035 0x18cc3044bb78c66 0x8b6116801a8c13 0x19da283c5070035) (w 0x18cc17246778c66 0x7860f0801a85cb 0x6a605cdfd0035 0x17d400d4b2d965a))) (q (q (w 0x1cde31987368beb 0x25725ffc63317fd 0xec00d495d8c66 0x1c4e389801a8077) (w 0x6a3edc6330fb5 0x2d6400d4c1198da 0x309e7d3801a96b3 0x6a617cca90035)) (q (w 0x415400d45ab8b56 0x30d687e801a9867 0x6a252c4a50035 0x1c7400d497592ea) (w 0x30de751801a8e3b 0x6a562c6331589 0x330400d4c3fa35e 0x312e6c3801a9893)))) (q (q (q (w 0x6a066c0cd0035 0x18cc01b4c4d989a 0x5be0b7801a806f 0x6a318c6330c61) (w 0x3f6c00d45dd8bba 0x18ce7d887fc8037 0x15fa599cb331e59 0x90c1d14c558aca)) (q (w 0x392c2ce85b88487 0x22a22cec6cf0fa6 0x374c1d545b992d2 0x422447a4c5f8af6) (w 0x29660f48a5898c3 0x4272631cca311ed 0x17a41a34c698602 0x17a609d852d06d6))) (q (q (w 0x31b62b890790f51 0x7bc11f8f2306a5 0x1b2c3008dfa98ef 0x23920f9c1f30d9a) (w 0x237a640c8d709a2 0x18444484c8b9b32 0x29760408a5c9927 0x211264cc1ad0879)) (q (w 0x2d2c5714c9d831e 0x15e411b87da9697 0x328e87387f89943 0x2fc2654c047112d) (w 0x1fe441a8cab871e 0x6b40d581a11102 0x6ae0c488348343 0x205c0d088870ab2))))) (q (q (q (q (w 0x62c65188868343 0x6840d6c88b031e 0x32c60cc88869947 0x32d665188350ab2) (w 0xeb465bd03719fd 0x1fe486e8881071e 0x328c41a8559196a 0x22020d0c1870342)) (q (w 0x222c87390dd1956 0x328c0d688349947 0x6b40d58816835b 0xe3c55e86ca8357) (w 0x221c44085651726 0x205c0d581950326 0x6840c3888b035a 0x2bf408f8d7e8357))) (q (q (w 0x221c62a83ad0aca 0x6440cc838f102e 0x6840c3888b220a 0x20d20d0c1ab0ff2) (w 0x6ac3fc81a10316 0x6ae0c788868343 0x3cb20d6c79f0add 0x205c44387f90aca)) (q (w 0x222c0c4818f0316 0x6ac41a456f906a 0x62c77787f88357 0x2af641a81870356) (w 0x20d40c583170ff1 0x48c88743178356 0x10cc18b811b023e 0x205c3fc8abd15fa)))) (q (q (q (w 0x15bc0d581890316 0x48e41a81871116 0x20d4091818d1101 0x6ae86e88808247) (w 0x22041d48e0119bd 0x61c0918b9121ba 0x9c42843179116 0x15be03080c50867)) (q (w 0x2af64408b9121b9 0xcbc66f910f02f5 0x46c09181871116 0x11c40544ca3823e) (w 0xf240c3888b0153 0x4372238c88121ba 0x222c2388cab95fa 0x1e465544719102))) (q (q (w 0x48c445888108e2 0x33fc03b8ca280f3 0x1e618b812300f2 0x222c03b8cff1579) (w 0x27a238c3170246 0xb041cb814d0866 0xce40b9817b018a 0x61c4458f3f0aa6)) (q (w 0xe7486e81230342 0x5ce18b811308e2 0x337c04f856f02e1 0x44c0918187065e) (w 0x222c05490dc813f 0x22040b981870153 0x27e18b8471013e 0x49c07484710151)))))) (q (q (q (q (q (w 0x48c03c8187013e 0xcbc66f900c80f3 0x48c18b80791102 0x27e66f81aa80f3) (w 0x2a64458b910245 0x1e401f809f0245 0x4641d4409f8152 0x61c05490dd1102)) (q (w 0x4a2089c079013e 0x437444081a5196e 0x61c09181130152 0x61c08e83a88227) (w 0x27c86e88810226 0x337a03cc0790152 0x61c04fc3ad15a2 0x3c4444340a98246))) (q (q (w 0xe2c0bd807b0332 0x61c44580a919fe 0x441403c87f90246 0x1e4882407b80f2) (w 0x44e7d08cfe8153 0x222c6968cb10ff1 0x46603d80790246 0x46465885570051)) (q (w 0x48c445807b0152 0xeb203dc0790ff2 0x61c62a816d0226 0x1fe40cc8887220a) (w 0x2a6091807b00f2 0x4414054811f013d 0x48c03d8079030e 0x1ee568857880f3)))) (q (q (q (w 0x220404fcb511672 0x48c0c3856521ba 0x61c04f407980f2 0x13ac00d409f8246) (w 0x11dc0c887f88153 0x222c2bf858319a2 0x1e440b8123030e 0x221a089c1a50aca)) (q (w 0x1e440b8113032a 0x2cda08cc4f90227 0x39a46018b870826 0x47644288171d56) (w 0x2043c88edb1261 0x21fc08c8b890eb6 0x22142c18169023a 0x155c2a2889708c6))) (q (q (w 0x222c28d855919a2 0x6942b288950226 0x338208cc2511102 0x160a08ec1a51552) (w 0x334408c84630376 0x159444581a5023a 0x4766978c548233 0x48e44686131121)) (q (w 0x2aa46688b8d0231 0x48c0d2888b036a 0x5b60d28123133e 0x4740da8ba70231) (w 0x15940b681a51116 0x1d743f386b882db 0x431c657811c82e7 0x4720bdc5650376))))) (q (q (q (q (w 0x4640da8f051d8a 0x183a08cc5651116 0x3acc6d18e071446 0x6ae048826908da) (w 0xc5e0f88daf13d5 0x414a19cc6871ae5 0x180c48e81f114f6 0x18ac3508b5c872f)) (q (w 0xc5c62086030867 0x61c1e58ff0862f 0x4c48a48a9688c7 0x12bc23185671a0a) (w 0x7c44f58c41120e 0x2fbc1c9835916a6 0xe5c18b8a070c06 0x194c84389d088e3))) (q (q (w 0x3c5c620846308d2 0x11c445688991fee 0xd645a981f1059a 0x281c82983930706) (w 0x281a18bc397062e 0x270c7f843978726 0xe5c8298469030e 0x7bc1c18a38872f)) (q (w 0x15941c98ff088c7 0x7e2238c1871386 0x1b420fcc4710c06 0x7e61cb81f90672) (w 0x270c3018da312ed 0x282c2734397830e 0xe5c2b281871e52 0x41421cbc1f103f2)))) (q (q (q (w 0x1b346f1833b0382 0x15ec30181e903de 0x2b721c6c38d1386 0x20dc44e889f20de) (w 0xc5c166838c88e3 0x318442544f98e7a 0x15be11c8ede8aa7 0x7a4350c23721d5)) (q (w 0x18b46298b5c9117 0x180c0f88d0d0866 0x1ae03588b28867 0x227a48ec603131d) (w 0x1b1c28d914b0ae6 0x250c4d186950ca6 0x22641d0875f0ec2 0x18ac2e188ad1fee))) (q (q (w 0x267e73b88d69263 0x1d344d18a970ae6 0x3cd24f5c75b0ec2 0x22cc41c85730276) (w 0x27ae4f583a1072a 0x3d8c180813b11c9 0x1ea43748a9700d6 0xb344f589f10ae6)) (q (w 0x114c498851b2296 0x118c503835920a6 0x10cc18b873d123a 0x7c4301839709f2) (w 0x2dcc34a413b859a 0x94c2b28ce493d7 0x10cc48e8a070c56 0x25fc46b4a0b8c06)))))))) (q (q (q (q (q (q (q (w 0x29543a888e51166 0x194c5058e93152e 0x170c498813b1882 0xd64829862b08a6) (w 0x10cc48e8a0708c6 0xc5c30181f1059a 0x4ee27c873d072e 0x2d72219c30113d5)) (q (w 0x2e52231cb591936 0x247653d85730cd6 0x114c42588e518c2 0x22cc4a2891c9263) (w 0xc5c0f889310866 0x170c27c873d072e 0xce431684530c56 0x22d248ec13b0c06))) (q (q (w 0x170c48e88f50866 0x13e41cb86030c56 0x414c4978b5c923b 0x4ec0f8891d16b2) (w 0x22b45c08432923b 0x24741cb860322b2 0x24bc8ac8898925f 0x4ec231891d09f2)) (q (w 0xe8422989a6923b 0x227c2318ff70c5a 0x24be1c186031132 0x250c1a28fdd00d5) (w 0x1ea43d189310dd2 0x13e428d892f0ae6 0x192c13c8453072e 0x157c31585c3095a)))) (q (q (q (w 0xce439e862d0856 0xc5c30186c7189e 0x4ec48e865303e2 0x267c761406b859a) (w 0x192c13c806b13e2 0x18b4215855f095a 0x1cf418b892f0672 0x313c30186c70a36)) (q (w 0x13e409d891d0ca6 0x4ec23182cd072e 0x24140f88f1480d7 0x1ae09d806b0c06) (w 0x270406b8a9f1ae5 0x12e409d8a3303e2 0x1ac1ac86cd0d92 0x1b2425c904f0c06))) (q (q (w 0x1cf403583590d9a 0x1af2035c603062e 0x1c541b4813b8bfa 0x8c1ea87750e32) (w 0x23b20f8c21707ca 0x61c1e58339a12e 0x13b453d8a1a872f 0x245c4138b5d09ca)) (q (w 0x10ae47d830105fe 0x18b21cbc39d072d 0x210a231c60108be 0x237458d8e510722) (w 0x159c6cf86cb1882 0x2c5464d84c91976 0x1aac2ea858d0956 0x118c0798c710ce2))))) (q (q (q (q (w 0x23b22afc68511f6 0x2b4231855f157e 0xe7447d8311122e 0x10ac44682f7072e) (w 0x1a9c7ac8eb08857 0x209c2af83250636 0x118c55f88ed09da 0x29cc326455f91f6)) (q (w 0x27bc3d488dd0ec6 0x32922fec8fb0aea 0x229489988430722 0x114c6da8eb1185a) (w 0x223403580f50bfa 0x23b42158b150abe 0x2afc41386710956 0x326c52684ed18e2))) (q (q (w 0xe5c2c688fb08c6 0x15ec45d8b5d0992 0x42544bb43979ebe 0xfcc048844a8857) (w 0x37e43da8cdc8abf 0x104c008855f080a 0x11cc2a7800d0c06 0x157402080dd0ab6)) (q (w 0x61c6d18bdd1faa 0x101681089771fa2 0x1004194832f0021 0x61c5f184048abf) (w 0x23ac0c78840880b 0xf3c020918e8bfb 0x45bc2c746a788e6 0x32402388370d8f)))) (q (q (q (w 0x212c00680091a1e 0x3842af47158af6 0x12e42a3883d0e2a 0x3428d807f0d4e) (w 0x18063008bda8e2b 0x343c02386c708e1 0x151c46b88f50abe 0x63c07084ad0972)) (q (w 0x146c79387150d4e 0x180403f85fd0012 0x7e4006818708b2 0x3fc402481a10af6) (w 0xcbc00740e1880a 0x1dda202c3b10652 0x36122a3c9b9031e 0xf435384bb004e))) (q (q (w 0x3c9c202807f0a8e 0x17f42bd860103f2 0x3840c38ff108b2 0x26e40cc8012807b) (w 0x1fe1c790c28027 0x23c84c41f9807a 0x61c69e80a700ea 0x4084020803d01c2)) (q (w 0x9c4dc408f92ee 0x29c0b58075024e 0x408402081871a7a 0xf3c4bb8473011e) (w 0xf42ad855d01c2 0x156c1e78a4d03f2 0x27da013c03d0aba 0x9c4758de5071e)))))) (q (q (q (q (q (w 0x173c50c4027807a 0x20dc8b7884a807b 0x26440f408f907a 0x132404781891032) (w 0x61c23b8ff909ce 0x68407f85651622 0x42ec0238f270092 0x3c9c2a1851b1382)) (q (w 0x20940c48840811f 0x1fc810408f811e 0x16f203fc08f0ab2 0x61c4e1408f9b1a) (w 0x45bc37640999566 0xccc1948e3310be 0x146c1fe80471442 0x1fc0c380430a86))) (q (q (w 0x26455980490342 0x200a021c4590aee 0x2667df89c10316 0x2641e380430051) (w 0x11642b285551566 0x2844646402980fe 0x1c8c52540438906 0x26638b858c80ff)) (q (w 0x3b3c72b87b3043d 0x250c44a88831112 0x29403a81d681c3 0x38c203ac269011a) (w 0x30415040a59bd2 0x49e1a98175057a 0xa7a0b5c4ab0925 0xe2480f41a18576)))) (q (q (q (w 0x195441941f98ce6 0x227c07a8e7e878f 0x7d42db4405910e 0x347223bc6cf08e7) (w 0x9fc59d449397a6 0x12ee26481a5191a 0x139e2778c5b079d 0x18c2202c7410809)) (q (w 0x151e3c589a30ae2 0x23d22aac9f31fd9 0x1e94477455b9eca 0xaa2aec6111242) (w 0x1844823455f83ea 0x23122fecddf0b7b 0x2852300ca2f1572 0x184447f46a78a5a))) (q (q (w 0x1c567078f608d8f 0x1b1e70d86c71205 0x1dde2b185451b75 0x188a3dacee30041) (w 0x439a401c30109a2 0x42644dc48258d8e 0x412045c9770116 0x1a62420c0c91dc6)) (q (w 0x15ca475c4c313c6 0x5148a048fb935e 0x40c3b648ff9272 0x772081c0c91082) (w 0x40c34585c11dc6 0x30fa081ccc50192 0x15bc3bf8b8b0b1a 0x24c3448a471dbe))))) (q (q (q (q (w 0x40c06484990d8e 0x1dfc2b38cd88eff 0x2044a441038206 0xf4423e8d19098e) (w 0x142e363850b0822 0xfc41fb80a112ed 0x61c679814f0a8a 0x1b1c2b380490a16)) (q (w 0x3b4208856700ce 0x24c7a340678206 0x19c24a83c507ba 0x19e08180c9005e) (w 0x35424c86891741 0xbc03381e703ca 0x28636380c90206 0x8459080811455))) (q (q (w 0x3540ec879d2106 0x66c2b381e703ca 0x3ed20a7d1971372 0x11f40a78685064e) (w 0x12bc55b8f1a829f 0x9647758d330b9e 0x2840a785671cd6 0x40c017810500ce)) (q (w 0x96636380ed0192 0x2adc55481171e09 0x159c34583d71c4e 0x53c12c876d0d8e) (w 0x331406a81dd0142 0x40c017810500ce 0x42a017c0c901da 0xbe01780c91b36)))) (q (q (q (w 0x2262033cf4f1259 0x1162050c601145e 0x184c46e410399fa 0x24ec461411791c2) (w 0x40e0c38102829f 0x130a12cc6811891 0x65440c43f18ea6 0x221447f887e87ef)) (q (w 0x12663448a08892b 0x352a257c7390ae5 0x19a285c6c71f42 0x180634a86990caa) (w 0x2ca345c69f0c55 0x237c466886b1fce 0xf3e36383ce8e73 0x27023a9c6c7137d))) (q (q (w 0x1b1c4e6477f8d8e 0x35e36380d69083 0x2bf2481c6c7157d 0x1b1c00849058d8e) (w 0x3e363800e8023 0x31c2005c6c70015 0x1b1c3bd491d8d8e 0x24be3638c148ef7)) (q (w 0x2f72276c6c709d9 0x1b1c56049318d8e 0x25163638c469277 0x1f4a4a4c6c71a31) (w 0x1b1c4bc47d38d8e 0x25fe3638b2892f3 0x29ea4cfc6c71375 0x1b1c6a549a78d8e))))))) (q (q (q (q (w 0x26e63638e4e935f 0x2b0a4ddc6c71c89 0x1b1c79e49bf8d8e 0x27363638aa69383) (w 0x3db24f1c6c71721 0x1b1c7d249eb8d8e 0x27de3638b8a93e7 0x3ffa505c6c71f6d)) (q (w 0x1b1c5b04a118d8e 0xba636382e89443 0x8ea511c6c7172d 0x1b1c55b423b8d8e) (w 0x28be3638cd09457 0x443a326c6c70c99 0x1b1c7184a398d8e 0x292e3638ba0948f))) (q (q (w 0x4582526c6c721e1 0x1b1c2714a738d8e 0x29ee363916c89c7 0x26420dfc6c7037d) (w 0x1b1c20049918d8e 0x118636384608803 0x21f254fc6c717f5 0x1b1c190487d8d8e)) (q (w 0x2a9e3638e508643 0x257255bc6c71815 0x1b1c51d495d8d8e 0x2d636380b49477) (w 0x437a55cc6c7159d 0x1b1c6094abd8d8e 0x2b063638d02957f 0x162252c6c70949)))) (q (q (q (w 0x1b1c56240598d8e 0x2b163638e029587 0x3c6a567c6c72351 0x1b1c8d64afd8d8e) (w 0x2cde3638f049653 0x2cca11ac6c70469 0x1b1c1fa4b338d8e 0x936363824c87eb)) (q (w 0x472286c6c70a19 0x1b1c0bd411d8d8e 0x29636380a482f7 0x39ba273c6c709cd) (w 0x187c10746c781ea 0x2d86024857b1b4a 0xdee1d7837b0f01 0x281413c827f1351))) (q (w 0x142c6d8883f026e 0x124443833b1486 0x1acc44f82f706b2 0x18fc746862b10c6) (w 0x39e4129826303ee 0x2b341d8837b1b52 0x3c0cebd075e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14794586003383372562438),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,8264798949741574537249),(13,1121515066619011186),(16,8486502173637977514081),(19,1139543211910078497),(20,9335047882586253582369),(21,135255434215559),(23,1728663),(26,8892371097101677158542),(27,127005874872384),(28,15503646784),(29,68312389427989571186147442),(30,9335174024612338540658),(33,4243165518152599814166),(35,16980123835),(36,1581239),(37,309515236545801054768156917789),(38,69288159443515199456957103638206169105),(39,86447346691911527884062752),(43,52174531574135881825911143057186021425),(44,1013431426153185422),(46,4462657536922256616090412386558096),(47,16107700288),(49,623997044324473749823011897524),(51,1135043460572610649),(52,1121499123901980838),(53,139104395567159),(54,1121528813870399631),(57,15503990898),(58,62870046285213568077013134),(60,100065826226209),(61,58337386221991189621710902),(63,76472749431397802342301729),(67,19948530483311984024567814),(68,11409694859),(69,8265006116424280752161),(70,936836693692129415),(71,1044962122311188646),(76,15235530866),(78,4611951758295341178902),(79,869294793908731937),(80,1135012671697158205),(81,554660008826799254484510949512),(82,128105185640590),(84,1121520014421336178),(86,1139547611097399488),(87,86448526675474819022266387),(89,19109802627395240610011181248663535648),(90,8228090130621636223126),(91,282270278373146871828672757766),(93,132505111314601),(102,1017933375104016498),(106,92918531571846),(107,132506252378321),(112,4694644454641154232316379653527020616353906742),(115,76472675473257231524511897),(117,534854175943384603354314457224),(119,9298276038363923882136),(123,14351864157160289263626),(129,554663636046894385549053870113),(131,12215058583),(132,1121520564580032626),(137,12214255649),(138,8892366583054944518287),(139,131956832157786),(140,1117016414861107254),(142,1013431976445870237),(145,131956831862838),(146,136351992594552),(147,544750443698991235197847158899),(157,14020088496555383291949),(163,1825580289944514897476308764278790),(167,708176663915698833779585720342),(178,136351992373368),(181,119861331779699),(182,123707273224246),(183,1108007018663657586),(185,1445724207648178236),(189,136904298733725),(190,1121523866068074662),(206,76171514222283411542409331),(208,851282596369686643),(209,11806208973588706598929),(210,14564114486),(211,4612122915974116999197),(212,1008911879848984609),(213,1135039609463734417),(214,1855536378965327952),(215,1008926176184057889),(223,15100747921),(225,9335065933273478987933),(228,71636972226331059042861204),(232,32040223802813787805122570),(234,4125806661722910743014263376384913609589063714),(235,91819019944070),(236,94018043199622),(237,98416089710726),(238,124804368777350),(240,9187564043226246914162),(241,74961702850859156133642392),(242,95117554827398),(243,99515601338502),(246,16107651130),(248,34712057826119396263493039813858120101784226947106),(249,9335137989766931775669),(250,1859699),(252,626472924587480426461934297240),(254,1324114368224616454),(258,1121499123834757255),(260,1080963976328511511),(263,1035927981128999046),(270,277330306866150144393750085666),(271,931039717331005828323848421448),(272,15637889193),(274,842266599142613106),(278,9187564043223428407410),(281,1121496924475826326),(282,123709823656089),(285,842272097640358027),(287,102266125508746),(289,11806208974138261200928),(291,139100637536349),(292,1414190210337841178),(294,1139537714419048656),(296,1116998272919207993),(300,1139547609688113266),(304,15975646010559141511190),(306,1085494518689120457),(309,98417700552850),(311,123616834470152191827386402),(315,277328793864097631546246447120),(318,11585073224685896048666),(321,1338782651207984607975840436797446),(322,11289920813158069854226),(323,11289920815357093109778),(325,1107986125795041427),(326,100617462112370),(328,102816485367922),(329,99517816004722),(331,102816619585650),(332,100617327632498),(333,102816350888050),(334,837769598330101906),(335,837769598330101875),(336,819754100241612915),(337,76473745609628124609700009),(339,86748618551282849632485398),(344,14020088496554242416693),(346,63144820787425168969048615455581233184),(353,544756790485752738703819907216),(366,842273747243294867),(367,106115422748829),(368,131953946189936),(369,1085493967993757830),(370,76171514159206626265301107),(371,10552541996447690915854),(372,1085489570215706822),(373,122608432676928),(377,1121523313359126711),(378,1040433231030558870),(385,15975398314778928021559),(395,1139543211574140983),(398,1540284403572727833),(399,8892339555959957332059),(400,1121502422638067854),(412,1035951072483262497),(433,1139547609016713330),(441,1000293334364073784938147889181),(445,132504104689824),(454,76473450403159657158123676),(458,792349332072929274772731658272),(459,139104932905062),(460,842272646657925267),(478,32040223946946570214768650),(480,14794739153262386675778),(483,4612231017209721708569),(485,139104395993248),(486,1139547609620979900),(487,14228750536),(490,1468229558448218118),(504,3579064712152207597590),(506,74962293196215708750135464),(507,837753100084658209),(512,66800678634040638034854036),(513,9076838526293229486217),(514,1072123780730046251076921262105),(517,1558304301049856011),(518,117269494288334069109948482),(525,126035128862779262621941786),(530,999918977332396170),(531,999920627271442630),(533,123157450194977),(535,83572547919905),(537,36574286156377732552253472),(542,1008889883777048600),(544,15201202598604196814873),(546,1108013067185963177),(556,123155772473377),(560,14228791441),(561,16980517069),(563,3547423),(567,9335174030110903509197),(568,67707889516590671866576951),(569,1108013067185733747),(570,842273747041992818),(571,1044962122109862003),(572,1121528812594897041),(580,12470512453668838203410),(581,120410819158130),(583,117112149532786),(584,120410684416114),(585,7505108121847589904702478972575799),(586,539798078894022058797917536278),(587,1108009763550158962),(588,15100993650),(592,517249969341432039186687935647780430217282),(593,25942769225122153660669548427196984680334556897306),(594,5132058762722127908930786189181042),(595,16617236399593237087901235419493253126),(599,1400672816600842272),(600,7859263322892843270280),(605,65590940846900451891003414),(607,544759813944144032382082695302),(624,9335174032859279827128),(625,1085491220153868441),(627,8892371098201793134792),(630,136903761952921),(633,1139535512845320360),(634,1112509519048122522),(636,1139543209829310519),(641,1008901434487865377),(643,1099002568859426930),(645,869293695404581017),(646,9335092956520846590156),(647,1017936123883069554),(648,999920078253801619),(663,123315045737123898500644930),(664,123314123386407213708361757),(666,1121502422638174368),(668,1121502420288675873),(669,2515266406971510306941989988876316),(672,123709756645491),(675,8701708382996231959396763923046432),(677,9335169526510470668403),(680,96723216019022085041291296),(681,9150593986733705986141),(682,42041886295828619415887038280378007704),(685,9298276029017134923869),(686,76170591286023999340290080),(687,135255433470067),(695,1417355),(700,819754099772031030),(701,139104932995265),(708,122059750949009),(709,119861331779730),(710,1884387),(711,1117026862100791410),(712,136355079839911),(717,1292599620019126304),(718,69823694141348060060778662),(719,130304208887976),(720,134702188298408),(725,1139531664151781490),(729,1032516346314112931077443518523),(732,8855301948774091194429),(734,1080987066072653913),(738,13872496542763753201752),(739,13282160193960348811304),(748,626472923849610658564743037042),(749,1080992019110232232),(750,1139542660073562226),(751,1117024664621220008),(752,122059348295819),(755,1032479775976032704315389599826),(756,940939013525403961419945697309),(760,1008911879848075288),(762,842273745968218226),(764,103372308143979643743551510),(765,16107372568),(766,131956428963929),(767,13429734148749316948012),(768,931007081019835621766788350008),(770,1121528812595183789),(771,139101979648157),(772,8855504620655008465011),(773,138554573168812),(774,131957301805228),(775,138554371571884),(779,222108865871974),(783,1135044011470151851),(785,36574175444400737622622240),(787,1035933477075992609),(788,1139547609419407541),(792,846818694760563553773871104055),(793,9150449851753615007760),(796,132506990665871),(797,1666395641519759410),(799,135804719833184),(800,4612095891077146583065),(801,134705409581170),(802,135803847467122),(803,1108019663920054386),(804,1108019663919792242),(805,1108019662846050418),(806,1139544860841803964),(807,1099002567986659442),(808,136904835883177),(815,13724918087124272185396),(816,62476231120297846563851675032787419202),(817,950361788171845811),(818,139104933027954),(819,136905641074802),(820,136905640812658),(821,139104664330354),(822,139104664068210),(823,134704470073458),(827,1135043461982658675),(828,1135043461982355571),(829,1117027411990839411),(830,1135041810500321395),(831,1135043461982617780),(832,16712130674),(835,16577781874),(836,16577388658),(837,1121532113076453561),(838,1117028512710443123),(848,1035930730847641768),(851,12765709912188456771610),(856,292766964819116057),(858,106114214764697),(861,517249969260297448407461202620828797698114),(865,9298023790046486437952),(866,15033229408),(867,1396182408629633049),(873,14351864145614343323654),(874,1035949973643051142),(875,14499438098204019736582),(876,131956831649820),(877,14315123789751604543522),(878,2312442300355490579888528234397714),(879,14942159955973048975366),(880,15089733908562725388294),(881,15089887040847405711394),(882,3449143),(883,3514655),(884,3547451),(885,37783175050993310500126742),(886,837768498281513018),(888,2765606863080066743648995440434436214725230614),(890,12987070844371908952093),(891,3350805),(893,3449113),(894,3514649),(895,3547417),(896,9298244507668638433447),(897,3416349),(899,2547993),(900,3547421),(901,9298276038363789492392),(904,9187451427393482580082),(905,2810228769089266267818213419005790648354947086),(906,36573585126059736060846112),(907,15503966322),(908,14499591248083033849922),(909,14315123807345938333762),(910,1139527816330846322),(911,436899197002948622),(912,3186983),(913,1139534415481421978),(915,3350823),(916,3187015),(917,2398342468350481932302),(918,1085489569947107470),(919,1540284404378034201),(920,3186995),(921,16175079584),(922,1892487),(923,139102919434355),(924,623987670500229230434481537056),(926,139104395567261),(928,3547447),(930,2434136759790973803798492227059736),(933,3350841),(934,3383611),(935,3416379),(937,139103321718937),(939,14020088512500852293692),(940,80273610948675),(945,3547457),(946,14647165200672710262850),(947,136904164434089),(948,1085491220154237070),(949,14942313105852063088706),(950,126453636219014),(951,58334913813285427608764438),(952,15052993570294320398402),(953,1080944184179867760),(955,1013430326775996573),(956,37783396492990289057120288),(957,9335174029560409325768),(958,2066283055127843749902),(959,139103322218696),(960,1117015865843515488),(962,3383639),(964,34760196396652087828807702),(965,3514711),(968,3383643),(969,139103657795805),(970,12802585385937366638647),(971,3514715),(974,1116972981198831736),(978,37783101264017565484982304),(979,80273610948714),(981,53331011780633),(983,33853797224871842992676870),(984,138554640236731),(986,1035949972367810657),(987,119861331779735),(988,1085497817425354950),(990,9298244510967039312044),(991,76171477306276165937881288),(992,916151800548384049514617913360),(993,86447051521491650942795888),(994,2312442299146564760276648040136722),(995,3416435),(996,135805324181705),(1000,123709823656081),(1001,98968060395688),(1004,36574286124867380446691360),(1005,9334894774494520754291),(1008,11806208973589243494429),(1009,86446239720631720074551310),(1011,3416445),(1012,9076897086833623203954),(1016,3383667),(1018,85766269313052),(1019,3394610782210772647950),(1025,4464621025926280831008),(1029,128108608602279),(1031,106394622747098993755029536),(1034,1108009767442727026),(1042,139103321661585),(1046,16711925874),(1049,544999332089618457),(1056,15101231313),(1060,56524034120313123050553369),(1064,819735405792378934),(1066,837749804301860922),(1068,864771402066083904),(1069,126458535739597),(1071,981883686357368922),(1074,64475265903537215234865257122017591328),(1076,10588976090494949449784),(1078,1288079524898275357),(1080,1108009767979884658),(1081,136349911810081),(1082,11585118278275161350194),(1084,999918978003992774),(1086,1085491219483164841),(1093,126456388042925),(1097,122607828803737),(1105,76171477328791963172225138),(1109,842271545871089778),(1116,12886179873),(1120,134704335569011),(1128,76171477328791965319970930),(1133,14899667058),(1137,842273746773524594),(1141,4464580488582973030422),(1145,1121511768218574962),(1149,29319845736436971480891424),(1151,3357676757270472687638),(1153,136904298930380),(1154,123709622419609),(1155,9335169523761758765171),(1157,9187564043225643262066),(1159,2028471242300489109506482273075206),(1162,9187564043226247241842),(1166,136905372631244),(1169,52177188911502288994206700416757366843),(1172,1121515066753458290),(1173,1108009767711449202),(1175,121510733349021),(1176,139103053611165),(1177,3383583),(1178,2629919),(1179,806175123316146202),(1180,1288079525166710806),(1181,135804518867086),(1182,122059549655185),(1183,2398328957551801188366),(1184,15975722638823687389209),(1185,3449209),(1186,8191340771957957787802),(1187,1008908577555570715),(1188,120410080493710),(1189,36574286124865180886564896),(1190,126035128903319903525101618),(1191,1035947773545725979),(1192,2892063),(1193,3088695),(1194,8191345281052122964082),(1195,5111783788616877406275515687633011),(1196,594245071879327059109264850984),(1197,8681480432176133911903036615426074),(1198,74055008486149284502438003),(1199,119860392173706),(1200,846779546565165170),(1201,8855419025868775497821),(1202,1288079525166899232),(1203,10551974509357860085815),(1204,8855301932278463569979),(1205,122059749908495),(1206,96722109214379864847237176),(1207,131956831289451),(1208,16108011627),(1209,1288079525166710798),(1210,609104282466564600413853016078),(1211,123158188392481),(1212,76472749431394504344289394),(1213,1013431975237787790),(1214,842273196212314227),(1215,139103321989273),(1216,1139544862251253969),(1217,1135043461982617785),(1218,1288082823433101326),(1219,139104596893867),(1220,2629947),(1221,1445688469694595114),(1222,8154325639884241059904),(1223,136905372827879),(1224,1013430323420307610),(1225,20605062413339159549049246343288291353),(1226,134705007009907),(1227,846779544618819698),(1228,10552519497145680920598),(1229,1098981675721973874),(1230,309521584070576447957808676896),(1231,123709890978001),(1232,1139513522008596634),(1233,3514721),(1234,13023964301730452537376),(1235,16174973137),(1237,37783211921949166198521888),(1238,707150362641645626),(1239,12081004712),(1240,4612095886679368613917),(1241,2580767),(1242,4612208486017445404701),(1243,2535600816706162261670368614023197),(1244,842273747646120104),(1245,106115557187752),(1246,9187564038826791084185),(1247,9335174000970690699378),(1248,1121520017105748125),(1249,139101174341792),(1250,139102919434394),(1251,15503646890),(1252,29319845722916825407553568),(1253,9335065931070697578586),(1254,9113705002738891890841),(1255,3383607),(1256,36574286084320138514333728),(1257,2629943),(1258,1139547610090455154),(1259,2810167),(1260,76171477238698530483658866),(1261,1139531664017686696),(1262,3449175),(1263,157785422086166),(1264,396355252263272470),(1265,1013431972486389905),(1266,2547999),(1267,100065961238662),(1268,127005875388566),(1269,67404514350056843261575318),(1270,1117015865104736310),(1271,34760196392142437129330710),(1272,9150593972441799458873),(1273,8043622688235273388188),(1274,6936818046562217599110),(1275,98967590625448),(1276,1139547609419415666),(1277,106115422945453),(1278,136904701657257),(1279,1139516821147631770),(1280,103366643826827),(1281,75264524651116065562009691),(1283,9335169526508390031475),(1284,2015457),(1285,8228076619823291138216),(1286,3416411),(1287,2842967),(1288,7121285484550198460570),(1289,9298280537558256320614),(1290,1558308699163549722),(1291,1135030815182258288),(1292,1139547610493419634),(1293,139104395854029),(1294,1108018014988058793),(1295,123708011520153),(1296,9335174018563480813682),(1297,846779545558401138),(1298,9335169526510873321587),(1299,9298239943588489093232),(1300,842274297670066290),(1301,123709890977992),(1302,1035947768780996691),(1303,123709890822301),(1304,8486340029205837258813),(1305,1139547610761625714),(1306,130307631538349),(1307,3357703783267290365978),(1308,547217860042301974545221910664),(1309,1139534415480955025),(1310,1008926173768187931),(1311,76473708756653131980701811),(1312,1532043),(1313,1117025214578606248),(1314,1966183),(1315,98967590600846),(1316,1035930179346415643),(1317,9076779967951456764018),(1318,136902151184556),(1319,1135030266030686301),(1320,1040453573673074823),(1321,1116994424628682904),(1322,35063091929821754662772762),(1323,227063311826999),(1324,138554639851689),(1325,3039543),(1326,122059078901775),(1327,102816753819802),(1328,37783396492999085485940824),(1329,571983612040409045366091284506),(1330,869297544030929050),(1331,9298280536463375671411),(1332,13872496542212319518776),(1333,13872496542762679066649),(1334,37222278560237887437003879249375002760),(1335,455612715245090992391564951686),(1336,544992733207773209),(1337,103916399558813),(1338,9335174021863693779058),(1339,1098993770350174322),(1340,9298028310144627318940),(1341,999920627875446926),(1342,13651613032275862511698),(1343,309521584070553912365539541018),(1344,8043627195683594010775),(1345,1589837195895308344),(1346,9529810983),(1347,849303339624973870246088081440),(1348,4543799551110257259754182165364768),(1349,76473708689116182483411059),(1350,139100838338653),(1351,8191345281055680061587),(1352,132506721820814),(1353,12684992654),(1354,91269868142731),(1355,11585073225236054728730),(1356,1139547610493157490),(1357,869298093518168209),(1358,1085489569477017735),(1359,74962403822613863385702514),(1360,1013431976714305681),(1361,1121511768487010418),(1362,1693488162481840216),(1363,98967590600871),(1364,132506252443864),(1365,1139547609687883890),(1366,1139544860908855483),(1367,34760528465067011962527794),(1368,1396207697464320022),(1369,105563586428961),(1370,1108018014988288201),(1371,626472924107896624436454318194),(1372,616566985831266864190581244104),(1373,1860039977921339417),(1374,9335137985368885264541),(1375,1085495068377948360),(1376,8523395681581840605326),(1377,76171514199764863985188979),(1378,106115422748825),(1379,1693419988129873945),(1380,9076816017639599128690),(1381,8458373925023886146211620980228122),(1382,12953493664),(1383,75264709154589447095156904),(1384,106114214789273),(1385,12987016787981636993041),(1386,6936818044912748806259),(1387,1139544862251253964),(1388,981888085410529436),(1389,1121531563521802409),(1390,436899197540032541),(1391,436899197539819542),(1392,999919527894032538),(1393,157232310468633),(1394,623997044324469246772938997942),(1395,3394610777814538125334),(1396,37781330205426611501801486),(1397,136904701427881),(1398,1292566082363932698),(1399,2066283061724913516558),(1400,559616303415044578916955267186),(1401,135805324288142),(1402,136905372786896),(1403,3579064711052024610838),(1404,869298094524833945),(1405,1121530463204991160),(1406,1013431976714764500),(1407,16174940265),(1408,13873036977466138828856),(1409,113647919311233919278915609),(1410,32039338462675541940060166),(1411,1103504516803125429),(1412,3579064711049474424854),(1413,3579064711049474424846),(1414,1288061931168702486),(1415,123617277192009961460531234),(1416,85772108693537),(1417,12765709902292852490266),(1418,1139547610090717298),(1419,29319845736440270149648410),(1420,3579028676757112152089),(1421,34760196392146835175874582),(1422,4464359791306953932825),(1423,2066283061724913549334),(1424,396361849333006350),(1425,396355253806825498),(1426,869297544769020057),(1427,1139516820946133145),(1428,869298643206906003),(1429,73752813929218680074698866),(1430,8458373925023886146211069143785498),(1431,1589839395724034140),(1432,1017936124017287282),(1433,1013431976647139473),(1434,1139542659738017906),(1435,1013431976714305689),(1436,106114483224733),(1437,1544764912113598486),(1438,1035949974046179467),(1439,1139516820744831129),(1440,1013431976714698841),(1441,1562802403186180128),(1442,157233854021658),(1443,1067476821644869837),(1444,2515308503280075497729613917339700),(1445,4464630029824785858585),(1446,931007081019907696403256574008),(1447,1108001519159402643),(1448,106115020071065),(1449,1139543209829310579),(1450,15436611648),(1451,1121530463808970968),(1452,1139547609687761010),(1453,1080992019110232231),(1454,139104932995288),(1455,1711502556964552764),(1456,9187564022331902058630),(1457,124825907931286049741266966),(1458,297140974714950986839901093940),(1459,36574286156395326617550880),(1460,2015451),(1461,8191340772507713495179),(1462,170428060852274),(1463,73752592536779443454320793),(1464,76473745650164369412382834),(1466,9076635854963142369395),(1467,12953518141),(1468,981868291314892833),(1469,1085489570618409158),(1470,869297544366366874),(1471,128106058186921),(1473,1017933924591100018),(1474,8523413677836462268531),(1475,846779544820039794),(1476,37782289463144991978422286),(1479,6936818045460960821362),(1481,1013431975707648145),(1484,9187564043225642999922),(1485,157236269916185),(1486,18943527341844850648433164718503567378),(1487,9187586566719794389107),(1489,6936818046562150465651),(1490,37783396492986989851140125),(1491,16711999710),(1492,3394610782210772647958),(1493,9335174030110500823154),(1494,9113727521837480018120),(1495,15436873824),(1496,9335052420825128337562),(1497,34758794281953104350101526),(1498,1139544860908806301),(1499,120960977576051),(1500,11409776786),(1501,15503966391),(1502,277331515939597768003812868140),(1503,616568496471861390734070620314),(1504,13651113095330674655303),(1505,7626953570371634206016490371997718),(1506,157231907807249),(1507,86749319824808420141703193),(1508,74961665777190732756156454),(1509,1837524727892598790),(1510,157240564908054),(1511,157234525061145),(1512,134702725243034),(1514,1121515067424546930),(1515,1558314196654506013),(1516,1121523863517569138),(1519,9150697570076971917426),(1520,11806353092076122865689),(1522,1103484725190959258),(1523,1441187618644951069),(1524,1558361479949549659),(1525,111838699131638170830815282),(1526,132506990485703),(1528,106115489833105),(1529,37783211944481459865616416),(1530,37783211944482009621430304),(1531,4464548965583463874585),(1532,1819510327235371014),(1534,549711573584510956456020017174),(1535,6899902032168378056819),(1536,3579082725447983906838),(1537,103366643654795),(1538,846779546565034098),(1539,83571004751961),(1540,1004418178309595250),(1542,132506654998729),(1543,1139534415481405600),(1544,9187586558474799693938),(1547,5050916748228279694518374927663136),(1548,1121515066753458342),(1549,1139544862318362829),(1550,5821668117791996939387748397580320),(1551,7674624745370176069774),(1552,136904701657289),(1553,136902150979737),(1554,11806479192865622130720),(1555,1139513520599122034),(1556,11806479192865622065184),(1557,1139547610493149365),(1558,1139547609687875765),(1559,1139531664957284466),(1560,53331683229721),(1561,8043622690984656339058),(1562,9335174032858675486834),(1563,9334894775044075135090),(1564,1139543211641249949),(1565,136905372827817),(1566,16175136849),(1567,74357276816506347190370418),(1568,139104597278893),(1569,9076838540586880647310),(1570,1288059731944095769),(1573,1040432129639604338),(1574,1121530463204868210),(1575,1139544862318100653),(1576,8486502192885001748684),(1578,123709823844512),(1579,7084391982655930638369),(1580,12619041175976855355464),(1582,29319808829438023770046493),(1583,1121528813870129336),(1585,9298276029012705771609),(1586,157233854021646),(1587,9187564043223428407462),(1588,309521584070553915114050027549),(1589,1950108670390173718),(1590,351604291002770912147912523802),(1591,136905372598473),(1593,136354476007629),(1594,132506990731433),(1595,76472675504793974727721098),(1596,1112516116586635318),(1597,238055407747094),(1598,1585333595798110240),(1599,67103500542408131869884559),(1600,1117015867520663641),(1601,16711999707),(1602,1108013067185471623),(1603,4243192539750364233750),(1604,1121523315305160857),(1605,16107913306),(1606,1540294300586934294),(1607,1540294300586934342),(1608,309521584070535900715876286496),(1609,131953610022966),(1610,4243161012899946897422),(1611,3394610782213591580694),(1612,1008889885924794401),(1614,85769021300769),(1615,122060422193353),(1616,76471457992662962175631414),(1619,2066283061724913541134),(1620,869297544634531894),(1622,123156644888609),(1625,1139543211977171160),(1628,981890282352754721),(1629,16711925943),(1630,8486398574354611904646),(1633,4464630018281725943833),(1635,846779546565034118),(1636,1116992773347090489),(1637,14020088505352482938909),(1638,15089733922307694616582),(1639,114859759342597481028821024),(1641,11806208973589042167833),(1642,102816485294234),(1643,15436529718),(1645,13651153631026661310546),(1646,1360017),(1648,16107618358),(1649,135805324288170),(1652,15503335559),(1653,57491443557272825640143496269403340806),(1654,9076838540586880450695),(1655,11585037204685372932122),(1656,1112517215025447111),(1658,12214657078),(1660,15503540393),(1662,544755278406032920444406988938),(1664,1288079523354746894),(1668,41377211416037469320923458104017076246),(1669,4990044759108075033841701747089430),(1671,98416425255046),(1673,127005942538390),(1674,80273879416966),(1675,1108012516490420390),(1677,76473561110659443088392348),(1678,13651113095329869160503),(1679,284756435243629658348332335110),(1680,11437499272096421175334),(1681,74962293196215706065412264),(1682,73752740142237981417889875),(1684,132506050961550),(1685,9187586566722344992934),(1689,128108541304966),(1690,34758831188952601950732314),(1691,1121528814205796553),(1692,188022394601527),(1693,8265006121920630620221),(1695,1080966175620202523),(1696,12987070831177165439005),(1697,252231819058216974),(1699,12685099174),(1700,65892212823396703455674390),(1702,999919527893614685),(1703,4543794599349140874029354768793736),(1704,12617998509),(1705,102815814008966),(1706,12617998506),(1711,138554640236716),(1712,102816283992218),(1714,127008761233591),(1715,102816753819818),(1716,12416532649),(1717,1042415336883305605417190965270),(1721,1139547061341700269),(1722,102815948292238),(1723,136905372475561),(1725,8265123232005697019962),(1726,6715317457704702402614),(1732,1139544862250991788),(1733,1139513522210095274),(1734,1112516666813104294),(1735,136902151053472),(1737,131957301805227),(1739,4464634536726974890016),(1741,1237127),(1742,15503655095),(1744,127008761438374),(1746,138555177181353),(1747,12483657894),(1748,12483764393),(1749,139101174456504),(1750,132506655137993),(1753,1392655),(1754,136905372598441),(1756,1121523865061089449),(1759,1085493969134764232),(1760,132506654998697),(1761,15503532174),(1762,74357535124981968016826515),(1763,122059750981777),(1764,15101149329),(1765,188029843685398),(1766,4243165518151660650518),(1767,1116992773347287094),(1768,1117024664621293736),(1770,123155503849561),(1771,136354475475033),(1772,138554371571901),(1773,5131994359914411224210022936608790),(1774,83569998045273),(1775,123155503726681),(1777,139101174431917),(1779,12987070831177367224352),(1780,15637749902),(1781,1135044011469668521),(1782,9076843042536300937305),(1783,124807053476009),(1786,120409074057355),(1787,1121502422637977753),(1791,123159866613912),(1792,106114214731921),(1796,139101174431925),(1797,7711175922554130087958),(1798,15906324646),(1801,9335151504415446753448),(1802,1585329197751664657),(1803,1163303),(1804,12654984380961251581974),(1808,1035949972569555115),(1809,549708248927772505289469345818),(1810,34760196392146835175874586),(1813,1121531562716274869),(1814,1121523862846480534),(1815,37783396492986988307603485),(1817,1116991675178483832),(1818,103371422700243763445039126),(1821,981870491076845706),(1822,128103306305670),(1823,1085482419967197336),(1829,124806650757288),(1830,9150666051479267631272),(1835,9150404784419448447030),(1836,136902151209129),(1837,103372308143979644079464536),(1838,1035951623917617313),(1839,120410617757850),(1840,15089733908563463725062),(1841,12953518113),(1843,12550774950),(1844,37783396492986988106031126),(1846,102816283992203),(1848,2312442300355490579888528234397717),(1849,127005942538418),(1850,999919524135018579),(1852,1008905284121591904),(1853,16175136993),(1854,120409073991835),(1855,11437499272096421175318),(1856,1022419932166848682),(1857,1121521114201645228),(1858,1139513522210095258),(1859,810742502202212376),(1860,98967590600810),(1861,1107986675685204118),(1862,8744765601171123798112),(1863,103366643785875),(1864,9335174032858675585177),(1865,119857236893723),(1867,3039519),(1869,15436562490),(1870,963203791195364248659031146513),(1871,106114483224718),(1872,102266125475975),(1875,10552375365460568571926),(1876,102264782405655),(1877,12215058455),(1878,123155504037921),(1879,58337017233056073467568161),(1880,1035926881885814886),(1881,16175136913),(1882,170428060852262),(1883,1441187618913443865),(1884,1121523315305357481),(1885,131956428595296),(1886,16107962464),(1887,34759864256161974921388054),(1888,1139544860841705629),(1889,67706560945638417969184794),(1891,1035911484024561697),(1892,34759864256161974921388057),(1893,1359887),(1894,1384583),(1896,1012721392766761445256486690830),(1897,74355800923858063028699251),(1898,846779546430816403),(1899,74962477695182193261068430),(1900,123617129618052973334986786),(1902,1040453573673099399),(1904,1360007),(1905,1499271),(1906,9187564042676491477209),(1907,14351864159359312551942),(1908,1121530463808970936),(1909,1121530462734835865),(1911,123709554950289),(1913,1896107256035295254),(1914,1085494519024713895),(1916,554655170651310261786093240345),(1917,126458938482893),(1919,136905372786913),(1920,11437274089915626496022),(1923,37782510941179011878092822),(1924,12953493683),(1925,981870486713802769),(1927,106394770266968805148852256),(1929,7416487435122425118868),(1932,1049465169229701263),(1934,13651113095330942828587),(1935,16175128777),(1936,9187577559522083152025),(1937,139102986346675),(1938,1013430877135978650),(1939,123155772538913),(1941,40045447784770506454028214838906527766),(1944,11843327642267988451354),(1945,869297543762387097),(1947,12483657767),(1949,1540297599524421702),(1952,213862125977699),(1953,12953542829),(1954,986394433817034909),(1958,122607896027305),(1959,1135030259722166361),(1962,96722588789159843437436960),(1963,309521583664748077784295014425),(1966,1540331138320105542),(1967,1966310),(1968,11806461178467179749408),(1969,9150404801458388541468),(1970,9298276025712023183453),(1971,849264650346164774728439889952),(1973,1135039612819300523),(1975,16107405340),(1976,130304678666394),(1978,22951780374),(1979,319503),(1980,11806461178465904492561),(1981,252231819058216986),(1983,8043645190834743615543),(1984,931007081019835655304376189044),(1985,1121528813870096557),(1986,5111711971772808855189187672096916),(1987,8006706636454615056398),(1988,131954281111616),(1989,15503540359),(1990,157239759790112),(1991,1585333595798208544),(1992,128102769434758),(1993,106394622792065170368888849),(1995,75264709168096400438132888),(1996,37783175050993312446283798),(1997,136905372278929),(1998,12550774926),(1999,9335174020214291865753),(2000,106114483200153),(2001,4464634546622512422937),(2004,9335061411529963667552),(2005,1765467133854670854),(2006,1540340481685938264),(2009,37222846517228019213326997614924824720),(2012,16644882552),(2013,65892212823396703455674382),(2014,9187528014429160341600),(2016,1080983767806246939),(2017,206716307021912),(2018,1121528813870317752),(2019,119858981978135),(2020,119857237680263),(2022,8892109854235006476430),(2023,981886985562406939),(2025,9187564038827596390553),(2027,8264983604474263158880),(2030,13872496536165609381943),(2031,74960116241692341310070841),(2032,1080962878159519856),(2033,13651108582384392953911),(2034,138554640236733),(2035,1135026959979126877),(2036,1085491220154286240),(2039,1117015865776078881),(2040,123158188490785),(2041,9335052420824926757018),(2042,1085495066498539680),(2043,9150449853955188408377),(2045,837755299107913761),(2048,869262905857409130),(2050,85771571437601),(2051,9150666030035837517881),(2052,1139544862251032757),(2054,106115489800337),(2057,1135043461982658740),(2058,106115221364881),(2059,1288082823701569558),(2060,1080949682677350433),(2062,8043627195683594010770),(2063,626472924587570515497180397720),(2064,123158188458017),(2066,1117012566838542363),(2067,1134990677303369817),(2069,105560230600737),(2070,1035951069798907993),(2071,106114483200033),(2072,136128400686889749762659555718424179056646),(2073,4243161012901758894102),(2074,1135026965348057115),(2075,106114483200145),(2076,96718677800160054364004384),(2078,138554640228521),(2079,119859250954267),(2080,76171477058537498595827762),(2081,10552519480646496944150),(2082,56523075042764573104979992),(2083,1080987066072694873),(2084,837753100084912186),(2085,75264229494203688565768344),(2091,1135039062525976672),(2093,16107946167),(2094,15436316700),(2097,136354877866097),(2098,136355549855864),(2099,842273747645841542),(2100,16643981425),(2101,16644964472),(2102,131956832206944),(2104,15436824666),(2106,16913318012),(2109,106115221528733),(2110,1414163272303001629),(2111,1414199006430904349),(2112,37783396492990289057087520),(2114,1117024664016519257),(2115,1117015865373171770),(2118,846779544484634758),(2119,12618554831199376441414),(2120,8356976741354039034996823241195585),(2121,131956831944768),(2123,1035933474257379361),(2124,7084207325725359611937),(2125,76471457997153916479946886),(2127,15436283928),(2128,684613670927802423),(2129,10201391128),(2130,37783211921949166131413024),(2131,12282314921),(2132,65288783368158364753363089),(2133,1121528813870080173),(2134,5111736709112541453140393948839968),(2135,132505111314598),(2136,1558296054712647739),(2137,3394610782212584636438),(2138,123158188081185),(2139,8265010634319237218400),(2141,105563586494497),(2144,1121528812863414441),(2145,12953550881),(2146,3025581310302207918102),(2148,2066283055127843782678),(2149,7870367244415686452791706793541649),(2152,102814874558598),(2154,1022419930287661190),(2155,126456051843095),(2156,11806758473767282212896),(2157,32040223802816536584192010),(2160,1085493969134469290),(2161,85771571511329),(2165,126456052400296),(2166,4243165518148841717782),(2167,102816753819675),(2169,128108541165738),(2171,9335174029558261653676),(2172,11806956639297712128032),(2173,1012665177679264893948108488729),(2176,1107986675685277865),(2177,1288061931168702478),(2179,981890281547448353),(2184,14966907046),(2186,1012672734756945604285275889698),(2188,12765709902292852555850),(2189,103371201222221288081719318),(2191,9187518983037966016681),(2192,12987485177736650776608),(2193,72846082666519258004062241),(2194,85769021251611),(2196,13872514559911175585817),(2197,8228072115124017766550),(2198,369333654096363534),(2199,1139547611030061237),(2201,4243016880121228558365),(2202,4243016880121228558362),(2203,170979964272662),(2204,390660774542806199975480254115423709274138),(2205,1932107468168167494),(2206,1558308699096301594),(2207,1080969473349779489),(2210,132506655146153),(2212,173176772624410),(2216,3357676757270472687630),(2218,1117025213705937063),(2219,103366643736719),(2220,16980074669),(2221,14832787611),(2223,106115490029721),(2225,15052993577442018426946),(2226,124528251687765581851271193),(2227,1117024664621293710),(2228,29233222134314316329596799643072931738253458063370),(2231,4464630030378501365815),(2232,111830250545370408986042423),(2233,1441187618846343197),(2235,9335133469124001595504),(2236,1080949679992610849),(2237,8855279414832968810608),(2238,1080983769819512859),(2239,131953677713558),(2241,126458870456416),(2242,309519768837001462063827255318),(2243,1000285777286429109445917474850),(2246,292764215704494094),(2248,369333656042602510),(2250,1558308699096301627),(2252,8486502164842085818465),(2253,1288113063425744922),(2254,1116976278525190177),(2256,37782289463144991978422294),(2257,8006404891978831757334),(2259,864770300876505137),(2261,10551947470167238508569),(2264,4611951758295341178894),(2266,8892199941071967682713)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2452350 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x94c3c0898f21e5 0x36a47468e790c56 0xebc56683b106f6 0x1df23c0c0491d7a) (w 0x99c131808103ee 0x208407891830c3e 0x221c47782f70666 0x15ec3c081870092)) (q (w 0x3f942e491828c3f 0x23bc2bd861f0756 0x9e413f88a28c3f 0x98c04091b10b5a) (w 0x23dc7f2889f107e 0x27ec83d82531526 0x221c0f7863f09f2 0x187c3c081870092))) (q (q (w 0x192227ccbaf0756 0x16b404091b104fe 0x1df61318ce304ce 0x1df41179149068d) (w 0xe1c164883f026e 0x26ec73c889f0576 0x221c47b8fe5207a 0xd640248781030e)) (q (w 0xaee27c8baf0756 0x39e463a82031c19 0x13e415d83891b56 0x235a15dc3ab175e) (w 0x4dc0a2883f1d82 0x3c46d381f72192 0x39e48af82c51042 0xbdc0c3889f1b52)))) (q (q (q (w 0x1ac3c082bb074e 0x13e60238049110e 0x54c0e38ce91aa5 0x46d415c8a5f1e8a) (w 0x235c6a88d551cf2 0x23dc3c083a7063e 0x1df615d84f914b2 0x170c8af81f71791)) (q (w 0x1246af8e791b4e 0x29643c083a70c3e 0xe9e3be82bb09f2 0x293c20d870d12c9) (w 0xdac09b8b6911ae 0x18fc5298fa1107e 0x23dc3be889f074e 0x61c44388ef09f2))) (q (q (w 0xaec024861f0f02 0x23bc75d88ef2306 0x24cc7c682688577 0xd4c1ac8f610eb6) (w 0x2db475a827903ee 0x13e639a8b86874f 0x1d6c1d0861f86b2 0x16321d3c3a7139e)) (q (w 0x3ef41cb463f956e 0x27c454c86150c22 0x2c323bec8ef05ee 0x63407f9173126a) (w 0x218e23e83628f03 0x7dc07990c9110d 0x308468b88211d06 0x2afc276814505ee))))) (q (q (q (q (w 0x3ba42e48c4f004e 0x10c430888f116ba 0x19943408aab1466 0x9e44f88ef11ae) (w 0x107408790310221 0xedc1dc8cda9353 0x3d426c88ea940b 0xeac40e85c305ee)) (q (w 0x3d0c4dd91b50f62 0x28ce1db8047207a 0x234c2bd85c90f61 0x15b451b4a339466) (w 0x3fc0a288ff192e 0x28245b488c9118e 0xedc1da83b30d9e 0x3dd22b6ca331136))) (q (q (w 0x28de3e5878b01fe 0xee438b827f0c7a 0x28cc2b6889b076e 0x234c51b8a048adb) (w 0x85c3d74a058d06 0x1432001c3bb0006 0x23245548469144a 0xc34c8fdd0992)) (q (w 0x1e143a087d51d6a 0x235407f8f750f1a 0x1a0c4698301140a 0x22c42d186190da2) (w 0x2db2001c7170ada 0xbfc75b8bcf0682 0x288c7668c26842f 0x2d1432981310c6e)))) (q (q (q (w 0x119c3e38385176a 0x1e1c44d88d51076 0x146c29085230f1a 0x325c0cd8f7511fe) (w 0x159446388c901fe 0x15b445880030ace 0xedc1dc83b50766 0x1ad45a8850a8007)) (q (w 0xedc1da91188777 0x14362298afe8a17 0x15b63ea8b010ae9 0x134426087850f3e) (w 0x1ab235ac3b70766 0x185446647af8cce 0xe00188cb9196 0x28161db83b31e75))) (q (q (w 0x233646786111199 0x312c3ac40038006 0x220c2b388da8eb3 0x236c44148cf8006) (w 0x14845a14a338006 0x114c46481a90a16 0x2b3c57a81e108f2 0x3f1486088d5064e)) (q (w 0x1724116890b1432 0xc44186890092 0x23ea0d4c8cf118e 0x292a0f0c3b7076a) (w 0x235441d85ab1872 0x1a2428d85210a46 0x233c46380031106 0x8b40cd81e0845b)))))) (q (q (q (q (q (w 0xc44180491162 0x28ca0f0c8cf118e 0x114c0f088c90aca 0x16fc21d88da83c3) (w 0x1a240f085cd040e 0x28120f0c0031106 0x2322103c50b141e 0x220c46a82070932)) (q (w 0x234c46788c70006 0x9342be422d8352 0x66c35a44798aca 0x11e44648d9d05ee) (w 0x220c02488b1045a 0x6a446981e10006 0x233c33f87e88353 0x220c34481a91256))) (q (q (w 0xa344f4422d8006 0x23443db822d0cff 0xc44186891256 0x3672116c1a9119e) (w 0x1edc32584b51306 0x19fe344828d0cfe 0x48408f875902e1 0x20ec12a82530472)) (q (w 0x36a44d88e4b067a 0x1241da889b1dc6 0x220c11788cf118e 0x1edc53b411f8006) (w 0x82c6ce811f11c6 0x220c116867f2026 0x23540d488cf0006 0x8b674089d8823f)))) (q (q (q (w 0x47c00189c71105 0x81c464411f95ea 0x235446788c708d2 0x1e440d64207823e) (w 0x35a0d6c50b0a42 0x234c0d688c9122a 0x235408f8453040e 0x6a426488cf118e)) (q (w 0x47e0f0862e81af 0x12d42598c410949 0x173403984ef18e6 0x78457a811f0b96) (w 0x220c34481a901ae 0x24ac3f440d78006 0x2864332858d023f 0x35e06b88ca8353))) (q (q (w 0x9a20d6d1210569 0x35c46641e18886 0x20741938d1281af 0x281407684d311a6) (w 0xedc1d98f750982 0x41f2103c0031106 0x1e2c103423986be 0xee413c863d0f96)) (q (w 0x232c46480d7076e 0x31ec3c6820681af 0x66c06b89e901da 0x82c46480491162) (w 0x35e46580031106 0x220a103ca2b1551 0x159446580031776 0x11c45a400381ae))))) (q (q (q (q (w 0x1afc2be40d791ee 0x125c0ac42558aca 0xece1be8ed4856b 0xb962e8832505c9) (w 0x28a411682050015 0x5fc49a83a0840b 0x52486a8ac8845b 0x814344829702a2)) (q (w 0x258461b837d0702 0xed617088a8840b 0x1a6434b86590439 0x145c2888156876f) (w 0xee612989f682af 0x3b2a252d0eb159a 0x30247dd858b1b8a 0x8bc5ea8bd9070e))) (q (q (w 0x1b3c02490eb1496 0x12d652683ab06b2 0xf3a260caed02fd 0x1ab42e9858b091e) (w 0x19a41608e2b1812 0x186464542c18d9e 0xdb41b78e70891f 0x43c16a88e706c2)) (q (w 0x1bfc3a081a917c2 0xf443d48aeb0ec6 0x134c58c80f50aea 0x235c4de881f1efe) (w 0x22142298565085a 0x22cc3b38db50c56 0x123c4708d770baa 0x236442e82110d9e)))) (q (q (q (w 0x363c2b281ae8353 0x363a0d4c1a9030e 0x6443fe436d830e 0x40821b7c42f1036) (w 0x22a1b6c36d0aca 0x2f42b282691b36 0x1abc115812f025a 0x7a43678d8f0e22)) (q (w 0x22e1b68335030e 0xfc0488461014d 0x13942758187195a 0x88201fc36d0116) (w 0x2a6427287e90c7e 0xcd43678c350cca 0x80c8888aea8117 0x22e0458da51ebe))) (q (q (w 0x3d7a05ec1450981 0x194454c422b93fa 0x10ec6da43358bb2 0x345c27884b30ef6) (w 0x1b3c61a8dff0b7e 0x159419a82230452 0x24ac53a43358116 0xcd42c6436d8d9e)) (q (w 0xcd63678c3506da 0x3d7208fc6cf023d 0x16342df83d10f0a 0x8a4264808b0d9e) (w 0x88e352811f0446 0x379c7f38611124d 0x1e7c52c8ebd0ae2 0x159419a84c90446))))))) (q (q (q (q (q (q (w 0x225a111c1a9007e 0x2bac7af442d9bce 0xfe469b83f3085f 0x199c35b84f10be6) (w 0x194435543f98ca6 0x1e843f383f9023e 0x132436785211bce 0xfc04585650446)) (q (w 0x37ac47843f98352 0x123e47681e90c26 0x199c27883f315d5 0x123c285c5d10d56) (w 0xcd411186cf07f2 0x142a1fcc08b0aca 0x22c2b282230d9e 0x184c6f589268447))) (q (q (w 0xfe4111891903d2 0x4147454223866a 0x22c19286cf0532 0x1b3c88082231dc6) (w 0x2482111c223064a 0x36d21fcc9270c22 0x1b3c56d8667134e 0xfe2247c1e90c16)) (q (w 0xcd4111848f1876 0xc741e8842e891f 0x379c3cf878519c2 0x1ada285c5fb09a6) (w 0x17cc59745118fce 0x36d42298c3b1e1e 0x2b6c32985210a16 0xcd411187670d9e)))) (q (q (q (w 0x6a4247803f0116 0xfc6d28ebc807f 0x231201fc565066a 0x249c47b80670c46) (w 0x37a42df408b8602 0x3194262808107a2 0x1ea43cf84670f0a 0x6a607f82030d9e)) (q (w 0x6a46f3808b1189 0x22e01f84d119c2 0xc28f851d1691 0x43c1f482b70353) (w 0x3e042b885750d32 0x43448688f718c6 0x67c3f042238d1e 0x249481c88a8833f))) (q (q (w 0xade49388bf1122 0xf9c265865f0d75 0x1f9c3cf85731bce 0xc290870d1266) (w 0x354c1d987d2891f 0x142e1a983551aea 0x2d642e6c58d0a0d 0x9647f345d98cca)) (q (w 0x178c8cd460b8a36 0x1ea423381311626 0x31ea31fc79f0f22 0x29da328cea90416) (w 0x194c3288c0517d2 0x1af435b835906c2 0x1f9c3cf87910f52 0xbdc73946598f42))))) (q (q (q (q (w 0x30141ac83a10cbf 0x1ea43b182970c7e 0x15a401c8c990cb2 0x3d54328463f8a42) (w 0x15a401c8c990c7e 0x16f231fc7a90ec6 0x377c6eb845315ea 0x326431f85710ae6)) (q (w 0x16f629085690072 0x15a46ef86152059 0x194626985748c7f 0x308a32cc537136d) (w 0x89c034467f837a 0x2ff2113c3251b72 0x8264788209208e 0x1ad600589b91b15))) (q (q (w 0x146c2a18f8f11e1 0x23c451d88088d6f 0x211c80c818f0316 0x1c4664189248d7f) (w 0x22a413f8847163a 0x1d9e07f876e8eb3 0x1afe09888a90d7e 0x2ccc404818b1689)) (q (w 0x23c43aa85630dce 0x1afc493804b20fe 0x9fc423890110de 0x52c3ac882b1152) (w 0x1afe001813102a6 0x22fc8bc91490471 0x52c42381310d7e 0x22440a988a904fe)))) (q (q (q (w 0x158e2b18b328d7f 0x63c0c588f11012 0x3d7a3acc8472032 0x27a435f47b78e2e) (w 0x3167af80cb018a 0x31606285670f6d 0x65435fc54511e1 0x2d7c32547b78eb2)) (q (w 0x27438682790fce 0x1f2e1b580ff161a 0xca419790371fc1 0x10406e81b7025e) (w 0x3f8403b8a38825f 0x6dc194832f0236 0x374020812f0762 0x16a40f84041836e))) (q (q (w 0x250c36384c50d32 0x19743a087850fce 0x1e7c3d087a30cb6 0xc1c7c78d970f52) (w 0x146c480886f0f6e 0x2f2a03bc00301fe 0x31942628085199a 0x119c3c28a45168a)) (q (w 0x6647c987a90f3e 0x1dc41580411012 0x3fcc497892707be 0x31428a851b10de) (w 0x3fc49288a90922 0x106001908511e2 0x211c3ac859b1619 0x145428d88f10082)))))) (q (q (q (q (q (w 0x24944548491018a 0x1a1c7af404181fe 0x211c3ac89270f96 0x22a428d85450e46) (w 0xd847f989268237 0x22fc0cd87150b72 0x146c08d88f10082 0x22a424880c50a2a)) (q (w 0x3fcc2dc4041924a 0x224445f82b70e2a 0x24947c787a90ec6 0xa647398f5e8237) (w 0x22444168040825f 0x4bc17b90a48083 0x12445f88a9124e 0xa64344864b0ca6))) (q (q (w 0x197c6cb412f8922 0x150c49288f11ebe 0x145428d812f06c6 0x1a243258653018a) (w 0x4be24880410532 0x4bc45c819b0d7d 0x14540208049117e 0xea020c491018a)) (q (w 0x10400488ab0132 0x159c00680c50922 0x2db44a986968083 0x211c3ac809c8133) (w 0x6de4b7891a825f 0x7c67f990090b71 0x1dc41581b30801 0x30844789085124a)))) (q (q (q (w 0x46a03bc92f0a8a 0x308447888bf0336 0x4bc497854500ee 0x145428d8ae11152) (w 0x1de5dd889101fe 0x34fc45f90070459 0x44bc80481f100fe 0x3fc03b89271fe6)) (q (w 0x22440d0829f0572 0x30413c81b71776 0x159c004800d1a1e 0x10406780c503ea) (w 0x9a44978c7e80ef 0x110c5bf85ba80ff 0x46e7af820304d2 0x46c1a58cf91ebd))) (q (q (w 0x159c28c8f431fc2 0x3140fa8077051e 0x72a097c041019e 0x10040b4839b0e46) (w 0x204048918d1056 0x224456a82671ad2 0x1f620b4cfe1117e 0x211c3bb88f1210a)) (q (w 0x2a3c28d804118d2 0x23c20d0c3010d1e 0x7c63ac819b0eee 0x249c0208a270341) (w 0x68411589248343 0x3f840b4834b0d92 0x224454780c104f2 0xa5430481f5051e))))) (q (q (q (q (w 0x7c4020856715c2 0x240068d0f018a 0x33c03b812f117e 0x68438890ea82d3) (w 0x5a40f482370fb6 0xa54448856703e2 0x22fc02080cf00ee 0x3d1445f412f825e)) (q (w 0x31940b4c7590336 0x2524420808111e2 0x2e9c7af41a18892 0xf440d0422b8ace) (w 0x146423e848d098e 0x1e2c3738567018a 0x2bf484241a181fe 0x34e41e784c91842))) (q (q (w 0xade23e848d0a12 0x113a1cdc40f0ace 0x1ddc4cf87591f1a 0x297463244018ace) (w 0x100447881690ae6 0x146c4d186e70ace 0x28ac115908482d3 0x5a41e883d7098a)) (q (w 0x3fc0d0839b151e 0x22442b3804103ea 0xf3c25c812f0f16 0x110e2b38a8f081e) (w 0x30841eb84012109 0x1e2c37384c50886 0x1040fa889101fe 0xf3a200c567151e)))) (q (q (q (w 0xa3c25c867b1842 0x10041e88169025e 0x103c4488567151e 0x7d415b804103ea) (w 0x1e2c2b38041081e 0x33c0d041699122 0x159c06281690a32 0x15cc47841699122)) (q (w 0x7820d0c4531082 0x14647af8d650416 0x10406281f50ace 0x4ac1fe844883c3) (w 0x8247c382f71e26 0x24440481991a86 0x24bc2a2894911e2 0xb342b3851b0a12))) (q (q (w 0x7dc2dd89128413 0xb647c885870b4e 0x1f1c372812b0c7a 0x1c3438783d10992) (w 0x3fc63291911642 0x66411a88f0856f 0x2415b83fda27e 0x324061847d0082)) (q (w 0x2bf482342b79012 0x20ac0c88b210992 0xbdc1fe8d428803 0x159c4048401056e) (w 0xade07f848d08fa 0x159c0488ac11ebd 0x1e7c0d0844887fb 0x31948c8893307a2)))))))) (q (q (q (q (q (q (q (w 0x146c28482090eb2 0x30c23e8567056e 0x31424683fd0192 0x82628489488343) (w 0x23a15bc5670a2d 0x113c86283fb03ee 0xf3c1ef83d707aa 0x1dd410482b7081e)) (q (w 0x1b5c0fa8f5f148a 0x68404080850106 0x21bc05583fd1012 0x123423e85670082) (w 0x23e00180c501fe 0x15d20d0c56720b5 0x1e7c4788103210a 0x113c3c284531082))) (q (q (w 0x2b0461083d70736 0x68444886151226 0x159c006840f079e 0x246c10480c3091a) (w 0x104062808103ea 0x159c04082090a2e 0x40c63241a1818a 0x113c3c6884108ce)) (q (w 0x244c56083d70736 0x145c5db83cf0c2a 0x30c2468567001a 0x7d448d82090342) (w 0x2242081c041018a 0x324067810322fe 0x33c4f481b68207 0x9fc04741b78192)))) (q (q (q (w 0x6dc44880411152 0x44fc7a28758811f 0x112442090848413 0x27742e0839b0d06) (w 0x4644590870f07a2 0x7d412f820918ca 0x3fc0478f5f06ae 0x40c04881b71122)) (q (w 0x159c02080c50342 0x23e067848d08fa 0x1a0c610807f0b81 0x39fc7af81f7200e) (w 0x1d44372807f85b2 0x31404781f50ace 0x104454827f059a 0x1cec03f410381da))) (q (q (w 0x31404781f50ace 0x104454827f059a 0x353435e407f81da 0x249c45f83610bca) (w 0x22a448d85671fe6 0x40c1a1807f0fce 0x22fc1b0804104fe 0x3140478ff3124e)) (q (w 0x461203fc8a90ace 0xa7a081c0f10326 0x1de0208077057e 0x20ac081c2ff0205) (w 0x22fc03f80d101ba 0xb3403b88a90082 0x3140478ff3124e 0x411c087407f8ace))))) (q (q (q (q (w 0x20245a6819102f6 0x273c1fe86fd0faa 0x22a40208e7f0e7e 0x34c03f85671fe6) (w 0x37441580f101ca 0x23c166807701a2 0x59c6c740d3818a 0x249483d8fe11cb2)) (q (w 0x20ac06982f7060e 0x31406880e301ba 0x1fc1668077011e 0x1dc166810680ef) (w 0x2be45688b2881a7 0xbdc06980e38366 0x151411a40d380fe 0x4214513869682cf))) (q (q (w 0xccc07141a1924a 0x1040b381a101c7 0x159c062808f1fe6 0x39fc4e787d5020e) (w 0x1fc03b80ed01a6 0x1de16688a90082 0x320c28a86b71249 0x27449989270f3e)) (q (w 0x159c7af80ff168a 0x34fc42388a904fe 0x31404780770eb2 0x78444840778082) (w 0x3d1203bc08f00ee 0xecc45f867d025e 0x1d640f88ff30a92 0x23c5478041018a)))) (q (q (q (w 0x168203fc0770ace 0x7d409789950236 0x159c28c8a8f0082 0x1dc7a180c5011e) (w 0x1fb43ab892481a7 0x1854489816913fa 0xb8402081f51236 0x23c2b38a8f0a36)) (q (w 0x3f844ff892706b2 0x314069835306ea 0x1d82069c0771e86 0xb841d08f5f02d2) (w 0x34c45f807f00ee 0x1fc115900680ff 0x314170835306b2 0x25ba03fc0d300ee))) (q (q (w 0x12e433d83cf1842 0x246c03f812f051e 0x2b84547804103ea 0x314047856700ee) (w 0x405c4d982388083 0x1fe2748a2e80ef 0x23e2b889a312b5 0x3167b0893518c9)) (q (w 0x2cda039c0731ebd 0x323a03fc11d00fe 0x8cc1e9892509aa 0x3e1436980cb0e36) (w 0x146c292852900aa 0x3f406e81b50516 0x1f0c4b98a15227a 0x1b9c3c587971272)))))) (q (q (q (q (q (w 0x240443780ab12b6 0x45f453189130d66 0xd84020807311c2 0xc02488bf1152) (w 0x1fe0da807e8197 0x1a144928b4b1056 0x23848be80730196 0x90c0e840cb8082)) (q (w 0x17bc18683090eb6 0x23fc415893300b6 0x4040bf80bd045a 0x240424180cb01da) (w 0x22a48be836100e6 0x1044708049117e 0x426a065c2e10aca 0x34e00680090292))) (q (q (w 0x106426184cd1325 0x1c3c85988ff13ba 0x240424187c301e6 0xc41588a911c2) (w 0x1cc0ad85690082 0x32c49380d30092 0x46c0da87528237 0x44fa065c0cb124e)) (q (w 0x32c0c9882b13c6 0x32e2b28049117e 0x278a08dc7c71a39 0x17ac582412f8aca) (w 0x61489e80850106 0x21bc454917d1fc6 0x1a5a0b3c0ff11c2 0x5d45138379200e)))) (q (q (q (w 0x1f540b381490ea6 0x1e142338a0d0f8e 0x120c69c878d0f0e 0x241449284150aae) (w 0x238405584c909d6 0x1cc06588910082 0x4bc40481b501ba 0x59e2b2811c825f)) (q (w 0x2492097c1b5025e 0x156449383c71382 0x4bc41580cb1122 0x10447080730906) (w 0x4c40728cfc82d3 0x16045e2845d1082 0x32343c6856508ce 0x20240b48c550992))) (q (q (w 0x1cc02088e1001a 0x224409780ff1056 0x159455040e58196 0x15942358a7b02d3) (w 0x13244708c950102 0x10416f917c8343 0x10c28d8168836b 0x6840c988bf036a)) (q (w 0x224407280ff0992 0x1cc097882b0196 0x394777804111c2 0x1b345a386088087) (w 0x2eca072c559070a 0x45a20d0c8a922fa 0x20c3b184670dfe 0xc6468c950f1a))))) (q (q (q (q (w 0x14a42048dcc836b 0x109436983d10e36 0x50c48d8081010a 0x2ac0068bc518ca) (w 0x104470890110de 0x1a0c2e041b78006 0x3d7c0fb83d103ea 0x1b944ee8eb5098e)) (q (w 0x15940db41e18e1e 0x120c734892503c2 0xbfc0da84d7099a 0x6ec45f81b91012) (w 0x224407f8043030e 0x10447080730196 0x4bc415886f1202 0x249c2b280e4836f))) (q (q (w 0x6840da81b70992 0x6e445f880905fe 0x3fc02181870376 0x32c448812f1056) (w 0x2384480886f00e6 0x169c30b40438082 0x194c56b40cb8bd6 0x1dac22e80cb0c6e)) (q (w 0x13241f185650afa 0x249c28d85270a56 0x285489e8c8d098e 0x238448084830d4e) (w 0x1c343e38a0d108e 0x3f040bf870f13ba 0x32e00180410086 0x2b144928e2f1151)))) (q (q (q (w 0x202441289270cfe 0x45e480c818b117e 0x211c47080cb030e 0x32e07f80410086) (w 0x289c4158eeb1249 0x2ea44da80f30ca6 0x2384493852d0906 0x45e40208fc1108e)) (q (w 0x32c4488049117e 0x25c0b040e58086 0xb841da85b90346 0x1c2441588251012) (w 0x1fdc3cc80f30ec6 0x45e44238a151752 0x25e2418049117e 0x22a42dc8a631ebd))) (q (q (w 0x224402488bf22f2 0x1040218fc10196 0x32c44882e101da 0x3de402d90da825f) (w 0x2f413e81a312e2 0x29f46b284df0b72 0x43408082e1076a 0x11ac3c78809038a)) (q (w 0xf8c2be857f0e32 0x323426384c907a2 0x1f1c4ee875b227a 0x1c3c499874f141a) (w 0x14ac097817f0e1a 0x120c04b851b0a4e 0x211c2b488e11202 0x22fc8bc80411f82))))))) (q (q (q (q (q (q (w 0x10c06588910092 0x10e00180e50aca 0x1ca04bc41b0e19 0x16b454c40438086) (w 0x45fa039cb7113aa 0x2b7a072c1010532 0x20ac478904701e6 0x10c02088e1108e)) (q (w 0xf940d4412f81ca 0xc4456387ab0d32 0x1c3c4a18901124a 0x24cc3cf8de70ae2) (w 0xbc20d0c19b179e 0x27540648e8300e6 0x334c0d0836316b2 0x146c49380d31152))) (q (q (w 0x1d6c3cf85711bce 0x4bc8238bcf1266 0x22fc0cd80e51056 0x238402482990d12) (w 0x1ce02188f10082 0xd1469c827910c5 0x2ed41ac84c91152 0x249c3328aab04b2)) (q (w 0x238428d89630a42 0x1c3c4ee870d0e9e 0x11f485986dc8193 0xe941b182a90426) (w 0x22fc12082790742 0xccc7f08eb51ef6 0x30d44fc8e9105ee 0x1a0407f890110de)))) (q (q (q (w 0x24cc3ad870f0dca 0x77c24740d3968a 0x178c3dd87cf0bfe 0x2c4c20b84a10ed6) (w 0x133c26580d3124e 0x15c460084c9208e 0x28343f3879f0192 0x24045a2870d1266)) (q (w 0x1a3c07f88f111c2 0x38c42340c98006 0x6540c788bf1056 0x10405580c90336) (w 0x1cc448804311e2 0x211c0d983b081a7 0x23c4069908515ba 0x224402088e10086))) (q (q (w 0xaac0d440e380e6 0x1e7c34b85711bce 0x1c3c49983e11286 0x2d145918b091ef6) (w 0x2022097c0ff01cb 0x2ca40978199201a 0x240407182f7065e 0x421456e8847124a)) (q (w 0x238402188f101a6 0x38e03988910082 0x22fc803819b025d 0x68649288911202) (w 0x20ac0ca8307025d 0x249484281a101c6 0x104470890101a6 0x1cc448804311e2))))) (q (q (q (q (w 0xe3c35888be80e7 0x146c4938aab06b2 0x211c3cf85711bce 0x3c40bf8adf1266) (w 0xc00240d3832a 0x38e00186de800b 0x14ea0d4c0030dc1 0xc3b241b58006)) (q (w 0x77e00183c0836f 0x1c6a0f0c0030ed5 0xc3b841f18006 0x84e00187188413) (w 0x1b5a115c0030da5 0xc25042338006 0xa7e0018b6484bf 0x3332059c0030165))) (q (q (w 0xc33042a98006 0xafe0018e60856f 0x14ba178c0031779 0xc02543098006) (w 0x3de00180f68097 0x14c21b1c0031dcd 0xc0a3439b8006 0xf0600186ba828f)) (q (w 0x129a05bc003016d 0xc76843d38006 0xfee001916887c7 0x21a1fec00322c5) (w 0xc25140878006 0x102600191388803 0x3a72141c0030505 0xc20644158006)))) (q (q (q (w 0xe00189a8881b 0x1a048bb83350da1 0x30d455184f2866b 0x346c25984ad10e2) (w 0x2aac33285690d02 0x364c86c4443866a 0xbdc2188047117e 0x1ea43b18443137e)) (q (w 0x1b24555851b0ae2 0x13dc4938665066a 0x7c1158864866b 0x13140a1813f0c3e) (w 0x3fc5a28c65108e 0x1484437890115ba 0x1e143d484670ec6 0x379c3d087e70f3e))) (q (q (w 0x110e1bc8a228863 0x10c44238131117e 0x20b401f8add168a 0x379c3d4846709ee) (w 0x3d7c1708891066a 0x816102847485c3 0x22fa19ac27905a9 0x117647884318336)) (q (w 0x2f7a247c6831a55 0x1a0460844a18d02 0x129e3418ace8947 0x37ba256caa70b39) (w 0x159457e44df83d6 0xb0e0f782c289d3 0x30fa284cea11b4d 0x3c9c54445178d12)))))) (q (q (q (q (q (w 0x14962b38ab88a33 0x2aca293c04915c9 0x2522296c9772246 0x1b542f085b5152a) (w 0x159c20880070126 0x277c5a2400796d2 0x3fc670441181fe 0x20fc665889e8a5f)) (q (w 0x4642298d05711ee 0xc1c001453b88fa 0xa0411581f08a93 0x162a2abc2d514d2) (w 0x24a4479831b169e 0x16761058c668ab3 0x169e54980810e25 0x239c527813921d9))) (q (q (w 0x317c49345a9909a 0x16d649090750c22 0x15942bf899f0b05 0x160e1808bc28aff) (w 0x16e6104872703f9 0x30a22f0c20b19b9 0x3cc41d145e59316 0x23fc3a78cee8bff)) (q (w 0x2d1424186178e1a 0x187e13f891b01fe 0x196e8be91351151 0x1af232ec08301ed) (w 0x15c2124c3690492 0x1e144d184c31cea 0x51a32fc75b0ec2 0x14408880af002e)))) (q (q (q (w 0x5c28f83d2815f 0x43c2b8857507d6 0x1cfc37e89a30222 0x329c16a8b1f00a2) (w 0xa0a3c0f1032a 0x15c42ba80170286 0x268c088817f130a 0x3c40ca86fd0dce)) (q (w 0x147c31a8b168007 0x8ac0ef82870286 0x36c37786f30e62 0xfbc00c80b10952) (w 0xaac0ca8111021e 0xfa42ab80b6802f 0x15d40a1801d0a3e 0x1ea40bf89850ae2))) (q (q (w 0x5c37c86ff1266 0x29ac34c82d70556 0x51c00187dd0e7e 0x5e26e819501e2) (w 0x1be449989390769 0x5141da40b1832a 0x147c28e8958816f 0xe942b8824b0436)) (q (w 0x24cc159875b0f3e 0x2c240bf822d07d6 0x2c4088810f016e 0x12445f84dd032a) (w 0x18bc114833a8163 0x1b6a05bc3b1159a 0x2b44757421b8456 0x15a475681871672))))) (q (q (q (q (w 0x15a44bb8229a00a 0xa1e0cd88988497 0x4a2155c19b1189 0x3c458f42b3857a) (w 0xed6499817e8677 0x344a19dc3070675 0x9fc19d42f585ea 0xf4e2298bc68677)) (q (w 0xfae54b89891ec1 0x98c17b81f705a5 0xd241ac822f0756 0x9fc39f8755152e) (w 0xe4449881f285a7 0xa8c192911e87df 0x51444c42a385ca 0x455c28542e59166))) (q (q (w 0x12a6101820d14e6 0x7dc7fd8e931a69 0xbdc1c5825304c6 0x2b1456683b1135e) (w 0x27c0c38ad106b2 0x19a4325409f8092 0xae432542938526 0x148453f42c5858a)) (q (w 0x2064418814504fe 0xec61ac8379071e 0x1a5a26ed037216d 0x3c009451d8992) (w 0xa1c44f40138016 0xaae15588f6850f 0x1d12065c0cb0ee5 0x46744614557842a)))) (q (q (q (w 0x1a160cb86328cc3 0xe2c1c38e011d11 0x61c1d44689a056 0x3a221d4d02b0d12) (w 0x2a6c1d48329206e 0x20a21d4d02b0d12 0x201a1d4c3a9032a 0x66664e83a90332)) (q (w 0xb7a1d4c57b0a4d 0x237c56f88450366 0xb7e024888f01fe 0x194c15b8621043d) (w 0x1ecc55586cb123e 0x3f9c28f81e1071e 0x15c46f3849d0a36 0x27743cf83e10986))) (q (q (w 0x24cc5848b231286 0x229c4b281450e1e 0x23f456f884505be 0x12444780ff0332) (w 0x1874288421f91be 0x3fc4b28f070e1a 0x14444fd88a68a23 0x194c744891b1242)) (q (w 0x3ae47e2801b13f2 0x247c19986ad0c16 0x1a1c10f84c909a2 0x12444781990b46) (w 0x184c1e0421f91be 0x4e43868c010fce 0x37dc329884510da 0x247c19986810d5a))))))))) (q (q (q (q (q (q (q (q (w 0x132426584d1099e 0x11c16f89211fce 0x223c07f819911fa 0x87c48888df0092) (w 0x247c19983a885bf 0xeec4228add09a2 0x223c10f82df1ebe 0x211210fc8df0092)) (q (w 0x134409c891f1bee 0x11c7f387891752 0x12444780ff0332 0xb7e46f821f0906) (w 0x148c17b8b271089 0x5148598f7b1fce 0x120c16f88a704fe 0x3fc0cc88df043e))) (q (q (w 0x2a5a10fc049111e 0x1c3417b874f16ee 0x9fc0cc8b451ef6 0xb7e024888f114e) (w 0x10d433d857b0c19 0x1b3436580e904ba 0xe3c073817502ee 0x4c409b88450366)) (q (w 0x155a073c8a705be 0x9f416c8f8f06ce 0x1d3c372879f152e 0x44cc386870f1266) (w 0x153c4228137202e 0x23f443580e70a36 0x3fc086839d0332 0x223c453827f043e)))) (q (q (q (w 0xd942ab40e78092 0x2a5c12482d91f1e 0x1d3c3f386e50f3e 0x3dec386870f1266) (w 0x5de13f80ff168a 0x1d1c1b4813b03bd 0xac209dc3150e8a 0x132c267813b055a)) (q (w 0xb647c78571042a 0x1f9c372879f1cfe 0x9fc386870f1266 0x9f633f88068277) (w 0x15ac22783d11d7d 0x7c48742df88a6 0x3afc69c857507c2 0x3dec6a1805101fe))) (q (q (w 0x2db439f89a30f16 0xeec42243a984fe 0x23f4435804b0783 0x12444788a704fe) (w 0x15d2073c0e71242 0xc241fe84c507c2 0x146c7c744358a66 0xde40a8891f024e)) (q (w 0x1240cc81b31bee 0x57a293c21f01ce 0x85418a82af055a 0x1c0c07f8f7b05b2) (w 0x2d1438786e50e1a 0xeb40de8806855f 0x57c0ae835900de 0xa0413d81a901b2))))) (q (q (q (q (w 0x21ac37b874b055e 0x1c34381810d073a 0xccc024888f168a 0x4054403406f923e) (w 0x54c6a9415d88ae 0x57c1ac835306a2 0x413c827b01b2 0x1bcc03782af002a)) (q (w 0x7840ef83fd0e92 0x3004265833302ba 0x1bd429b84cf123e 0x1e7c29388451a82) (w 0x2d1438689330e06 0x4341ce819911fa 0x87c024888f01fe 0x607380471242))) (q (q (w 0x58c75a86e50e09 0x2444403807103f6 0x322480a83150dc6 0xd641ba8e890422) (w 0x9ec4fd835301b2 0xe7447e886b04f2 0x1bdc0868049111e 0x247c6fb88450e96)) (q (w 0x319400e82d880df 0x1c607f8933139e 0x85418a83730561 0x57e07f8b6d05b2) (w 0x57a0fdc08504f9 0x1c3c0ae86e503c2 0x7ec3cf8c650ae6 0xafc03780710fca)))) (q (q (q (w 0x247c6fb88450266 0x132426584d1099e 0xe740cc88fd10d6 0x24840868049111e) (w 0x409880e7008e 0x7c0d4406f8e96 0x34e42628051090e 0x1e7c233878518ca)) (q (w 0x9f607f85710f52 0x13440378333123d 0x223c0cc886b04fa 0x247a037c0010092) (w 0x66417b83332102 0x9f607380471242 0x6642688b771339 0x9f407380471242))) (q (q (w 0xd4c79089ba8503 0x15847af82790972 0x1a0c3a1815f1276 0x8ac071851515c2) (w 0x2040fd847d0da2 0x1f9c6328d390ace 0x1e8423387410f0a 0x21ac2b887a90f3e)) (q (w 0xe740cc856911fa 0x87c0868049111e 0x4d409880471242 0x247c6fb88450266) (w 0xabe00080e70502 0xd640b184230d79 0x9e413d835301b2 0x38c377874302be)))))) (q (q (q (q (q (w 0x1f9c63281fb0456 0x1e8423387090e82 0xff40ae85730f52 0x4d409982af0996) (w 0xa0448f8df7108a 0x23f4435806f04fa 0x124447839d0332 0x39c0238921021a)) (q (w 0x49a037c0010262 0x14dc42281b306f2 0x4098806f0a36 0x12407380471242) (w 0x1be5688e888003 0x1ba06cc5370781 0x461781b31386 0x1be28d80d91242))) (q (q (w 0x378c62084d11549 0x30bc5108e89123e 0x1c3c4a1851b0002 0x229c0378845202e) (w 0x3fc06c8921008e 0x246a073c049111e 0x10e4268862f15a6 0x8844168267123e)) (q (w 0x1c5c0038e2102ae 0xcbc80a88070ace 0x40cc80e703d2 0x24cc3cf851b043e) (w 0x229c0378845202e 0x3fc06c8921008e 0x2da2037c049111e 0x366268891f0d02)))) (q (q (q (w 0x246a073c567043d 0x113c48f89a70b8a 0x39c1ea83d1105a 0x1dd404087a31286) (w 0x127c1df849b0466 0x14400287830912 0x1314632801f10d6 0x119c5a280b90002)) (q (w 0x130c10f84f70f52 0x6642b8879f0f0a 0x12444780ff00de 0x1610f800101b2) (w 0x268c328406f9bba 0xeaa05cc73f08a6 0x3667a189bb149a 0x94c12b868b0755))) (q (q (w 0x369406c90eb047e 0x1b443418f5f0af6 0x163a06cc0070092 0x1ea43298741066a) (w 0x229a073c5711b2e 0x229a093c1310676 0x248455687411cfe 0x1cbc1e386530f1a)) (q (w 0x20a407a83071066 0x55e024888f000a 0x248437885371089 0x4c4093804702a2) (w 0x15a40ab847d0a2a 0x7d407a83070332 0x1bc06c891f0e2e 0x12444780051052))))) (q (q (q (q (w 0x365c5b1879e824f 0x1c5c093851b0ae2 0x247c183806f0332 0x1441480f501b2) (w 0x3882093c049111e 0x55e87982211a46 0x7dc57b85a514e1 0x18ac3178e0d08a6)) (q (w 0x1c2a0aec0f502ae 0x12847a187a71d9a 0x1b44346815d008e 0x49c48886131236) (w 0x247c003806f0332 0x223c002882901b2 0x2fc4403406f8092 0x1be2b3806e81b3))) (q (q (w 0x1ea445384672355 0x18648008de7063e 0x1bc46f81990ad2 0x12444780051052) (w 0x21140988442824f 0x46ac5cd8b45114e 0x1e1418e83d1085e 0x1ce43d4879f08ce)) (q (w 0x223c0cc86b31bce 0x237c00288290092 0x49c522891f00de 0xe3c22d80d882bb) (w 0x2b740a288451612 0x3d403788df0332 0x12444780051052 0x5744908047114e)))) (q (q (q (w 0x4ba06cc1271236 0x5c39f8e7f028a 0x3641838add0006 0x237c0cc88fd10d6) (w 0x1441480f500de 0x377a037c049111e 0x1be2b4806f000a 0x1b2c06cc3591ec1)) (q (w 0x1ea43298763024f 0x15b20aec5751296 0x39fc39f89cf1346 0x22f40cc86231236) (w 0x1e4c554415f80de 0x9fc16c41638b46 0x20c407985a883f7 0x3b417a8eaa843f))) (q (q (w 0x9f63088dde84f7 0x13fc31b85eb1bbd 0x1fc43c8881f0906 0xa0641085730f3e) (w 0x411c2648b5d1bad 0xabe410902704fa 0x13cc52f915b1545 0x3b44ad42b18a0e)) (q (w 0x42c41b090b30f2e 0x419a18ac6cf028a 0x28c3f943359482 0xe94787809b08a6) (w 0x1e643c887630f3e 0x4c43fb85010102 0xbdc18d8e871ac2 0x1aa43568adb1c7a))))))) (q (q (q (q (q (q (w 0x17c440f88210d9e 0x3b8c19a80491036 0x8ec8228d608137 0x2d6c03440a39d0e) (w 0xa8c8608db9064a 0x2c1c33e83c50146 0x26c32989b51022 0x206c18a9049066a)) (q (w 0x13240248ee30be2 0x208429086b31bae 0x26e40f8483055e 0x297c7438f43066d) (w 0x132436786ad15b6 0x18b482340a39bae 0x3a1c229827d1ee2 0x28c5f286530502))) (q (q (w 0x204485990490262 0x14842418ba90272 0x26c75582af1042 0xbdc4d5423b903e) (w 0x17547d98ded06b2 0x7a46eb86cf1f36 0xf24329881b0bfa 0x2f9433e84b9097a)) (q (w 0x4c409c88110146 0x42cc82486b31752 0x120c15785211d56 0x8ec04d8821103e) (w 0x28c1bc8e588147 0x412409c88110476 0x14846eb90b31752 0x207c24182af1042)))) (q (q (q (w 0x17c204dc09b1d56 0x375c04d80a38a72 0x297c5df409b9042 0x16f431f423b8d9e) (w 0xabc410881f0503 0x187417842a38136 0x1f9c12f82490bc6 0x3c1c38684170e9e)) (q (w 0x3aac0a2896515ce 0x148426784cb1046 0x20846ea82a3102e 0x92604d82af103e) (w 0x11f435690ef1751 0x97e3678aa30cd2 0xa8e6eb89a70c09 0xcdc35686670bfa))) (q (q (w 0xa04755825f1496 0x208429082492092 0x1b3c264881f055e 0x3d0c04d8dd7007e) (w 0x1b3c755825f1496 0x375c01f85210992 0x26c12490490502 0x28c41082af103e)) (q (w 0x208204dc8211bae 0x159c04d40a38146 0x92617f89408137 0x3c9c7568d8f09b9) (w 0x27e433282b08503 0xac6269809a855f 0x962178c0270b19 0x92445a42af855e))))) (q (q (q (q (w 0x221c2648bd50522 0xe4c17885068493 0x39e212cc2590cca 0x2eba178cd8f205e) (w 0x375c2648c190416 0x30940cf853c8677 0x334c371879b061a 0x10643ad8209036e)) (q (w 0x23fc49c90b31266 0x90c05e419f81e6 0x67c499835d0eb6 0x218445a90211272) (w 0x124a0cfc0f311d2 0x3b0c38682f70f8e 0x9fc0a286cf1272 0x61c14041b7910e))) (q (q (w 0x13240cf8049036e 0x120c26684d71bae 0xac404d80f311ae 0x27d48468d12836f) (w 0x2d744788613205a 0x13246eb82271f52 0x3f5c5278ba88487 0x90c19a8d610262)) (q (w 0xcec77190211cf2 0x375c2648049044e 0x26c07988d70906 0x89e15881b7113e) (w 0x7ac7d48b5d21ed 0x1b141ea424383de 0x5429481f10e52 0x4c47eb8ba90822)))) (q (q (q (w 0x23dc320883f0476 0x23a46eb84c90486 0x235c24184cd09ae 0x6dc44f809b01e6) (w 0x8ee1588227110e 0xd641c083770a31 0x23c2121c23715aa 0x29646f6430d84fa)) (q (w 0x1b3c1868b5d0baa 0x90c73c8dd70992 0xac40db889f044e 0x14d417842278476) (w 0x89c0c390211e4e 0x375c15881b7113e 0x1ab415c8d24836f 0x1b3c5ea8669033e))) (q (q (w 0x96417b8394844f 0x2e7443a423b93f2 0x121411d88f7184a 0x12445a819f19a6) (w 0x292c12088e9059a 0x1d3c01f86cf044e 0x24e4499875b0e1a 0x67e44f88d701e6)) (q (w 0x51411d8ef911ed 0x3cc49c89330eb6 0x221c15d889f11ae 0x227c1138a4b033e) (w 0xac446b84d7099a 0xfc36784c90136 0x67e2b381b71bae 0x67c810902f1e4d)))))) (q (q (q (q (q (w 0x1b3c44f82271496 0x235c6eb803f0992 0x6dc15884cd09ae 0xf520cfc09b0ace) (w 0x1ca46ef80150c2a 0x131c52f81f11fae 0x1ab43c68a4f0a52 0x19a4124825f08fa)) (q (w 0x23a43678aa31252 0x3cc26684d711ae 0x67c15788f70136 0xac42648dd7007e) (w 0x1c320f8c567036e 0x293c69d8ae31596 0xa5c23a82050262 0x23dc46b86cf0092))) (q (q (w 0xcdc3d782a2840b 0x13241578237040a 0x411c04d82b1033e 0x1b3c0f88a4b04fa) (w 0x159c0db8dd7007e 0x4c417b8936844f 0xddc53289fb06a2 0x8dc1028887044e)) (q (w 0x26c36781f11496 0xfc0cf82af0562 0x13246eb8567036e 0x2f548178a4a8137) (w 0xfc04d90211e4e 0x1b3c6eb8567036e 0x3a5c8b8409b8992 0x2f44356419f92ca)))) (q (q (q (w 0x26a0dbc6cf14be 0x4c40db409b8aca 0x81620e81b483e3 0x18ea113cc8d11c9) (w 0x26845da82790ca6 0x4c428d855b1096 0x1f1c3c48b1b029e 0x1e1c079846715c6)) (q (w 0x23d44728e5b0f1a 0x376a11dc09b0092 0x92624187890a36 0x1d8c23386ff07f5) (w 0x2c243d4814104b3 0xf446b2425f8ca2 0x11043c284c503ea 0x2274470825f08a6))) (q (q (w 0x188c124885d11b2 0x41c213ec0390622 0x9f45aa83110492 0x114c848427d8092) (w 0x32344f78e690f0a 0x3242151c3110136 0x227447382b186c2 0x26c18886230546)) (q (w 0xbc601c8b548573 0x12404d827d0572 0x17e213ec23b01e6 0x359463d83d10f1a) (w 0x92483881f50416 0x124178809b0622 0x2bc571430d8476 0x1f7c23386ff05ce))))) (q (q (q (q (w 0x21744739129034e 0x26c18886230546 0x22cc7cc88c48547 0x26c024830d0546) (w 0x3cc13e833f0476 0x50c12c878c84fb 0x3cc5a583110986 0x23a446b88b50906)) (q (w 0x12411d827d10c2 0x51a11dc5670136 0x2684023827904a2 0x2d1449c8131115a) (w 0x1e24233884b0ab6 0x396c07a878d15ba 0x23944848877112a 0x11020a3c23b0136))) (q (q (w 0xf4421d908f0f0a 0x23840fa90711a16 0x188c3678249110a 0xae419f82a284b3) (w 0x3aac04d8cc904b2 0x1484654887e84b3 0x22145a58789028a 0x9f6755830704a2)) (q (w 0xa8e45982e51695 0x165424a8853002d 0x2d2c47584fd028a 0xae624187891636) (w 0x1944173c41d0751 0x39fc39f89a30a8e 0x217446c8885113a 0x386464642b98572)))) (q (q (q (w 0x22dc58d8016861b 0xcd645988571102 0xcee43d890d002d 0xdce58d8e69112e) (w 0x2be5a280af18c9 0x1f6423386ff0a6e 0x239c89486550fbe 0x11c1b9885d110a)) (q (w 0x9f415c833f066a 0x8ec04d8eab04b2 0xfec06b4147828e 0x227c3ad86f908ce) (w 0x5140a18b630f1a 0x3aac1838631078e 0x221c2418b4b1f46 0x218447488d711ea))) (q (q (w 0x159c11d809b028e 0x1e3406b8404828f 0x159c46b8e351cd2 0x3cc0248113060e) (w 0x65447a90210326 0x2e3a06bc09b028e 0x26946f34147870a 0xd7487d810e8477)) (q (w 0xa14379834501b6 0x107439881df0412 0x15c4206847f090a 0x1e7c1f084c319a6) (w 0x1d3c37d89dd0eb6 0x1c3c49987ab1612 0x22b40a781450e1a 0x230c43b8909059a)))))))) (q (q (q (q (w 0x23940798adf0092 0xbc3298a7681b7 0x3d942fa835917ea 0x51c86a8b8f125a) (w 0x212c06d80cd1dc6 0x36e47280f315be 0xb12087c04905e1 0x36a419e82f5005e)) (q (w 0x53e02486cf1b3a 0x3caa058c0f30161 0x188c0588e9b01e6 0x26c0a790710622) (w 0x26c06b80db021e 0x43e18888488163 0x36c02480b105e2 0xcf2058c09b01ae))) (q (q (w 0xa340248d9d1b52 0x159c05840db852e 0x24e443489e08163 0x53c47680f3028a) (w 0xc4406b809b113e 0x235c02488b511ea 0x23d406b810f0162 0x159c02480b1116a)) (q (w 0x4322058c0492042 0x24940a2806b1e6e 0x8ec496891f0c22 0x239444a88ad01ea) (w 0x43e0588cc90136 0x11c400bc15b002d 0x77e43f88531142 0x3cac104d17d0341)))) (q (q (q (w 0x43c311839d03be 0x3aac06b8cc90136 0x15245fb423b8162 0x1d7c01183410df6) (w 0x85c16b82d5063a 0x2d144e787850282 0x97c2298bc70882 0x2364442889d1916)) (q (w 0x26c755823b10ba 0x43e08780b11992 0x39c3cf847d1575 0x16942e3423b8ae2) (w 0x78415b87b30c42 0x15c46f3847f0a3e 0x27743cf83e10986 0x24cc3d58b091286))) (w 0x21fc49c81450e1e 0xc1c1898889110a 0x3c3 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,869278848440418401),(1,8701401337294232517352080477011993),(2,106113140605025),(3,1794187),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,67706487500997273905659937),(11,26088553836458343523628881896261566489),(13,1121515066619011186),(16,8486502173637977514081),(19,5132066193687167942613496400592992),(20,9335047882586253582369),(21,135255434215559),(23,1728663),(26,8892371097101677158542),(27,127005874872384),(28,15503646784),(29,68312389427989571186147442),(30,9335174024612338540658),(31,1121518917392867442),(32,131956093378672),(33,131956496031856),(35,16980123835),(36,1581239),(37,37782621648653506423570461),(38,69288159443515199456957103638206169105),(39,86447346691911527884062752),(43,52174531574135881825911143057186021425),(44,1013431426153185422),(46,4462657536922256616090412386558096),(47,16107700288),(49,623997044324473749823011897524),(51,1135043460572610649),(52,1121499123901980838),(53,139104395567159),(54,1121528813870399631),(55,12952879201),(56,1860016886029484039),(57,1080944732324888602),(58,62870046285213568077013134),(59,3578961116714380795926),(60,100065826226209),(61,58337386221991189621710902),(63,123709957578905),(67,1254459670602641915910),(68,11409694859),(69,188590712355583382149785844061628555981555139892437024),(70,936836693692129415),(71,334868258183208656722465986525190942883866),(75,86745039725303814443991066),(76,4464634531776756637746),(77,14966521945),(78,4611951758295341178902),(79,65893578463474191839272993),(80,1135012671697158205),(81,1121519462718382104),(82,128105185640590),(84,1121520014421336178),(86,1139547611097399488),(87,3189387694596430508562083157587880848209944598),(88,9150593989484297256985),(89,2332739578539458082276755523256352),(90,8228090130621636223126),(91,74962293083605374415929496),(92,1400734389587148825),(93,132505111314601),(94,3357577669831192477718),(98,4464404832802530656270),(100,41377089701773411208414184739124232210),(101,72543850833281343355224119),(102,1017933375104016498),(105,41377089429394565404126880633373016089),(106,92918531571846),(107,9150593989482216579097),(108,11806767454028502065184),(109,9150625492691187859570),(112,4694644454641154232316379653527020616353906742),(113,1823976541990764550),(114,164715609117155299606559870837244823814166),(115,337595002674914151487986246419818100293654),(117,534854175943384603354314457224),(119,9298276038363923882136),(123,1751930493898776586),(129,4612203968122623287321),(131,12215058583),(132,1121520564580032626),(135,41210611681270760875514978841999441945),(137,12214255649),(138,8892366583054944518287),(139,131956832157786),(140,1117016414861107254),(141,15385107038258567012407),(142,1013431976445870237),(143,9003029044096224927858),(145,131956831862838),(146,136351992594552),(147,792358098703735967643838373920),(151,20106885878558996534003890483062112282),(157,26217079572744485360425479177234602639441982062614),(163,9334894775043202531442),(167,74961924216274046411800690),(171,74962293196215708749873334),(174,42041297796421577053251128640680681504),(175,2454456320291001043248023547076630),(177,1139543211977146471),(178,136351992373368),(179,123709554950301),(180,123709823385745),(181,119861331779699),(182,123707273224246),(183,1108007018663657586),(185,1445724207648178236),(187,1393953121414265146882490386275974363692089368),(189,136904298733725),(190,1121523866068074662),(204,7114334241),(206,76171514222283411542409331),(207,37783396492986988307603488),(208,41210936123061253877660362694176997402),(209,11806208973588706598929),(210,14564114486),(211,4612122915974116999197),(212,1841990940500246534),(213,1135039609463734417),(214,4237620758467613838740568924691081802153418784),(215,1008926176184057889),(218,307039356319764441765379637276),(219,9187482970184066965658),(223,15100747921),(225,9335065933273478987933),(228,71636972226331059042861204),(232,32040223802813787805122570),(234,4125806661722910743014263376384913609589063714),(235,91819019944070),(236,94018043199622),(237,98416089710726),(238,124804368777350),(239,37222805907839945708961911111791607833),(240,296757132197658503246183674094915290341398),(241,74961702850859156133642392),(242,95117554827398),(243,99515601338502),(246,16107651130),(248,9187482970184066965531),(249,9335137989766931775669),(250,1859699),(252,626472924587480426461934297240),(253,11437499272096353927190),(254,1324114368224616454),(258,307039356319764441765715181596),(259,1085491219953025224),(260,337599989247485222024770203625208102477912),(263,1035927981128999046),(265,1769969634775760968),(267,96725503838561265414234137),(269,247603725516224686323537100806),(270,277330306866150144393750085666),(271,623989487689213139033382608928),(272,15637889193),(273,281388759364315432095647388939581475090411104866869270),(274,842266599142613106),(275,103372308143962051557654550),(276,106112536551457),(277,1751918947952836614),(278,2398346976348357214230),(281,1769933346462318598),(282,123709823656089),(284,1414166021082071069),(285,337580214871442085600697803082679632207894),(287,102266125508746),(289,4543799549599100093333835384512608),(291,139100637536349),(292,42039289823015535177171087803289960470),(293,9664471073),(294,1139537714419048656),(296,1116998272919207993),(298,9335156013512968044752),(303,136129065442874412665162996543349950980118),(304,15975646010559141511190),(306,1085494518689120457),(309,98417700552850),(311,123616834470152191827386402),(315,277328793864097631546246447120),(317,127005740957719),(320,75263897281638387218645025),(321,143617366974359995321851920390),(323,1008911882129981473),(325,1107986125795041427),(326,100617462112370),(328,102816485367922),(329,9187586549676558671986),(331,102816619585650),(332,100617327632498),(333,102816350888050),(334,837769598330101906),(335,36272091640008665385730100),(336,819754100241612915),(337,539799892430501096257482915865),(339,86748618551282849632485398),(340,1842004685469474822),(341,1135030264285593633),(343,76473745573595479367024754),(344,309521584070535900715809177632),(345,65288783476259050132545686),(346,74357276816491502038499442),(348,20463453957059604702082214708936295571396025851926),(349,15033966688),(351,1841990941238583302),(352,616566985572980912063637790834),(353,66498631651092862805975184),(354,1108000969470681202),(361,15791282185049337159706),(366,842273747243294867),(367,36888957269950662928503186135892549654),(368,5050914259049611347184027532197920),(369,1085493967993757830),(370,981890284365807643),(371,156546506101203019642439398665832316026912),(372,1085489570215706822),(373,122608432676928),(377,1121523313359126711),(385,15975398314778928021559),(388,15053106169082507141192),(390,34759975017691210471366678),(394,4523430465451027427460224813326368),(395,1139543211574140983),(398,1540284403572727833),(399,8892339555959957332059),(400,1121502422638067854),(412,1035951072483262497),(413,41873197185626512119358834124607684633),(433,1751932692922064902),(438,76473745587110128620609650),(439,105563317993505),(445,132504104689824),(454,76473450403159657158123676),(459,139104932905062),(460,842272646657925267),(461,15052993577442286829597),(467,38385251577645049136756788476254806048),(472,32071459162485301580899266714000613400),(473,842272646657949843),(474,227051298832406),(475,511804786755282129721090455014657052999714),(476,103915929821352),(477,12953297049),(478,32040223946946570214768650),(483,4612231017209721708569),(485,139104395993248),(486,1139547609620979900),(487,14228750536),(489,86749319432977110148849689),(497,123623216840922668328001550),(501,299616248522722925113529073690),(503,1139543210299138205),(504,3579064712152207597590),(506,74962293196215708750135464),(507,837753100084658209),(508,16913399932),(509,3568508561317665567577431767834423961730596874),(510,1837523630058840140),(512,3166841946426044148029137236295895989476368410),(513,9076838526293229486217),(516,47688082829932397421023843468236267546),(517,1558304301049856011),(518,14315123814493904920648),(520,369333656042602522),(522,117578587760863920963895313),(525,126035128862779262621941786),(530,999918977332396170),(531,999920627271442630),(533,123157450194977),(534,871585956698595177194806755360),(536,1080969471202172961),(537,36574286156377732552253472),(538,8276094731445308154166524625813526),(542,1008889883777048600),(544,15201202598604196814873),(546,1108013067185963177),(556,123155772473377),(558,1080987068757049377),(560,14228791441),(561,16980517069),(563,3547423),(567,9335174030110903509197),(568,67707889516590671866576951),(569,1108013067185733747),(571,1044962122109862003),(572,1139537714419007696),(581,120410819158130),(583,1121528813870399654),(584,120410684416114),(587,1108009763550158962),(588,15100993650),(593,1121520566325100658),(594,8486371572550540263584),(595,9187564043223227007144),(596,1040434329468248218),(598,8523400163738776862888),(599,1400672816600842272),(600,7859263322892843270280),(602,41376886875201497527995026468474675232),(605,65590940846900451891003414),(607,544759813944144032382082695302),(608,2213875024315052933142),(623,15235236009),(624,9335174032859279827128),(625,1085491220153868441),(627,8892371098201793134792),(628,123709823844564),(630,136903761952921),(633,1139535512845320360),(634,1112509519048122522),(636,1040434880566239346),(641,1008901434487865377),(643,1099002568859426930),(644,12483657863),(645,56826413360862197980446854),(646,16174096465),(647,1017936123883069554),(648,2535588436701306498061954303057952),(651,8338910206652945940594),(652,554663031141388825653586690108),(654,1693472765024043064),(658,75264524637605818181222600),(662,1085489568873054241),(663,16107618327),(664,940910601038970794523507818588),(668,1121502420288675873),(669,950298007973396494),(672,123709756645491),(675,8701708382996231959396763923046432),(676,209531928449054416897175884165599798392596960473333766),(677,9335169526510470668403),(680,96723216019022085041291296),(681,9150593986733705986141),(682,42041886295828619415887038280378007704),(684,9187586554074739679346),(685,9298276029017134923869),(686,76170591286023999340290080),(687,135255433470067),(689,123709756219537),(695,1417355),(700,819754099772031030),(701,139104932995265),(703,123709756735648),(705,7626953570371634206016490975977494),(708,122059750949009),(709,119861331779730),(710,1884387),(711,1117026862100791410),(712,136355079839911),(717,1292599620019126304),(718,1121528813870047413),(719,130304208887976),(720,134702188298408),(723,23021394076379269489127797165590243788945176657946),(725,1139531664151781490),(729,1032516346314112931077443518523),(730,1135044008248541308),(732,252569994259103259348777099270),(734,69822218275691683023429723),(742,1099004767882682482),(748,9335174024063052259442),(749,1080992019110232232),(750,1139542660073562226),(751,1117024664621220008),(752,15503646865),(754,309504657079788835163043348512),(755,1032479775976032704315389599826),(756,940939013525403961419945697309),(760,1008911879848075288),(765,16107372568),(767,284745856294081232413839851546),(768,931007081019835621766788350008),(770,1121528812595183789),(771,139101979648157),(772,8855504620655008465011),(775,138554371571884),(779,5821316502922524411052459575951382),(783,594245979606776985056666976282),(785,36574175444400737622622240),(787,1035933477075992609),(788,1139547609419407541),(793,9150449851753615007760),(796,132506990665871),(801,134705409581170),(802,135803847467122),(803,1108019663920054386),(804,1108019663919792242),(805,1108019662846050418),(806,1139544860841803964),(807,1099002567986659442),(812,309521584070576445756839034909),(813,594277112176858300195111624736),(814,14351814606018777849871),(815,794824608684570260364052398102),(816,1116998270905679905),(817,950361788171845811),(818,139104933027954),(819,136905641074802),(820,136905640812658),(821,139104664330354),(822,139104664068210),(823,134704470073458),(827,1135043461982658675),(828,1135043461982355571),(832,16712130674),(834,74960485185565614680776737),(838,1117028512710443123),(848,1035930730847641768),(851,12765709912188456771610),(856,292766964819116057),(858,76471457997162163891142791),(865,9298023790046486437952),(876,131956831649820),(877,14315123789751604543522),(881,15089887040847405711394),(882,3449143),(883,3514655),(884,3547451),(885,37783175050993310500126742),(886,837768498281513018),(890,12987070844371908952093),(893,3449113),(894,3514649),(895,3547417),(896,9298244507668638433447),(897,3416349),(899,2547993),(901,9298276038363789492392),(906,36573585126059736060846112),(907,15503966322),(910,1139527816330846322),(911,436899197002948622),(912,3186983),(913,1139534415481421978),(917,2398342468350481932302),(918,1085489569947107470),(921,16175079584),(922,1892487),(923,139102919434355),(926,139104395567261),(928,3547447),(934,3383611),(935,3416379),(937,139103321718937),(939,14020088512500852293692),(945,3547457),(947,7120961158848318799898),(948,1085491220154237070),(950,126453636219014),(951,58334913813285427608764438),(953,1080944184179867760),(955,1013430326775996573),(956,37783396492990289057120288),(957,9335174029560409325768),(958,76472823096761508843749433),(959,139103322218696),(960,292766415130648605),(962,3383639),(964,34760196396652087828807702),(965,3514711),(968,3383643),(969,139103657795805),(970,12802585385937366638647),(974,1116972981198831736),(978,37783101264017565484982304),(979,80273610948714),(984,138554640236731),(986,1035949972367810657),(988,1085497817425354950),(990,9298244510967039312044),(991,76171477306276165937881288),(992,916151800548384049514617913360),(994,2312442299146564760276648040136722),(995,3416435),(996,135805324181705),(1000,123709823656081),(1001,98968060395688),(1004,36574286124867380446691360),(1005,9334894774494520754291),(1009,86446239720631720074551310),(1011,3416445),(1016,3383667),(1018,85766269313052),(1025,4464621025926280831008),(1029,128108608602279),(1031,106394622747098993755029536),(1034,1108009767442727026),(1042,139103321661585),(1046,16711925874),(1056,15101231313),(1064,819735405792378934),(1066,837749804301860922),(1068,864771402066083904),(1069,126458535739597),(1071,981883686357368922),(1078,1288079524898275357),(1081,136349911810081),(1082,11585118278275161350194),(1084,999918978003992774),(1086,1085491219483164841),(1093,126456388042925),(1097,122607828803737),(1105,76171477328791963172225138),(1109,842271545871089778),(1116,12886179873),(1120,134704335569011),(1133,14899667058),(1137,842273746773524594),(1141,4464580488582973030422),(1151,3357676757270472687638),(1153,136904298930380),(1154,123709622419609),(1155,9335169523761758765171),(1157,9187564043225643262066),(1159,2028471242300489109506482273075206),(1166,136905372631244),(1169,52177188911502288994206700416757366843),(1176,139103053611165),(1177,3383583),(1180,1288079525166710806),(1182,122059549655185),(1183,2398328957551801188366),(1185,3449209),(1186,8191340771957957787802),(1187,1008908577555570715),(1190,126035128903319903525101618),(1191,1035947773545725979),(1192,2892063),(1194,8191345281052122964082),(1195,5111783788616877406275515687633011),(1196,594245071879327059109264850984),(1197,8681480432176133911903036615426074),(1198,74055008486149284502438003),(1199,119860392173706),(1201,8855419025868775497821),(1202,1288079525166899232),(1203,10551974509357860085815),(1204,8855301932278463569979),(1205,122059749908495),(1206,96722109214379864847237176),(1208,16108011627),(1209,1288079525166710798),(1210,609104282466564600413853016078),(1211,123158188392481),(1212,76472749431394504344289394),(1213,1013431975237787790),(1214,842273196212314227),(1215,139103321989273),(1216,1139544862251253969),(1219,139104596893867),(1222,8154325639884241059904),(1223,136905372827879),(1224,1013430323420307610),(1227,846779544618819698),(1228,10552519497145680920598),(1229,1098981675721973874),(1230,309521584070576447957808676896),(1232,1139513522008596634),(1233,3514721),(1235,16174973137),(1237,37783211921949166198521888),(1238,707150362641645626),(1239,12081004712),(1241,2580767),(1242,4612208486017445404701),(1245,106115557187752),(1248,1121520017105748125),(1249,139101174341792),(1250,139102919434394),(1251,15503646890),(1252,29319845722916825407553568),(1253,9335065931070697578586),(1254,9113705002738891890841),(1255,3383607),(1256,36574286084320138514333728),(1257,2629943),(1258,1139547610090455154),(1259,2810167),(1261,1139531664017686696),(1262,3449175),(1264,396355252263272470),(1266,2547999),(1267,100065961238662),(1268,127005875388566),(1269,67404514350056843261575318),(1270,1117015865104736310),(1271,34760196392142437129330710),(1272,9150593972441799458873),(1273,8043622688235273388188),(1275,98967590625448),(1277,106115422945453),(1278,136904701657257),(1280,103366643826827),(1281,75264524651116065562009691),(1283,9335169526508390031475),(1284,2015457),(1285,8228076619823291138216),(1286,3416411),(1288,7121285484550198460570),(1289,9298280537558256320614),(1290,1558308699163549722),(1291,1135030815182258288),(1293,139104395854029),(1294,1108018014988058793),(1295,123708011520153),(1297,846779545558401138),(1298,9335169526510873321587),(1301,123709890977992),(1302,1035947768780996691),(1303,123709890822301),(1304,8486340029205837258813),(1306,130307631538349),(1310,1008926173768187931),(1311,76473708756653131980701811),(1312,1532043),(1313,1117025214578606248),(1315,98967590600846),(1316,1035930179346415643),(1317,9076779967951456764018),(1319,1135030266030686301),(1320,1040453573673074823),(1322,35063091929821754662772762),(1323,227063311826999),(1325,3039543),(1327,102816753819802),(1328,37783396492999085485940824),(1329,571983612040409045366091284506),(1331,9298280536463375671411),(1334,37222278560237887437003879249375002760),(1335,455612715245090992391564951686),(1336,544992733207773209),(1340,9298028310144627318940),(1344,8043627195683594010775),(1345,1589837195895308344),(1346,9529810983),(1347,849303339624973870246088081440),(1349,76473708689116182483411059),(1350,139100838338653),(1352,132506721820814),(1353,12684992654),(1355,11585073225236054728730),(1358,1085489569477017735),(1359,74962403822613863385702514),(1361,1121511768487010418),(1363,98967590600871),(1364,132506252443864),(1367,34760528465067011962527794),(1368,1396207697464320022),(1369,105563586428961),(1370,1108018014988288201),(1374,9335137985368885264541),(1375,1085495068377948360),(1376,8523395681581840605326),(1377,76171514199764863985188979),(1379,1693419988129873945),(1382,12953493664),(1384,106114214789273),(1386,6936818044912748806259),(1388,981888085410529436),(1390,436899197540032541),(1391,436899197539819542),(1393,157232310468633),(1395,3394610777814538125334),(1396,37781330205426611501801486),(1399,2066283061724913516558),(1400,559616303415044578916955267186),(1401,135805324288142),(1402,136905372786896),(1403,3579064711052024610838),(1405,1121530463204991160),(1407,16174940265),(1408,13873036977466138828856),(1409,113647919311233919278915609),(1410,32039338462675541940060166),(1412,3579064711049474424854),(1413,3579064711049474424846),(1414,1288061931168702486),(1415,123617277192009961460531234),(1416,85772108693537),(1417,12765709902292852490266),(1418,1139547610090717298),(1419,29319845736440270149648410),(1421,34760196392146835175874582),(1423,2066283061724913549334),(1424,396361849333006350),(1425,396355253806825498),(1426,869297544769020057),(1428,869298643206906003),(1429,73752813929218680074698866),(1430,8458373925023886146211069143785498),(1432,1017936124017287282),(1434,1139542659738017906),(1436,106114483224733),(1437,1544764912113598486),(1438,1035949974046179467),(1439,1139516820744831129),(1440,1013431976714698841),(1442,157233854021658),(1445,4464630029824785858585),(1448,106115020071065),(1449,1139543209829310579),(1450,15436611648),(1451,1121530463808970968),(1452,1139547609687761010),(1454,139104932995288),(1456,9187564022331902058630),(1459,36574286156395326617550880),(1460,2015451),(1461,8191340772507713495179),(1462,170428060852274),(1463,73752592536779443454320793),(1466,9076635854963142369395),(1468,981868291314892833),(1469,1085489570618409158),(1470,869297544366366874),(1473,1017933924591100018),(1474,8523413677836462268531),(1475,846779544820039794),(1476,37782289463144991978422286),(1481,1013431975707648145),(1484,9187564043225642999922),(1487,9187586566719794389107),(1489,6936818046562150465651),(1490,37783396492986989851140125),(1491,16711999710),(1492,3394610782210772647958),(1493,9335174030110500823154),(1494,9113727521837480018120),(1495,15436873824),(1496,9335052420825128337562),(1498,1139544860908806301),(1500,11409776786),(1501,15503966391),(1504,13651113095330674655303),(1507,86749319824808420141703193),(1510,157240564908054),(1514,1121515067424546930),(1515,1558314196654506013),(1516,1121523863517569138),(1523,1441187618644951069),(1525,111838699131638170830815282),(1526,132506990485703),(1529,37783211944481459865616416),(1532,1819510327235371014),(1535,6899902032168378056819),(1536,3579082725447983906838),(1537,103366643654795),(1539,83571004751961),(1540,1004418178309595250),(1542,132506654998729),(1543,1139534415481405600),(1547,5050916748228279694518374927663136),(1548,1121515066753458342),(1549,1139544862318362829),(1550,5821668117791996939387748397580320),(1551,7674624745370176069774),(1552,136904701657289),(1554,11806479192865622130720),(1555,1139513520599122034),(1556,11806479192865622065184),(1557,1139547610493149365),(1558,1139547609687875765),(1559,1139531664957284466),(1560,53331683229721),(1561,8043622690984656339058),(1564,1139543211641249949),(1566,16175136849),(1569,9076838540586880647310),(1570,1288059731944095769),(1574,1121530463204868210),(1576,8486502192885001748684),(1578,123709823844512),(1579,7084391982655930638369),(1580,12619041175976855355464),(1582,29319808829438023770046493),(1583,1121528813870129336),(1586,157233854021646),(1589,1950108670390173718),(1590,351604291002770912147912523802),(1591,136905372598473),(1595,76472675504793974727721098),(1596,1112516116586635318),(1597,238055407747094),(1598,1585333595798110240),(1600,1117015867520663641),(1602,1108013067185471623),(1603,4243192539750364233750),(1604,1121523315305160857),(1605,16107913306),(1606,1540294300586934294),(1607,1540294300586934342),(1608,309521584070535900715876286496),(1609,131953610022966),(1610,4243161012899946897422),(1611,3394610782213591580694),(1615,122060422193353),(1616,76471457992662962175631414),(1620,869297544634531894),(1625,1139543211977171160),(1628,981890282352754721),(1629,16711925943),(1630,8486398574354611904646),(1633,4464630018281725943833),(1635,846779546565034118),(1636,1116992773347090489),(1639,114859759342597481028821024),(1642,102816485294234),(1643,15436529718),(1646,1360017),(1648,16107618358),(1649,135805324288170),(1652,15503335559),(1653,57491443557272825640143496269403340806),(1654,9076838540586880450695),(1656,1112517215025447111),(1658,12214657078),(1660,15503540393),(1662,544755278406032920444406988938),(1664,1288079523354746894),(1668,41377211416037469320923458104017076246),(1669,4990044759108075033841701747089430),(1673,127005942538390),(1674,80273879416966),(1679,284756435243629658348332335110),(1680,11437499272096421175334),(1684,132506050961550),(1689,128108541304966),(1692,188022394601527),(1697,252231819058216974),(1699,12685099174),(1700,65892212823396703455674390),(1703,4543794599349140874029354768793736),(1704,12617998509),(1705,102815814008966),(1706,12617998506),(1711,138554640236716),(1712,102816283992218),(1715,102816753819818),(1717,1042415336883305605417190965270),(1721,1139547061341700269),(1722,102815948292238),(1723,136905372475561),(1725,8265123232005697019962),(1726,6715317457704702402614),(1732,1139544862250991788),(1734,1112516666813104294),(1739,4464634536726974890016),(1741,1237127),(1742,15503655095),(1744,127008761438374),(1746,138555177181353),(1747,12483657894),(1748,12483764393),(1750,132506655137993),(1753,1392655),(1754,136905372598441),(1759,1085493969134764232),(1760,132506654998697),(1761,15503532174),(1763,122059750981777),(1764,15101149329),(1765,188029843685398),(1766,4243165518151660650518),(1767,1116992773347287094),(1768,1117024664621293736),(1771,136354475475033),(1772,138554371571901),(1773,5131994359914411224210022936608790),(1777,139101174431917),(1779,12987070831177367224352),(1786,120409074057355),(1791,123159866613912),(1792,106114214731921),(1796,139101174431925),(1797,7711175922554130087958),(1801,9335151504415446753448),(1802,1585329197751664657),(1803,1163303),(1809,549708248927772505289469345818),(1810,34760196392146835175874586),(1813,1121531562716274869),(1814,1121523862846480534),(1817,1116991675178483832),(1818,103371422700243763445039126),(1821,981870491076845706),(1823,1085482419967197336),(1830,9150666051479267631272),(1835,9150404784419448447030),(1838,1035951623917617313),(1839,120410617757850),(1841,12953518113),(1843,12550774950),(1844,37783396492986988106031126),(1846,102816283992203),(1849,127005942538418),(1852,1008905284121591904),(1853,16175136993),(1854,120409073991835),(1855,11437499272096421175318),(1858,1139513522210095258),(1859,810742502202212376),(1860,98967590600810),(1863,103366643785875),(1865,119857236893723),(1869,15436562490),(1871,106114483224718),(1875,10552375365460568571926),(1877,12215058455),(1878,123155504037921),(1880,1035926881885814886),(1881,16175136913),(1882,170428060852262),(1883,1441187618913443865),(1884,1121523315305357481),(1885,131956428595296),(1886,16107962464),(1887,34759864256161974921388054),(1889,67706560945638417969184794),(1891,1035911484024561697),(1892,34759864256161974921388057),(1893,1359887),(1894,1384583),(1897,74355800923858063028699251),(1899,74962477695182193261068430),(1900,123617129618052973334986786),(1902,1040453573673099399),(1904,1360007),(1905,1499271),(1906,9187564042676491477209),(1908,1121530463808970936),(1913,1896107256035295254),(1914,1085494519024713895),(1916,554655170651310261786093240345),(1917,126458938482893),(1919,136905372786913),(1920,11437274089915626496022),(1923,37782510941179011878092822),(1924,12953493683),(1925,981870486713802769),(1932,1049465169229701263),(1934,13651113095330942828587),(1935,16175128777),(1937,139102986346675),(1938,1013430877135978650),(1945,869297543762387097),(1952,213862125977699),(1953,12953542829),(1958,122607896027305),(1959,1135030259722166361),(1963,309521583664748077784295014425),(1967,1966310),(1968,11806461178467179749408),(1969,9150404801458388541468),(1970,9298276025712023183453),(1971,849264650346164774728439889952),(1973,1135039612819300523),(1975,16107405340),(1979,319503),(1980,11806461178465904492561),(1981,252231819058216986),(1983,8043645190834743615543),(1985,1121528813870096557),(1988,131954281111616),(1989,15503540359),(1991,1585333595798208544),(1995,75264709168096400438132888),(1996,37783175050993312446283798),(1998,12550774926),(1999,9335174020214291865753),(2000,106114483200153),(2001,4464634546622512422937),(2004,9335061411529963667552),(2005,1765467133854670854),(2006,1540340481685938264),(2009,37222846517228019213326997614924824720),(2012,16644882552),(2017,206716307021912),(2018,1121528813870317752),(2019,119858981978135),(2020,119857237680263),(2022,8892109854235006476430),(2023,981886985562406939),(2025,9187564038827596390553),(2027,8264983604474263158880),(2030,13872496536165609381943),(2031,74960116241692341310070841),(2032,1080962878159519856),(2034,138554640236733),(2035,1135026959979126877),(2036,1085491220154286240),(2039,1117015865776078881),(2040,123158188490785),(2041,9335052420824926757018),(2042,1085495066498539680),(2043,9150449853955188408377),(2045,837755299107913761),(2051,9150666030035837517881),(2059,1288082823701569558),(2062,8043627195683594010770),(2063,626472924587570515497180397720),(2064,123158188458017),(2066,1117012566838542363),(2070,1035951069798907993),(2073,4243161012901758894102),(2074,1135026965348057115),(2075,106114483200145),(2076,96718677800160054364004384),(2078,138554640228521),(2079,119859250954267),(2080,76171477058537498595827762),(2081,10552519480646496944150),(2085,75264229494203688565768344),(2094,15436316700),(2097,136354877866097),(2098,136355549855864),(2099,842273747645841542),(2100,16643981425),(2101,16644964472),(2102,131956832206944),(2104,15436824666),(2106,16913318012),(2114,1117024664016519257),(2115,1117015865373171770),(2119,12618554831199376441414),(2121,131956831944768),(2123,1035933474257379361),(2124,7084207325725359611937),(2127,15436283928),(2128,684613670927802423),(2129,10201391128),(2131,12282314921),(2132,65288783368158364753363089),(2133,1121528813870080173),(2134,5111736709112541453140393948839968),(2135,132505111314598),(2138,123158188081185),(2141,105563586494497),(2145,12953550881),(2146,3025581310302207918102),(2148,2066283055127843782678),(2149,7870367244415686452791706793541649),(2152,102814874558598),(2154,1022419930287661190),(2155,126456051843095),(2156,11806758473767282212896),(2160,1085493969134469290),(2161,85771571511329),(2165,126456052400296),(2172,11806956639297712128032),(2177,1288061931168702478),(2179,981890281547448353),(2186,1012672734756945604285275889698),(2189,103371201222221288081719318),(2194,85769021251611),(2196,13872514559911175585817),(2197,8228072115124017766550),(2198,369333654096363534),(2201,4243016880121228558365),(2202,4243016880121228558362),(2203,170979964272662),(2205,1932107468168167494),(2206,1558308699096301594),(2207,1080969473349779489),(2210,132506655146153),(2216,3357676757270472687630),(2218,1117025213705937063),(2220,16980074669),(2223,106115490029721),(2226,124528251687765581851271193),(2227,1117024664621293710),(2231,4464630030378501365815),(2237,8855279414832968810608),(2238,1080983769819512859),(2242,309519768837001462063827255318),(2243,1000285777286429109445917474850),(2250,1558308699096301627),(2252,8486502164842085818465),(2256,37782289463144991978422294),(2257,8006404891978831757334),(2259,864770300876505137),(2266,8892199941071967682713)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2452350 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c3c07289431f85 0x152212cc939028a 0x44416b85710032 0x50437f87410f3e) (w 0x2c8c618878d0f0a 0x16ac5534019863a 0x42bc28d855b0c06 0x114c2b88a1d0c5a)) (q (w 0x2c8c584879f07a2 0x249448b89331096 0x185449c8adf028a 0x2254456891f0c22) (w 0x2c02088c6cf11ca 0x5143878b091286 0x221443f8ce11272 0x9f412c81de84fb))) (q (q (w 0x30bc52541df83c2 0x42ba142c6cf00d6 0x3bc2d68269087e 0xf446858a1d050a) (w 0x227464590710032 0x77c42e88d91166 0x78413e823b0a36 0x26c3678eab0222)) (q (w 0x6608780b101ae 0x1bec4d18de70445 0x43e3af87611286 0x59439f8e1705ad) (w 0x242443b88950006 0x3aac664809b11ca 0xcc2018abc8007 0x1c7404a820d07b6)))) (q (q (q (w 0xce3678385184e 0x3d5c86c85c31ed5 0x22340198897021e 0x338456f8615106a) (w 0x332404d8885111e 0xc0838eab01ae 0x2d12087c0b10032 0x114c27d81a1178e)) (q (w 0x188c1ce815d1bb6 0x1484291833b0a36 0xafa088c23b067e 0x31141cd83e3003e) (w 0xc7441e8bc707c2 0x574543803308a6 0x57646c885d0a36 0x4c458483d31689))) (q (q (w 0x41c40ae8a4f074e 0x43c11d81111916 0x26c75581070006 0x2c4664801901ae) (w 0x43e65488808007 0x215c45b801705d5 0xc7c0874017860e 0x2492087c88119c2)) (q (w 0x11c308892d063e 0xcea088c8c3123e 0x14842918017008e 0x3d408883070476) (w 0x2c406b809b021e 0x5e0018019067e 0x26ec511873521a1 0x41c411d903d149e))))) (q (q (q (q (w 0xc1c07a80471916 0x5c47288851166 0x35c04d80190006 0x1c7447b40038162) (w 0x3be441f8359134e 0x5143c086b1178e 0xaec47888b51272 0x235c44f88ef0c22)) (q (w 0x5e443830701ea 0x7dc21f8c431a15 0x2c8c8648bc707a2 0x1b3c41f8a3d10da) (w 0x6607a830711ae 0xac04a83db19d9 0x22d400c83a71fae 0x2ebc30882bb11e2))) (q (q (w 0x221c183801711de 0x26c367800311ea 0x288a001c0b101ae 0x159c00140178702) (w 0x408200cc1950007 0xe00180190576 0x221443f8e931695 0x66151804902da)) (q (w 0x1f7c646912911cd 0x159400140b18f1a 0x35e77181468007 0x1b3c291835f011d) (w 0x2cc5e08c8e811f 0x1e1429084830caa 0x43e6f3879f0fe2 0x1b944ee85830985)))) (q (q (q (w 0x30e44ed41119286 0x20ac4138f4d1ce6 0x204428d86110c2a 0x2b7c3c482f71992) (w 0x20a4417809b0492 0x207c2b2843d1042 0x344a0a3c0030ace 0x209c8a2827b067a)) (q (w 0x3aac30886151056 0x206c414814701da 0x1e820a3c00303ea 0x5762908de70bce) (w 0x26c2b3881f0906 0xc41786551052 0x20c42b28821087a 0x51e001881b028e))) (q (q (w 0x206206bc0d7029d 0x94408382590066 0x2b7c40880d7102e 0x20840a3882f0136) (w 0x207c40d8565087a 0x209c308882b0ace 0xce00188290c2a 0x3b475580db13d1)) (q (w 0x20a430a88270066 0x3ad2019c1470006 0x205c1288c651eee 0x119c3a088270b7a) (w 0x207c6f387a90c2a 0x51c414809b0ace 0xce00180331062 0xc01985651041)))))) (q (q (q (q (q (w 0xcc2b285f08067 0xec41d540338006 0x2b74685881105ee 0x368440f882122aa) (w 0x20ac4138b690aca 0x26c36786110c2a 0x7d440b8829105e 0xcc02480031d56)) (q (w 0xeac17b825881af 0x20bc023838f1032 0x2b744088eab01ae 0x207c04d85651042) (w 0x12440b86cf16d2 0x206206bc0030066 0x379c18f87a918d6 0x208475580d71062))) (q (q (w 0x20ac5b48565103e 0x20a404d86cf0c22 0x35e01980490006 0x2dc2b2846d1d59) (w 0xc41486111056 0x35c0c380330092 0xce1ac822c8007 0x60a05bc6cf0ab1)) (q (w 0x35e4c384671b66 0x227c01381450065 0x1ea42b888d711da 0x146c7cb82f701ae) (w 0x26c367866516b2 0x199c4d340278006 0x35e57a8ee90067 0x407a06dc48b0945)))) (q (q (q (w 0xc36786650706 0x22747cc88ae828f 0x41c48198e9a829f 0x3cc04d8d9d03bf) (w 0x2bd431288e083c3 0x323471a8575127e 0x1e343d48081087e 0x26c1058c7b04d2)) (q (w 0xe601c82f70006 0x26c0f081df01e6 0x192a0f0c56501e6 0x16fc23e82990d46) (w 0x24c2238b2103ca 0x367410582690102 0xc771809b0d9e 0xfc36780b71496))) (q (q (w 0x2d6483a42238006 0x26c6f385710a36 0x3cc49c89510006 0x292c74d8baf20e2) (w 0xc01f86cf016e 0x7842b280f30446 0x2b8c0a183fa83c3 0x1d8c23386ff05fe)) (q (w 0x21fc44c88531142 0x3cc64690330f1a 0x1b9c3ad83fa8447 0x1cfc4e781410dfa) (w 0xbfc13f8e7f163e 0x23644598885113a 0x88e079822310ba 0x37fc16284ab1239))))) (q (q (q (q (w 0x1b3c0f68b991dd2 0x9aa11dc0030cd2 0x9e42d68349045e 0xa4c323864b15f6) (w 0x2774261847d058a 0x24e4386870f0e9e 0x3cc04d823b028a 0x8ee00186690d9e)) (q (w 0xbfc12f845315e9 0x221444e88d71916 0x8ec42e88d91166 0x26c0f0822301e6) (w 0x2ac463d423b8006 0x9e478081a484bf 0x11f4162864b0d5a 0x1b3c37289dd0986))) (q (q (w 0x9ae00186690136 0x9ee07989391d35 0x3dfc10b870707f5 0x217446c8885113a) (w 0x3cc0c18ae300a2 0x9ac3af870f04f6 0x88c079823b16aa 0x1462b2809b03c2)) (q (w 0x23bc0138de71241 0x12140648611117a 0x24cc4ee879f0986 0x338449c81450e1e) (w 0x7b4001809b1916 0x1b3c52585a301ae 0x9e001803f066e 0x1e7c5d78de720e9)))) (q (q (q (w 0x26c83889391266 0x3cc01385d91d36 0xfc02886cf1496 0xc04d81e10446) (w 0x4144f540278aca 0xb7408240518022 0xe601c8d9c83c3 0xe210bc43b08e5)) (q (w 0x2c6c5d7403981e6 0x4141cc905d20e2 0x1b3c18d828905de 0x4160018ee30136) (w 0x7fe03481ff1415 0x4140ff832500a1 0xe407980031dc6 0x41c46d98c9480a3))) (q (q (w 0x26c01c8051046e 0x34201cc565004e 0x5ac27884b7051e 0x33540db897d03b2) (w 0x323464540518006 0x1c3c23b89dd0b92 0x4c44f08ae307a2 0x26c0fa8c2100a2)) (q (w 0xe40838eab0006 0x34601386cf0abe 0x217c52380811929 0x26c06881f513fa) (w 0x30b483a40d18006 0x2ebc3c4851b0a42 0x9c001809b20e2 0x291a082c0391d56))))))) (q (q (q (q (q (q (w 0x27bc04084531b6a 0x41c45d78f5f192a 0x3aac001809b020a 0x60a068c0d10072) (w 0x293c10f8081183a 0x2b541ac83811526 0x3aac00182370fb6 0x7a4121833703de)) (q (w 0xe401380d103de 0x78452540398aca 0xa5c05b8ee313d2 0x346001803f0d9e) (w 0x297c255904b0d55 0x119c5718131036e 0x2a8c23e84c30f1a 0xc04d86cf0cd2))) (q (q (w 0x1ac417541059d56 0xd4409890d506b2 0x16b435586431ac2 0x5ae11b86cf1cce) (w 0xf443878ef30b81 0x4c413c89e115c6 0x7863678a2306a2 0x293c17087a51391)) (q (w 0xd641c0851905d6 0x3e2c1fc816b03c2 0x8dc0a38ce11916 0x41452583372156) (w 0x26c36780d11d56 0xc01c803f004e 0x3362c680cc81a3 0x292a084c58d0211)))) (q (q (q (w 0x1b3c06681090d42 0xc01c803f004e 0x40842b3856501a2 0x40cc43f40278aca) (w 0xcac339901e8073 0x40cc4cc86ed071e 0x119c02380030d9e 0x3aac04d8c8d0f1a)) (q (w 0x161c61040d18092 0x194c338863709e2 0x3ae419885d10d56 0x32343c387c701a2) (w 0xc04d86cf0906 0x7e2068c0491d56 0x42600186cf0656 0x22a481b8e150ff5))) (q (q (w 0x119c8198999113e 0x32343c2879f0f1a 0x124755809b01a2 0x322c02380030af6) (w 0x21fa068c0030af6 0x227a0a3c1a5036e 0xf6c028416b829e 0x161c0fb85cf0b82)) (q (w 0x168464382d90d56 0x51c1ba835304f2 0x41c00186cf0656 0x26c646878d0e82) (w 0x2842028c0491d56 0x4c40b58051095a 0x344533903315c6 0x32343c684670006))))) (q (q (q (q (w 0x9c0248eab0136 0x5ac0988d7480a3 0x40cc57180510102 0x32343c68467192a) (w 0x3440248eab0136 0x85c57a4051804e 0x322c068c6cf0b92 0x772028c00300a2)) (q (w 0x15bc0a2861100e6 0x292c15d806f0e6a 0x11c0848b2b03da 0x124367857b0cca) (w 0x34a039c003007e 0x1bc082861122fa 0x2f640d285c90576 0x124001809b17aa))) (q (q (w 0x2a42069c051004e 0x4162e48af5087e 0x184406441078006 0x121467082bb00de) (w 0x24e438789dd0986 0x26c08381ed028a 0x3260248eab0006 0xb820a3c06f11dd)) (q (w 0x42ac15d806f0c22 0x292c06480030136 0xfc01386cf01a6 0x322a064c00300a2) (w 0x322a069cbd90b92 0x3240698a4b020e 0xc3678051007e 0xb4a028c567004e)))) (q (q (q (w 0x1ab474981a50a8e 0xdd41648a4f02d6 0x26c36783ab070e 0x3aac08480030656) (w 0x77a064c0270092 0x35dc87589af046e 0x12475580030136 0x14401380c91ebe)) (q (w 0xb041d540c98ace 0xcac6ff83ff0bb6 0xc01f8bd517b2 0x41d4501862a81a7) (w 0x12483890eb04ae 0x34c52581078af6 0xfc367802700a2 0x1447af80c90006))) (q (q (w 0xa02028c5650ace 0x61c01380030a72 0xa013c56500a2 0x14601385fb01a2) (w 0xc0768e2d1d55 0x9c028909e8193 0x12ac16d864a80a3 0x269c2df86671216)) (q (w 0x35c57a83370876 0x35e00185c90d9e 0x20420983d70895 0x2c8400684f1134e) (w 0xb1423e858b0956 0x2e640648ee91bfe 0x26c36780d70cd2 0x14401f80270be2)))))) (q (q (q (q (q (w 0x9c2fd80030b92 0x1462b38027213e 0x148440c80471061 0x207a064c7892066) (w 0x14e475580c90ace 0x9c41080030136 0x2062064c0510092 0x18444b2882b063e)) (q (w 0x379c3d4882908ce 0x208404d80731062 0x3240288049102e 0x20aa039c027103e) (w 0x34c3098e87020e 0x1440138073104e 0x28c00180c9007e 0x15942b380270006))) (q (q (w 0x7f407187248007 0x1466ba8a46804f 0x2a446af4073836e 0x235a04dc5c916ba) (w 0xe7c02b40a3928e 0x357a064ce7f00af 0x34e2e48b5d2156 0x17fc3ad80710551)) (q (w 0xd8413f826f1852 0x426843816a81af 0x77610581f51b41 0x21fc07f824902d5) (w 0x421c45688991fee 0x154c5d4416b913a 0x2ea20efc1310292 0x3a144258f650272)))) (q (q (q (w 0x38cc14781df0766 0x120c09282371aa6 0x27b464084d101fe 0x2f3428541df8ace) (w 0x1e347b1808108ce 0x32341248adf1642 0x35f458b41e18906 0xa3c74281310292)) (q (w 0x359c0e582b283f3 0x354c0448a011806 0x78407681f910a2 0x5ac8a281df06fe) (w 0xc36781f50056 0x120c0d28881112a 0x2260ee8567110a 0x32820aece5702b9))) (q (q (w 0x120c0ae88970112 0x45140ef8885111e 0x7d4015856702d6 0x89a044c1dd0d9e) (w 0x33520f0c9dd0222 0x4c428d897d18ee 0x1c3c3d1817f0ae2 0x78488d41f986fe)) (q (w 0xecc0ec41e193ba 0x7e452781ff99aa 0x4c44be87a30ae2 0x14410bc70f02fe) (w 0x3194098808100a3 0x3fc0f0870f02fe 0xac8a281df0112 0x7740b586cf03ea))))) (q (q (q (q (w 0x134483440898ace 0x35d4553421fa10a 0x5fc76b81310406 0x2c8438782170102) (w 0x14bc241821f03c2 0x5ac0448c8b19c2 0x1b3c0ee81f50056 0x2e1472640898ace)) (q (w 0x10345d4416b83ea 0x3fc24181451212 0x27b464084d1099e 0x25946b5870e844f) (w 0x3fc11dc27f0906 0x2ad2121c9ed1902 0xfbc44b42498d9e 0x120c62e815d106a))) (q (q (w 0x239a135c885111e 0xc0481c896d07de 0x78447288b30ebe 0xcfc13580ff2066) (w 0x20d439e889684d7 0x15e42418c5d02ba 0x36820aec885111e 0x22cc1808d0b22aa)) (q (w 0x57407f903311ca 0x4514121824904d6 0x7742b386cf03ea 0x200c470415d8112) (w 0x14bc8198c8a84d7 0x2240ee815d043e 0x146c5d440898ace 0x3ea41f781f3147a)))) (q (q (q (w 0x25f40ff415d91ae 0x19544da883f1fae 0x235c241815d11ee 0x3120aec88701fe) (w 0x354413383590102 0x221c0ae8e79046e 0x227c121903282bb 0x23c48a2824902ba)) (q (w 0x7d4477802b0c22 0x22d40ee888701fe 0x1b3c04488f511ae 0x468c0f640898ace) (w 0x3b42ce8c191916 0x82c68980691da6 0x159c00186cf064e 0x1ba40648c2880d3))) (q (q (w 0x3382064c7630e82 0x57643f81a501a6 0x2ea2036c06d0135 0x6dc7cf81311fce) (w 0x44945d4409b8006 0x1f6c56a8fe70702 0x120c04d8e89046e 0x45ec4b18ba88137)) (q (w 0x3046a741dd8262 0x35840228381018e 0x1dcc7f080911d1e 0x7744be81b700e6) (w 0x1b40f6809b0c22 0x1b3c0158c210ace 0x57407f81f513fa 0xc04480690906)))))))) (q (q (q (q (q (q (q (w 0x2bd402881ec80e7 0x5fc2ba813108a6 0x277404084670f3e 0x3234590878d0f0a) (w 0x159c24180730992 0x7d44fe86cf0056 0x224034815d01fe 0xf444ee908e80a3)) (q (w 0x129c2db84c9042e 0x322c85585c901a6 0xac2b38051113a 0x3fc0fa89fd0d9e) (w 0x146044806902ba 0x23c406984e509cd 0x14444f88ef0c22 0x22400181f51842))) (q (q (w 0x14bc11d8c8a80a3 0x423a039c1f519c2 0xf4407f827f1676 0x16dc0fb84c9034a) (w 0x1cc2e4848f00da 0x22403481f500a2 0xeca028c5670d9e 0xc9c17940698292)) (q (w 0x2263a8834880db 0x30666e90d10951 0x44f46b585ef0111 0xa1c0a2879504fe) (w 0x1e424180ff0182 0x159c2f0802b035e 0x1b3c7f790b503ea 0x1444bb8ff10006)))) (q (q (q (w 0x11742e48eb280f3 0x25dc03c90b50c22 0x3fc0fd405180a2 0x2fcc1b0885680f3) (w 0x2262688655021e 0x27b403380ff0dd5 0x1b3c1918b748183 0x418c84240c78006)) (q (w 0x3fc81940d389a2 0x5764ed912a821f 0x148489589db1231 0x40cc58b80ed0a36) (w 0x7760a28eb10006 0x284c0fdc5210629 0x134448b86af0c52 0x3ac418c81dd0992))) (q (q (w 0x22ec46e8a2d114a 0x5720eec0030d9e 0x40cc83a851b01da 0xc2688089162e) (w 0x2260a284831d12 0x41c483a8fe70629 0xfbc62e884482bb 0x30ac05685d30992)) (q (w 0x120c044891f02ba 0x2d5474d90711d12 0x186402881dd0c2a 0x35ca044c567018e) (w 0x22940fd8919072e 0x14445d88dd145a 0x13b2063c0890ace 0x5746b980ad08c6))))) (q (q (q (q (w 0x3a6c8388b550906 0xc04480c70c2a 0x1445d7856700a2 0x99c12d86388113) (w 0x1db2063c2371aa2 0x3b8c05a81011482 0x14404480c70006 0x435c07f8cf48113)) (q (w 0x41d40568fb8816b 0x40cc37584c909a2 0x3a6c2b39071016a 0x1445d7808900a2) (w 0x3ac40f88ba882bb 0x26c83a86150a42 0x13447dc8fd3015a 0x574001888b0992))) (q (q (w 0x41c424180b5175e 0x26e04480510ace 0x41d40fc80a50c5d 0x14844ee808108a6) (w 0x1e246468b2107e2 0x41c405a84830136 0x222c5d78b550ace 0x3d7c028808902ba)) (q (w 0x3411f408980a2 0x99c2368fcd00ea 0x18540cc400d8006 0x2ebc0448051212e) (w 0x185419c405180a2 0x225c4b288ae80eb 0x8cc7d5408991ce 0x57651785848137)))) (q (q (q (w 0x2e941f5816d1069 0x195452a41dd86c2 0x1462b2805083e3 0x2d447d081b300f5) (w 0x44009407b906a 0x2b4421584591f42 0x421a009c003030e 0x3062418b170182)) (q (w 0x2274473813b1689 0x217446c88851f8e 0xe24060ca4f0182 0x434194915f18be) (w 0x40fc15d8049073a 0x4ee02880030776 0x26bc0688b530181 0xe74086903f0276))) (q (q (w 0xc1dd82bb0092 0x3060fa914500a2 0x46d48af823715a9 0xc8a280c11376) (w 0x3060fa80510092 0x144024807303d9 0x2b7467040738182 0x1440248f6f03be)) (q (w 0x4360248c9281a3 0x1e2409884c9036d 0x34408680ff1752 0x14400180010906) (w 0x1440238a4f1916 0xddc11b8ba28003 0x346028804913f6 0x2e8a000c00113e5)))))) (q (q (q (q (q (w 0x2d44592837913ee 0x14402480030002 0x41018da08003 0xac060807301a2) (w 0x14415d81f50d9e 0x159c04f40018ace 0xc15d80012186 0x1c2a000c56500a2)) (q (w 0x43ac2848da716c2 0x7ac0f7915f0712 0xeaa039c0030092 0x167c1298a430666) (w 0xc02490eb135e 0x41c411780bc813f 0xd641338e9b016a 0xcbc05d83ab087e))) (q (q (w 0x40248073013e 0x27a05ec00300a2 0xc70081bd159a 0x11642b380bc8183) (w 0x402883bb0182 0x47af40bd8006 0xee487540bd817a 0x2b4425283ae8183)) (q (w 0x4360018049030e 0x2940b284d12159 0xeac15d8d5f06b2 0x46d40f58b9f065e) (w 0x11c36783bb149e 0x3d7c00180d100a2 0x144000810d017a 0xbb2000c5650ace)))) (q (q (q (w 0x1b3c1058319051a 0x6a028c0010006 0x20dc4568add0992 0x227c44e887f08e2) (w 0x1f8a052c0010006 0x148c63684090102 0x213c41a89ed06be 0x96205ed03f1112)) (q (w 0x3fc7b1884b09a2 0x74c484840081a3 0x1dc18083a31802 0x1e041af852315ba) (w 0x24cc381875b01a2 0x2f407f8b450e1a 0x3ba205ed03f0002 0x4001832d0cd2))) (q (q (w 0x2394180878081a3 0x20fa086c885107a 0x2f444389f10f02 0x16b46d340bd821a) (w 0x6c334811f15f6 0x29405e813b865a 0xbac00181ef00a2 0x3b2c68041b78002)) (q (w 0x22b47c787a908ce 0x36720e9c89f0416 0x20dc0e981df864e 0x74e001889d1af6) (w 0x292c21f8a350c59 0x1b3c6ce832304d2 0x7e610580010006 0x11540fdc9090779))))) (q (q (q (q (w 0x133c842805b0bde 0x2b9c60084d10996 0x298c0768adf0982 0xbac7b7835f0a46) (w 0x6dc0fc81d3207e 0x1d6c07683b483ff 0x20fc1af90f914c6 0x85c0ff8c8a842f)) (q (w 0x40fc0db81d303f2 0x74e00181df05d6 0x77e43f84711159 0x74c17580bd817a) (w 0x3fc7058af483f3 0x227c43f8d7b03da 0x18944ac41ffa07e 0x300426584cf0842))) (q (q (w 0x1c0c2918add02c2 0x14c20b0cb450e1a 0xe8c0b0877d149e 0x1e041af82f905fa) (w 0x24cc3f3875b1ede 0x322c2978b450e1a 0x9040ff810519c2 0x74c0fc803f1496)) (q (w 0x417586cf036e 0x163428b4161a07e 0x400186cf0516 0x74e4498002836f) (w 0x15bc451829903c9 0x292c6b9858d1dc6 0x74e00086cf03a6 0x11fc268805b03f5)))) (q (q (q (w 0x2b9c26083e7082e 0x148c6008ba915be 0x1b9c268804e80b7 0x16c076895b011e) (w 0x25c408b835f0d9e 0x74c836903f0db2 0xa643b6404f9d36 0x42c6856f15e2)) (q (w 0xfc02dca4b0006 0x6dc02783271dc6 0x13e00180010d9e 0x6c334858d023d) (w 0x58402780bc811f 0xd7c6a440bd85d6 0x43ac11780b520ba 0x13c05e803f1d36))) (q (q (w 0x13e00082eb02c2 0x79414c810113d1 0x292c77182690126 0xc10580510002) (w 0xc8c6ce40518d9e 0x3d7a028c00300a2 0x2f602881b703a6 0x3b8c01f80b700b5)) (q (w 0x1b3c02880bd064e 0xfba028c0010006 0x295c3cf405b9e3e 0x14846f380b781ce) (w 0x22b4000805b115e 0x80c6d340bd81fe 0x1d0412f40e78dda 0x22bc6f387a902c3))))))) (q (q (q (q (q (q (w 0x82405e80e70e7a 0x3fdc84380ff1006 0x227c43f8899115a 0x2f6000804f00a2) (w 0x11942e58ef50b7d 0x19b41f7850707ae 0x6de00086cf0b56 0x19c0e9c3610b65)) (q (w 0x27b44b3870d036e 0x31b20f2c0010d9e 0x156c4ba83610102 0x51400086cf125a) (w 0x119c0e9808883f3 0x436787a90f42 0x3fc18080e483a7 0x379c44b890d01cb))) (q (q (w 0x6dc0fc81d303f7 0x7960a2800103ca 0x6dc3cf8de71189 0x230c4b284d11266) (w 0x2cd20f2c1e51102 0x10b20ffc0010722 0x6840fc81d31006 0x8260a28001043e)) (q (w 0x230c290859b12c9 0x82410bc8c51102 0x7fa0f2c1e503fe 0x3fc8d088f7036e) (w 0x79445a888713e2 0x370c2238a1c836f 0x16cc38641e58d9e 0x27b4033896706c2)))) (q (q (q (w 0x7e20ffc0010d9e 0x40e981ff03f6 0x292a0e9c217028a 0x436781e50e7a) (w 0x247c40188bc83f3 0x338410f81a10c22 0x51400081d303f2 0x7e475e41fb836e)) (q (w 0x27c407f91a111ee 0x6dc0fd88b5110e 0x2f60278051017a 0x15d41f08023121d) (w 0x268c2628d3905ae 0x3d9c2998141139e 0x1c54116875b0ec2 0x6de18083612072))) (q (q (w 0x6dc473805b03f1 0x2394640880311c2 0x235c4428fc7113a 0x2f4459885d11b2) (w 0x3e3a02dc051009e 0x1e343d48d3909f6 0x421c07f812f02c2 0x21fc45088ad1fee)) (q (w 0x173205ec001113e 0x4be00085ab0cda 0x2ec595866b134d 0x46b98a4b09be) (w 0x200c48b40bb8d9e 0x68409190930c26 0x74c09780bb01a6 0x51402d8001009e))))) (q (q (q (q (w 0x16c5d78051017a 0xf8424e820480b7 0x131469c85751f1e 0x6dc0b0878d0f52) (w 0x22744728c810602 0x236446b88851f8e 0x56c02d88b310ba 0x39a02dc051009e)) (q (w 0x2f60f680d1020a 0x23e000808f0005 0x292a05ec0bd1d35 0xfc36780d1020a) (w 0x7bc09d40e78002 0xf2082c0030002 0x2d64303893109da 0x22fa01ec0010006))) (q (q (w 0xd841b2829f0a22 0x16cc1f384cb082e 0x14847838de71626 0x24cc506879f07f2) (w 0x338407f89650e1a 0x51434780010d9e 0xf475e8c8b025f 0x1b3c07381051496)) (q (w 0x14402d80bd007e 0x2caa01ec001009e 0x167c2c6862d0066 0x1762019c00121d6) (w 0x4bc838404f8002 0x292c019804f20da 0xfc05e803d011e 0x4367805100b6)))) (q (q (q (w 0x3aec30884308067 0x61c006803da16a 0xcc4bb80911172 0x2cc41c48700801b) (w 0x4001915f1b4e 0x42ee403383de 0xaec10f8adc809f 0xcc7b78ce11916)) (q (w 0x34024800316a2 0x24b47a78adc8067 0x2cb2028c897109a 0x4104386836b04f2) (w 0x27b426889651096 0x16e02880010d9e 0x1f9c5a285e91069 0x1e8423386e90f22))) (q (q (w 0x16c6f387a90f3e 0x254437a405b80a2 0x20f447288e7168a 0xc002805b110a) (w 0x77c15d903f0092 0xeec0f289af071a 0xcc00680490006 0x87c56e8c8a800b)) (q (w 0x12402dcce11ede 0x1600680050576 0x3e840d98ad11495 0x1b3c0198005011f) (w 0x1600680030002 0x2445668e9f135d 0xc0c3801315a2 0xc1948e088027)))))) (q (q (q (q (q (w 0x41b406985708067 0x48c5a289330f3e 0x40fc0398033149e 0x14024800316a2) (w 0x29e2019c00d0026 0xeec04f80bb065e 0x4c00280490006 0x48a039c033001a)) (q (w 0x45c06986d915ba 0x1240398013000a 0x4c002906d001a 0xcc0478073001a) (w 0x3400180010d9e 0x13c6f18a4a800b 0x3072019c0010d9e 0xeac2da8b4506b2))) (q (q (w 0x40fc5278ce10576 0x39c01980130092 0x141998001007e 0x292a019c003001a) (w 0xc3678b511f42 0x12d4052404f8002 0x124019809f020e 0x4c000803f009e)) (q (w 0xcc7af8005001a 0x4002803f009e 0x24c0ec4005801a 0x238c13489c70202) (w 0x4001820b1dc6 0x19b454f8e12801b 0x4e000850f06fe 0x27cc11b838315b1)))) (q (q (q (w 0x21b2009c1e50026 0x247c1b88139012e 0x27b426880671096 0x3d8a019ca4f1902) (w 0xe8423e805117ae 0xbac45c83591812 0x6ac0e540518002 0x269c60684ef0252)) (q (w 0x2a0405f899b0cde 0x7940068a23203a 0x4c619829103de 0x1ce0018001000a) (w 0x14423e8d391109 0x1e143c880731812 0x15c43d4879f0ec6 0xbac45c800d0066))) (q (q (w 0x140008013149e 0x4c06389f28027 0x16a009c00503ca 0x29ba019c005001a) (w 0x4c01940518396 0x16e1be84f88027 0x23e0008013000a 0x23c52583811aa1)) (q (w 0x1400086cf03ca 0x257c225408f8026 0x8342df8dd10bbe 0x300c5c383db012a) (w 0x436781eb06fa 0xe047c58b86812f 0x1b3c04fca4b046e 0x221204bc0970002))))) (q (q (q (q (w 0x41ac04588b304d6 0x33744bb8ecd184e 0x4c04780970406 0x4e0028001001a) (w 0x9a4045c09100a1 0x1aac00480df0b5a 0x19a4196802f0b16 0x1b3c551850f0036)) (q (w 0x4c000803f000a 0x13cc1b6402f8006 0x23e000803f055e 0xd4409883590b4d) (w 0x313417b86431ac2 0x445c86cf0d5e 0x22c5494097846e 0xd4471d8159017e))) (q (q (w 0x2bec3218d611cda 0x1ea43b190d905ee 0x16b404b84c90ae2 0x3e2c17588b91cce) (w 0xfc3678a4b046e 0xbc0478a4f0002 0x22e00280130006 0x42c07584b10945)) (q (w 0x892047c0010006 0x25e00086cf092e 0x23c53686a5023d 0x25c08581cb008a) (w 0xfc3678a4b046e 0x23e00280030002 0x308404780911f39 0x292c11b8f8b0116)))) (q (q (q (w 0x1403686cf005e 0x4009803f0006 0x1a42c5801a805f 0x27c00080031546) (w 0xfc3678005005e 0x143a009c0010026 0x33200dc0010b1a 0x292c11b90eb0002)) (q (w 0x6c000802f8d9e 0x18b436088a280db 0x265c40a8649134e 0x1b3c76680d50536) (w 0xad47af80011482 0x6c0368a410b1a 0x4c00280010d9e 0x1b603680048117))) (q (q (w 0x4c000808b007e 0x4c00d802e8117 0x352017c001000a 0x140178a411d9a) (w 0xa6c61388a2811f 0xfc2c6808f0012 0x6c00086cf005e 0x2600280130116)) (q (w 0x436780171495 0x1cc06c88f48027 0x23bc30888f101a2 0x21b4499875b116a) (w 0x140068887107e 0x5e00488b911ae 0x43644f880e71d79 0x1400688b5046e))))))))) (q (q (q (q (q (q (q (q (w 0x9d4400402f8012 0x27c466e88f1074a 0x27cc01f820303ca 0x24cc3ad8017005e) (w 0x22d441f88b910da 0x4006888711ae 0x16a006c009000a 0x5e00680050002)) (q (w 0x39e47eb82371f15 0x2400280170026 0x79475e400d801a 0x245d78009001a) (w 0xc1ba915e8013 0xca006c009000a 0x34525803f03ca 0x240008f430d9e))) (q (q (w 0x3ccc027400d800a 0x3415d40038006 0xe00280090006 0x3b34455858d1145) (w 0x2904036801b007e 0x11c00086cf0006 0x342a000c0050012 0x159c000400387a2)) (q (w 0x1611590ca8003 0x2422000c5650001 0x446d40099f86 0x4e0008bba801b) (w 0x22544968361152d 0x438b40179186 0x64c271881e8037 0xbe00088b31972)))) (q (q (q (w 0x6ba019c36107d5 0x3eb4224402f805e 0x1c3c203845313ba 0x5144b991511616) (w 0x1b4201fc0010906 0x138c753404f8002 0xfc428688ea80b7 0x3fc456889f210e)) (q (w 0x1c3c02d881880db 0x11e426481110446 0x120c07f806d08d2 0x2264456887f1fee) (w 0x185a02dc0010026 0x247c4b3827f01fe 0x51447a88c3112a 0xc04761406d8906))) (q (q (w 0x1ce4f684d104fe 0x22e0008e23089d 0x432c7bc835d230d 0x20c3b1822b01c6) (w 0x11b463e87f90f52 0xfc040808b08a6 0x222442780f901fa 0x1cc0879033110e)) (q (w 0x43a047c483028a 0x220445a809789a2 0x692036c06d011e 0x11a423c84c9021e) (w 0x16e009805b00da 0x206441b84e30211 0x120c7d180ff136a 0x22b443f88af0caa))))) (q (q (q (q (w 0x4009805b1132 0x1d54373896480db 0x5e0a28895002e 0x225c13f83011ef5) (w 0x120c0a2808f03ba 0x22040cf88c4811f 0x4c0368017011e 0x109c43c405b80b6)) (q (w 0x134456e406d8002 0x402d8716811f 0x40fc050822c80b7 0x23dc0728896813f) (w 0x19e496890d00ce 0x110404f84e31061 0x225c499830101fe 0x226000892d0112))) (q (q (w 0x1fac4a18aff0d25 0xd8431685f30d72 0xfa41db409f8caa 0x235c6408fdd18fa) (w 0x296472830110ba 0x11a42718441103d 0x3d841d2835d014a 0x273c4d1875b0faa)) (q (w 0x168c0868b6d0e7e 0x22cc47283010c32 0x2274009888504fe 0x438b800100b6) (w 0x16c2f0852c80b7 0x101c6e340a58002 0x3fbc0518795227a 0xbc0c383cb050e)))) (q (q (q (w 0x294089852d08da 0x2ee000805b0336 0xaac051836103e1 0x2f60cd82871fde) (w 0x198440c851b22dd 0x2ec05e81bf0b02 0x11b401781870326 0x16c05281130a5a)) (q (w 0xf4489640bb8002 0x101c22684490102 0x22644618795227a 0xbc24180bb05ca) (w 0x44c07f852d08da 0xbe000805b014a 0x16e0488c1f0355 0x16a017c02f0035))) (q (q (w 0x401c32d405b88da 0x296009802f1122 0x22b47fb8623113d 0x197449c40bba10e) (w 0x7543e6846712e6 0x3dea05ec27f0db6 0xd741ad80bd05fa 0x5142d182750bfe)) (q (w 0x3d0411340bd84fe 0x23d4241810f155e 0x168c063c89504fe 0x4c05280bb0c22) (w 0x147c3c88cea819b 0x1e7c042808301f2 0x31f401f90330166 0x18cc427845b13da)))))) (q (q (q (q (q (w 0x5142d1830113e2 0x200c40040b38176 0x385444340d18ff2 0x268c49c807301fe) (w 0xe943ad87611266 0x51405980d104ea 0x3a485440b38176 0x31740768461106a)) (q (w 0x27b424190330116 0xc0466489f1034a 0x221a068c14505ee 0x344039810f0c46) (w 0x51406680b30122 0x4c05286110176 0x235c401888480e7 0xbc03988e511c2))) (q (q (w 0x184405e40738026 0x225445688771212 0x20941288f7a8167 0x9fc35980b3101a) (w 0x22b444a8017028a 0x8c26a809a802f 0x34e40a1813f098e 0x120c5a280ff1d6a)) (q (w 0x1d6c49989cf0f0a 0x214c2d18275074a 0x146c0dc81688137 0x3fc2088c97207e) (w 0x113c20383d10906 0x1fec23580911b92 0x5c43f8ff70136 0x40098073014a)))) (q (q (q (w 0x14ac07c8b048137 0x1e440268939227a 0x20c3ad875d1266 0xd7c39581a3010a) (w 0x213c0b68275106a 0x51400b83010c66 0x14ac58240b38c22 0x3e43c8804d227a)) (q (w 0x214041875b0eba 0xd7c3958be7045a 0x5b43fc883504ea 0x2cc89a8145109e) (w 0x225a026c1450c22 0x10440ee8dcf104a 0x25ec1e884830116 0x514026846b0122))) (q (q (w 0x4c05280170136 0x39fa00bc00100e6 0xe943ad89cf1f8e 0x13644288e104ea) (w 0x6e447389cb103d 0xf4408691851986 0x1ffc048897b1f8e 0x23944428301009a)) (q (w 0x4c0398017113a 0x25da00bc001005e 0x372c228404d8bc2 0x1cfc203878b0122) (w 0x3fc3ca8e7f0a0a 0x120c026811313e2 0x3fbc0d789770146 0x400b819b050e))))) (q (q (q (q (w 0x26e017816a80e7 0x2963fd81bf1031 0x1d4c73f8a5b0f81 0x9fc0c3836f0d0a) (w 0xf5c0ae40b38226 0x244045844f0992 0x2940a280b308d6 0x26c08980ff0fea)) (q (w 0x6340cb81870906 0x403980170326 0x441c0df881e8137 0x5c0c980730136) (w 0x1c34348811a802f 0x9fc08789651ef6 0xbc00b805e80e7 0x1b8c1fe40178036))) (q (q (w 0x1b9c07b8414805f 0x15c17c87550db6 0xc2204dc27104da 0x413240a58352) (w 0x267438a88968167 0x3fc8c240bb89a2 0x442068c8f7019b 0x33442640d981fe)) (q (w 0x20e2066c8351ec6 0x13dc2a2898d013a 0x3e3c44f40df8ad2 0x21ac05240e5915a) (w 0x30341e740a591fa 0x52c7f9848d134e 0x3e2c3ce40e78002 0x152c18b823f01ce)))) (q (q (q (w 0x1e2074c895000e 0x273c03880e317f2 0xe8c2ff875b0282 0x17dc01740e384fe) (w 0x1ea42b986bd083e 0x6ac406402f8fde 0x15c2075c24104da 0x27743cf8435005e)) (q (w 0x1054387893308ce 0x3ac37186db04ee 0x247c43b89090c32 0xbf4496836101fe) (w 0x38a075c89505f2 0xbf407585ff027a 0x24b41b0889510ee 0x212c074892d230a))) (q (q (w 0x225413f80ff00ee 0x4c2d188ad11ea 0xd6454640e9802e 0x1f7c7b080e50d2e) (w 0x364130875f0f46 0x1c18b823f01fe 0x445421a40e5a10e 0x268c1d280ff1d6a)) (q (w 0x1f747b387630e82 0x324434b87d90fbe 0x3fdc07288af0caa 0x214c44f908710fe) (w 0x3a400b80131142 0x39c7c5885081cb 0xd7c5038835047e 0x3ae2a5800706b2))))))) (q (q (q (q (q (q (w 0x3f7c1e784bf03e5 0x18b431786030b96 0x31f428d84531b82 0x21a080c0071f1e) (w 0xd1c07e8053000a 0x119c37490172206 0x4dc08087a90ec6 0x214405580e7106a)) (q (w 0xc044278889000e 0xc040d280eb0e6a 0x3a400980e513e2 0x57a002c0170a96) (w 0x23bc44784d101fe 0x1dd431a8c5880a7 0x10740da82130472 0x1a647c78c7d07d2))) (q (q (w 0x1d343c289431346 0x1d6c3af87610cae 0x222407583a113a2 0x134435984f70b46) (w 0x3e3c16f8c7c81d7 0x3646a187a30102 0x3ac080c27f01fe 0x49a075c00109a2)) (q (w 0x39c7f9875b1182 0x20fc09889cf0a9e 0x9fc8998ec316da 0x140758001110e) (w 0x5c00980e50a96 0xf94070400581d2 0x31f457b8b670f46 0x195430c809f08a6)))) (q (q (q (w 0x40f402240e189a2 0x4a40d8809f08ca 0x37407080ed0256 0x69400385a310a2) (w 0x196441a83610176 0xc0439a84d1112e 0x39417b8cc913e2 0x1407480170026)) (q (w 0xac40808896808b 0x221a070c00109a2 0x1402280e101a2 0x1600980e901ca) (w 0x14c30880410ee5 0x7b439a906b0602 0x1c009800519c2 0x2443964005802e))) (q (q (w 0x25dc236804d008b 0x66c75d8001000a 0xe6a002c005216a 0x2a5c7c783671db2) (w 0x24cc1f0874f0f3e 0x405c5918b090e1a 0x3fc26881372266 0x3462a580e6809b)) (q (w 0x5dc3cf807106c5 0x18b2038c27f0ae2 0x97428982a70872 0x1ff403e848d082a) (w 0x5d41ef81b1079e 0x1c428d830902f2 0xd641b48ed90db6 0x52c07f84d1000e))))) (q (q (q (q (w 0x37418382fb060a 0x215c45b804d1072 0xfa468f40718002 0x34e42628141003e) (w 0x1a4c5a28c6518fa 0x1c343d087870a66 0x9fc4a6899d0fae 0x37632a80ff09a2)) (q (w 0x144c1e880810a75 0x117c2a682e9089a 0x38600083c9081e 0x52c070807104a1) (w 0x22dc461804d1072 0x37404c888110ae 0x20e406888c50caa 0x1cd442c84d1009a))) (q (q (w 0x1c01b888104fe 0x226445b8857002e 0x1445a88bd1186 0xdc068805a809b) (w 0x25dc2368edd2132 0x1c02681871fe2 0x400288b5002e 0x1c5c00288bd1f12)) (q (w 0x2dc7c740058002 0x303a01bc0ff09a2 0x150c1e5895d1302 0x1f7c581404d8002) (w 0x16e456881904c2 0x1c675f896b1a85 0x94407f805b04fe 0x13245458905047e)))) (q (q (q (w 0x11a42a58cb3034a 0x4c0028017000e 0x2660f6805b8002 0x6e43ad91a70aa1) (w 0x32c7b789cf0c22 0xc0439a91331cfe 0x26467080ff20d6 0x5c003804d00b6)) (q (w 0x2b02026c0050026 0x1c5a02dc0010122 0x2ba026c001009a 0x1f7c38788190dfe) (w 0x1a5c06c80ff09c6 0x324432a80a106e2 0x214c4568ff7115e 0x2aa40d284c909ee))) (q (q (w 0x5c0268dad1456 0x2660008013000a 0x3fc16a89d30741 0x2c8a05bc251015f) (w 0x112406683d1026e 0x28405b8905081e 0x26413f84c908d2 0x36b45158aa9034a)) (q (w 0x4c0028017009a 0x459441840b78002 0xb548c289cf125a 0x2dc271825101fe) (w 0x13240d2809904fe 0x11a46d68a2b1552 0x4c0268005002e 0x4c67040998002)))))) (q (q (q (q (q (w 0x2640f640b78132 0x401c1809068819b 0x3448c283f881a3 0x26405b80ff019a) (w 0x13600d804d0026 0x241412880ff00e1 0x11a42a58cb30992 0x134440889904fe)) (q (w 0x400b80050026 0x1c602688bd1f12 0x94427a80031d7d 0x138c07083cf0992) (w 0x3fc0fa8dad1552 0x20e40a58f890002 0x216407f80df013a 0x9fc03888c50e6a))) (q (q (w 0x226400b8007000a 0x13444088bd1186 0xdba001c01b0026 0x40c3807f02d2) (w 0x1c645c8545009b 0xe00b80050006 0xc7dc40059d36 0x400187b5002f)) (q (w 0x2660018baf19ae 0xc00b809720e1 0xc5d780050132 0x2de00087b48133) (w 0x14e66b830100a5 0x1d3c3e38f1d0691 0x1a5426d821c819b 0x1d743eb83a50d2e)))) (q (q (q (w 0x153c3658653019a 0xd641ad835d1462 0x219c180827f07d6 0x13446ed40cd8c2a) (w 0x3fcc2a7847d01fe 0x185406681311492 0x2dc66b830100a6 0x26400b86190006)) (q (w 0xc5d78001000a 0x266000858880a7 0x41d400180531ebd 0x253405240538006) (w 0x50409e83ed01f6 0xac48c289ab0eba 0xc0481c80330866 0x195405b8cd704fe))) (q (q (w 0x3a6c0298361002e 0xce0018baf0006 0x442184e3104d 0x11f43914053a146) (w 0x4c40a284c320e2 0x2f1c57180f30f0a 0x2aa4264846922ca 0x241484f80a58f26)) (q (w 0x1e4c2348aa91436 0x5c01980031d36 0xc7af800320ea 0x3460b983a0819b) (w 0x2d0404f40dd8be6 0x4271409f8002 0x204881905c81bf 0x16441fa844f0a8a))))) (q (q (q (q (w 0x1fbc23390af0442 0x27c28d862f0eae 0x5c74d836108d2 0x406680330006) (w 0x2d5200bc0031ebe 0x60200bc0170006 0x1efc3b440338dce 0x42348d290002)) (q (w 0x16642cb86b8813f 0x13441808258819b 0x2ebc8388cd7016a 0xc00b8005001a) (w 0x2cf42098e5c81cb 0x2aa464f8a1b0b02 0xc072879308d2 0x184c51840e58002))) (q (q (w 0x200c0d040e792d2 0x5c7dc906d01a6 0x140a280030246 0x194c28e84e881a7) (w 0x39c4a186cb0e3a 0x2d14116870f06b2 0xc04069879301fe 0x39408b8123028a)) (q (w 0x5c0028fb9001a 0x40d403340d38006 0x222033c00d11ce 0x249c0068067142e) (w 0x5c06989190c26 0x4c432f40678006 0x11f4329858e8113 0x16ac6ed8697053a)))) (q (q (q (w 0x146c82e87df12aa 0x134401b878104c2 0x2dc66b8301016a 0x241402940378002) (w 0xc0477d80a50f02 0x345d78cd71966 0x1c6b9823f006e 0x19c00180051f72)) (q (w 0x41d40018f5f002e 0x1c5466b400d8006 0x41c45d78521016e 0x341b080031f72) (w 0x1f146144037800a 0x1d6c43a8347019a 0xc2c055874f0fce 0x1c34499830f0602))) (q (q (w 0x2544b98b890eda 0x27c0a280810126 0x5c01b8fb920e2 0x1400683610d66) (w 0x3fc8d040538006 0xdc24c81230602 0xc029811720ca 0xde0068005002e)) (q (w 0x134405a80890459 0x2dc66b90390602 0xd840018fb9175e 0x401b8005001a) (w 0x2e0c0628cd680a7 0x1c04080950eda 0x14c2c68fb9013e 0xd8435980170006)))))))) (q (q (q (w 0x3d7c01b8005001a 0x160018b550006 0x29c0468cbd0131 0x25dc836846d0122) (w 0x66c0c380032042 0x6fc763400d800a 0x11ac7f440178c4e 0x40c3836f1056)) (q (w 0x40df852c806f 0x14c0df913e80a7 0x3400b8613006e 0x3600281930006) (w 0x3fa405391991169 0x14b4236809104d2 0x61c00688c32126 0x160008003000a))) (q (q (w 0x2e9a006c671079d 0x9cc1d240178002 0x465d403785fa 0x194c06e898e80a7) (w 0x3f145ab836105ee 0x21aa033c1a5112e 0x441640898c22 0x8540e78026811b)) (w 0x24e0dd8990804f 0x2b444e18b3f135d 0x99837a 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,223),(1,136354945564858),(2,16644571322),(3,1794187),(4,206724829847640),(5,98967590600839),(6,1139547611365736648),(7,98967590600843),(8,98967590600851),(9,1892535),(11,2040039),(12,4564081958898269513283227036680217),(13,1892466),(16,8486502173637977514081),(19,3763392517657193431046),(20,9335047882586253582369),(21,135255434215559),(23,4817131121846527992575238000332175615153422368),(25,235847391854606),(26,8892371097101677158542),(27,11806425149669825126432),(28,460568704982114940791346692118),(29,68312389427989571186147442),(30,131956429291553),(31,34760196392146836987838478),(32,131956093378672),(33,131956496031856),(34,1085489569947107473),(35,16980123835),(36,1581239),(37,37782621648653506423570461),(38,1013430875323605025),(39,246),(40,37222278560234260659545035361985101958),(41,2039991),(43,6368961373795884011951493940174897),(44,1013431426153185422),(45,127008291586193),(46,4462657536922256616090412386558096),(47,16107700288),(49,623997044324473749823011897524),(51,5111783787106088913445938946031648),(52,102816485187731),(53,139104395567159),(54,121510666305734),(55,12952879201),(56,123709756538913),(57,36574249204339491106717722),(58,1035951072483303457),(59,3578961116714380795926),(60,1396179110363324454),(61,869294793908731932),(63,123709957578905),(67,1254459670602641915910),(68,925731),(69,7674485095843945398298),(70,2039922),(71,544988887333134365),(73,1013430325634900122),(75,36574249231378681325608992),(76,139101174177937),(77,1282437145255753758576651899352900768626778122),(78,4611951758295341178902),(79,9298276038363789926542),(80,1135012671697158205),(81,1008926175781453851),(84,1121520014421336178),(86,1139547611097399488),(87,2398346976349900914720),(88,8762624936448243253829228864675862),(89,132506654949577),(90,15436529687),(92,1400734389587148825),(93,5111617866868770056634002089410592),(94,172866049626291125017518934773247124818442218690052113),(96,1035931830359326888),(98,4464404832802530656270),(99,337597330791468873442490765024036116717600),(100,71947000857817277339220382600986361878),(101,72543850833281343355224119),(102,208915598712892),(104,37783211994006760236449824),(106,92918531571846),(107,556722723802846374630959407277680458219552),(108,15532703508846179000375),(109,1121520566727778418),(111,132506251927705),(112,72845861229009938168602656),(113,156546837759083145746289863506854186057746),(119,9298276038363923882136),(123,1751930493898776586),(129,4612203968122623287321),(135,4243161012901759082528),(137,12214255649),(138,8892366583054944518287),(140,1117016414861107254),(142,1013431976445870237),(145,131956831862838),(146,136351992594552),(163,15033966698),(167,5111707018196643172749319422083094),(171,74962293196215708749873334),(177,1139543211977146471),(178,136351992373368),(179,123709554950301),(183,1108007018663657586),(189,136904298733725),(190,1121523866068074662),(204,7114334241),(206,76171514222283411542409331),(210,14564114486),(211,4612122915974116999197),(214,4237620758467613838740568924691081802153418784),(225,9335065933273478987933),(228,71636972226331059042861204),(232,32040223802813787805122570),(234,4125806661722910743014263376384913609589063714),(235,91819019944070),(236,94018043199622),(237,98416089710726),(240,1042420474522751468967538647062),(241,74961702850859156133642392),(243,99515601338502),(246,16107651130),(249,9335137989766931775669),(250,1859699),(254,1324114368224616454),(259,1085491219953025224),(263,1035927981128999046),(269,247603725516224686323537100806),(271,1117024664016396377),(274,842266599142613106),(276,106112536551457),(278,2398346976348357214230),(282,123709823656089),(287,102266125508746),(291,139100637536349),(293,9664471073),(294,1139537714419048656),(298,9335156013512968044752),(321,143617366974359995321851920390),(328,102816485367922),(333,102816350888050),(336,819754100241612915),(339,86748618551282849632485398),(348,20463453957059604702082214708936295571396025851926),(349,15033966688),(353,66498631651092862805975184),(369,1085493967993757830),(371,156546506101203019642439398665832316026912),(385,15975398314778928021559),(390,34759975017691210471366678),(395,1139543211574140983),(398,1540284403572727833),(399,8892339555959957332059),(400,1121502422638067854),(433,1751932692922064902),(439,105563317993505),(445,132504104689824),(459,139104932905062),(477,12953297049),(483,4612231017209721708569),(485,139104395993248),(486,1139547609620979900),(487,14228750536),(506,74962293196215708750135464),(507,837753100084658209),(508,16913399932),(517,1558304301049856011),(522,117578587760863920963895313),(525,126035128862779262621941786),(530,999918977332396170),(537,36574286156377732552253472),(538,8276094731445308154166524625813526),(546,1108013067185963177),(563,3547423),(567,9335174030110903509197),(572,1139537714419007696),(581,120410819158130),(583,1121528813870399654),(584,120410684416114),(595,9187564043223227007144),(599,1400672816600842272),(605,65590940846900451891003414),(624,9335174032859279827128),(628,123709823844564),(630,136903761952921),(634,1112509519048122522),(641,1008901434487865377),(658,75264524637605818181222600),(662,1085489568873054241),(663,16107618327),(672,123709756645491),(682,42041886295828619415887038280378007704),(686,76170591286023999340290080),(689,123709756219537),(701,139104932995265),(703,123709756735648),(710,1884387),(732,252569994259103259348777099270),(754,309504657079788835163043348512),(768,931007081019835621766788350008),(770,1121528812595183789),(772,8855504620655008465011),(775,138554371571884),(783,594245979606776985056666976282),(802,135803847467122),(806,1139544860841803964),(807,1099002567986659442),(813,594277112176858300195111624736),(817,950361788171845811),(819,136905641074802),(823,134704470073458),(827,1135043461982658675),(828,1135043461982355571),(832,16712130674),(838,1117028512710443123),(851,12765709912188456771610),(856,292766964819116057),(858,76471457997162163891142791),(865,9298023790046486437952),(877,14315123789751604543522),(881,15089887040847405711394),(882,3449143),(883,3514655),(884,3547451),(885,37783175050993310500126742),(890,12987070844371908952093),(907,15503966322),(910,1139527816330846322),(911,436899197002948622),(912,3186983),(913,1139534415481421978),(918,1085489569947107470),(921,16175079584),(922,1892487),(923,139102919434355),(928,3547447),(934,3383611),(935,3416379),(945,3547457),(947,7120961158848318799898),(950,126453636219014),(951,58334913813285427608764438),(953,1080944184179867760),(955,1013430326775996573),(956,37783396492990289057120288),(957,9335174029560409325768),(959,139103322218696),(962,3383639),(964,34760196396652087828807702),(965,3514711),(968,3383643),(970,12802585385937366638647),(979,80273610948714),(984,138554640236731),(988,1085497817425354950),(990,9298244510967039312044),(995,3416435),(996,135805324181705),(1000,123709823656081),(1001,98968060395688),(1005,9334894774494520754291),(1011,3416445),(1016,3383667),(1018,85766269313052),(1025,4464621025926280831008),(1029,128108608602279),(1031,106394622747098993755029536),(1046,16711925874),(1056,15101231313),(1066,837749804301860922),(1069,126458535739597),(1078,1288079524898275357),(1081,136349911810081),(1082,11585118278275161350194),(1086,1085491219483164841),(1093,126456388042925),(1109,842271545871089778),(1116,12886179873),(1151,3357676757270472687638),(1153,136904298930380),(1154,123709622419609),(1155,9335169523761758765171),(1157,9187564043225643262066),(1166,136905372631244),(1169,52177188911502288994206700416757366843),(1176,139103053611165),(1177,3383583),(1180,1288079525166710806),(1182,122059549655185),(1185,3449209),(1186,8191340771957957787802),(1191,1035947773545725979),(1195,5111783788616877406275515687633011),(1202,1288079525166899232),(1211,123158188392481),(1212,76472749431394504344289394),(1215,139103321989273),(1223,136905372827879),(1224,1013430323420307610),(1229,1098981675721973874),(1230,309521584070576447957808676896),(1232,1139513522008596634),(1233,3514721),(1235,16174973137),(1238,707150362641645626),(1239,12081004712),(1241,2580767),(1242,4612208486017445404701),(1245,106115557187752),(1248,1121520017105748125),(1249,139101174341792),(1250,139102919434394),(1254,9113705002738891890841),(1255,3383607),(1258,1139547610090455154),(1259,2810167),(1262,3449175),(1266,2547999),(1267,100065961238662),(1270,1117015865104736310),(1275,98967590625448),(1278,136904701657257),(1284,2015457),(1286,3416411),(1290,1558308699163549722),(1293,139104395854029),(1295,123708011520153),(1297,846779545558401138),(1298,9335169526510873321587),(1301,123709890977992),(1310,1008926173768187931),(1311,76473708756653131980701811),(1312,1532043),(1319,1135030266030686301),(1320,1040453573673074823),(1328,37783396492999085485940824),(1336,544992733207773209),(1345,1589837195895308344),(1346,9529810983),(1355,11585073225236054728730),(1358,1085489569477017735),(1364,132506252443864),(1369,105563586428961),(1374,9335137985368885264541),(1375,1085495068377948360),(1377,76171514199764863985188979),(1379,1693419988129873945),(1382,12953493664),(1384,106114214789273),(1386,6936818044912748806259),(1390,436899197540032541),(1396,37781330205426611501801486),(1399,2066283061724913516558),(1401,135805324288142),(1402,136905372786896),(1414,1288061931168702486),(1415,123617277192009961460531234),(1416,85772108693537),(1418,1139547610090717298),(1419,29319845736440270149648410),(1424,396361849333006350),(1428,869298643206906003),(1436,106114483224733),(1442,157233854021658),(1445,4464630029824785858585),(1448,106115020071065),(1450,15436611648),(1451,1121530463808970968),(1454,139104932995288),(1459,36574286156395326617550880),(1461,8191340772507713495179),(1462,170428060852274),(1463,73752592536779443454320793),(1468,981868291314892833),(1469,1085489570618409158),(1470,869297544366366874),(1475,846779544820039794),(1481,1013431975707648145),(1490,37783396492986989851140125),(1491,16711999710),(1493,9335174030110500823154),(1494,9113727521837480018120),(1495,15436873824),(1496,9335052420825128337562),(1498,1139544860908806301),(1500,11409776786),(1525,111838699131638170830815282),(1526,132506990485703),(1535,6899902032168378056819),(1536,3579082725447983906838),(1539,83571004751961),(1547,5050916748228279694518374927663136),(1549,1139544862318362829),(1552,136904701657289),(1554,11806479192865622130720),(1555,1139513520599122034),(1556,11806479192865622065184),(1566,16175136849),(1576,8486502192885001748684),(1578,123709823844512),(1579,7084391982655930638369),(1582,29319808829438023770046493),(1586,157233854021646),(1591,136905372598473),(1596,1112516116586635318),(1597,238055407747094),(1598,1585333595798110240),(1600,1117015867520663641),(1602,1108013067185471623),(1603,4243192539750364233750),(1604,1121523315305160857),(1605,16107913306),(1606,1540294300586934294),(1615,122060422193353),(1635,846779546565034118),(1639,114859759342597481028821024),(1642,102816485294234),(1643,15436529718),(1646,1360017),(1648,16107618358),(1649,135805324288170),(1652,15503335559),(1656,1112517215025447111),(1660,15503540393),(1662,544755278406032920444406988938),(1668,41377211416037469320923458104017076246),(1674,80273879416966),(1680,11437499272096421175334),(1689,128108541304966),(1697,252231819058216974),(1699,12685099174),(1705,102815814008966),(1706,12617998506),(1711,138554640236716),(1732,1139544862250991788),(1734,1112516666813104294),(1739,4464634536726974890016),(1741,1237127),(1746,138555177181353),(1748,12483764393),(1750,132506655137993),(1754,136905372598441),(1759,1085493969134764232),(1766,4243165518151660650518),(1768,1117024664621293736),(1771,136354475475033),(1772,138554371571901),(1779,12987070831177367224352),(1786,120409074057355),(1802,1585329197751664657),(1810,34760196392146835175874586),(1813,1121531562716274869),(1823,1085482419967197336),(1839,120410617757850),(1841,12953518113),(1844,37783396492986988106031126),(1853,16175136993),(1854,120409073991835),(1855,11437499272096421175318),(1858,1139513522210095258),(1859,810742502202212376),(1860,98967590600810),(1863,103366643785875),(1869,15436562490),(1877,12215058455),(1880,1035926881885814886),(1883,1441187618913443865),(1886,16107962464),(1892,34759864256161974921388057),(1894,1384583),(1904,1360007),(1905,1499271),(1906,9187564042676491477209),(1908,1121530463808970936),(1917,126458938482893),(1919,136905372786913),(1924,12953493683),(1925,981870486713802769),(1932,1049465169229701263),(1937,139102986346675),(1938,1013430877135978650),(1953,12953542829),(1967,1966310),(1968,11806461178467179749408),(1975,16107405340),(1985,1121528813870096557),(1989,15503540359),(1996,37783175050993312446283798),(2009,37222846517228019213326997614924824720),(2012,16644882552),(2018,1121528813870317752),(2020,119857237680263),(2023,981886985562406939),(2027,8264983604474263158880),(2034,138554640236733),(2035,1135026959979126877),(2036,1085491220154286240),(2040,123158188490785),(2042,1085495066498539680),(2045,837755299107913761),(2066,1117012566838542363),(2070,1035951069798907993),(2078,138554640228521),(2079,119859250954267),(2081,10552519480646496944150),(2094,15436316700),(2099,842273747645841542),(2101,16644964472),(2104,15436824666),(2106,16913318012),(2114,1117024664016519257),(2115,1117015865373171770),(2128,684613670927802423),(2131,12282314921),(2135,132505111314598),(2141,105563586494497),(2145,12953550881),(2146,3025581310302207918102),(2152,102814874558598),(2160,1085493969134469290),(2161,85771571511329),(2165,126456052400296),(2177,1288061931168702478),(2203,170979964272662),(2205,1932107468168167494),(2210,132506655146153),(2220,16980074669),(2223,106115490029721),(2227,1117024664621293710),(2231,4464630030378501365815),(2238,1080983769819512859),(2242,309519768837001462063827255318),(2250,1558308699096301627)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2452350 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x39fc09e802705b1 0x14dc600402784fe 0x29e0e0857e814b 0x60c881807b1d55) (w 0x202c857407b8092 0x1e7c2ba84530c5e 0x27b4670807b1266 0x1ee00085690092)) (q (w 0x31f42e182f71505 0x94c229862b0756 0x99c396823f04ae 0x204000804919c2) (w 0x12444a89ed00f6 0x16e203dc569000e 0x12041f08023083a 0x2426285750ae2))) (q (q (w 0x351c1d540099642 0xbdc372807903ee 0x9fc6328d430e1e 0x19e45b740b780f6) (w 0x7bc2648dd70a36 0x15cc2468bb11096 0x8fc1298c7d0aea 0x269c4d18131026e)) (q (w 0x1cfc3b7826708a6 0x7dc02080790e5a 0x184439a82691a2a 0x15a4003804900de) (w 0x2dc040800101fe 0x36b4103406f80f6 0x12444381a519c2 0x2de850891e80f7)))) (q (q (q (w 0x1cd40658469215d 0x15044e680b70c22 0x34e0fa80070b82 0x2aa405b86110195) (w 0x131451584c9046a 0x34c1e883db07ae 0x1b944ee807903ee 0x1c6328d430e1e)) (q (w 0xaec03d827f01fe 0x24c7b740dd80de 0x13141e8844f08d2 0x7dc03c873f0f16) (w 0x2d14586813104d2 0x20415d807b01fe 0xf4406940938002 0x1e473f84c503ee))) (q (q (w 0x24c38786e513ba 0x1bc15d807b01fe 0x1364408409381ba 0x1cfc3738b0d1096) (w 0x6ec13481f700f2 0x24c26480a70afe 0x3fc15d80dd0102 0x1be00d806f00f6)) (q (w 0x170c16c86350d25 0x114c857862f03ee 0x250c372879f18fa 0x3194590870f1266) (w 0x2d9a03dc4d101fe 0x18ac45785c30caa 0x8fc12b8453062e 0x2041348267006a))))) (q (q (q (q (w 0x21fc00384d100f6 0xd600081ed0092 0x170c0fb8a711031 0x1ccc73d90af0382) (w 0x7b401a889f08d2 0x22b400d804910fe 0x854004403580de 0x1b944ee879f00f2)) (q (w 0x2bbc38789331286 0x2613f80ff18ca 0x21c39f89a31c29 0x1be09e8141004e) (w 0x7400f913705b1 0x18d44a18ac6803b 0x31945908aef0e1e 0x338200fc30701fe))) (q (q (w 0x25c492407b8092 0x1bc5a2408791c2 0x20400e885d054e 0x9fc07f8009021e) (w 0x1344063401d8002 0x21c308801d1902 0x168c2b4804900f6 0x2984457401d806a)) (q (w 0x6c00e81ec80df 0x270c1c7805c803b 0x6cc4d3845f08da 0x148441a808b112e) (w 0x2c5c62e80810a36 0xe4241803f1d56 0x21fc4f688851f9e 0xae201cc5690092)))) (q (q (q (w 0x13441dd881f060e 0x1dbc812903f028a 0xe407f85690092 0x1cb201fc035003a) (w 0x2043cf857508a6 0x120c6468b210f0a 0x3fc01f889d210e 0x15a401a80490072)) (q (w 0x438b8001003a 0x2e944bf8896803b 0x6441a8483102e 0x225444388850232) (w 0x66024839d10fe 0x7b4835814500e5 0x1d0405840399916 0x207c26c83071cfe))) (q (q (w 0x239c04e883d00fe 0xfe00080ff04fe 0xd400e80390031 0x6ec1e5803e8073) (w 0x409481f80a3028a 0x7400c80ff0ede 0x2d2a00cc039006a 0x7040dd8819207e)) (q (w 0x22b444e889f0e66 0x7401a80390032 0x45d380010e2e 0x7627084e88033) (w 0x24430880411a29 0xaec39a82290332 0x264201ac019000e 0x158c41440398296)))))) (q (q (q (q (q (w 0xe47b790e30312 0x1cd406586110f4e 0x1c0248113030e 0x321a01ac019006a) (w 0x87c3ca85050bd6 0x41ac0a284830332 0x9fc07f8c8b0576 0x26ba01cc0490226)) (q (w 0x61c59c8b5115a2 0x8a404c806e807f 0x421c454889f07ee 0x6401c88ad113a) (w 0x140c4d74039806a 0x398c19983310656 0xe600c839d0072 0x2443e8846b00b1))) (q (q (w 0x1fc0c58f6e80b3 0x1760008b790ffe 0x742037c00100fd 0x85415682450bda) (w 0x2a5c1a4919500aa 0x1ba450681851cfe 0x1e1c2c984670e82 0x12ec6468c870f1a)) (q (w 0x44c13f80ff0992 0x61c08e4055828a 0x45bc43940738002 0x15462a80730a36) (w 0x1ee0248113030e 0x62c40c807f106d 0x1fe00087fb0322 0x1fc01a807b00b9)))) (q (q (q (w 0x6401c818700b2 0x1ffc0bd8f0a80bb 0x2c44199895680f7 0x15462a80730052) (w 0x1fc02e868300f6 0x61c01a803900b2 0x212a014c0190092 0x3e0c1c585c30c02)) (q (w 0x33e44d7806b1fea 0x2a5c1a18137045e 0xc0c39d87df0e9e 0x2b3417b83591cfe) (w 0x61c13f8e63075e 0x64024811301fe 0xfc1fb40358052 0x6401a889f1ff6))) (q (q (w 0x640c38732806b 0x23ba00cc0350052 0x6438b40298332 0xd67af80198002) (w 0xcc419585031d0d 0xe6731839d0666 0x2541d58b290ed9 0x2415382f71b4a)) (q (w 0x3c413f8c6515de 0xfe00083bb104e 0x21439680b9004d 0x407881410102) (w 0x242bd803e804f 0x1c413902d004e 0x417483888050776 0x51c09b81450c2a))))) (q (q (q (q (w 0x1d9c00c8049006a 0x2600c804919ae 0x3bc317846512f1 0xeec41680e102ae) (w 0x4dc0a2905d20e2 0xd400c80490262 0x203a013c0010012 0x20b40008157187a)) (q (w 0x3fc0bf89330f3e 0x6402480270c2a 0x40048035028e 0x2600c804919ae) (w 0x9e000846d0089 0xaec01a80490012 0x2b346d480c08013 0x640248e63075e))) (q (q (w 0x6474d8009030e 0x39ec78c872c8013 0x11a400c8049215e 0x2601a80010012) (w 0x2c5200cc7350ee5 0x15f201ac9d50cc6 0x4224403f8002 0x126000844e808b)) (q (w 0x144a02ac0010b01 0x4228405d8002 0x1ee000893c80e7 0x248a03fc0011725) (w 0x464f40858002 0x22e0008a9c810f 0x2daa049c0011289 0x452840978002)))) (q (q (q (w 0x28e00081e28133 0x2dea010c0010041 0x462840a78002 0x2e600084248163) (w 0x3fa2060c00107e9 0x429640c78002 0x600081c281a7 0x3762348c6f0a49)) (q (w 0x1ab2072c7df0d2d 0x22e2006c5cf001a 0x42ea000c1870002 0x13ac481836f00fe) (w 0x270402640018002 0x1ca03fc8b9030e 0x13fc04083d1080e 0x1e143c88183098e))) (q (q (w 0x1ce3d4879f08ce 0x39e45a86eb1165 0x3a64b289b310e9 0x6b2073c0ff01cd) (w 0x1d344d1875b0fca 0x9c4bb40eb8eaa 0xbfc07a918481db 0x27607f809c81df)) (q (w 0x752078c9d705ad 0x343574037806e 0x129a006c68309da 0x13b47e28c89065a) (w 0x406004805e81e7 0x1dea03dc40700f5 0x200c47741058e6e 0x2400141078c22))))))) (q (q (q (q (q (q (w 0x1d6c01b40039ebe 0x273c1ad835d0f8e 0x9fc5b680af0e76 0x23fc03d8806806f) (w 0x1cdc6458483017a 0xc297868f0d66 0xb347af810103da 0x1ee308886b11fa)) (q (w 0x1ec17f800d1051 0x23f4435803705ee 0x1a3c35985a30c22 0x3d7c08081ed0006) (w 0x322c8be861e801b 0x1dc7b78931020a 0x3084297800d11e2 0x7b413f800303ea))) (q (q (w 0xde1668f5f0202 0x1ee17f80f50619 0x43c17b84c90039 0x1dfc0038c8b0cb6) (w 0xac610800d0196 0x7b400181f50d06 0x3af2006c0371ebe 0x24002819b0002)) (q (w 0x1572006c101001a 0x1e343d480e3086a 0x1e9c06480d70156 0x22430888fd11de) (w 0xd8405782fd05f2 0x10400c401d84fe 0x1bc4144019800e 0x64308801d006f)))) (q (q (q (w 0x3a47b78c8b000e 0xac081852f013a 0x7d416680050d06 0x341fc8f5f0b46) (w 0x2402f81ed04fe 0xf403f8004801b 0x12006c00d0012 0x6c7af40198012)) (q (w 0xbdc774400d801a 0x129c0fb86731a42 0x1ac0fa89fd02fa 0x9fc5b6401d8b92) (w 0x15c417385748113 0x3a6c044873f1346 0x2d74264886b11fa 0x641cb8615011a))) (q (q (w 0x43c46f4089801a 0xbfc41484ed0e6e 0x2d74264808d0112 0xe5c5d78e9b0c2a) (w 0x64006800916aa 0x3d4078831c8113 0x207a046c89f1032 0x74764873f2276)) (q (w 0xbdc196864d011a 0x2d5c77484c907e6 0xf4425386731c56 0x5f42db844503ee) (w 0x1724341806b03ea 0x6c00ec00d0032 0x1ec41440898112 0x132477284eb20e2))))) (q (q (q (q (w 0xe5c74d861502c6 0x64006800916aa 0x3c8c01a407b8112 0x163403d8bab13aa) (w 0x22400c800d059a 0x240c0798554806b 0xd434185c908de 0x1ac16680090112)) (q (w 0xe5a01ac019001a 0xd400c80290c2a 0x1ac004800080d7 0x72000c019006a) (w 0x401a81870796 0x2afc60d401d801a 0x7400d40358786 0x369487540018002))) (q (q (w 0xb3405a9184803b 0x245aa800120ea 0x273c03c406b9d36 0xca03dcc290eb6) (w 0x26c3aa81410106 0x204542403380ae 0x24cc3a681830686 0x30a403d875b05a2)) (q (w 0x23f443588070066 0x1312019c27f06c2 0x27743cf8435005e 0x1c3c49984670046) (w 0x1b8c390841503fa 0x9b42f240238db6 0x8a017c3610462 0x20c574402385a2)))) (q (q (q (w 0x15e07d80f706c6 0x15c16c89e50829 0x201401786db0046 0xcc30a886711f2) (w 0xbf417c827f06c2 0x2d5474d802700d6 0xb340049075175e 0xa2011c001001a)) (q (w 0x8e004802300ea 0x6406e80e920e1 0x245aa800120ea 0x340118e9b04fe) (w 0xb34004802701a6 0x216c48e4023801a 0x11ec063402f934e 0x3406d802e8067))) (q (q (w 0x15e00c80230b1a 0x5141a3822f0039 0x15c8388fe701d6 0x3a6c000907506c2) (w 0x8c340800916aa 0x7600682cd0032 0x21d461282cf1271 0x106c075875d0e1a)) (q (w 0x15c838894f0a42 0x41d41b0801d0c2a 0x245aa8e9b0002 0x7601180190d02) (w 0xfe01f816f0c09 0x20a405484eb1d12 0x3ac202bcdb50d02 0x209c05484eb007e)))))) (q (q (q (q (q (w 0x1ac413c80570c2a 0x36d4838814501d2 0x745d7846901ba 0x3a6c000907506c2) (w 0x1a04006800916aa 0x2eba00ec0230032 0x9c00e824b00fe 0x3416680090032)) (q (w 0x8e06f8ab2803b 0x18bc01fc43700b9 0x20e40a590c508fa 0x7dc0eb83d11586) (w 0x16dc610804b000e 0x9fc073848f0056 0x215c2e4868303ea 0x3fc45a88c5116e))) (q (q (w 0x15e1068c848097 0x2444c804b0035 0x7400680190002 0x18bc246803e8097) (w 0x26b442a80e1123a 0x1a0c2db84f7000e 0x7d46108ac30b92 0x7400680190002)) (q (w 0x37342f58d08807f 0x227426485210906 0x227c07f803f029e 0x7dc00088a7115e) (w 0x7d42db83d1091e 0x7400c85c90d06 0x3f940e4403f801a 0x67425e898f1abe)))) (q (q (q (w 0x131409884c916ae 0x1cfc373878b168a 0x123c0fb80ff00f2 0x1a0c0fa85b707a2) (w 0x1a0c02b803f0b92 0x7d46108ac30b92 0x34000801d0032 0x20dc29b8c16807f)) (q (w 0x7400688af113e 0x2400080a10032 0x213407f807680af 0x13b47e2405d91ee) (w 0x274057881105ee 0x15c13f805d01de 0x2bd422f803f0142 0x3400c80010012))) (q (q (w 0x3eca01fc04b003a 0xb0c031833703d2 0x74000800d059a 0x17600481cd0032) (w 0x24cc3a680852085 0x28402b83a10eb6 0x3ba407f82f700ba 0x12cc27284b70956)) (q (w 0x117c4d3890b0cce 0x9c025803f15ea 0x1a0c00082cd0012 0x600e800d0032) (w 0x34166800901d9 0x740068eff0002 0x3609180018032 0x5c00680530005))))) (q (q (q (q (w 0x466b40038006 0x6945ae8066801b 0x244408003000a 0xe006800110fe) (w 0x24cc3cf8575175d 0x260298018800b 0x2408940038006 0xcfc000c0010006)) (q (w 0x2602380008007 0xe2006c68d009d 0xa3c0004019832a 0xe61488000803b) (w 0x201fc3750001 0xdf4000404786fe 0x15e45580008097 0x202ec1550001))) (q (q (w 0x544000406382a6 0x1ae1a7800080cf 0x203ac14d0001 0x524000407786f2) (w 0x1ee1a8800080f3 0x203fc3550001 0xe14000408386a6 0x2261ab8000810b)) (q (w 0x2046c2370001 0xa6c000409b847a 0x28614a8000813b 0x2054c34b0001) (w 0xe0400040ab8706 0x2f61a68000816b 0x2063c2250001 0x35540004097812e)))) (q (q (q (w 0x32e4cd80008193 0x2069c9bb0001 0x3a3c00040d79d0a 0x37e73e800081b7) (w 0x2070cfd70001 0x315c00040e3998e 0x3a65c3800081cf 0x2075d0d10001)) (q (w 0x2b5400040ef9446 0x3ce5be800081e3 0x207ac7b10001 0x182400040f79e86) (w 0x4066fa800081f7 0x2081c3210001 0xec000410597fe 0x4263ed80008077))) (q (q (w 0x2085d1590001 0xc7c000410d976a 0x4465208000821f 0x2001c0030505) (w 0x594000411399aa 0x4660928000822f 0x208dcc270001 0x222c000411d9aa6)) (q (w 0x48e3bb8000823f 0x2092c37b0001 0x1a40004127a0ce 0x4be35a800080d3) (w 0xea000c9a10001 0x4de08e80570922 0xf3a00cc0190575 0x2544d3808b10b6)))))))) (q (q (q (q (q (q (q (w 0x124424581d90277 0x3404d8f5f0076 0x19bc327403b8b1a 0x3b3409d800b0916) (w 0xec03181d90017 0x26c7af811f001a 0x3b34077403b8b1a 0x1ac054800d00ae)) (q (w 0x397a01dc09b0076 0x2240678267022a 0xec06f8057820a 0x2c3b640cf9ebe) (w 0x47c044810100c6 0x191402740ef8b1a 0x80406a8065012e 0x2743e9826304ce))) (q (q (w 0xec06780ef0072 0x247201dcf5f023e 0x15ec4e280ad09ea 0x204c10d4065809e) (w 0x33435e8219049e 0x1f9c1d18eb70742 0x4d43d487a10ec6 0x14dc60085730266)) (q (w 0x2ebc5aa905d20ea 0x72c0948eab19ae 0xa941ac804b058e 0xb6429b84ae8097) (w 0x5c466b905d20ea 0x2ebc0958eab039a 0x12c0418279057a 0x83c0168015004a)))) (q (q (q (w 0x10e4134810303ee 0x27dc22980930d3e 0x47c6d2862d0c56 0x13c3408057004e) (w 0xf2427a860f00fa 0x47c032802f078a 0xec0138007009e 0x29483a40159ebe)) (q (w 0x4b47558baf20ba 0x1a7434f80250396 0x366c770810308a6 0x254013862d0c56) (w 0xf241e6860f1d9a 0x47c05e81d90276 0x1c01d8f5f009e 0x5403180670262))) (q (q (w 0x25da00ac01501be 0xec01380150032 0x845d740159ebe 0x660298ee31f72) (w 0xc405c4015802a 0x27da010c0951dc2 0x99a012c329065e 0x31c04481db012a)) (q (w 0x2540458abc805b 0xbe042811b0e3a 0x41c47dc808f20b9 0x540068cd7005e) (w 0x21b482e40319ebe 0x2c4229800520e2 0x1a7455f8035021a 0x13240d280870d36))))) (q (q (q (q (w 0xc45d7400596ba 0x3d7c00a804f000a 0x2d541808d96800b 0x41d408786550a42) (w 0x147af8fb920e2 0x3a2018ccd7002a 0x1d8c7b083590042 0x379c0d387a920ba)) (q (w 0x2d54268830120e2 0x3ee48389075021e 0x140888f5f002a 0x112018ccd70062) (w 0x183c214804f19e2 0xd608f8d5f0c5a 0x20438f806920b9 0x1db4107845304d2))) (q (q (w 0x369401089af006a 0xc4838811f0222 0x2ebc00a80051ebe 0x61c0928976800b) (w 0x167af8027000a 0x5603a807903cd 0x18f2002c0190009 0x102c27f80030bd6)) (q (w 0x1f9c07c80fd199e 0x1cc3b187910fe2 0x120c3d4879f0f42 0x4405580da8007) (w 0xf3c1ec80488033 0x122c79240219082 0x25401040318a7e 0xb42c681371df6)))) (q (q (q (w 0x340028031000e 0xc60548a3e8043 0x29c04a8d331abd 0x35a01ac469013e) (w 0x175c6df40398072 0x8401c89f71cf6 0x340028f5f011a 0x140468f5f006a)) (q (w 0x44401640218042 0x472010c00d0042 0x1ac04680630016 0x32c12a8bec8017) (w 0x3f240ac890507ba 0xf2c0178a1b038a 0xd400284690012 0x9c234800b014e))) (q (q (w 0x1404680bd1ebe 0x1634088800d0042 0x2c8708f5e8017 0x2b44588400b800a) (w 0x15dc051400d93ee 0x61c026816700de 0x8c1b740219172 0x3d7a011c1870066)) (q (w 0xb6002800b01ba 0xbe5d687c90c5d 0xbc554869d0c5d 0x2c0168a0908d2) (w 0x241a005cf5f000a 0xb62a18723091a 0x11c00c848d10f9 0x376431640198e46)))))) (q (q (q (q (q (w 0x22477d811d0032 0x3b8c00380e3024e 0x1e00284690016 0x29c0058ee305c5) (w 0x18ba00cc00508d2 0x1c00c402f8182 0x3b8c08e40079ebe 0x64005800700c6)) (q (w 0x3c3b640199ebe 0x4bc03d80470022 0x18c017400f8216 0x27c23480610eda) (w 0x429c003800f1dc6 0x2c0028f5f0032 0x140508bb8800b 0x14c003800b0032))) (q (q (w 0x51c02f40058016 0x338483581070c22 0x1c3088028800f 0x87c7cc40078082) (w 0xaec2978c8b07f2 0x41fc400b8012 0x2b743c48f6f0a42 0x17c08388f1210a)) (q (w 0x3384835852f1916 0x1dc861400b8016 0xf415d818f1ede 0x20a2003c0070016) (w 0x45c3088c07003e 0x27dc10182690102 0x150401f89cd19c2 0x10c04680831412)))) (q (q (q (w 0x27da005c007000a 0x9456883ad007e 0x120c1e388290382 0x41ac645861107f2) (w 0x234004800b19c2 0x10ca005c0070086 0xc0432a80d10c36 0x338402f906b07f2)) (q (w 0x15041ac80fb005a 0x8b2007c0430106 0x20c7b783590272 0xdc7b740018002) (w 0xfe432a89b51cd2 0x184418084830002 0x41ac2978c8b00be 0x10c005800f19c2))) (q (q (w 0xfc0064001800e 0x61c046808301e6 0x33f2005c18700b2 0x48c24680c300b6) (w 0x1fd2006c0050a8a 0x150402f800d031a 0x40058021030e 0x16ea000c09b000e)) (q (w 0xf6c04a804922ce 0x408e8007841a 0x1400d800503ea 0x37446c640018112) (w 0xf6c04a809903d6 0x1408e82a1041a 0x7d4002811d0056 0x1047cc88e08017))))) (q (q (q (q (w 0xaec0a3821f0c22 0x20405b8aee801b 0x10c50f82690c22 0x744fb8203001a) (w 0x338429783f90016 0x24046800104f2 0x430c002801b000a 0xc2006c0010152)) (q (w 0x234000800b003a 0x421463d80e4801f 0xfe408383010caa 0x3384835852f00be) (w 0x1f343d68bea8033 0x23f40578c7b161e 0x1844180865510d6 0x41ac297805f07f2))) (q (q (w 0x3c00c804319c2 0x744fb82110406 0x9e400285a30016 0x3e0068001011a) (w 0x8200cccdd12ed 0x80c00c801f80e2 0x14005801d13ee 0x34000800f011a)) (q (w 0x42000c0050036 0x33e4089810501ee 0x1c3a005c001000a 0x31402f400d83c2) (w 0xd64007c08119c2 0x408c807f04ce 0x44c3e940198016 0x2d455940218212)))) (q (q (q (w 0x99c08280110122 0x64005807f0226 0x40028cf90002 0x20a000c0050036) (w 0x40f44fb80d31e12 0x23400080050012 0xac57985ba8017 0x4610683db012a)) (q (w 0x20e445a879f0de9 0x31940628933118a 0x16c41348081022e 0x661ac804f1fca) (w 0x231445a86c30ef1 0x27dc03480188053 0x6604681f5228a 0x27b444385371339))) (q (q (w 0xae44a8897106a 0x45144fb80690032 0x661ac808d03ea 0x2ec1808a3d0459) (w 0xa607f8a4f0052 0x18b42d787b91bb1 0xb650484691cf6 0x47400580830032)) (q (w 0x45144fb80d70022 0x23400081f5000a 0x27dc008811d003a 0x2340008005228a) (w 0x8c076400b83ea 0x40058187024a 0x6601080888017 0x3f9200ec0290055))))))) (q (q (q (q (q (w 0x6403f804f19c6 0x1484001401999f2 0x213c4f688871bce 0x1400c80008007) (w 0x6002801b0016 0x17c06c81072109 0x2e6708b450e1e 0x69407f800d1689)) (q (w 0x19d442084790992 0x4c4005c00b1b12 0x47403180bd011a 0x2400081f5000e) (w 0x2834353400d800a 0x2d1438683f91916 0x3400ccf6f19c2 0x1c08e807900c6))) (q (q (w 0x4c40fa800520d6 0x28fc00c400d8002 0x4740318079001a 0x2340988005000e) (w 0x360fa8001017a 0x1641d680251621 0x17c0c3808d0576 0x1e47b7818f031a)) (q (w 0x2f40028007023a 0x1e000800d03ea 0x1403180110239 0x1402006c1f50002) (w 0x32040288483048e 0x1c3c0f08a0d1bae 0x865a280ff0e1a 0x20d463c8e25110d)))) (q (q (q (w 0x7ca010c021110a 0x11a4209824d0166 0x240278021144a 0x9c05e809b0262) (w 0x279c046914513ee 0x47405f8079001a 0x1400381f50022 0x16bc3de40218002)) (q (w 0x38fc07a862d038e 0x14092804f22be 0x283450a8c80804b 0x3fc386870f03c2) (w 0xc4404029968a 0xa44478897110a 0x16bc3174003949e 0x484165402980da))) (q (q (w 0x2aa402a8677038a 0xc234804f0052 0x1e405f8021004a 0x451400889f7023a) (w 0x2340988005004e 0x7d4000806b017a 0x472001c00d000e 0x3fc44bb807919d2)) (q (w 0xc0c381250046 0x6c0008005000e 0x18443b94003800a 0x174003cf8b0f4e) (w 0xc000800500c6 0x240078266801b 0x1a007c3590232 0x62003c07900ea))))) (q (q (q (w 0x2c51f400f801e 0x3c08c80090212 0x4c4001800d000e 0x1c00c80050002) (w 0xc0008131000a 0x3e2c0754007801a 0x11c4d74009800a 0x1467c81090192)) (q (w 0x34c016801c8017 0x37c67c80c906b2 0x3ac00381190016 0x400280031f16) (w 0x5403b80f0800f 0x438c30888088017 0x63c15d818b00b2 0x3e2c0c3800b1ede))) (q (q (w 0x40038003000a 0x39c00f80e08017 0x147c5800b1172 0x2e00380030002) (w 0x49401180091fe1 0x400381870016 0x4c002801b0006 0x28017000a)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h15 h23 h43 h55 h59 h61 h79 h87 h88 h95 h97 h103 h107 h117 h119 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2452350 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3909,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u87 Z949 87),(R u98 Z1840 98),Z2793⟩,⟨⟨Z300,Z4035,Z300,Z300⟩,Z1251,(R u43 Z2067 43),(R u127 Z3045 127)⟩,⟨⟨Z541,Z4145,Z541,Z541⟩,Z1401,(R (R Z2299 u47 47) u61 61),Z3445⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),Z1534,(R Z2485 u128 128),Z3697⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3931,(R u1 Z103 1),(R u1 Z103 1)⟩,Z995,(R u34 Z1918 34),(R u55 Z2865 55)⟩,⟨⟨Z401,Z4057,Z401,Z401⟩,Z1285,(R u34 Z2131 34),Z3111⟩,⟨⟨Z610,(R Z4161 u117 117),Z610,Z610⟩,Z1427,Z2332,Z3498⟩,⟨Z790,(R (R Z1629 u31 31) u64 64),(R u98 (R u82 Z2587 82) 98),Z3759⟩⟩,⟨⟨⟨Z185,Z3954,Z185,Z185⟩,Z1076,(R u103 Z1995 103),Z2942⟩,⟨⟨(R u65 Z440 65),Z4076,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1325 82),(R (R (R u43 Z2191 43) u47 47) u59 59),Z3221⟩,⟨(R u15 Z632 15),Z1453,Z2357,Z3579⟩,⟨Z822,(R u34 (R Z1729 u2 2) 34),(R Z2646 u119 119),Z3824⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3999,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R (R u87 Z1176 87) u88 88) u95 95),(R u103 Z2041 103),Z2990⟩,⟨⟨Z489,Z4129,Z489,Z489⟩,Z1375,Z2261,Z3327⟩,⟨Z695,Z1504,Z2381,Z3618⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1800 34),(R u55 Z2701 55),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3914,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u87 Z960 87),Z1860,(R Z2800 u117 117)⟩,⟨⟨(R u87 Z329 87),Z4042,(R u87 Z329 87),(R u87 Z329 87)⟩,Z1262,Z2089,(R u127 Z3057 127)⟩,⟨⟨(R (R Z563 u79 79) u107 107),Z4149,(R (R Z563 u79 79) u107 107),(R (R Z563 u79 79) u107 107)⟩,Z1406,Z2307,Z3458⟩,⟨(R u15 Z778 15),Z1539,Z2499,Z3719⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3935 u117 117),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1011 82),(R u98 Z1937 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R Z405 u88 88),Z4061,(R Z405 u88 88),(R Z405 u88 88)⟩,(R u18 Z1293 18),(R u34 Z2137 34),(R Z3118 u128 128)⟩,⟨⟨Z614,Z4165,Z614,Z614⟩,Z1432,Z2337,Z3508⟩,⟨Z794,(R (R Z1653 u88 88) u95 95),(R u55 Z2613 55),Z3764⟩⟩,⟨⟨⟨Z194,Z3958,Z194,Z194⟩,(R u18 Z1083 18),(R (R u103 Z2005 103) u119 119),(R Z2960 u125 125)⟩,⟨⟨(R u65 Z447 65),Z4085,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1332 82),Z2223,(R (R Z3225 u125 125) u128 128)⟩,⟨Z650,(R (R Z1473 u31 31) u61 61),Z2362,Z3586⟩,⟨(R Z826 u79 79),(R u98 Z1739 98),Z2678,Z3837⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4006,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R (R (R u87 Z1180 87) u88 88) u95 95) u119 119),(R u103 Z2045 103),Z2995⟩,⟨⟨Z498,Z4133,Z498,Z498⟩,Z1382,Z2267,Z3339⟩,⟨Z713,Z1509,Z2435,Z3633⟩,⟨(R u82 Z906 82),(R u34 Z1811 34),Z2710,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3918,(R u65 Z31 65),(R u65 Z31 65)⟩,Z970,(R u103 Z1893 103),(R u63 (R u55 Z2808 55) 63)⟩,⟨⟨(R u103 (R u87 Z336 87) 103),Z4046,(R u103 (R u87 Z336 87) 103),(R u103 (R u87 Z336 87) 103)⟩,Z1268,Z2109,Z3087⟩,⟨⟨Z590,(R Z4153 u117 117),Z590,Z590⟩,Z1413,(R Z2323 u125 125),Z3465⟩,⟨(R u15 Z782 15),Z1545,(R (R Z2539 u97 97) u117 117),Z3733⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3939,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1032,(R u98 Z1948 98),(R (R Z2911 u88 88) u128 128)⟩,⟨⟨(R u1 Z414 1),Z4065,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u18 Z1303 18),(R u98 Z2152 98),(R Z3123 u128 128)⟩,⟨Z618,Z1438,Z2342,Z3553⟩,⟨Z814,(R (R (R Z1657 u88 88) u95 95) u128 128),Z2629,Z3794⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3984,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1094 18),(R (R u103 Z2010 103) u119 119),(R Z2964 u125 125)⟩,⟨⟨Z455,Z4097,Z455,Z455⟩,Z1349,(R u43 Z2229 43),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128)⟩,⟨Z654,(R (R Z1495 u95 95) u125 125),Z2367,Z3593⟩,⟨(R u18 (R u1 Z836 1) 18),Z1746,Z2682,Z3849⟩⟩,⟨⟨⟨Z261,Z4010,Z261,Z261⟩,Z1199,Z2052,Z3003⟩,⟨⟨(R u15 Z518 15),Z4137,(R u15 Z518 15),(R u15 Z518 15)⟩,Z1391,(R Z2271 u107 107),Z3415⟩,⟨Z718,Z1516,(R (R Z2458 u47 47) u64 64),Z3641⟩,⟨(R u82 Z912 82),(R u98 Z1826 98),(R Z2725 u61 61),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3924,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z981 18),(R u34 Z1910 34),Z2859⟩,⟨⟨Z357,Z4050,Z357,Z357⟩,Z1277,(R (R Z2116 u97 97) u107 107),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z599,Z4157,Z599,Z599⟩,Z1423,(R Z2328 u125 125),Z3491⟩,⟨(R u15 Z786 15),Z1551,(R u34 (R u18 Z2561 18) 34),Z3741⟩⟩,⟨⟨⟨Z158,Z3946,Z158,Z158⟩,(R u87 Z1052 87),(R u103 Z1988 103),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u1 Z424 1),Z4072,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1316 82),(R u98 Z2160 98),(R (R Z3199 u61 61) u64 64)⟩,⟨(R u15 Z622 15),Z1442,Z2349,Z3572⟩,⟨Z818,(R u34 (R u1 Z1669 1) 34),(R Z2642 u119 119),Z3813⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3988,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1119 82),Z2029,Z2969⟩,⟨⟨(R Z483 u2 2),Z4125,(R Z483 u2 2),(R Z483 u2 2)⟩,(R (R Z1367 u31 31) u59 59),(R u43 Z2233 43),Z3321⟩,⟨(R Z666 u79 79),Z1500,Z2371,Z3613⟩,⟨(R u82 (R u65 Z862 65) 82),(R u103 Z1779 103),Z2693,Z3860⟩⟩,⟨⟨⟨Z288,Z4014,Z288,Z288⟩,Z1235,Z2056,Z3013⟩,⟨⟨(R u43 (R u15 Z525 15) 43),Z4141,(R u43 (R u15 Z525 15) 43),(R u43 (R u15 Z525 15) 43)⟩,Z1395,Z2281,Z3432⟩,⟨Z722,Z1529,Z2474,Z3651⟩,⟨Z925,(R u98 Z1836 98),Z2767,Z3901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3911,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u87 Z950 87),(R u98 Z1841 98),Z2794⟩,⟨⟨(R u15 Z302 15),Z4036,(R u15 Z302 15),(R u15 Z302 15)⟩,Z1256,(R u43 Z2076 43),(R u127 Z3049 127)⟩,⟨⟨Z546,Z4146,Z546,Z546⟩,Z1402,(R (R Z2300 u47 47) u61 61),Z3452⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),Z1535,(R Z2486 u128 128),Z3703⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3932,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z998 82),(R u34 Z1924 34),(R u55 Z2866 55)⟩,⟨⟨(R Z402 u88 88),Z4058,(R Z402 u88 88),(R Z402 u88 88)⟩,Z1286,(R u34 Z2132 34),Z3112⟩,⟨⟨Z611,Z4162,Z611,Z611⟩,Z1428,Z2333,Z3503⟩,⟨Z791,(R (R Z1630 u31 31) u64 64),Z2594,Z3760⟩⟩,⟨⟨⟨Z187,Z3955,Z187,Z187⟩,(R u18 Z1077 18),(R u103 Z1997 103),Z2947⟩,⟨⟨(R u65 Z441 65),Z4077,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1328 82),(R (R (R u43 Z2193 43) u47 47) u59 59),Z3222⟩,⟨(R u15 Z633 15),(R (R Z1469 u31 31) u61 61),Z2358,Z3581⟩,⟨Z823,(R u98 Z1735 98),Z2647,Z3830⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4000,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R (R (R u87 Z1177 87) u88 88) u95 95) u119 119),(R u103 Z2042 103),Z2991⟩,⟨⟨Z491,Z4130,Z491,Z491⟩,Z1376,Z2262,Z3328⟩,⟨Z697,Z1506,(R u127 Z2411 127),Z3619⟩,⟨(R u82 Z901 82),(R u34 Z1801 34),(R u55 Z2703 55),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3915,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u87 Z961 87),Z1872,(R Z2801 u117 117)⟩,⟨⟨(R u103 Z330 103),Z4043,(R u103 Z330 103),(R u103 Z330 103)⟩,Z1264,Z2096,(R u127 Z3062 127)⟩,⟨⟨(R (R Z564 u79 79) u107 107),Z4150,(R (R Z564 u79 79) u107 107),(R (R Z564 u79 79) u107 107)⟩,Z1407,Z2309,Z3460⟩,⟨(R u15 Z779 15),Z1540,Z2511,Z3722⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3936,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1012 82),(R u98 Z1942 98),(R (R (R Z2907 u88 88) u119 119) u128 128)⟩,⟨⟨Z406,Z4062,Z406,Z406⟩,(R u18 Z1297 18),(R u98 Z2145 98),(R Z3119 u128 128)⟩,⟨⟨Z615,Z4166,Z615,Z615⟩,Z1433,Z2338,Z3521⟩,⟨Z795,(R (R (R Z1654 u88 88) u95 95) u128 128),Z2623,Z3765⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3959,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z1087 18),(R (R u103 Z2007 103) u119 119),(R Z2961 u125 125)⟩,⟨⟨(R u65 Z449 65),Z4091,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1337,(R u43 Z2224 43),(R (R Z3226 u125 125) u128 128)⟩,⟨Z651,Z1478,Z2363,Z3587⟩,⟨(R Z827 u79 79),(R u98 Z1740 98),Z2679,Z3840⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4007 u117 117),(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R (R u87 Z1181 87) u95 95) u119 119),(R u103 Z2046 103),Z2997⟩,⟨⟨(R Z510 u66 66),Z4134,(R Z510 u66 66),(R Z510 u66 66)⟩,(R Z1388 u95 95),Z2268,Z3341⟩,⟨Z715,Z1510,Z2446,Z3635⟩,⟨(R u82 Z907 82),(R u34 Z1812 34),(R u55 Z2712 55),Z3876⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3920,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z971 18),(R (R Z1903 u97 97) u117 117),(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨(R u103 (R u87 Z342 87) 103),Z4047,(R u103 (R u87 Z342 87) 103),(R u103 (R u87 Z342 87) 103)⟩,Z1271,(R (R Z2111 u97 97) u107 107),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z594,Z4154,Z594,Z594⟩,Z1414,Z2324,Z3467⟩,⟨(R u15 Z783 15),Z1546,(R u34 (R u18 Z2551 18) 34),Z3735⟩⟩,⟨⟨⟨Z139,Z3942,Z139,Z139⟩,Z1043,(R u98 Z1949 98),Z2912⟩,⟨⟨(R u1 Z417 1),Z4069,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1305 18),(R u98 Z2154 98),Z3177⟩,⟨(R u15 Z619 15),Z1439,Z2343,Z3559⟩,⟨Z815,(R u34 (R u1 Z1663 1) 34),Z2630,Z3799⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3985,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1107 82),Z2011,Z2965⟩,⟨⟨Z459,Z4099,Z459,Z459⟩,(R (R Z1363 u31 31) u59 59),(R u43 Z2230 43),Z3317⟩,⟨Z663,(R (R Z1496 u95 95) u125 125),Z2368,Z3594⟩,⟨(R u18 (R u1 Z838 1) 18),(R u43 Z1754 43),Z2690,Z3854⟩⟩,⟨⟨⟨Z262,Z4011,Z262,Z262⟩,Z1200,Z2053,Z3004⟩,⟨⟨(R u43 (R u15 Z519 15) 43),Z4138,(R u43 (R u15 Z519 15) 43),(R u43 (R u15 Z519 15) 43)⟩,(R Z1392 u95 95),(R Z2273 u107 107),Z3417⟩,⟨Z719,Z1520,(R (R Z2459 u47 47) u64 64),Z3642⟩,⟨(R u82 Z914 82),(R u98 Z1827 98),Z2753,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3925,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z982 18),(R u34 Z1912 34),(R u55 Z2860 55)⟩,⟨⟨Z363,Z4051,Z363,Z363⟩,Z1280,Z2117,Z3100⟩,⟨⟨Z601,(R Z4158 u117 117),Z601,Z601⟩,Z1424,Z2329,Z3493⟩,⟨(R u15 Z787 15),Z1552,(R u98 (R u82 Z2577 82) 98),Z3745⟩⟩,⟨⟨⟨Z159,Z3947,Z159,Z159⟩,Z1057,(R u103 Z1989 103),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u1 Z426 1),Z4073,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1319 82),(R u98 Z2161 98),(R (R Z3200 u61 61) u64 64)⟩,⟨Z628,Z1444,Z2354,Z3574⟩,⟨Z819,(R u34 Z1714 34),(R Z2643 u119 119),Z3816⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3991,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1120 82),Z2031,Z2977⟩,⟨⟨(R Z484 u2 2),Z4126,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1369,Z2240,Z3323⟩,⟨Z671,Z1501,Z2374,Z3614⟩,⟨(R u82 (R u65 Z864 65) 82),(R u103 Z1791 103),Z2696,Z3861⟩⟩,⟨⟨⟨Z293,Z4015,Z293,Z293⟩,Z1239,Z2057,Z3015⟩,⟨⟨(R u15 Z529 15),Z4142,(R u15 Z529 15),(R u15 Z529 15)⟩,Z1398,Z2283,Z3434⟩,⟨Z723,Z1530,Z2479,Z3661⟩,⟨Z937,(R u98 Z1837 98),Z2768,Z3902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3912,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z951,Z1850,Z2795⟩,⟨⟨(R u15 Z305 15),Z4040,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1259,(R u43 Z2077 43),(R u127 Z3051 127)⟩,⟨⟨(R (R Z560 u79 79) u107 107),Z4147,(R (R Z560 u79 79) u107 107),(R (R Z560 u79 79) u107 107)⟩,Z1403,(R (R Z2302 u47 47) u61 61),Z3454⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z1536,(R Z2487 u128 128),Z3716⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3933,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z999 82),(R u98 Z1932 98),(R u55 Z2869 55)⟩,⟨⟨(R Z403 u88 88),Z4059,(R Z403 u88 88),(R Z403 u88 88)⟩,Z1288,(R u34 Z2134 34),Z3113⟩,⟨⟨Z612,Z4163,Z612,Z612⟩,Z1429,Z2335,Z3505⟩,⟨Z792,(R (R Z1631 u31 31) u64 64),(R u55 Z2600 55),Z3762⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z3956 u117 117),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1081 18),(R u103 Z1999 103),Z2954⟩,⟨⟨(R u65 Z443 65),Z4078,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1329 82),(R (R (R u43 Z2195 43) u47 47) u59 59),Z3223⟩,⟨(R u15 Z634 15),(R (R Z1470 u31 31) u61 61),Z2359,Z3582⟩,⟨(R Z824 u79 79),(R u98 Z1736 98),Z2652,Z3833⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4004,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R (R u87 Z1178 87) u88 88) u119 119),(R u103 Z2043 103),Z2992⟩,⟨⟨Z492,Z4131,Z492,Z492⟩,Z1377,Z2265,Z3333⟩,⟨Z701,Z1507,(R u127 (R u103 Z2416 103) 127),Z3620⟩,⟨(R u82 Z902 82),(R u34 Z1802 34),(R u55 Z2704 55),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3916,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u87 Z962 87),(R Z1875 u39 39),(R Z2802 u117 117)⟩,⟨⟨(R u87 Z332 87),Z4044,(R u87 Z332 87),(R u87 Z332 87)⟩,Z1265,Z2097,(R Z3068 u107 107)⟩,⟨⟨Z565,Z4151,Z565,Z565⟩,Z1411,Z2311,Z3462⟩,⟨(R u15 Z780 15),Z1541,(R (R Z2537 u97 97) u117 117),Z3724⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3937,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1021 u88 88),(R u98 Z1943 98),(R (R (R Z2909 u88 88) u119 119) u128 128)⟩,⟨⟨(R u1 Z408 1),Z4063,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u18 Z1299 18),(R u98 Z2148 98),(R Z3120 u128 128)⟩,⟨⟨Z616,Z4167,Z616,Z616⟩,Z1436,Z2339,Z3525⟩,⟨Z796,(R (R Z1655 u95 95) u128 128),Z2624,Z3774⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3960,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u18 Z1088 18),(R (R u103 Z2008 103) u119 119),Z2962⟩,⟨⟨(R u65 Z450 65),(R Z4093 u117 117),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1341,(R u43 Z2227 43),(R (R Z3227 u125 125) u128 128)⟩,⟨Z652,Z1481,Z2364,Z3589⟩,⟨(R Z828 u79 79),(R u98 Z1742 98),Z2680,Z3841⟩⟩,⟨⟨⟨Z244,(R Z4008 u117 117),Z244,Z244⟩,Z1196,(R u103 Z2047 103),Z2998⟩,⟨⟨Z512,Z4135,Z512,Z512⟩,(R Z1389 u95 95),Z2269,Z3385⟩,⟨Z716,Z1513,Z2448,Z3637⟩,⟨(R u82 Z909 82),(R u34 Z1813 34),(R u55 Z2713 55),Z3878⟩⟩⟩,⟨⟨⟨⟨Z88,Z3921,Z88,Z88⟩,(R u18 Z972 18),Z1905,(R u63 (R u55 Z2817 55) 63)⟩,⟨⟨(R u103 (R u87 Z345 87) 103),Z4048,(R u103 (R u87 Z345 87) 103),(R u103 (R u87 Z345 87) 103)⟩,Z1273,(R (R Z2112 u97 97) u107 107),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z596,Z4155,Z596,Z596⟩,Z1420,(R Z2325 u125 125),Z3488⟩,⟨(R u15 Z784 15),Z1547,(R u34 (R u18 Z2557 18) 34),Z3737⟩⟩,⟨⟨⟨Z146,Z3944,Z146,Z146⟩,(R Z1046 u23 23),(R u98 Z1950 98),Z2922⟩,⟨⟨(R u1 Z421 1),Z4070,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1306 18),(R u98 Z2157 98),Z3196⟩,⟨(R u15 Z620 15),Z1440,Z2344,Z3560⟩,⟨Z816,(R u34 (R u1 Z1666 1) 34),Z2640,Z3803⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3986,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1108 82),Z2025,Z2966⟩,⟨⟨Z460,Z4101,Z460,Z460⟩,(R (R Z1364 u31 31) u59 59),(R u43 Z2231 43),Z3318⟩,⟨Z664,(R (R Z1497 u95 95) u125 125),Z2369,Z3595⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1769 u39 39),Z2691,Z3858⟩⟩,⟨⟨⟨Z275,Z4012,Z275,Z275⟩,Z1202,Z2054,Z3010⟩,⟨⟨(R u43 Z522 43),Z4139,(R u43 Z522 43),(R u43 Z522 43)⟩,(R Z1393 u95 95),(R Z2274 u107 107),Z3418⟩,⟨Z720,Z1527,(R (R Z2460 u47 47) u64 64),Z3644⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1828 98),Z2755,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3926,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z983 18),(R u34 Z1916 34),(R u55 Z2862 55)⟩,⟨⟨Z388,Z4055,Z388,Z388⟩,Z1282,(R u34 Z2122 34),Z3105⟩,⟨⟨Z605,(R Z4159 u117 117),Z605,Z605⟩,Z1425,Z2330,Z3495⟩,⟨Z788,Z1606,(R u98 (R u82 Z2583 82) 98),Z3756⟩⟩,⟨⟨⟨Z172,Z3951,Z172,Z172⟩,(R u87 Z1063 87),(R u103 Z1991 103),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u65 Z434 65),(R Z4074 u117 117),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1322 82),(R u98 Z2163 98),(R (R Z3201 u61 61) u64 64)⟩,⟨(R u15 Z630 15),Z1446,Z2355,Z3575⟩,⟨Z820,(R u34 Z1719 34),Z2644,Z3817⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3997,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1121 82),(R u103 Z2039 103),Z2978⟩,⟨⟨Z486,Z4127,Z486,Z486⟩,Z1370,Z2242,Z3324⟩,⟨Z693,Z1502,Z2375,Z3615⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z1796 u97 97) u107 107),Z2697,Z3863⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4016,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1242,Z2064,Z3016⟩,⟨⟨(R u43 (R u15 Z530 15) 43),(R Z4143 u117 117),(R u43 (R u15 Z530 15) 43),(R u43 (R u15 Z530 15) 43)⟩,Z1399,Z2285,Z3437⟩,⟨(R (R u15 Z746 15) u47 47),Z1532,(R Z2482 u128 128),Z3665⟩,⟨(R Z940 u23 23),(R u98 Z1838 98),Z2773,Z3903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3913 u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,Z952,Z1852,Z2799⟩,⟨⟨(R (R Z323 u23 23) u39 39),Z4041,(R (R Z323 u23 23) u39 39),(R (R Z323 u23 23) u39 39)⟩,Z1260,(R u43 Z2080 43),(R u127 Z3055 127)⟩,⟨⟨(R (R Z561 u79 79) u107 107),Z4148,(R (R Z561 u79 79) u107 107),(R (R Z561 u79 79) u107 107)⟩,Z1404,Z2303,Z3456⟩,⟨Z777,Z1538,Z2488,Z3718⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3934,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1000 82),(R u98 Z1936 98),Z2897⟩,⟨⟨(R Z404 u88 88),(R Z4060 u117 117),(R Z404 u88 88),(R Z404 u88 88)⟩,(R u18 Z1290 18),(R u34 Z2135 34),Z3117⟩,⟨⟨Z613,Z4164,Z613,Z613⟩,Z1430,Z2336,Z3506⟩,⟨Z793,Z1644,(R u55 Z2606 55),Z3763⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3957,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1082 18),(R u103 Z2002 103),(R Z2959 u125 125)⟩,⟨⟨(R u65 Z446 65),Z4083,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1331 82),(R (R (R u43 Z2196 43) u47 47) u59 59),(R (R Z3224 u125 125) u128 128)⟩,⟨Z643,(R (R Z1471 u31 31) u61 61),Z2361,Z3585⟩,⟨(R Z825 u79 79),(R u98 Z1737 98),Z2670,Z3835⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4005,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R (R (R u87 Z1179 87) u88 88) u95 95) u119 119),(R u103 Z2044 103),Z2994⟩,⟨⟨Z497,Z4132,Z497,Z497⟩,Z1381,Z2266,Z3337⟩,⟨Z709,Z1508,(R u127 (R u103 Z2422 103) 127),Z3632⟩,⟨(R u82 Z903 82),(R u34 Z1810 34),Z2706,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3917,(R u65 Z29 65),(R u65 Z29 65)⟩,Z967,(R u103 Z1880 103),(R Z2804 u117 117)⟩,⟨⟨(R u103 Z333 103),(R Z4045 u117 117),(R u103 Z333 103),(R u103 Z333 103)⟩,Z1267,Z2100,Z3071⟩,⟨⟨Z588,Z4152,Z588,Z588⟩,Z1412,Z2315,Z3463⟩,⟨(R u15 Z781 15),Z1542,(R Z2538 u97 97),Z3726⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3938,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1023,(R u98 Z1944 98),(R (R (R Z2910 u88 88) u119 119) u128 128)⟩,⟨⟨(R u1 Z411 1),Z4064,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u18 Z1302 18),(R u98 Z2151 98),(R Z3122 u128 128)⟩,⟨Z617,Z1437,Z2341,Z3546⟩,⟨Z797,(R (R (R Z1656 u88 88) u95 95) u128 128),Z2628,Z3793⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3983,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u18 Z1089 18),(R (R u103 Z2009 103) u119 119),(R Z2963 u125 125)⟩,⟨⟨(R u65 Z452 65),Z4095,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1344,(R u43 Z2228 43),(R u127 Z3258 127)⟩,⟨Z653,Z1490,Z2365,Z3591⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2681,Z3848⟩⟩,⟨⟨⟨Z249,Z4009,Z249,Z249⟩,Z1197,Z2051,Z3001⟩,⟨⟨(R u15 Z513 15),(R Z4136 u117 117),(R u15 Z513 15),(R u15 Z513 15)⟩,(R Z1390 u95 95),(R Z2270 u107 107),Z3412⟩,⟨Z717,Z1515,(R (R Z2456 u47 47) u64 64),Z3639⟩,⟨(R u82 Z910 82),(R u34 Z1815 34),(R u55 Z2716 55),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3923,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z974 18),(R u34 Z1906 34),(R u55 (R (R Z2829 u23 23) u39 39) 55)⟩,⟨⟨Z356,Z4049,Z356,Z356⟩,Z1274,(R (R Z2114 u97 97) u107 107),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z598,Z4156,Z598,Z598⟩,Z1421,(R Z2326 u125 125),Z3489⟩,⟨(R u15 Z785 15),Z1548,(R u34 (R u18 Z2560 18) 34),Z3739⟩⟩,⟨⟨⟨Z148,Z3945,Z148,Z148⟩,(R u87 Z1051 87),(R u103 Z1985 103),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u1 Z423 1),Z4071,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1308 18),(R u98 Z2158 98),(R (R Z3198 u61 61) u64 64)⟩,⟨(R u15 Z621 15),Z1441,Z2345,Z3561⟩,⟨Z817,(R u34 (R u1 Z1668 1) 34),(R Z2641 u119 119),Z3806⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3987,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1109 82),Z2026,Z2968⟩,⟨⟨Z472,Z4124,Z472,Z472⟩,(R (R Z1366 u31 31) u59 59),(R u43 Z2232 43),Z3319⟩,⟨(R Z665 u79 79),(R (R Z1499 u95 95) u125 125),Z2370,Z3596⟩,⟨(R u82 (R u65 Z859 65) 82),(R u103 Z1778 103),Z2692,Z3859⟩⟩,⟨⟨⟨Z287,Z4013,Z287,Z287⟩,(R Z1205 u23 23),Z2055,Z3012⟩,⟨⟨(R u15 Z524 15),Z4140,(R u15 Z524 15),(R u15 Z524 15)⟩,Z1394,Z2276,Z3420⟩,⟨Z721,Z1528,Z2472,Z3649⟩,⟨Z917,(R u98 Z1829 98),Z2762,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3930,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z985 18),(R u34 Z1917 34),(R u55 Z2863 55)⟩,⟨⟨(R Z400 u88 88),Z4056,(R Z400 u88 88),(R Z400 u88 88)⟩,Z1283,(R u34 Z2125 34),Z3106⟩,⟨⟨Z607,(R Z4160 u117 117),Z607,Z607⟩,Z1426,Z2331,Z3496⟩,⟨Z789,Z1617,(R u98 (R u82 Z2586 82) 98),Z3758⟩⟩,⟨⟨⟨Z184,Z3952,Z184,Z184⟩,(R Z1074 u117 117),(R u103 Z1993 103),Z2941⟩,⟨⟨(R u65 Z437 65),Z4075,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1323 82),Z2166,Z3220⟩,⟨(R u15 Z631 15),Z1447,Z2356,Z3578⟩,⟨Z821,(R u34 Z1720 34),(R Z2645 u119 119),Z3823⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3998,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u87 Z1167 87),(R u103 Z2040 103),Z2989⟩,⟨⟨Z488,(R Z4128 u117 117),Z488,Z488⟩,Z1371,Z2249,Z3325⟩,⟨Z694,Z1503,Z2377,Z3616⟩,⟨(R u18 Z894 18),Z1799,Z2699,Z3864⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4034,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1248,(R u43 Z2065 43),Z3017⟩,⟨⟨(R u43 (R u15 Z531 15) 43),(R Z4144 u117 117),(R u43 (R u15 Z531 15) 43),(R u43 (R u15 Z531 15) 43)⟩,Z1400,(R (R Z2297 u47 47) u61 61),Z3439⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z1533,(R Z2484 u128 128),Z3670⟩,⟨(R u87 Z948 87),(R u98 Z1839 98),Z2776,Z3908⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
