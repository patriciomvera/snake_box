import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2088325 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 133603213598867) (lf 1794255) (lf 3408225)) (node (lf 14161436819) (lf 1441222253865271344) (lf 1630362445917470762) (lf 113259898847256)) (node (lf 4362346521) (lf 14832771277) (lf 13724918087124272185396) (lf 133055537627226)) (node (lf 1053937981860438154) (lf 16443482325) (lf 3490079) (lf 1053937981860438154))) (node (node (lf 11208417415) (lf 1499191) (lf 1013430876934635680) (lf 3457387)) (node (lf 48932092911641) (lf 5302181895) (lf 68726792233005) (lf 128653330300956)) (node (lf 1368103) (lf 14027448463) (lf 13872528070710125068344) (lf 136355146301546)) (node (lf 26941189316623) (lf 8120901705) (lf 3522863) (lf 26941189316623))) (node (node (lf 11476787339) (lf 35737953542169) (lf 128108608643239) (lf 3539321)) (node (lf 3959644179) (lf 15638012103) (lf 13577380161132188991568) (lf 138550679928886)) (node (lf 819750800968704134) (lf 132506252353741) (lf 8658067577) (lf 819750800968704134)) (node (lf 35737416622121) (lf 1558296054712647706) (lf 3440961) (lf 35737416622121))) (node (node (lf 113811198697607) (lf 12550840477) (lf 136904835915977) (lf 1490998)) (node (lf 10805813403) (lf 12175328519691929477130) (lf 1666395641519685682) (lf 131954281152576)) (node (lf 32438747504683) (lf 133055538421906) (lf 3350935) (lf 32438747504683)) (node (lf 1466419) (lf 68725987057693) (lf 3539279) (lf 1466419)))) (node (node (node (lf 9799024774) (lf 1089973376486105234) (lf 53332555800609) (lf 3539297)) (node (lf 99516339658901) (lf 12953460897) (lf 130307900137643) (lf 128653061865496)) (node (lf 53330676293657) (lf 8707854109071898132620) (lf 136905641320629) (lf 128657893703776)) (node (lf 3288703019) (lf 5973368903) (lf 3227941) (lf 3288703019))) (node (node (lf 110512261243017) (lf 170427993702438) (lf 194621209362531) (lf 3482023)) (node (lf 88520954929289) (lf 127007083520135) (lf 139104127639757) (lf 138548935098396)) (node (lf 56628540203047) (lf 1712209) (lf 16712106216) (lf 138554572243056)) (node (lf 1360113478899384334) (lf 123709622493337) (lf 3424567) (lf 1360113478899384334))) (node (node (lf 13624500363) (lf 94300641436780481642561560) (lf 1044962122311188646) (lf 3391869)) (node (lf 6107389979) (lf 15638143177) (lf 132507057856721) (lf 123157785346106)) (node (lf 1384489) (lf 1080987069898670284) (lf 8658034801) (lf 1384489)) (node (lf 62126769446953) (lf 14698569931) (lf 3178821) (lf 62126769446953))) (node (node (lf 1812111379) (lf 16980074653) (lf 136905372803241) (lf 1785946)) (node (lf 14832345237) (lf 129206509461643) (lf 134706483585203) (lf 119860592590926)) (node (lf 10994736874783114616842) (lf 6241853525) (lf 3547567) (lf 10994736874783114616842)) (node (lf 63225878470707) (lf 139103053766861) (lf 3424599) (lf 63225878470707)))) (node (node (node (lf 4764852231) (lf 7852204085) (lf 12987084341976047943712) (lf 3424615)) (node (lf 954862087519248530) (lf 1679561) (lf 129758144315562) (lf 138548666662936)) (node (lf 123708011454617) (lf 1504246261309063238) (lf 136905641074869) (lf 138553498501216)) (node (lf 1417387) (lf 22951903302) (lf 3244331) (lf 1417387))) (node (node (lf 1812062219) (lf 12282282134) (lf 16242229475) (lf 3506547)) (node (lf 972865490711134356) (lf 126457663250566) (lf 139104396091565) (lf 113261912113206)) (node (lf 100617059377319) (lf 62127843434569) (lf 14020102025498824900700) (lf 100617059377319)) (node (lf 792729753094504590) (lf 136904298930329) (lf 3277113) (lf 792729753094504590))) (node (node (lf 1171471) (lf 172627285327898) (lf 66528037642343) (lf 3408255)) (node (lf 102814874558603) (lf 1663051) (lf 132506990739632) (lf 133053390143546)) (node (lf 11879653543) (lf 6107603027) (lf 8657969217) (lf 11879653543)) (node (lf 132503030849705) (lf 68725987057755) (lf 3342661) (lf 132503030849705))) (node (node (lf 10403094675) (lf 16980123821) (lf 1117024664621465768) (lf 1966192)) (node (lf 19193397274) (lf 1679437) (lf 134156727763122) (lf 131955220676686)) (node (lf 102815948431499) (lf 7852433429) (lf 3490073) (lf 102815948431499)) (node (lf 102816619602099) (lf 123709890928797) (lf 3359067) (lf 102816619602099)))) (node (node (node (lf 13355786375) (lf 16443154611) (lf 15101272273) (lf 3228009)) (node (lf 100065759912082) (lf 1630279) (lf 68727060930667) (lf 113260167282716)) (node (lf 1417385) (lf 14027448523) (lf 1135043461982617780) (lf 136354877866086)) (node (lf 1417357) (lf 5973385241) (lf 3408175) (lf 1417357))) (node (node (lf 5033517067) (lf 35737953558553) (lf 1612345848116297798) (lf 3252619)) (node (lf 1269787) (lf 5436416009) (lf 1135037413930401964) (lf 128655075131446)) (node (lf 100617059360903) (lf 12396716473473078755400) (lf 16980549869) (lf 100617059360903)) (node (lf 96218677297294) (lf 1794139) (lf 3522875) (lf 96218677297294))) (node (node (lf 5301723143) (lf 12953542837) (lf 13282196226605859799080) (lf 3539327)) (node (lf 981870491076804746) (lf 50033081278475) (lf 64329148424243) (lf 119859653066816)) (node (lf 15637815465) (lf 7718199315) (lf 3227907) (lf 15637815465)) (node (lf 1080961229026328744) (lf 51133398229021) (lf 3260747) (lf 1080961229026328744))) (node (node (lf 12013723795) (lf 1135012671697354924) (lf 1925227) (lf 85772107743256)) (node (lf 1318945) (lf 7315628109) (lf 68727329415253) (lf 123159932829786)) (node (lf 129204361715851) (lf 14295916693) (lf 3359007) (lf 129204361715851)) (node (lf 133602810945683) (lf 8265136760400524181660) (lf 3539291) (lf 133602810945683))))) (node (node (node (node (lf 1138823) (lf 837769598330101906) (lf 15034171598) (lf 3440993)) (node (lf 10182981059645553156114) (lf 1441222253865271328) (lf 1630362445917274154) (lf 119856968712216)) (node (lf 6509830169) (lf 15906513101) (lf 13724936101522781667380) (lf 136354072559706)) (node (lf 1053944578930204810) (lf 14832803989) (lf 3522847) (lf 1053944578930204810))) (node (node (lf 13355901063) (lf 1396146674501828646) (lf 1859683) (lf 3285391)) (node (lf 10330573028833030774804) (lf 6912794631) (lf 139104396091627) (lf 131951865233436)) (node (lf 56628003282983) (lf 13893197967) (lf 13872528070709319761976) (lf 138554169589866)) (node (lf 25841409253391) (lf 5973286937) (lf 3277107) (lf 25841409253391))) (node (node (lf 13624270987) (lf 66524816023605) (lf 128108608413863) (lf 3187075)) (node (lf 6107127827) (lf 14564335817) (lf 13577380161132188991536) (lf 105565599039546)) (node (lf 1035927981531660455) (lf 132506252353737) (lf 8658067569) (lf 1035927981531660455)) (node (lf 62125695688745) (lf 1558296054712582170) (lf 3473729) (lf 62125695688745))) (node (node (lf 113259295359110) (lf 16980074677) (lf 136904835915945) (lf 1523770)) (node (lf 10537361557) (lf 129206509478091) (lf 1666395090623021106) (lf 133053792796736)) (node (lf 32438747488267) (lf 5973385299) (lf 3449251) (lf 32438747488267)) (node (lf 32439284441139) (lf 105181121517887267174711324) (lf 3244369) (lf 32439284441139)))) (node (node (node (lf 1105927) (lf 1482805) (lf 12987084341976316444752) (lf 3162467)) (node (lf 117108525703317) (lf 12953452704) (lf 129207851638955) (lf 131951596797976)) (node (lf 106113677893785) (lf 1695823) (lf 139104664576213) (lf 131956428636256)) (node (lf 7315234859) (lf 188022394601542) (lf 3309861) (lf 7315234859))) (node (node (lf 109962438189190) (lf 100617327796375) (lf 194621209395299) (lf 3359091)) (node (lf 119307817394327) (lf 126457663258823) (lf 139104127639725) (lf 136351119769646)) (node (lf 56628003266567) (lf 53331750412365) (lf 16712106200) (lf 136355683172466)) (node (lf 1360112928808026126) (lf 136903762026649) (lf 3506487) (lf 1360112928808026126))) (node (node (lf 7453250302387237781643) (lf 1531963) (lf 127558852591782) (lf 3416479)) (node (lf 85232590957988797898440714) (lf 14564270217) (lf 132507057856689) (lf 126456320278586)) (node (lf 3825541159) (lf 1080987069898670280) (lf 8658034785) (lf 3825541159)) (node (lf 106114751783085) (lf 14698504347) (lf 3227973) (lf 106114751783085))) (node (node (lf 3422773267) (lf 12953493661) (lf 132506789159081) (lf 1835104)) (node (lf 8117288054694580748428) (lf 129207314768011) (lf 133605898215603) (lf 123159127523406)) (node (lf 102816082665643) (lf 7852466261) (lf 3383707) (lf 102816082665643)) (node (lf 63225878437907) (lf 121510733389981) (lf 3473751) (lf 63225878437907)))) (node (node (node (lf 9597689991) (lf 7852171285) (lf 15101305049) (lf 3457383)) (node (lf 100615582834835) (lf 1745097) (lf 1062978719843958954) (lf 100066027552796)) (node (lf 123156108116120) (lf 1504246261309063182) (lf 1135043461982863540) (lf 128658296356966)) (node (lf 15906218155) (lf 1777753) (lf 3260715) (lf 15906218155))) (node (node (lf 5033287691) (lf 100617260679318) (lf 16242262243) (lf 3539315)) (node (lf 972861642219094152) (lf 1646665) (lf 132507057627309) (lf 119858981978166)) (node (lf 127005338443943) (lf 62128917192783) (lf 1711438235534524524) (lf 127005338443943)) (node (lf 96768768688294) (lf 136903761928345) (lf 3359035) (lf 96768768688294))) (node (node (lf 3154239499) (lf 1414162721943142426) (lf 66528037642313) (lf 3441023)) (node (lf 120407060603019) (lf 50033081294923) (lf 132506990543024) (lf 136351925076026)) (node (lf 11342766217) (lf 7718215763) (lf 8657838145) (lf 11342766217)) (node (lf 132504104607919) (lf 53332555816989) (lf 3342663) (lf 132504104607919))) (node (node (lf 12013707411) (lf 16980123805) (lf 1080992019110232232) (lf 1982578)) (node (lf 157232310468622) (lf 6241755211) (lf 133605831098546) (lf 133054732320846)) (node (lf 129205167038635) (lf 14564368595) (lf 3244315) (lf 129205167038635)) (node (lf 100617462112403) (lf 139103322218701) (lf 3391835) (lf 100617462112403)))) (node (node (node (lf 10134610055) (lf 1482901) (lf 15101272225) (lf 3309929)) (node (lf 100065759912070) (lf 5302198343) (lf 68726792478765) (lf 119857237147676)) (node (lf 1482921) (lf 114912858300559) (lf 2039929) (lf 138553901154406)) (node (lf 1941677) (lf 6510288969) (lf 3440943) (lf 1941677))) (node (node (lf 9597722763) (lf 66524816023607) (lf 1612345848116297766) (lf 3375481)) (node (lf 3959660571) (lf 7047159881) (lf 1135039063399170220) (lf 131953610063926)) (node (lf 127005875364007) (lf 132505178595533) (lf 16980549853) (lf 127005875364007)) (node (lf 1450033) (lf 51133398278171) (lf 3350935) (lf 1450033))) (node (node (lf 5301985295) (lf 12953542829) (lf 136905372803303) (lf 1245208)) (node (lf 981886983751221386) (lf 58829174300683) (lf 63228563054643) (lf 123158187999296)) (node (lf 15637749897) (lf 12470512453668838203410) (lf 3260675) (lf 15637749897)) (node (lf 1080969475564880044) (lf 68725718605853) (lf 3342667) (lf 1080969475564880044))) (node (node (lf 14161207443) (lf 1135009372759752860) (lf 59930564976683) (lf 100065759117336)) (node (lf 2214830105) (lf 14027432139) (lf 68727329415221) (lf 126458467762266)) (node (lf 129205167022219) (lf 14832836821) (lf 3408159) (lf 129205167022219)) (node (lf 102816619585683) (lf 9298154428528259072156) (lf 3244381) (lf 102816619585683))))) (node (node (node (node (lf 1204359) (lf 1089973376620331187) (lf 1843297) (lf 3490145)) (node (lf 86321931657363) (lf 1441222253865205792) (lf 1630361895557480490) (lf 123155503644696)) (node (lf 6510092321) (lf 15906611405) (lf 139104933028083) (lf 138553095848026)) (node (lf 1053944579064422538) (lf 16443416725) (lf 3178789) (lf 1053944579064422538))) (node (node (lf 13356032135) (lf 170428060852274) (lf 63229100089443) (lf 3375473)) (node (lf 10330573028833030774792) (lf 12027736546106405347334) (lf 132507057873101) (lf 133051376877596)) (node (lf 56628540153895) (lf 13893165199) (lf 136905641238745) (lf 133057014022256)) (node (lf 1360113478899417126) (lf 8120901657) (lf 3309875) (lf 1360113478899417126))) (node (node (lf 11476885643) (lf 66524816023593) (lf 127558852821190) (lf 3219847)) (node (lf 3959644171) (lf 15638077641) (lf 13577380161132188794928) (lf 113262180548666)) (node (lf 1035923583082487942) (lf 1008921229322191048) (lf 8658067553) (lf 1035923583082487942)) (node (lf 62126769446959) (lf 1558295504352788506) (lf 3522881) (lf 62126769446959))) (node (node (lf 113261375774858) (lf 12550774941) (lf 128108608430249) (lf 1572928)) (node (lf 10805813389) (lf 129207314784459) (lf 134706483716307) (lf 136352327729216)) (node (lf 58827831894059) (lf 6241820755) (lf 3482023) (lf 58827831894059)) (node (lf 63225878454323) (lf 139103053766869) (lf 3342675) (lf 63225878454323)))) (node (node (node (lf 4764803079) (lf 3825639475) (lf 12987084341976316444704) (lf 3309923)) (node (lf 117110136348821) (lf 630857) (lf 129758144512202) (lf 133051108442136)) (node (lf 123705863938201) (lf 44535523106831) (lf 139104933028053) (lf 133055940280416)) (node (lf 7315267629) (lf 22951952466) (lf 3326245) (lf 7315267629))) (node (node (lf 109962438312073) (lf 12282380454) (lf 133606435250403) (lf 3391859)) (node (lf 720660063086346376) (lf 113263121064070) (lf 130307900154029) (lf 102266795671606)) (node (lf 56628540137479) (lf 62127843434573) (lf 16712007896) (lf 138554706460786)) (node (lf 97318524510375) (lf 136904298930377) (lf 3522871) (lf 97318524510375))) (node (node (lf 112711552966797) (lf 172627285393450) (lf 127008761233574) (lf 3359103)) (node (lf 102814874558611) (lf 15638012041) (lf 132506789224625) (lf 128655343566906)) (node (lf 7046766631) (lf 1080987069898653896) (lf 8658034753) (lf 7046766631)) (node (lf 132503030849709) (lf 990912328639266970) (lf 3260741) (lf 132503030849709))) (node (node (lf 5570256915) (lf 16980123829) (lf 136904835670185) (lf 1884262)) (node (lf 2214813711) (lf 981897982156300426) (lf 134156727894226) (lf 126457662455886)) (node (lf 96218878664843) (lf 7852499029) (lf 3244303) (lf 96218878664843)) (node (lf 11289668611578937106450) (lf 139103053766813) (lf 3490135) (lf 11289668611578937106450)))) (node (node (node (lf 10134560903) (lf 1482931) (lf 15101305041) (lf 3506535)) (node (lf 100615582834823) (lf 1745101) (lf 129207784521898) (lf 102265050841116)) (node (lf 123158188531868) (lf 1504246261309030414) (lf 1117027414004367540) (lf 131956831289446)) (node (lf 1450157) (lf 6510288981) (lf 3309867) (lf 1450157))) (node (node (lf 2885902347) (lf 35737953558581) (lf 1892455) (lf 3309941)) (node (lf 972865490711134344) (lf 5436416071) (lf 1135039063399415980) (lf 123157516910646)) (node (lf 100616656707719) (lf 62128917192781) (lf 1711438235534524508) (lf 100616656707719)) (node (lf 96768768688270) (lf 1117015867454554312) (lf 3391803) (lf 96768768688270))) (node (node (lf 5301723147) (lf 12550824107) (lf 66528037642281) (lf 3473791)) (node (lf 120409073868947) (lf 58829174317131) (lf 132506722107568) (lf 138550948364346)) (node (lf 15637749927) (lf 7718264915) (lf 3162371) (lf 15637749927)) (node (lf 132504104607917) (lf 68725718605909) (lf 3162443) (lf 132504104607917))) (node (node (lf 14161191059) (lf 16980025501) (lf 1117020816129196200) (lf 2031736)) (node (lf 19193397262) (lf 7315497035) (lf 2007157) (lf 136353267253326)) (node (lf 102816082649227) (lf 14832804051) (lf 3277083) (lf 102816082649227)) (node (lf 133602945179827) (lf 123709890863261) (lf 3440987) (lf 133602945179827)))) (node (node (node (lf 11208351879) (lf 2007221) (lf 15101206689) (lf 3342697)) (node (lf 100065692762246) (lf 6912811079) (lf 68727060930637) (lf 123155772080156)) (node (lf 1482925) (lf 14027448519) (lf 66528305946681) (lf 131957099724906)) (node (lf 1433647) (lf 8120967257) (lf 3457327) (lf 1433647))) (node (node (lf 11476770955) (lf 31339772715033) (lf 1612345848116068390) (lf 3424633)) (node (lf 6107144219) (lf 14027399367) (lf 1974385) (lf 133053121708086)) (node (lf 127005338427527) (lf 132505178595529) (lf 139104597410012) (lf 127005338427527)) (node (lf 35737416622125) (lf 50033349713947) (lf 3375425) (lf 35737416622125))) (node (node (lf 9961593105863866925062) (lf 12953542813) (lf 132506789404873) (lf 1277980)) (node (lf 1286173) (lf 58829979607051) (lf 1666395641519816786) (lf 126456722931776)) (node (lf 1044931881915957384) (lf 133605361361107) (lf 3293443) (lf 1044931881915957384)) (node (lf 1080969475564880040) (lf 68725987057749) (lf 3457359) (lf 1080969475564880040))) (node (node (lf 12013756563) (lf 1581121) (lf 58830516477995) (lf 102264782405656)) (node (lf 4362346525) (lf 14832738507) (lf 68727597867093) (lf 128657491050586)) (node (lf 837765199746654346) (lf 16443449557) (lf 3440927) (lf 837765199746654346)) (node (lf 133603213631667) (lf 1843419) (lf 3318163) (lf 133603213631667))))) (node (node (node (node (lf 1204363) (lf 1089971177462849682) (lf 53332555800657) (lf 3514795)) (node (lf 99516071190675) (lf 11806492703664302850080) (lf 130307900334251) (lf 126454038577176)) (node (lf 35736342732825) (lf 15906480269) (lf 136905641320661) (lf 126458870415456)) (node (lf 1417261) (lf 9003002018649834406036) (lf 3195173) (lf 1417261))) (node (node (lf 7305658333200028598407) (lf 170428060852262) (lf 194620672491619) (lf 3457393)) (node (lf 119307280507029) (lf 127007486189767) (lf 132507057873069) (lf 136349911810076)) (node (lf 30239724199943) (lf 936862535504150670) (lf 136905574121688) (lf 136355548954736)) (node (lf 1360113478899417102) (lf 136904298930389) (lf 3359031) (lf 1360113478899417102))) (node (node (lf 13624369291) (lf 66524816023577) (lf 127558852821158) (lf 3375485)) (node (lf 6107127819) (lf 14027399305) (lf 13577380161131920359472) (lf 119859250413626)) (node (lf 1035927981128999046) (lf 1080978823360118984) (lf 8658067521) (lf 1035927981128999046)) (node (lf 62126769446957) (lf 14832853203) (lf 3547567) (lf 62126769446957))) (node (node (lf 113261375774854) (lf 16980074669) (lf 136905372803273) (lf 1687630)) (node (lf 10537312397) (lf 129206375243915) (lf 134706483716275) (lf 138551351017536)) (node (lf 10994520702001000833034) (lf 7852433491) (lf 3514795) (lf 10994520702001000833034)) (node (lf 32439284424723) (lf 121510733455517) (lf 3359063) (lf 32439284424723)))) (node (node (node (lf 2617368583) (lf 7852171315) (lf 12987084341976316379168) (lf 3342691)) (node (lf 954862087250813074) (lf 178126521466952) (lf 129758144512170) (lf 136349643374616)) (node (lf 123708011454621) (lf 43435743043599) (lf 139104933028021) (lf 136354475212896)) (node (lf 11879686315) (lf 22951952454) (lf 3309863) (lf 11879686315))) (node (node (lf 1138699) (lf 12282380438) (lf 15705358563) (lf 3424627)) (node (lf 7969714099905612644488) (lf 126457260597382) (lf 139104396091597) (lf 105565330604086)) (node (lf 10847144907794660253702) (lf 53331750412361) (lf 2072701) (lf 138555109113976)) (node (lf 96218744414351) (lf 123709622395033) (lf 3211577) (lf 96218744414351))) (node (node (lf 112161729912970) (lf 172627285393434) (lf 1908841) (lf 3383707)) (node (lf 120407060603027) (lf 8560262142083443769480) (lf 132506990739664) (lf 131953878499386)) (node (lf 3825606697) (lf 1728595) (lf 8657969249) (lf 3825606697)) (node (lf 106114751783081) (lf 1810525) (lf 3293509) (lf 106114751783081))) (node (node (lf 10134659219) (lf 12953428125) (lf 1117024664621465800) (lf 1917034)) (node (lf 157232310468622) (lf 1053962173263995018) (lf 134156727894194) (lf 128656685744206)) (node (lf 129204361732267) (lf 6241820693) (lf 3277077) (lf 129204361732267)) (node (lf 11289920815357093109778) (lf 139103322218709) (lf 3539287) (lf 11289920815357093109778)))) (node (node (node (lf 11208302727) (lf 12148170901) (lf 15101304993) (lf 3539303)) (node (lf 83573018345606) (lf 14228750536) (lf 1941613) (lf 105563585773596)) (node (lf 160532187676712) (lf 1504245711217672206) (lf 1135041812513849524) (lf 133056342933606)) (node (lf 15906250925) (lf 8120901717) (lf 3359023) (lf 15906250925))) (node (node (lf 5033385995) (lf 31339772813337) (lf 57731273252903) (lf 3342709)) (node (lf 972865490711117960) (lf 5973286983) (lf 1080994218401956012) (lf 126456051843126)) (node (lf 127005875314855) (lf 62128917192777) (lf 1711438235534458972) (lf 127005875314855)) (node (lf 96768768655502) (lf 1008925627771322520) (lf 3506491) (lf 96768768655502))) (node (node (lf 3154239495) (lf 102816283967642) (lf 13282196222757367775272) (lf 3506559)) (node (lf 120409073868939) (lf 58829979639883) (lf 1990771) (lf 113262583201856)) (node (lf 11879653513) (lf 6107586579) (lf 3187075) (lf 11879653513)) (node (lf 132504104607913) (lf 68725718605901) (lf 3244363) (lf 132504104607913))) (node (node (lf 10403111059) (lf 16979959965) (lf 1117024664621220008) (lf 2064508)) (node (lf 19193348110) (lf 6241787981) (lf 68727597867123) (lf 138552290541646)) (node (lf 129205167055019) (lf 16443416787) (lf 3326235) (lf 129205167055019)) (node (lf 133603213615283) (lf 139103322218653) (lf 3490139) (lf 133603213615283)))) (node (node (node (lf 13355835527) (lf 16443154581) (lf 123709622460577) (lf 3391851)) (node (lf 1253401) (lf 6912860231) (lf 68727060930605) (lf 126454307012636)) (node (lf 12081004712) (lf 114912858267791) (lf 13872528070710125199448) (lf 133056611369066)) (node (lf 26941189349391) (lf 6510288921) (lf 3506479) (lf 26941189349391))) (node (node (lf 10403045515) (lf 66524279136281) (lf 1612345298024710182) (lf 3449251)) (node (lf 50031738724379) (lf 14564270279) (lf 62129454063665) (lf 136351656640566)) (node (lf 127005875298439) (lf 132506252353743) (lf 3129472) (lf 127005875298439)) (node (lf 62125695688749) (lf 1558296054712647754) (lf 3408193) (lf 62125695688749))) (node (node (lf 113811198697611) (lf 16980123835) (lf 132506789404841) (lf 1425454)) (node (lf 51129505521691) (lf 12175256455500821782538) (lf 1666395641519816754) (lf 128655746220096)) (node (lf 1400875) (lf 119860996235410) (lf 3326211) (lf 1400875)) (node (lf 1080969475564863656) (lf 68725987057741) (lf 3490127) (lf 1080969475564863656))) (node (node (lf 14161240211) (lf 35737953509409) (lf 1630362445917470794) (lf 105563317338136)) (node (lf 6509830173) (lf 15906480331) (lf 68727597867061) (lf 131956025983066)) (node (lf 1053944579064430763) (lf 14564368533) (lf 3473695) (lf 1053944579064430763)) (node (lf 133602945163411) (lf 1843407) (lf 3375457) (lf 133602945163411))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1cc632f81c50cc9 0xa5a399c3330621 0x193c2bc47358586 0x166a39bc5bd0af3) (w 0x1ce6308859b8c7e 0x1cee38384510e1d 0x3c239ec64f0b79 0x1d06082873f8192)) (q (w 0x17123a1c7030da6 0x18fc31e45c58ad2 0x1b223a2c5c10c7b 0x10b422247478192) (w 0x165e32785968e93 0x147a301c63f0c05 0x15e42ff474b88a2 0x15ac326853e8e9b))) (q (q (w 0x17fa3a7c63b0ad7 0x193c32647518c9e 0x1d5629f87538bfe 0x193c2d947578822) (w 0x184e2b286128b67 0x55423b4759887e 0x193432786248eb7 0x160e2b485828ebb)) (q (w 0x6923afc1770371 0x4e411847618252 0x18923b2c0950ec7 0x1d3c29045978b2e) (w 0x1d9e32b853e8e9f 0x15fa3b4c5810ace 0x3ca3b5c59d0c52 0x5940d3476d8192)))) (q (q (q (w 0x1dc6082866a8edf 0x12423b9c2010011 0x129c3bac1b50086 0x16f23bbc16f039a) (w 0x128c26745b38b66 0x1dee28284f08ef3 0x3d23bec4a30919 0x1b5239bc2850e6e)) (q (w 0x1b0a3bfc6e704ba 0x1dfe3bf827304d2 0x1806324864b0c01 0x18123c0c4670a4d) (w 0x18a42ee46058c0e 0xa2a3c1c6550bbb 0x181c2ef478583ae 0x1e1e136811e8bbf))) (q (q (w 0x1e26145819503ae 0x222b1c5630b51 0x22067c0cf01a6 0x17c2066c0cd01a2) (w 0x1e2e2ff85f18c9e 0x15ec2dac64b0b69 0x1e3e2a387108f1b 0x9ea2f8c5f10c8d)) (q (w 0x17423c8c28b032a 0x1e4e2c6828f0ac2 0xa5a329c6530a7d 0x16723cac3f307de) (w 0x170c0d487978aca 0x169e32785a68f33 0x93a3a2c7450a41 0x159c2d5479b83c2))))) (q (q (q (q (w 0x1e7631f85e88b57 0x1e861c7879f8afa 0x18ec2f3c64f0bcd 0x1e962b1857c8f47) (w 0x14fc2ce86290ca9 0x16823d4c1a90f4f 0xfa414b45a18ad2 0x1ad41ce86be87d3)) (q (w 0x1eb62f385fe8f57 0x16023d7c64b0c91 0x55408f45678ace 0x1b6c11d870e8b03) (w 0x19142c347b18d6a 0x47a2c3c1170b5e 0x72c08f45af839e 0x1ece2e4828e8c8b))) (q (q (w 0x158608b85610b19 0x19122c6c5050a55 0x14242c04645839e 0x6ca3dac52b0a5a) (w 0x5dc24847b782ee 0x1eee28284ee8f73 0xa123dec42d091d 0x192c2f947998f32)) (q (w 0x1c6c22d87288f7f 0x1f0e2ee857e8f83 0x1f162a285410e1d 0x1f1e2a4854f0e1d) (w 0x1f26099845f0895 0x1f2e35a854b0d7d 0x16a23e6c6130bd5 0x56408f459b8b36)))) (q (q (q (w 0x14ac296821d0b53 0x44414583b1032a 0xe0c07480908f9f 0x15fc07a40e98436) (w 0x8b210dc59d0aca 0x1e8407a4383842a 0x1f4603780e88b3b 0x1f4e09d83830c89)) (q (w 0x6e23eac13b0895 0xd5437d47d78276 0x19323edc7170fb3 0x1cf629f82850e7a) (w 0x1b8a3eec1750371 0x10f23efc6d906aa 0x109438447e188a2 0x1f9610b80908fc7))) (q (q (w 0x1f9e34e80bd0df1 0x1fa6383854b0e31 0x11d210dc21b0351 0x1fae26984d1058a) (w 0x1fb609881cf036d 0x3d232bc6070cad 0x152c39347ef8ed2 0x8ba3e3c7c70e16)) (q (w 0x13523f8c09303f6 0x189a3f9c2c30592 0x124421945658aca 0xf6c37c4627808e) (w 0x12423fac69d0e22 0x12ea3fbc1910336 0xa541a647f98606 0x594128434d8526)))))) (q (q (q (q (q (w 0x18be31f862e8ff7 0x12e2315c64f0c55 0x193e26a84d10606 0x47a3fec63b0a45) (w 0x16f414147ff831e 0x166e2cd81aa9003 0x1614401c6430aa9 0x18b2402c1170002)) (q (w 0x5940d5462d8c96 0xdfe1bf8090900f 0xa12165c2cb0055 0x8ec36f48098b7a) (w 0x1554000480b8e42 0x13dc27045558aae 0x20360c781828aaf 0x6da407c1d1023d))) (q (q (w 0x47a406c1b9101a 0x8ec347481184c2 0x16cc12848138472 0x1b4c0b286aa8b67) (w 0x81e10a82068d57 0x16e219ec33d052d 0x13dc29a45698ad2 0x2056094843e8b73)) (q (w 0x11e02280470929 0x205e02080430929 0x14f240cc4a3091d 0xf941f4481b8946) (w 0xfa6314862087cb 0x18860c881950369 0x1452314c1510369 0x93a28ac53d043a)))) (q (q (q (w 0x594241481d83d2 0x187e325861e903f 0x932410c2150405 0x165c0d348238ad2) (w 0x175632185d48b2f 0x47a412c4f70ded 0x714338482784e2 0x20ae39886709053)) (q (w 0x13ba416c4990a6d 0x87408f482f8a32 0x1b92419c53d1063 0x12642624835847e) (w 0x184631f8610906f 0x133c269815908e9 0x20e61d682968c7f 0x76a41dc3a50a41))) (q (q (w 0x14b20edc1dd0232 0x56429641dd889e 0x120e1f48482907b 0x172241fc19b0ff1) (w 0x172614780011006 0xfea401c21d0a31 0xa5a1fdc25f04ba 0x7f411948418686)) (q (w 0x21160fe82569087 0xa2a3c9c793022d 0xdf429e4847832a 0x15142a986e69093) (w 0x213615f82ac9097 0x22427c38109d9 0x1462428c03f003a 0x1d34206485386fa))))) (q (q (q (q (w 0x13ca42bc0f110ab 0x7cc117485983fa 0x2176325857a90b7 0x1d3a42fc78d01e5) (w 0x1d54206486189ee 0x21963df865090c7 0x1722433c53f077e 0x112a169c2d305b2)) (q (w 0x942434c2c5057a 0x2ec078886b8f1a 0x21be2a3828290db 0x1d162a687450505) (w 0x11fa438c1d709a1 0x116c26a48738932 0x17ce42e85f290eb 0x21761ab83510b91))) (q (q (w 0x21de1d783a9052d 0x20e243cc44f09a9 0xd044204839874e 0xb5c05e83c29083) (w 0x240b6811e90f7 0xa5a43ec13d0266 0x21fe3f984d10966 0x6e2440c0bb01e1)) (q (w 0x1e2c20646298c52 0x7f4277478b8782 0x16ae2d585ec9107 0x10323d2c7a50449) (w 0x3d22f4c5e90c06 0x3c2301c38d0f3e 0x117c22347a18f42 0x195c2f64885826e)))) (q (q (q (w 0x14fa32bc38f0a7e 0x64c0be48878ca2 0x222e1f088629113 0x218a446c1350461) (w 0x192c328488f87a2 0x192e29f86498c92 0x174414746518a62 0x224601580b68ba3)) (q (w 0x1252449c4c90a4d 0x102a44ac4bb0326 0x17b2326c64d0ea2 0x192429b45ed8c0e) (w 0x1c0be46498a7e 0x225e2b486588ea3 0x16b244cc53f04a6 0x89432c85ad8b8e))) (q (q (w 0x42443145c78a7e 0x22762d682289137 0xc9a44fc74d01e5 0x840a242af855e) (w 0x14fa450c22d045e 0x114421c475d8eba 0x229603d822e9147 0x13ba453c4630a59)) (q (w 0xab2454c50903ea 0xa3a455c2ed0006 0x9415645cb8b96 0x22be22288ad888e) (w 0x1d6e222875b0899 0x149a458c2550405 0x141429e48b388b6 0x22de0ac8472916b))))))) (q (q (q (q (q (q (w 0x13c245cc15508e5 0xf0a45dc50903ea 0xcc17048bd8192 0x173e2e7828e8067) (w 0x13b427982190a31 0x230631a8500917f 0x10e421f814d08b1 0x1936326853e9187)) (q (w 0xb4a462c469023d 0x17da463c35706a2 0x225c29f45f78c0e 0x232614a8346912f) (w 0x123c246804905d9 0x225e44b824e9197 0x233628583ef0a79 0x103a467c1d5023d))) (q (q (w 0xf023a9c53f0ea6 0xc42432c53f10ca 0xa7c39948d1853e 0x234e03c80088e67) (w 0x14fa46ac45b099d 0x8411647838f06 0x1cc3f248d7845e 0x20ae13e882a8fcb)) (q (w 0x22323a5c5490e95 0x157400048d9812a 0x157e2af80008abb 0x22acc5590001) (w 0x161408b40018ab6 0x16162c481168ab7 0xa3a08bc58b022d 0x196429f428f8b9a)))) (q (q (q (w 0x14fe32a853e8b13 0x182a2b8c6070ae1 0x18e430c458b8c86 0x156631c85588b9b) (w 0x172a2c2c6390b09 0x188c2c945cb8c72 0x176631185d88b27 0xa3a000c6230001)) (q (w 0x17f42ae428f8c46 0x173e2fe85ce8abb 0x157a2bbc5bb0aed 0x151c140455f8b76) (w 0x17f602286268b77 0x223a303c0fb10d9 0x1f3421c460b8a8a 0xe841cb85ce8c33))) (q (q (w 0x194c3ce83908c47 0x18e6284811e8c4f 0x512321c2d711a1 0x65408f4655802e) (w 0x1f3618284d28cb3 0x1312436c56b0b79 0x75c08f488f8eba 0x3c246dc1d511a3)) (q (w 0x12bc31f48dd817a 0x213e1ba884e91bf 0x2386277837709e5 0x238e18b87c301e5) (w 0x133c26a81970971 0x239601e80ea8973 0x1722473c5071165 0x221a474c2a10536))))) (q (q (q (q (w 0xf6c43d48eb8f7e 0x23be03d835e91db 0xa1a478c08106bd 0x157c2f248f390da) (w 0x23de1a784f091eb 0x16402a829b10b9 0x23e607a838d071e 0x8b247dc4990c91)) (q (w 0x126444748fd8882 0x23fe0a8822c911f 0x239a480c76901e1 0x117c08f48e7874e) (w 0x24162b380f09207 0x14d2483c5f10781 0x21b414149098c8e 0x2fc48385349217))) (q (q (w 0x243614d82d2920f 0x187230dc5cf0c35 0x128c465461d8abe 0x24462e28282921f) (w 0x188c30649138bde 0x241e1ed8906922b 0x1e4a48bc26b023d 0x76224fc49f093a)) (q (w 0x130248cc28b032a 0x174c152491b8eba 0x143429e42a58abe 0x247622d88ae8ba7) (w 0xf0248fc4f50a55 0x2292490c0bd07b6 0xb5c43348a58102 0x248e02c85c890cf)))) (q (q (q (w 0x2122326c3330c99 0xb14268484986f6 0x10b445f492589a6 0x24a6216848c924f) (w 0x147c29182110a05 0xbdc17983108a07 0xaa615480089257 0xf8e2e585fb07c5)) (q (w 0x12322fdc60d084d 0xc42496c4a505ca 0x11fa019c3150066 0x47a188c2f905e6) (w 0xb04223492f8432 0x4640a04931889a 0x81e10382569267 0x24d616182c90ef1))) (q (q (w 0x24de0e482450b75 0xa0249cc29f0715 0x13f424f82450392 0x91629b853509fe) (w 0x125424681730975 0x2d43e880b689fb 0x24ee24e84c08fa3 0x117425c493d865a)) (q (w 0x7f411644b98522 0x2424a0c121127f 0x1be05a80b700de 0xc4a4a1c267023d) (w 0x98c4a147c38f86 0xfac1f38296928b 0xfae27a852887cf 0x5a62c2859102d1)))))) (q (q (q (q (q (w 0x17543d941898312 0x115e30d84568b0b 0x111c22280250281 0x186e1c9852a8b23) (w 0xd641c8494790c6 0x252e252848c9293 0x11124a6c467052d 0xe54205494f88c2)) (q (w 0xafc457495187ba 0xeac14b4953888a 0xc0439a49558766 0x119c296473586f6) (w 0x256625284ce92af 0x224adc50f0a51 0x157c2ed40d581aa 0xc54019805500b2))) (q (q (w 0x1372019c29f1292 0x8ca2edc6530c5e 0x87428b495d83f6 0x2586234852c92bf) (w 0x224b1c8410ef1 0x7c408f496583f6 0x13524b4c13712cf 0x8c426496b8652)) (q (w 0x2566420895892db 0x245a4b7c5090a55 0x7dc278497184de 0x12bc45a49738a12) (w 0x23c42774975852e 0x7f445048f189da 0x25e6252829692ef 0x20c24bdc2e3052d)))) (q (q (q (w 0x14aa4bec159032a 0x1434295497f8a22 0x11a422d81449303 0x174e2e982969307) (w 0x261614b84a90a29 0x1e1a171c2e31295 0xa4c1fc494b84e2 0x71c0e4856087f3)) (q (w 0x23062e788c0838f 0xcf24c3c50709d9 0x212414b433b8676 0xaa19ec4a3126a) (w 0x66c2694935802e 0x21c24c5c1d51313 0x80412b498d88be 0x26462d181ec931f))) (q (q (w 0x1724c9c45b0a59 0x18d202ec5590ada 0x17b4318456d8b9e 0xa5425785148c63) (w 0x18d6153894e8a2b 0xa1a4a7c4630a51 0x16f42088523097e 0x194c2b586050c7a)) (q (w 0x66402745238ece 0xd541c6404f81d6 0x265e27b8744932b 0x2612301c3550c05) (w 0x78411649858f2a 0x266e287852a9333 0x9424cec4a90a79 0x96408f499f8ad2))))) (q (q (q (q (w 0x268e1be85169343 0x2fc1e049a58a52 0x26a6216875a934f 0x95a4d5c2470d7d) (w 0x10b424a49ad82ee 0x114c22a849e935f 0x1156132881088a7 0x15722d9c5b30509)) (q (w 0xa5a408c0c3018e 0xa0a4d8c3f507e2 0x70408b42418482 0x85412b49b3837a) (w 0xdf41b984ec936b 0x26e60bc804a936f 0x6d24ddc42d136d 0xdcc1af49bd839a))) (q (q (w 0x18a40a381b8937f 0x270e099811e9383 0x27161d389591071 0x23ba4e3c133088d) (w 0xbfc17648ef86e6 0x140a4e4c495091e 0x154c3b345038ada 0x272e0aa81468adb)) (q (w 0x2256494842d1129 0x6ca4e6c2c9052d 0x96c4d049cf8266 0x274e0ca84d293a3) (w 0x6a24eac0bd01e5 0x184421d49d78242 0x275e2d089d693b3 0x276e08c81cd0fd5)))) (q (q (q (w 0x165e41b81650b2d 0x80a41bc2fb0689 0x277627984ed0432 0x8c24efc193023d) (w 0x64c26849e18276 0x11340aa814093c7 0x222424649e5888a 0xb242254889892a)) (q (w 0x4ac091880493cf 0x20160f484e08247 0x6924f4c62d09c1 0x7a411149eb8b42) (w 0x27b6232811e8447 0x12ea4f7c53b12bd 0x7c22649f18336 0x4844cc49f3803a))) (q (q (w 0x27d622d84469333 0x25e243cc32910f1 0x109426f49798fe6 0x27e623384ce93ef) (w 0x124a4fdc9cd0a51 0x14f417e82151162 0x13b404089fb0952 0x14ac4db850509de)) (q (w 0xbfc24a42fd8a0a 0x16c33342ff891e 0x27f614f83148927 0x22c23d3c7a70355) (w 0x20416484730236 0x1fba458c4ef09da 0x182c36c49ff80b6 0xb2417f82969403)))))))) (q (q (q (q (q (q (q (w 0x1dc43324a03936e 0x14a44588a02940b 0x1b1405d86989163 0x1b3c05d86a29407) (w 0x28261f0840c940f 0x12b42318215023d 0x1004494889512a6 0x13b417e88f10792)) (q (w 0x22c645889b709de 0x22c4478892d13f5 0x129c24748b1936e 0x282e2c180f293f7) (w 0x123a458c8b10a55 0x16224f8c2ff13e2 0x16c36b48239046 0x59c2ae8594941b))) (q (q (w 0x6d442881b28b2b 0x4e404a823290a3 0x241e27b8906941f 0xab2508c19104ad) (w 0x10b42264a139262 0x285e14f86dc942b 0xd7a50cc2990899 0x66c29e437586ea)) (q (w 0x6e40b7880c9437 0x287e25889da943b 0x28860b784ab091d 0x1aa2511c621023d) (w 0x1352512c3d107a6 0x9bc08f4a279082 0x1b241e986949453 0x28b625184d09457)))) (q (q (q (w 0x19ba517c3d10d81 0xf843824a3185ae 0x1bca512ca250d36 0x13dc3394a33904a) (w 0x17a44ca4a358cee 0x28de21286b68bd3 0xdfe05a837f0159 0x191251cc1771391)) (q (w 0x5dc24a4a3b84b2 0x23de27a88f6947b 0xd7a3faca250fe9 0x840db4a2587fa) (w 0x29064698a3f8036 0x47a521c231045a 0x291e0e88a45839a 0x22e2524c16f13f5))) (q (q (w 0x292e294852b0592 0xdf414988b90a59 0xd2a526ca4b0a2e 0xd121a4c3490522) (w 0x65c0d9434b852a 0xccc2074a4f8326 0x6dc020818294a3 0xa4c42084b894a7)) (q (w 0x295e10e881a94ab 0x226a52cc45b09a1 0xb5c1e1489b8aa6 0x150c24c891a94b7) (w 0x29760b284809237 0x297e16482bf0e91 0xd7a530c463088d 0x22531c2ad000a))))) (q (q (q (q (w 0x117414b4a6585d6 0x152c397445d894a 0x1b6a3e2c7c50e22 0x14fa3c7c84b0f1e) (w 0x19f23acc4250eb2 0x19ea425c6d3074a 0xa2a533c6bf074a 0x1a124bec52d12fa)) (q (w 0x1c3a534c39d074a 0x29a6534868f073e 0x2322535c1cf0515 0xb5c39148c98526) (w 0x29be1cf868094db 0x1c32538c2190459 0x6ca539c68d073e 0x1e410440418082))) (q (q (w 0x47a53ac231045a 0xb1c0154a778262 0x1dd60bc877494f3 0x124a020c041036d) (w 0xdf44bc4a7b867e 0x25e6296864f0a52 0xd544ca863109c5 0x5640aa81b68c63)) (q (w 0x29fe234864e94fb 0x29a2540c0fb01e1 0x10ba541c3930a5a 0x153c3c14a859386) (w 0x1e5c01c81a6950f 0xf442ea853f05c2 0x1d544a8840b0f66 0x102e2a784c5093a)))) (q (q (q (w 0x102a170c58505c1 0xc4c18a829b0eba 0x102e199854f150e 0x80a22bc29b08ad) (w 0x161603987e504ba 0x102e199888f0815 0x17562338511052d 0x2a1e05880150055)) (q (w 0x2da544c089016d 0x2a2e23a82c9059a 0x2a361488295076d 0xa121c0c38113dd) (w 0x15042dc49ef8a8e 0x20b62a1882c8b73 0x237210bc2170b09 0x153c528458581f6))) (q (q (w 0x29fe08c8a7e94a3 0x218222bc29f08ad 0x153c32648618a82 0x244e2a689128c9b) (w 0x19a205c5430815 0x26a032c0650006 0x2542033c099000a 0x150c49e40998a8a)) (q (w 0x16ce2a385b28137 0x165a49ec5470e79 0x3fc35445978a86 0x238441749518e22) (w 0x1d2421688ac905f 0x2a3e53e811e915b 0x272a548c4250875 0x60a221c0250886)))))) (q (q (q (q (q (w 0x2a4e24480490326 0x10f254ac097045d 0xbec1764a97853e 0x82400281449533) (w 0x1bdc14f871a9537 0x2a7e0208062953b 0x44a550c01b0461 0x292a551c52b0156)) (q (w 0x6d432f4aa58276 0x190e3218704954f 0x11de223893108ed 0x2aa638d84510e5d) (w 0x5f2555c3d30cd1 0x2ab6247848d0092 0x8b2557c21d0a51 0xbfc25d4ab183ea))) (q (q (w 0x11443904ab3891e 0x284c2264ab58e26 0x2ade4ca86f89427 0xb5c1e24ab98e1a) (w 0x2af603b80d89577 0x1f0a55fc16f0365 0x14d2077c0ef05ae 0x13422f8c9210be2)) (q (w 0x4dc21747c3890e 0x2b060fe893f105e 0x95c561c26512cd 0x2b1e0118230958b) (w 0x7f449f8021045d 0x2b2e4b3822e9593 0x10ca566c021026a 0xe944ca4acf8f72)))) (q (q (q (w 0x14341bd852a95a3 0x2a8600e8aa095a7 0xb0e16282c30a59 0x145a56ac3b1012d) (w 0x188256bc1fd03e2 0x6e256cc257007e 0x6540204adb8272 0x2b7e40b875e95bb)) (q (w 0x2b865598197091d 0x8c2571c13b0459 0x284a4b4c22f12d2 0x192c2dc4ae5826e) (w 0x23dc29a45b98a82 0x17dc32388f78782 0x14b2573c7670ad6 0x2ba623489a5934a))) (q (q (w 0x2422575c1cf139d 0x118c4d249098ad6 0x1f460ab87d095db 0x147a575c17715d5) (w 0x150424f84530742 0x114e088828a8743 0xab224fc1e90449 0x177c18b4aef8802)) (q (w 0x4a43584af18ece 0x1ce40d44af38dda 0x2bde0b2866295eb 0x2be633081290cd9) (w 0x1a6a0f9c1f30459 0x3cc3b68afb8176 0x2bfe22d859095fb 0x11a4294853910e1))))) (q (q (q (q (w 0x141429448719296 0x2c0e0b2866e9603 0x2bea582c4250df5 0x60c0da4afb8192) (w 0x1a52583c003003a 0x2c2e0648b09817a 0x88a586c1030cd5 0x159c3b642238252)) (q (w 0x27ae4f58588961f 0x2c4635f81290e31 0x1b41b282f70b91 0x150c29f4b13856a) (w 0xa7c02d8316962b 0x2a0605d8a80962f 0xa1258cc1510371 0x4041414b1b838a))) (q (q (w 0xc1c25d4b1d8472 0x52c1088116860f 0x2c8602d821a963f 0x2012591c5ed1571) (w 0x13d430d480586aa 0x2c9e29a840d164b 0xc4c14f82d70e25 0x1cc43704b29862a)) (q (w 0x4a438947319052 0x20a60d4876f0d72 0x80a52ec49914b9 0x4043434b2b800e) (w 0x2cbe11d88f2965b 0x17c61ed85470be1 0x173a598c1fd09e1 0xcd449d45cf87ba)))) (q (q (q (w 0xf7c1ee85d09277 0x2cd617584949667 0x8c22e7c3df0b9d 0x29d259bc13f012a) (w 0x18342144b3989ae 0x2b660ba8ad89677 0xa5a59ec2d11179 0x4a421d4b3f86ba)) (q (w 0x2d0e3f880089683 0x2d1640b81790369 0x6d25a3c3e90901 0x27cc5094b4980be) (w 0x2d3609c81b69697 0x14a22aac0c50aa9 0xec42954b4f88b6 0x29860998a6096a3))) (q (q (w 0x193a22ec45d09a5 0x1622327ca590326 0x23841af499f933e 0x1efc47b4b5389e6) (w 0x1440db48f78f5e 0x2d5e52989ce96ab 0x21d22e7c5cf022d 0x1e3407b4b59867e)) (q (w 0xaa5aec25116b7 0x117c5164b5f859a 0x6dc192844c945b 0xb3416384d496c3) (w 0x2dc042809c96c7 0x744e54b65816a 0x269e1e989a69397 0x14b25b3ca57023d))))))) (q (q (q (q (q (q (w 0x2dae2348b6992aa 0x20725b6c467144d 0xc1414b4b6f8b6a 0x1552182c4d30fe6) (w 0x2d6c12945558182 0x2d6e24c84c284a7 0x14d25b8c5550ab5 0x5944114b7387a2)) (q (w 0xcee286833a9047 0x6a217ec42d05f9 0x14c2ae4b758376 0x204101405780ae) (w 0x2de625184d296ef 0x23da182c37b0609 0x284a47bc3d10192 0x1e6c47b4b7b885a))) (q (q (w 0xb5c45e48f78192 0x2dfe0b7849096fb 0x2e060c781970921 0x134c26a84b31299) (w 0x21ae43580f2929b 0x278411680411481 0x8645264a418276 0x1045214b839496)) (q (w 0x2e1621284e29487 0x22da5c3c0930011 0x22de2c68b010592 0x143c23982c90a55) (w 0x48421e495b92b6 0x11841d9852c9713 0x221c30f84849717 0x131a5c7c425171b)))) (q (q (q (w 0x776312839303ba 0xa5a5c8c1c51279 0xb5c40f4b9388d6 0x2e560988a74903f) (w 0x22824bcc97909a1 0x1b9a5cbc45b03a6 0x8ec3494a019402 0x1cbc1e887029733)) (q (w 0x2e761aa84e09737 0x2b125cfc1391485 0x5d406880410262 0x1cda5d0cb9f0012) (w 0x2b140a881b900a2 0x112a068c17501a2 0x15e44004ba38532 0x20062d38800974b))) (q (q (w 0x265c3a284ff03dd 0x3c03580010b46 0x3c411382250062 0x8ec5d2880101ea) (w 0x1e3c07c824b0cc2 0x7be1ce86650cee 0x1fba27fc60b0cd1 0x13fc20085a38926)) (q (w 0x20065d087458cbe 0x1fc43b280d10011 0x45440087450376 0x7bc3f8866501f2) (w 0x1e3c33b8675073a 0x15642b980ca81a3 0x3d43b581aa83df 0x1c82400c15f0e8b))))) (q (q (q (q (w 0x19aa4cbc29f0eb2 0x42b740d181a2 0x47c23486ba8adf 0x32c2bb85e49743) (w 0x251a2bbc06d06b6 0x15b22f2c53509ea 0xc42bb838d0bda 0x173a2bbc0f501e2)) (q (w 0x251e0c68661046a 0xe6c29584f50a66 0xf741e885770726 0x191c142814f0bca) (w 0x2c9a2bbc56b0b7a 0x15e42ff857b0f5e 0x14cc0c685ce964f 0xe3c15a88c10b9f))) (q (q (w 0x23061ee83df0822 0xe6c29584f50b9d 0x198411a88c10726 0x17fc142814f164e) (w 0x15e43d7879d0b7a 0x146c2bb857b0afa 0x173e32585e48aef 0x442f2c35903dd)) (q (w 0x3c41c6838f0062 0x195a2f3c5e701ea 0x19a42008667061a 0x179c2ff841101ea) (w 0xd6403584e08bcf 0xc42e585730196 0x18ae31580f501e2 0xa14299814f128d)))) (q (q (q (w 0x13d431585bd0c8e 0x179c1c9839b0a56 0x173c1ef83dd07a2 0x159c2b643dd8aee) (w 0x1ac0f743dd87ba 0x89c1128031001e 0xf4433080f501e2 0x16f42bc85a70b9e)) (q (w 0x197a1eec3dd0506 0x14409081a1036e 0x100433441a18376 0x8a22bbc4930adb) (w 0x92c1ee45a78342 0x1e3c06880f901ba 0x179e14c832687bb 0x3c2315c3d10cd1))) (q (q (w 0xf7433b464b8f4a 0x1e9602f862887bb 0x2ac11881551585 0x47a460c52b0a52) (w 0x1ebc5b9494784ca 0xa1439b85bf0aee 0x11a40d9865f1056 0x9544b3815502b2)) (q (w 0x13d44d1852d04ca 0x3e40fe81f11182 0x2ac2c0852c8b7f 0x8bc116826104ca) (w 0xf74068878f0b7e 0xa7c40a40d18cee 0x1606234897887bb 0x22c22dfc6210cbd)))))) (q (q (q (q (q (w 0x452274c4e909d6 0x255429540d181a2 0xa5c236852c8f1f 0x66c0ca8a58902b) (w 0x1bdc20087049183 0x34606886649587 0x19aa5b9c0610371 0x2f432e40d181a2)) (q (w 0x2e9e2bb87ee974b 0x19da5d4c06d0719 0x237432e4bab8a8a 0x2ebe1ce8674975b) (w 0xf8433b4bb1881a 0x2ec65d88bb38cba 0x2ed607c87558eaa 0x2e9c5dbc7691759))) (q (q (w 0xe4c4314ba78cbe 0x274453e8bb98a5a 0x1da407c80f500a2 0x42c07c8ba71766) (w 0x16060eb8580974f 0x2ed25d3cbab174d 0x2e9e0858ba70f8a 0x2ece33383330ce1)) (q (w 0x3425dac1551061 0x1f143aa40d1974e 0xd544f4857a8eab 0x3443354ba793aa) (w 0x2eee231844a81a3 0x19ca5dec0510fdd 0x150c38541f783ee 0x2f0616483b6977f)))) (q (q (q (w 0x2f0e295852906f6 0x19ea484c3d11211 0x19fa4d5c8131356 0x27ea409c813106a) (w 0xe7c32d483582e6 0x2f1e02d80f4978b 0x23c25e4c1c50e79 0xf4c42a4bcb8a0a)) (q (w 0x25ec246485591ba 0x1d763ae84c6979b 0x2f3e33585530cc9 0x24025e8c1290f51) (w 0xeec1c64bd3817a 0x1d9c43189010bda 0x4a414f875897ab 0xf4e1e9865c97af))) (q (q (w 0x2f6633a823b0cc1 0xbac2484bdb8506 0x1cac4cb871885d7 0x28360e28a0c932f) (w 0x1f92315c62b0ced 0x2f437f4bdd870a 0xa40594bdf8d46 0x275e4eb823097c3)) (q (w 0x24025f1c58313a9 0x15b43318be58192 0x2fa65e9869497cf 0x2f943344beb8d8e) (w 0x2fbe4ff865e97db 0x225a2bbcbe50aed 0x3e42d14bf183c2 0x267a5fac65f17e7))))) (q (q (q (q (w 0x67c3b64bf782ca 0x1d9c49e899f0ace 0x260c296419f8192 0x8bc11688d70156) (w 0x2de449288369307 0x173a5fcc4a30922 0x154c13486770c56 0x30c2e445cf820a)) (q (w 0x2fee09b893e8c57 0x19da2e7c4010b9d 0x19d41ce860b04d2 0x10042e781050cd2) (w 0x2edc33445cf8cce 0x199c08285530802 0x259c45045cf8b9e 0x2ff61ce860a976f))) (q (q (w 0x2ffe001800501b1 0x16c08285530fdd 0x134a2e7c5cf0cbe 0x2d2600c925106e) (w 0x182c3604c038726 0x301e06486ac980b 0x168c082855317cd 0x173c08285530cbe)) (q (w 0x16340aa8a748b9f 0x54c1184be78a5a 0x2fb65f686629813 0x8a22e7c5cf0cd5) (w 0x151c0cf459b8b36 0x8bc0498b52833f 0x2f262a88bc89817 0x1d9c606c56701ed)))) (q (q (q (w 0x172c2f18338981f 0x208c4cc81aa8673 0x178e2c485a102ca 0x14aa4ccc42d15c9) (w 0x7a444b4c1195ae 0x3056199888e9827 0x69a60bc9531325 0x2545c34c198926)) (q (w 0x2a5e0948a969837 0x1bd25cccb990d4d 0x193260ec6b10476 0x776199856b03ba) (w 0x3aa32ac1530ca9 0x1e3a075c2790332 0x19ca0ccc5390952 0x644556478f9602))) (q (q (w 0x2ddc2774c1f891e 0x14245a74b7789da 0x305e22d8c169843 0x1992604cc090169) (w 0x1dfc34b45cf8b9e 0xa5c2548bcc8eff 0x2bd657a843a979b 0xf322c3c5870491)) (q (w 0x14a2611c2d1079e 0xd3c1e64c258a12 0x30a614889a8984f 0x116250cc1211431) (w 0xcbc095814d0c3a 0x25243ac843905b6 0x109414f8b1713fa 0x1e7429f86130bba))))))))) (q (q (q (q (q (q (q (q (w 0xd4c2e4414d8ca6 0xb54197812b08b3 0x25243ac838b05b6 0xa7c1ce8b1713fa) (w 0x194c3ce853f0bba 0xb5607f86968257 0xf12615c19b09a1 0x1c1a16ec0c705ba)) (q (w 0x1c2435a870d17ae 0x265c37a4c2d8dd6 0x4a440349979622 0x1c5c379871f00b6) (w 0x1a52403c6d10d7a 0x20a43ab8b1181fe 0x14b42498bb30726 0xa2c13981bb02b2))) (q (q (w 0x197c2c485a110e2 0x197c2e78bf31296 0x30c60948a90985f 0x30be2e7825f185d) (w 0x1b14366812b0d95 0x6ec2498829132e 0x16242d088070516 0x173c617825f17e6)) (q (w 0x265e32f8c2d0cbe 0x5940f4805b0b35 0x4a437886cf0b37 0x1c7412f854f0d76) (w 0x153c43887250e2a 0x197c2e7854b0cea 0x1c4a4cbc66b132e 0x30be36686b90446)))) (q (q (q (w 0x4aa619c129044d 0x30cc35886bf00b6 0x1b2c24f86b68257 0x16844038c2f0256) (w 0x4ae32985890ac6 0x1c1c36485630445 0x4ac32986b50e1a 0x88e0f482288257)) (q (w 0x7a43624c2f8d9a 0x14a427a83dd09be 0x30bc212843b089e 0x18bc30885630252) (w 0x16c0a643dd8ca6 0x1ae4360842514ba 0x187c1ee86ad0d62 0x1684403851b110e))) (q (q (w 0x7a4411414d8b12 0x1adc389871707bb 0x158c6174c338d96 0x158c1114c358ca6) (w 0x2f5c3624c378ca6 0x30d60948c35186e 0x7ac091805b0355 0x137c24d82db041a)) (q (w 0x109427b8481090a 0x1ae435f86c102ca 0x18bc61a86ad0d62 0x1684443861f0ca6) (w 0x53409588070b12 0x4ae2c485a11866 0x1a840a6c0ff13fd 0xeac4af420d8dde))))) (q (q (q (q (w 0x832240c52d0a52 0x194c30881291522 0x109414f84388937 0x184424d86b10d72) (w 0x53434f449b8ca6 0x2a5a0a6c49b0dda 0x1c5c37986530c22 0x1204227814d0d7a)) (q (w 0x222a0a6c65f04ba 0x1bdc34c839d01fe 0x126e12e8bd70dea 0x201e27b83e10a69) (w 0x126c35f86c10d26 0x8342b58647029a 0x173c4cb812b04ba 0x201c34f420d8cbe))) (q (q (w 0x191c10687190e36 0x4ac12e814d0ad6 0x8362e7865f132e 0xe7424dc29f0cad) (w 0x83439587170de6 0x197c2e7812b029a 0x4ae32f8c2d132e 0x1b04094859b0da9)) (q (w 0x16c4a880f4829b 0x113c21d86170b06 0x10940a6825d0902 0x1cb437b87230252) (w 0x1f142a286c10e36 0x836094859a829b 0x34402d8b750515 0x113c21d86170b42)))) (q (q (q (w 0x109410686c90902 0x1ad438687070252 0x1f140a686eb0e12 0x197c2e789970256) (w 0x1a5407f8bee8257 0x83605d80f2829b 0x300c1c7459b81fe 0x3e414c80230032)) (q (w 0x4844ff844d1426 0x158c35c86ef185e 0x197a00cc6530f3a 0x4ac00c866307ba) (w 0x66330865f0866 0x641eec25f0b9d 0x4842d484468c2f 0x96414581bb0352))) (q (q (w 0x173c32f805b04b6 0x16a62c485a101a2 0x96c37a8aed023d 0x3fc431839d04b2) (w 0x16a437b869907c2 0x6430b85cf04ba 0x19ac339812b0866 0x1c7443887208033)) (q (w 0x21c437a45a98e46 0x281c12946178de2 0x16c0b281e904e6 0x1cb643886bb0d9e) (w 0x9cc35380bb16b9 0x1cb436986ab00b6 0x152c2a285a90cbe 0x185c2e780190a9e)))))) (q (q (q (q (q (w 0x642a5854f0b9e 0x1f1460b87288c2f 0x1caa396c5450a9e 0x1cb430b872510e2) (w 0x10cc2e7854f0a96 0x94a30bc0190256 0x9cc34e805b0176 0x1c3437581e902ca)) (q (w 0x150c60b870a84a7 0x1b2412987110f8a 0x173c30b87090d6a 0x6409584330cbe) (w 0x6412f872c84a7 0x173c219812b04a6 0x46c23940198cd6 0x141458083b316ee))) (q (q (w 0x166a095c8710b1a 0x1b3437786a100b6 0xece07f8bd284a7 0x16c41481bb0515) (w 0x16242d0865f029a 0x280c07f8900829b 0x9cc5f9814d0d32 0x1a9a0a6c5cf0cbe)) (q (w 0x167c2b382730b36 0x1bd4355805b0356 0x1f2c09486d30e42 0x4ac0a687e90a96) (w 0x6432f85cf085e 0x2c04231894a8257 0x168c3b78b10829b 0x94c14581bb0926)))) (q (q (q (w 0x16842e78bf304e6 0x94e32f85890b06 0x111a2cdcb030cc5 0x167e145815902a2) (w 0x19d230bc0ff0cb9 0x53433a46ab8a96 0x173c09582530a96 0x4ae2e7825f0032)) (q (w 0x53610a821d09dd 0x197c277c6170b45 0x75c08f826b0e5b 0x1f2e2e7828b032a) (w 0x1fa633b888b0cb9 0x2eac32f8bf30f95 0x20a433148078256 0x197c24985890b42))) (q (q (w 0xa6432b48298376 0x118c0a883930896 0xa2c4148919114e 0x1ca2414c5cf100e) (w 0x2da4afc54f0a8a 0xe1628c838506fa 0x1bba4cbc44b085d 0x2b2581c6c50ede)) (q (w 0xa5a588c0b712da 0xf24184804b0552 0x3a4073821709e2 0x2c44045808501c6) (w 0x9ac5bb842f0896 0x5441a48065070a 0x12d4514815702b2 0x9ac201826f02fe))))) (q (q (q (q (w 0x6439685cf0516 0x4ac403895f1052 0x1b3c0b2871c8033 0x10dc225871281c7) (w 0x1314263847b089e 0xc4c18a829901c6 0x6a458181a70242 0x14fc31285a10bba)) (q (w 0x19c2073c56b0b12 0x198c33786770b2e 0x1db436a40e98926 0x257c5f9801882af) (w 0x66095865f100e 0x19c20bfc1d713a1 0x199c3378677182a 0x173c14581bb12be))) (q (q (w 0x64068812b100e 0x39a00cc66b0256 0x29d458084930f8e 0x252c0ac81511766) (w 0xa2c13681bb0f12 0x178c5f786c481cf 0x19bc355812b8cbe 0x39c07c849310e2)) (q (w 0x85e00c85cf0cbe 0x4ae07c812b0cdd 0x1b3c0718a0710d5 0x85c24982530a9e) (w 0x6413980e701f2 0x4aa071c65f0b9e 0x173c00c828b0926 0x217c12640e78cbe)))) (q (q (q (w 0x260c0b280bb03c2 0x1f142d486d50d52 0x124c073854b0a8a 0x197c14580f90216) (w 0x173c00c84bd01c6 0x124c30b821a81cf 0x6ec32f83830242 0x75c0ea811f04d6)) (q (w 0x39e2e7801901ce 0x3a2095c05b0d89 0x197c085828b0376 0x54411840e99766) (w 0x185c4af85a2842f 0x197c07180e701d2 0x34414540e38b9e 0x3a612f817f01cf))) (q (q (w 0x38a0bfc0e30b9e 0x12043aa425387ba 0x7640ac8151127e 0x39c12e861704b6) (w 0x64071817f04a6 0x197200cc66b0b9e 0x2eac3e540e397c6 0x5fe33585cf0f12)) (q (w 0x15ea0ecc27309dd 0x3cc392825396de 0x1b3c35d8a071602 0x5640ec854f0f8e) (w 0xa2c48c86170926 0x173c139865f02fe 0xe7435341d98cd6 0x77635181dd0c9a))))))) (q (q (q (q (q (q (w 0x1a8c0ee84090815 0x16c3f7895101fe 0x115a0eec26b12be 0x131c205849d073a) (w 0x19c418a8099098a 0x177c30285650cee 0x2664af87670a7e 0x47c0a48bb30926)) (q (w 0xa2c0dd819503ba 0x7640bf85cf0cbe 0x76607f888082ff 0x1624443856911ed) (w 0x19ac0bf866683bb 0x11427283cc82ff 0xd140be881b0a2a 0x2494245819107ca))) (q (q (w 0x307c4388bf916f2 0x1aac2d142a98946 0x275432e434590e2 0x197c07c8344870b) (w 0x129c60087f6868b 0x2eac5fa817e87bb 0xd162e7817f068a 0x2fd41f2c54f0ce1)) (q (w 0x5fe335817f068a 0x19721a2c3dd023d 0x1d345d843dd8176 0x173c074817e8813) (w 0x5fc4e885ce81d3 0x2acc27382568817 0x168405c81a702be 0x268c2088609113e)))) (q (q (q (w 0x56429685290726 0x124c08c811b0376 0x97430b8bb312be 0x102407a443781ce) (w 0x97c4af825d0813 0x124c12e8617086e 0x197c00c866b04be 0x173c205817f01d2)) (q (w 0x85432c834481d3 0x260c3e285a282ff 0x252c32f828b01f2 0x173c00c80e902fe) (w 0x102e4b88616868b 0x6ec33584930436 0x5fc1168121068a 0x173c00c80e90cbe))) (q (q (w 0x6a43cb8b1482ff 0x3fc34c86a300b6 0x86e0dd865f12a2 0x2c841a2ca031201) (w 0x6ec32f895f0436 0x6a43b580f68437 0x1a7402d80bb086f 0x48410d86eb0d92)) (q (w 0x1e1c08f826b0706 0x197c0bf85cf01d2 0x102210dc1950376 0x85411780ab0a56) (w 0x124c08580f9043a 0x2e1a204c95f0cbe 0x198a22bc22f11ae 0x93c36243dd87ba))))) (q (q (q (q (w 0x15ec2f085b50626 0xf7424980f31416 0xbac168845703c2 0x47c0cd81910fee) (w 0x3e40bf8bb30812 0x197c10d828b0216 0x6407484031296 0x173c4e8866b0b9e)) (q (w 0x2ecc04c866682ff 0x6ec0eb866b0926 0x52408582730516 0x12a459f84f08133) (w 0x125424884310a72 0xac41678a651002 0x2a40908155026e 0x8bc11680930156))) (q (q (w 0xb820a4c0f911b2 0x124c333831305e6 0x10441b4821b9766 0x15e42ee85ff081e) (w 0x234c01780f50afe 0x5743e3846f0566 0x2ac054899917ce 0x46c23c823114ea)) (q (w 0x2ecc07c849311b2 0xc5415b821a805f 0x10441b48bb30926 0x12440cc87c7081e) (w 0x199c18982d10072 0x17843cb81ab02be 0x3cc505889f0afe 0x2ecc249847907ba)))) (q (q (q (w 0x124c0a4802f0242 0x46c08c827b0772 0xaa4335834901f2 0x100c04c827b0516) (w 0x173c00c80e90cbe 0xbe0bf811b0232 0x124424b84c50ce1 0x15943cb81a702be)) (q (w 0x185c5d980f50afe 0x29943e3866b0926 0x8c453a80931602 0x6ec0eb815902a2) (w 0x100c04c827b005e 0x236408c811b0032 0x173c074865f02fe 0x97c0eb80e6805f))) (q (q (w 0xbac183804a8133 0x26400480d702f6 0x100c532811904be 0x19401788d90fe2) (w 0x173c00c80e902fe 0x2fac2bb87ee8033 0x2eac017c6170802 0x19741d986688097)) (q (w 0x25c402540998802 0x173c00c894b0cbe 0x3fc42a404b8cd6 0x1b1c0ec869a8153) (w 0x39e12d811e8157 0x12e2e789d10095 0x1d9c2b3873f0155 0x185c2008beb04e6)))))) (q (q (q (q (q (w 0x1e6c3bd40e984e6 0x269c1a783550e4a 0x1cfc2bd85b50f7e 0x1b3c37f8bdf0d46) (w 0x100443880e90a9e 0x642e782730c2e 0x159c5d680aa81d3 0x1aac30b84010ece)) (q (w 0x3a400c85cf04e6 0x2ae33585cf04be 0xa2c08580d104f5 0x3a608c811b03ae) (w 0x19a40a4c9090ced 0xa2c0ac852909ea 0x5fe4af84010216 0x34414581591771))) (q (q (w 0x1fd430b895f005e 0xbe20080e902fe 0x19d40a481dd1469 0x97433186690cee) (w 0x257c04c40d192be 0x1004074802f01a2 0x173c025865f0032 0x2fa200cc66b0156)) (q (w 0x2f52017c66917ca 0x1004334804b873e 0x10140ce80190cb6 0x2ae081865a8133) (w 0x10140ce80190132 0x118c5808a748133 0x2ec48040d1826e 0x526251898c81d3)))) (q (q (q (w 0x168a0bfc29f0e29 0x10140ce80190156 0x2aac32e40998132 0x26bc0c989288333) (w 0x77639f866283b3 0x1a4210dc3d10ced 0x13fc33b42a9873e 0x56449f89a485c3)) (q (w 0x2752175c11b02a2 0x77433442f380b6 0x26dc23683b683bb 0xd12183cb010b1a) (w 0x128c556434593fe 0x26543cf873e86d3 0x102600d88428767 0x1d5a237c25d0225))) (q (q (w 0x55c382447b8666 0x1b54064870482af 0x12d60fe822e8903 0x2ba2277c25b176d) (w 0x15ac3fe44ff8236 0x165e2828a4a8aef 0x15da2d4c2730225 0x28ac363457788a2)) (q (w 0x1a5405e86c68b9f 0x1826049885a8bc7 0x29d2326ca4d14e9 0x1a6a392c8a11536) (w 0x1942396c8810e7e 0xbac08f474d8932 0xbae145825904b6 0x1a2a3aac1f101cd))))) (q (q (q (q (w 0x20b437f476b873e 0x1e261cf86788edb 0xaa3cdc39f0d05 0x30aa3e5c0b51812) (w 0x19b23fec11f03aa 0x4c53c4801853e 0x1cc60ce8730900f 0x24ea414c11b15d9)) (q (w 0x11a45cb48558a86 0x13fe43884fe90b7 0x242242fc29316d9 0x46c560486b8a8a) (w 0x16064388580913f 0x912469c545164d 0x46c06842458aa2 0x23de2a68b2e81a3))) (q (q (w 0xd2a447c543111d 0x1264384434b8526 0x24ee04c866a9213 0x254633a83a50cb5) (w 0x1d9c2b383dd01e1 0x260e001809687bb 0x16e24c6c0bf0d51 0x1c3c38687110fea)) (q (w 0x196c07d865c9333 0x46c0ac89a4934f 0x87442d8528940f 0xa7c37d4a65842a) (w 0x19b253cc38f132a 0x4ec23b4a9b93fa 0x2b061ce86c89557 0x197a000c0011321)))) (q (q (q (w 0x2d8c01549919482 0x2c0e51d828a95db 0xa2a588c6170cd5 0x2c8632f8b1583a6) (w 0x1a52440c8810d3d 0xe743884b279116 0x2cfe07d86a4965f 0x8bc11881f114ed)) (q (w 0x3be05e80ee96c7 0x9425b6c1511231 0x5bc0da4b6f82be 0x2e1e08d8b9496eb) (w 0x197a59fcb3f0d19 0x13ec0f64b959276 0x13ee47f88a083db 0x6ca47fcb0d0d09))) (q (q (w 0xe743854a5394a6 0x2b043694b0d8e4e 0x2e5e5de81b09583 0x1025dbca6b023d) (w 0x28340d54bb98262 0xca42f34a0d834a 0x2ef62028a048bcf 0x47c5eac131127d)) (q (w 0x2cd25ebc26304ce 0x7ec12b4b3582f2 0x41416a4be382ee 0x1b6455d86d6820b) (w 0xb2c05642d58dbe 0xa7c37942cb8162 0x2e161aa8b8497cf 0x1c5a5f1cbe30011)))))))) (q (q (q (q (q (q (q (w 0x2f9e4ca838f17ce 0x2ee246fc8df052d 0x64440c4bb983a2 0x91c41d436986d2) (w 0x2fae09881b297d3 0x8541044bf383a2 0x2fe650b86d697eb 0x13ca600c5ed0719)) (q (w 0xbb2601c07d00fe 0x42432d431b8636 0xd661ac84588213 0x203222cc2d7162d) (w 0x1844064c158036 0x30b608086809857 0xd1a617c17504ad 0x7142614c338586))) (q (q (w 0x41e083865c986b 0x116c223815114fd 0x5d44e04aff95fe 0x41e083865a986f) (w 0x1ca2409c8130d5d 0x1c1261cc5490a82 0x30ee39186f714b6 0x1bf24c6c98d0e09)) (q (w 0x18c406476d8eda 0x15042a18726987b 0x310607e865c987f 0x17cc621c0c90781) (w 0x2ac47f4c458e7e 0x311e07e869a91ff 0x19fe34b80fb0cfd 0x1bfa34bc54311f5)))) (q (q (q (w 0x2fc457348fb96fa 0x1fec3c68afc96fb 0x22ca3c6cafb00b6 0x42433547fb8a12) (w 0x1e9e09487a68213 0x19aa180c3010f99 0x25bc08f47cd8a8a 0x2fc5be4bf183aa)) (q (w 0x20f641e828a96fb 0x1c2a61ccc390e5d 0x208427849099212 0x9ac1378bb69893) (w 0x23ec38e4bb78216 0x312e16b887291f7 0x1ba2626cbb70031 0x3f434e4c4f988a))) (q (q (w 0xfe2082c1050db6 0x42433243f98522 0x1c842a4871c98a3 0x1c0c2a486fe98a7) (w 0x19c42a4867498ab 0x3166064824e98af 0x316e08f894f085d 0x30e2083c1070cfd)) (q (w 0x151c33b467f987e 0x1a6262ec6651873 0x150c3384c5f9242 0x1bac2a286f698c3) (w 0x2eee0998bba98c7 0x22484c9090e21 0x2efc3884c65973e 0x153433a495f92be))))) (q (q (q (q (w 0xbce179869e977f 0x1bd2633cc410cc9 0x20c42954a339466 0x14b40ac804098d3) (w 0x6e2635cc690262 0x7ec11580090036 0x2b6e00d8ada98db 0x23b62a388eb11d9)) (q (w 0x31be2528b4f085d 0x10e430a85ed071d 0xe4c61c8bf90dba 0x185621183ad12ea) (w 0xb9c184803d0921 0x19403380270012 0x47c0fa81f90286 0x18540e981d5005a))) (q (q (w 0x113c23483ff0556 0x134c46a84cf085e 0x13b4420883918de 0x9e1d883ad09e2) (w 0x12441688801062d 0x69c0d4815f15e6 0x17bc2f585a10bba 0x216c32f8493071a)) (q (w 0xb60dd839303a6 0x1c6c01ec6190715 0xf436e4065953a 0xb4032854717f2) (w 0xffc252844f09a6 0x108c1c9842f138a 0x13ac5a788391082 0x9c1a783ad12ea)))) (q (q (q (w 0x1b042a386ae804f 0x1c6c2a386dc805b 0x19614f86ee807b 0x9e01383fd11e1) (w 0x19920a1c025158d 0x133c2598c3911a2 0x25d44208839144e 0x9c2928509075a)) (q (w 0x12945f884d2804f 0x25844208957052e 0xe2e0ea894c8557 0x47a259c63911e1) (w 0x12cc21785eb8ff6 0x258442083fd0716 0x25d2155c0270556 0x2bd21c5c5050f02))) (q (q (w 0x13ec249802d0252 0x25340dd81cd0cbe 0x1424211811f09ce 0x6544a6402d807a) (w 0x11a422d802d0966 0xe2c1ff852d089e 0x9c155884107fa 0x134a013c0270a56)) (q (w 0x14aa016c4a71702 0x19cc0138507074e 0xf6283852a804f 0xfcc3ca883912ad) (w 0xa5c01e86728557 0x258408f81d50602 0xaac62e896f12ae 0x9c2098673004e)))))) (q (q (q (q (q (w 0xaae00e8146804f 0x47c2538433115d 0xc0c513883912fe 0x20a452c8b5909aa) (w 0xc0642f887108b6 0x6d40c889d1160d 0x29fc1808147003a 0x27440c1438b90e2)) (q (w 0xe2c02081b30322 0x232a1c5c87114fe 0xf02259c3410992 0x14aa27dc57b0f7e) (w 0x186610e86158836 0x21c4145810f04f6 0x9c26b838b02ee 0x7427f81468c73))) (q (q (w 0xc0431c81b3036a 0x6d231cc02709ae 0x13443c0c1b31396 0xe2c31c84a702de) (w 0xc0601384d70602 0x317a1c5c4310965 0x12ce37b86e906aa 0x39a31cc9fd0df5)) (q (w 0x31123fdc4d709fe 0x282c2f7485b87b6 0xd5433180c90722 0xb44253849090bf) (w 0x181c47186fd02be 0x1a0c363878d0176 0x216a303c85f0d36 0x1bec365869f0fb6)))) (q (q (q (w 0x135c3038a9d053e 0x313a303c49310e2 0x1ba436283db06aa 0x47c30386f70d32) (w 0x1fec26b84ff10e2 0x1c1048a948c0f 0xc043108aa100c6 0x197c0e9811f04b6)) (q (w 0x44408780f90c0e 0xffc26b84ff07fa 0x106c01389930c32 0x3c439f8b088603) (w 0x96c27f89a08c0f 0x1fee5d286688f1b 0x19da42dcc610ced 0x6ec4c8485f8a86))) (q (q (w 0x14aa468c2851636 0x8c15648e394e2 0x229c5dd83ad13c2 0x10c5678a12929b) (w 0x65c3eb8adb18da 0x29041168a75031e 0x13124bac13b13c2 0x17fc312840f05f2)) (q (w 0x16c18a42f9866a 0xc0038096866b 0xd9403685c8898b 0xdbc03485c886cb) (w 0xdbe25889d280d3 0x21d22e4c0b91589 0x29620cbc8d5032e 0x231c1e148d5894e))))) (q (q (q (q (w 0x2646181849092ff 0x10824e2c60b0e01 0xbec18d49cb90ee 0x274e2a7804a8637) (w 0x4c41168c6d0461 0x265436c4a0b82ee 0x2b16031862094e3 0x95a563c34f1661)) (q (w 0x7ec11781fb00ee 0x13dc3d1883a80ef 0x13d456347a395a2 0x2b3e04c86da958f) (w 0xe42432c35510c9 0x158c3ce82291432 0x13441c584d29433 0xe2e1ff83fd14b2))) (q (q (w 0x19ca579c4690a51 0x2ec3254af5829a 0x237a583c1e90c97 0xa541a0895908be) (w 0x2e4c4b148df8522 0x32405e877e92b3 0x258e1aa83c48eff 0x16124bfc97f0781)) (q (w 0x10642964b098b06 0x2fc623484cf16b3 0x266a2f9c5f30789 0x14e4579811f1072) (w 0x19945df819b095e 0x266c08f4af3979e 0x174a419c8330826 0xdbc20a83410686)))) (q (q (q (w 0x19945df8bf11066 0x15443388af3179e 0x2c22e9cc5d0cca 0x278c4de483397ba) (w 0x247c26e49e3839a 0x2bce0f486ce923f 0x17ce05e85f311b9 0x20e25dfc11b03bd)) (q (w 0x1c0274bcf8682 0x199447b8674809f 0x204e4d5881297bb 0x14b25f8c101178d) (w 0xdbe4cd836f118a 0xe42462cafb0cc5 0xd542ed4afb86aa 0xca43a9866a9873))) (q (q (w 0x181c3634c4f867e 0x28142e98c4e8c0f 0x1cb43034c4f867e 0x313e627836e8c0f) (w 0xf3c19d88930a79 0x1d5a19dc36f189e 0xbec465436f873e 0xcec3334893891a)) (q (w 0x137c31786528677 0x31761ff8666989f 0x111262fc1311485 0x25a2630c8af057a) (w 0x5642384c6d8126 0x31be60e86d688e3 0x2df2638c3a50719 0x5344e143db87b6))))))) (q (q (q (q (q (q (w 0x27240218adf0c42 0xff41ff842d135e 0x29f422349c382ee 0x93a23bc4771696) (w 0x32427186330ad2 0x31ce08080f096fb 0x20e2488c1011221 0x26762958413133a)) (q (w 0x23ca63ac0fd0d31 0xff43344c77838a 0x31ee230852c98f3 0x18aa4f4c9e9110d) (w 0xf5c1ea83c505ba 0x219c150829b0f7e 0x18ae16b8627110e 0x219e10e821509e1))) (q (q (w 0x2a7e3f68131153d 0x3da315c3550c55 0x31fe32f8c7d80b6 0xe42640c26b0cb9) (w 0xf14641c0f7061e 0xd544908c80990b 0x19cc08f88870f7e 0x2486490865c9903)) (q (w 0x219a643c8870f7e 0x211a643cc87069e 0x14b2644c4030222 0x14fa4b6c23112da) (w 0xf4420644838906 0x323622f84d49917 0xeda647c01f0559 0x165c0d94c918032)))) (q (q (q (w 0x6d415581b29927 0x12a417287b88557 0x325609e8b728f73 0x6dc26a831f0891) (w 0x112415e8c8e863f 0x117c0998c8d036e 0x2d3c4d189928893 0x120e16b8482991f)) (q (w 0x2aea16ac7df05a9 0x1acc35886b906aa 0x127c28e88048fbf 0x1e742fc85ad071a) (w 0x14761aa85f50c5e 0x17422fac59b0355 0x1aca2e8c3950736 0xf843a94805932a))) (q (q (w 0x10e438a4abb8a8a 0x326642385d2992f 0x240264dc42d1391 0x87455240fd81fa) (w 0x32762e98886954b 0x1b0a623cc470db1 0x1ea264fc6d30476 0x32436747a98242)) (q (w 0x22742c44ca18dfe 0x174c13887c4913b 0x46425887ea9947 0x32960f488988963) (w 0x2e92653c1d1139d 0x160c64e80f704ba 0x2682319c6330c5a 0x47c0e7825b18be))))) (q (q (q (q (w 0x31925d2c25904b6 0x108c56f40418082 0x18ac319866f09c6 0x9a4334867706aa) (w 0x1cdc3b88c4107fa 0x1e940dc866700a2 0x78433285d302ea 0x1040dd893f0ce6)) (q (w 0x18ce098822d03f6 0x91c26f83eb0ce9 0x109464e88f30c5a 0x1f5433781010cda) (w 0x1d940118a0b0cb6 0x6ec0ac86330012 0x7840fd86730082 0x174c116893f0462))) (q (q (w 0x1065d281310cca 0xe941c785ab093d 0xcee19e833a87d7 0x1924299836d0a01) (w 0x1fba1b6c56b0c8e 0x5e424a45018ba6 0x10c41b445ab85d2 0x9f42e9873c86d3)) (q (w 0x2de40ac87788c67 0xf8e17b83e28e6f 0x5dc0da81510ebd 0xc6e021831a8ee3) (w 0x1de61d483af1309 0x47a3eac3ff0031 0x1cd418249858e6e 0x1cd64ec8652860b)))) (q (q (q (w 0x1fba4eccb51012d 0x44404b4a0b940a 0x257c3f74adf8036 0x3e40288adf1883) (w 0x7f427f883d04be 0x2b7e0f880e703f6 0x268c07c89d91881 0x1440f8825f05d6)) (q (w 0x6c56f875509fe 0x317a3aac1fd03f6 0x7c40fe89a502b2 0x31065d9866a95bf) (w 0x11cc14982c91821 0x30460f881fd134a 0x7c45f98a450365 0x47c4ba8c10948b))) (q (q (w 0x5d452281f103fa 0x25d602f8adf0456 0x13ba56acad51921 0x1043ff44ef89fe) (w 0x25940f88b9f15b6 0x76c29c89f889ff 0x14a4161815d04be 0x174c480415d8592)) (q (w 0x26940ae894283b7 0x5411581fd0592 0x560f8896509fe 0x14b456b846d1285) (w 0x7c414980150a56 0x5761348106802b 0x97c2e9865f13fe 0x30624a1c09518ba)))))) (q (q (q (q (q (w 0x1fe444949f98e62 0x57c2d089f895bf 0x11a421889c90b12 0x26941fe83ff08c6) (w 0x197c2e981f103fa 0x3dc2e48106973f 0x124c3b485d313fe 0x47c0b98c5d0ba6)) (q (w 0xffc04a865f173e 0x7c44b284ff1286 0x118c21884fc8b93 0x96c14a811f05da) (w 0x1e34175861515ae 0x26941ff83fd0b92 0x7f44b284ff1286 0x2e9c32e44fd83e2))) (q (q (w 0x124c33984f50cd2 0x3e408786150cbe 0x17261fe83ff05d6 0x1bca5cfc5d313fd) (w 0x13d45cf86e9173a 0x327431680f90c2a 0x1bb25cec3ff07fa 0x1ba437986ef170a)) (q (w 0x13844fe87da974f 0x14ac21084f50652 0x1c0260cca790726 0x306438b871f08b2) (w 0x2e7c02d81071362 0x1e742ef8b9d174e 0x194c3b3865f0c5a 0x11342e485d3193a)))) (q (q (q (w 0xffc4a184fd0866 0x8ac0fe81e107fa 0x13fc4b28023012a 0x257c4ff4459802a) (w 0x13f65cf878d04be 0x257a2e4c25f05d5 0x1c5e2e9878d04be 0x7f404a88ff09f9)) (q (w 0x259427f84590cbe 0xe3c14e836489fb 0x1e74188805309c6 0x1fbc480861f0c5a) (w 0x174c64e865310c6 0x1bdc537842504be 0x1bac37986ed0dde 0x23fc00581e10802))) (q (q (w 0x13f44b2809508b2 0x26455c429d83fa 0x7f4329879d08b2 0x1c7e3f187068623) (w 0x14ac27a84df0132 0x194c31783110726 0xa7614e845903c2 0x1c5e0fe84590e2d)) (q (w 0x7f438b829d0ce5 0x29cc20089c4853b 0x1e6a3f1c6f30e1a 0xc9c194875307a2) (w 0x137c14a871f05de 0xe4c29584f515ae 0x1c5c32983110c5e 0x8c55081e10806))))) (q (q (q (q (w 0x13f414e87e30a5e 0x259404a845911fe 0x2ea40f7431183fa 0x222c32980530f3a) (w 0x318c3f7890114de 0xc441dc84010dd6 0x2c125829d0a5e 0x13f404a845911fe)) (q (w 0x17941c6429d92ca 0x1fbc480879d00a6 0x14e2a2888b0ca6 0xc4627e84010ccd) (w 0x97c37f8bc90db1 0x2f34569850d1036 0xf4c20644fd8e0a 0x1d9c3ce86051572))) (q (q (w 0xe4c2e982690ca6 0x2f34286852b04be 0x174a1e9c4030862 0x274c02587290f1a) (w 0x13f41e987110d22 0x10c404a88ff002a 0xc4420181fd053a 0x47a00ac45912ca)) (q (w 0x14a188c469106a 0x14e34186f9073e 0x304408c82551565 0x5429789a50622) (w 0x7f421881f1053a 0x19ca00ac4ff0cbe 0x14c382429d8c62 0x78414e40538e02)))) (q (q (q (w 0x21ac154429d83fa 0xe7c61c870c873f 0xa741c9852b09ea 0x2c0fe824b00a6) (w 0x257c04a865f11fe 0xa764ff86ea80a7 0x257c02984010132 0x47c22d865f04ce)) (q (w 0x113422584630846 0x13fc22c88ff002a 0x8c04a822b03e2 0x9540d8401592ca) (w 0xf9404c40538c8a 0x2bea1cfc65f0cd6 0xbec4c843d3853e 0x19b42128c4e85f7))) (q (q (w 0xf962e9866f0ce6 0x11a429484f510e2 0x7f40f08267023e 0x5d4522445983e2) (w 0x10cc4fa845889fb 0x264a22cc22b03fa 0x124421882e7067a 0x11640bd88190946)) (q (w 0x25a22cc01503fa 0xa5456a44ff92aa 0x8ac27e846709fe 0x26940fd80150006) (w 0x17960f881fd08b2 0x10c44fd84ef07c9 0x7842f2852b09ea 0x2694234811f02e2)))))))))) (q (q (q (q (q (q (w 0x7f40f88459191e 0x5c6115801509fa 0xf9638089f70df9 0x2f435289f70d41) (w 0x126c336445987ca 0x126c3ed838c89df 0x1f0432187228bcb 0x190e2e987668c63)) (q (w 0x1b6c38589091869 0x1dac38547178ba6 0x13841aa83e48ed7 0x174c23d866a87cb) (w 0x11ec39e86d688f7 0x47c0ac852d0726 0x174c0b88671032a 0x6c40dd81f100a6))) (q (q (w 0x11ee115801502ea 0x13860fd89830029 0x7c43aa80530cbd 0x56460840538456) (w 0x26944ba87d70362 0x5c411581f103fa 0xc220d8c01502ea 0x14e423d80430076)) (q (w 0x14a41a484ff0702 0x7ec0fe81590a5a 0x544a281710006 0x197c0d88269020a) (w 0x9a40828b9700a6 0x540ba85d30456 0xee029865f0362 0x6c400a826718d5)))) (q (q (q (w 0x138401d83b10cbe 0x14b40ad806e8077 0x41c5a883b10a1a 0x30cc210405381f2) (w 0x11ee00c80968693 0x1b5a270c9a313b1 0x25a27fc6f11636 0xb2456a450d8f9e)) (q (w 0xe04295852906f6 0xc23d437b8006 0x1e3617384908eab 0xec0fd819d0ea9) (w 0x3e41a44755802a 0x5c401d819d06f6 0x13842958ad7052a 0x7c400a80030eaa))) (q (q (w 0x31720b8c1fd03f6 0x1d540b88349973e 0x54001850d0076 0xd220b8c75503f6) (w 0x97c134894500a6 0x7c401d875502e2 0x25143d2847a8077 0xec1ff800304aa)) (q (w 0x11ea029c1fb002a 0xc2c02981b118ba 0x7ec00a80030076 0xee0e28b5a802b) (w 0x14e34586890d22 0x1c1437e803b0dfd 0x100438b80530096 0x27c201dc3ff12be))))) (q (q (q (q (w 0x5544a3417182f6 0x6c617582310226 0x5c42b586250075 0x113c1188a4d0882) (w 0x257c32f8acf11fe 0x7f41ff80190362 0x7f44d2801503e2 0x1f5c608403b83e2)) (q (w 0xec0ba805f0f4a 0x2ee44de811e8077 0x6c60f8817500be 0x7f41188c8f0289) (w 0x2ba4001801503e2 0x7f401d81b103f7 0x7c40fd403b83e2 0x2b41db41b183fa))) (q (q (w 0xd2c56b87e50a56 0x1bea056c015022a 0x3cc5d384591652 0x1d9c2c1862d0bbe) (w 0x41c27a8589193a 0xff420e87cb0a56 0xca405683411072 0x2bb4028846709a6)) (q (w 0x26f44d285d30336 0x4ec12d81cd0eee 0x5d427e8b63128e 0x7f40f08ae90362) (w 0xec001801503e2 0x2b7409d8a4c815b 0x540f881fd16c6 0x6c600a823082eb)))) (q (q (q (w 0x7ee0d889691705 0x2f7a1a4c01503fa 0x14c0e2801907fa 0x16c5f889d701e6) (w 0x14e2c1865f0ba6 0x2b3c31583fd0db1 0x14c37186e70dbe 0x16242de862509fe)) (q (w 0x197c2e9844f0ad6 0x2d441d8883280a7 0x14c07c8105020e 0x7c40fe89a5002a) (w 0x2694220817104b6 0xc0f881fd028a 0xd2413281190076 0x5411880ad02ea))) (q (q (w 0x47c57481fa8077 0x14e00a81f103fa 0x2b64cc84010539 0x7c408f81cf17d5) (w 0x26447f80ac820b 0x97408280190cbe 0x1f1412d81fd04aa 0x5dc24740ad84be)) (q (w 0x97c02980ac820b 0x96453b40ad84b6 0x6423782ea828b 0x2b4116825b028a) (w 0x1f9c573417584be 0x100437c87f51332 0x57c3a2805b0dd6 0x264388847b00ee)))))) (q (q (w 0x54414580f90cbe 0x97412c87c5023e 0x96c0ba814504be 0x8bc116812111ae) (w 0xf1c4784077815a 0x317a056c84f09da 0x9b40a2c11f039e 0x29ac205417584e2)) (q (w 0x215a0f8c65f01f2 0x19d43e280c9073a 0x86c32f81f102ea 0x1dc331865f02ea) (w 0x3e3 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,17531416866987303042629638),(10,1121499123834839191),(12,15033811097),(19,1121528813466951794),(22,1085496716772851885),(23,981886983818182688),(25,6937411063155642406598052764311628),(29,9298280512273448853643),(30,136905506881749),(32,102816619552937),(35,129207784136843),(37,576514084724539417),(39,66498447071048940483936403),(41,9298280512273448853676),(43,222654258888719),(46,2877899250978160459782),(50,1053955569616740423),(51,12215058583),(52,28110329535413350150782982),(55,65289816489413132611166344),(59,123158255853751),(76,8590729263),(77,13577366650333038239821),(84,576514084724998173),(85,10201341985),(86,134156727894237),(102,102814874558598),(103,120407060603014),(104,9335174024610325127337),(106,986391133134340230),(113,1950144406665560078),(115,106115422912680),(116,70372703862813),(117,5111711971772808855189187672096916),(119,32342123342444148608442382),(126,70373106491418),(130,1062978719843836079),(131,105563586494497),(132,123155503390753),(139,222104838832168),(145,31131758528153741401669642),(149,927843781712404495),(161,13356163207),(162,869295345477476524),(164,9335137998015349399721),(166,16309305525),(171,86447494243346117275418638),(174,1139516271391604769),(180,32038452888361113923944458),(184,9298240006267967332491),(186,139101174423727),(191,1080990361922953287),(196,32038452901873012317683722),(203,1121528813870252205),(204,119857237205085),(207,4612095881731566329888),(208,3288653839),(216,1121499123834839206),(227,1842034374364004401),(236,1094503917571096749),(237,12885164058),(238,157244794028064),(246,757657087291571744494617780242),(247,27202970889757340920266758),(248,74961665826747370617659438),(249,100617462005907),(251,102816485367922),(259,8929066404872709161106),(262,1288061931168702478),(267,100617193595030),(273,1396179110363324454),(288,11806492703664101392409),(290,940931148534689195368192213057),(297,1292596318933803034),(327,220457719136328),(338,30830486416546749686562822),(340,1134990677303369817),(341,8486322025807343861928),(343,69520909405732027682111622),(353,16711819465),(357,6198826668829495689350),(361,27506161805062804009533446),(362,856727655831627959772683698202),(366,1558304301049856011),(368,1135026959375073312),(369,1085496717980852429),(377,708171221461708926612297605152),(380,124524082295749764014538784),(381,129206643695786),(382,9335174031210683621558),(383,129207784546474),(384,9187564039925564448897),(386,132505983983792),(387,76473745663672971955609752),(392,75264524660128214834176180),(397,119860794843279),(399,596757225156504630374375481510),(410,1504246261309030447),(412,4132503064260091936840),(413,76473745654670719161204814),(414,1139543212648243404),(418,7600896313669523464224),(421,123159598211278),(422,131956429463761),(428,4243124977508542398470),(434,28110587807869520008265734),(436,76473487400253688972263598),(438,112434824153659314663161908),(439,576514083986341913),(442,121510666330258),(447,54407565543407564495143048),(448,16443654365),(449,12282405030),(450,1288115261442097166),(453,75264561580639609889235120),(463,16107962542),(464,7626495532557135621407211329585192),(473,517963990832734240),(489,1540294301392265295),(493,8965694149300729634845),(494,102265051414560),(497,37480131907821365780611100),(498,916148777717326163484651348018),(499,121510733349021),(500,3481963),(501,36574249109763898999234585),(508,1008927827197239452),(509,8154442781860312916155),(516,8965959893569615552647),(539,216198623187386382),(545,128106460790951),(548,72846304045470238884880553),(553,123708011577497),(554,12550733981),(555,100617260572810),(558,72846451650961772264423600),(568,1117024664621465777),(571,74962256293718161978941606),(576,1135026965348057115),(577,4722852930459380867114),(585,13824811023),(589,70375657111631),(591,1396179110363332663),(600,9335169526511208628397),(601,104581381537576552160452686),(602,133603213631638),(604,9298244509318174605513),(610,10201784459),(628,9187573052623585460403),(631,126452427849807),(637,1292583676697788442),(640,12885164046),(641,62476312257366017395436919340032163912),(650,9335169527061703000269),(654,12802585385937366638647),(657,316949224232501751111798423584),(671,3473536),(682,213858971246598),(683,13651153631026661179442),(684,218254266155014),(685,213308745809960),(686,222652312666118),(687,224851335921670),(688,224853617901608),(689,3449143),(690,3481969),(691,3514655),(692,3547451),(693,3383424),(694,1695834),(695,152283568488454),(696,3514649),(699,4722911480553876947000),(700,3383583),(704,1121528811319820457),(705,3547423),(706,157236269916185),(707,36270136028414079079350296),(708,3539072),(709,3187043),(710,139104933011672),(712,8560329705972183711912),(713,3285291),(714,17531121683048928624328710),(715,9335174031211019157671),(717,128655343083563),(718,48383209504782),(719,1040455771689918624),(720,3547439),(721,113258287980576),(723,1396146124410462223),(724,1139533863980376216),(725,1058470171138973835),(726,3547447),(727,869293696008708268),(729,37781330205425513064038426),(730,3416379),(732,68727597850716),(733,1441220604597829680),(735,11610996782),(738,3547457),(739,70372502724658),(740,1121502422638190752),(741,218258695880776),(742,3252585),(743,8265123232005697019962),(744,224306882355276),(745,1572993),(746,9187582063122851659957),(748,3285323),(749,576524531696156754),(750,3481935),(751,3514703),(753,981886983817609243),(754,103372086837130239513657423),(755,932356183070220359),(756,38689869415704834284912672),(757,75264598474125007253766312),(758,3514711),(760,4612208486017445404701),(761,409872651033772061),(762,11142887365091109683214),(763,3514715),(765,222108463186019),(766,1090000867430719627),(768,3121505),(769,517963990832513038),(770,3514721),(771,1288149352678916128),(772,100617461899411),(773,563003285842886688),(776,3449191),(777,3481959),(778,136905574064289),(779,10469777441),(780,136904298635425),(781,16712106073),(782,198463056855046),(783,3416427),(784,11745468558),(785,222659225526348),(787,8590606406),(788,96218677321870),(789,4722929496052166516815),(790,3416435),(791,3449203),(792,55500380607805228236412203425168228431),(793,4362469408),(794,1121523315976560841),(796,100953792421929644641083406),(798,3449209),(799,9150670557827942711496),(801,3506368),(802,106114953126063),(804,70377133670492),(805,2176968032516785307677),(806,623997044361407791257596911796),(807,623997044324487282614945054891),(808,576529479565672540),(809,3440768),(810,126455515504777),(811,8590655558),(812,12081045672),(831,138555110064257),(843,68727060914268),(853,16644055137),(911,8634112177563386011744),(914,73148498426729119549341864),(918,1288149350664855584),(920,131954280636463),(921,12322934004627232383050),(922,576517933821083686),(923,1139543212648169641),(924,2941231),(925,9150621011627119288416),(926,70373106647072),(927,157236270161952),(928,1288082825849348155),(929,86447346669393527331102785),(931,1008908577555570715),(932,1094503917638443206),(933,13872496542763753201752),(934,4722929496602325114972),(935,576527280542253112),(936,837765199746654355),(937,576514084792041504),(939,576514084523606048),(940,4722884455657577693222),(941,9150666051479267770566),(942,576522881690370096),(943,1058448728514674830),(944,11142297321521979711530),(945,100617059221639),(946,100617059246215),(947,3506304),(948,2351232),(949,1080987066072694873),(950,114856808354507320143347802),(951,11142315338119512449038),(952,1058448728514699406),(953,1094477525801844870),(954,1062978716488294539),(955,1085496714558021771),(956,76473708765686172778963097),(957,1139547611231568050),(958,1139543212648317130),(959,864759304283488283),(960,8597218666330316988586),(961,2744448),(962,132504104542368),(963,139101174333608),(964,702645111263797276),(965,316941969902793790644325449754),(966,1062978718434410635),(967,139104932921458),(968,9298028310144358809756),(969,3099395317540793450536),(970,139103322218696),(971,3481903),(972,38688024520596339019743246),(974,3449175),(975,2810143),(976,48383209504794),(977,38690238458685343916294169),(979,4722830383870988599310),(980,752171509736661006),(981,1117015865104736310),(982,2892119),(983,3416445),(984,9150593972441799458873),(985,213310893555784),(986,1121529912374952103),(987,1058448728581857446),(988,9335110967619747274927),(989,1139547611231699122),(990,1094504467595583658),(991,3416411),(992,9298280537558256320614),(993,8892389116999019921579),(994,138555109933185),(995,136355549806721),(996,1085494517078286505),(997,65289373781066162262687878),(998,15033442429),(999,136904298733721),(1000,8154433755417255608473),(1001,1040437629077037231),(1002,13892960409),(1003,1040432130981970062),(1004,1035947768780996691),(1005,1089997568291422291),(1006,842269348726947979),(1007,856725237389638863760793190426),(1008,13208413754460270542886),(1012,9297861645066738270240),(1013,9150670557827942449320),(1014,869295345141883022),(1015,8590196750),(1016,102816619372691),(1017,132505715417264),(1018,1135030266030686301),(1019,15772237997),(1020,1135039063399211180),(1021,14631010331),(1022,1085495066498597032),(1023,98967926169768),(1024,15435685959),(1025,138555110105300),(1026,12618554831199376441398),(1027,114910240563337),(1028,1855553419583291424),(1029,9150639008432972570679),(1030,8633913992245169733770),(1031,1085466478122492076),(1032,222657211752454),(1033,1116998272919207993),(1034,1121515068699803817),(1035,129207784038539),(1037,1139544862318485724),(1038,1414193508872806426),(1039,109411771653779054783848495),(1040,102266796662930),(1041,576519580135342127),(1042,9298086821201158496334),(1043,139101174399144),(1044,1135044011537260713),(1045,131953072807985),(1046,1711436585461702748),(1047,9298276039463032750258),(1048,16443080872),(1050,1085496717980688557),(1051,1008921229322182856),(1052,136904298930380),(1053,13872528070710124806169),(1054,1121515067424448672),(1055,138554573168849),(1056,132506252378321),(1057,1094477526070509718),(1058,1094477526070542490),(1059,12953428128),(1060,139104060383445),(1061,1116994972370542650),(1062,119310837670022),(1063,133605831188693),(1064,792729753094414482),(1065,1135043461982658740),(1066,13577366650333038387277),(1068,1094498968359362743),(1069,16913399937),(1070,3357681261970483920902),(1071,16912490609),(1072,563016481593032760),(1073,576514084792107040),(1074,576523980396781594),(1075,16309174453),(1076,127007620407462),(1077,68727262158939),(1078,2629760),(1079,1441220604597829664),(1080,139104932995265),(1081,13356005721448725102666),(1082,1121528813870252208),(1083,123709622419609),(1084,132502963167313),(1085,12765628834750780792861),(1086,8523206506205483950226),(1087,8892375597952793968813),(1088,10552573523844911292448),(1089,1099011914909311159),(1090,1085494518957400233),(1091,3408000),(1092,8670987639222433071242),(1094,100616656568455),(1095,563012083009585200),(1096,65289373713512167852114054),(1097,8707921672962785812686),(1098,76171292834334579537576138),(1099,70372704010266),(1100,576493191252230170),(1101,436899747295928345),(1102,70372435574822),(1103,76171477315285562806427817),(1104,1035928531555958952),(1105,13208413754460270772294),(1106,14161469587),(1107,136904701575337),(1108,1121529913046130869),(1109,8043708269824413597895),(1110,8966176093294126809288),(1111,1044962122311254216),(1112,9187577560622870315190),(1113,1121530463808970968),(1114,1139547611231781084),(1115,9335174031211019157681),(1116,1080992019110232231),(1117,1121529911972389045),(1118,1558296054712582203),(1119,9298276039463033012434),(1120,136905372786861),(1121,891425031574052344718489616454),(1122,119859250954267),(1123,3357681263619953197062),(1124,131955691233486),(1125,8707921672962785788108),(1126,1139544312227045589),(1127,1085473625149415592),(1128,96722588789161495926153248),(1129,10589552563342484930592),(1130,9187564045425672847533),(1131,12282380423),(1132,100616656593031),(1133,132504104632497),(1134,157236269940765),(1135,76473708761182573151494313),(1136,133605831123122),(1137,1121515066753458342),(1138,66497229585940075653529739),(1139,9187573055923462873301),(1140,3099408830539973672970),(1141,2842752),(1142,4612167953620597743645),(1143,119861331779735),(1144,1099011914909565140),(1145,576496490189815840),(1146,186368428949510),(1147,544971292731113504),(1148,103373709524536906205462560),(1149,856727051368718100774339076155),(1150,1049465722005545138),(1151,15033630753),(1152,8590196762),(1153,1085495618804547756),(1154,28789964826),(1155,316950433453550337364026941469),(1156,9298240005718076661856),(1157,70373106712608),(1158,27506161805062803942424582),(1159,76473450479738995181469900),(1160,1950129011758137369),(1161,1544801197004095520),(1162,195171434831948),(1163,106114416181405),(1164,1080970025119318176),(1165,563012083009781840),(1166,9187564043226314293448),(1167,13651712129607257571410),(1168,1558331241366511698),(1169,25390357139784014084825098),(1170,132506990485680),(1171,76171477315286115515269330),(1172,1094504467595583690),(1173,1504253408134668358),(1174,1085496717980950733),(1175,134702188298408),(1176,127008761258150),(1177,819750801304248454),(1178,109962438434953),(1179,11806479223655571660841),(1180,1540287703315791951),(1181,15033434159),(1182,68723839205408),(1183,133603213631654),(1184,133603213631527),(1186,16980074664),(1187,102816418168989),(1188,188024206442515),(1189,16980123816),(1190,75264155680195898076684457),(1191,136905574113449),(1192,16644243545),(1193,1044962122311344334),(1194,136903761952921),(1195,136905372664009),(1196,76473450479738445022986409),(1197,9335174029561080225960),(1198,842273746773524627),(1199,138554573062273),(1200,136905372663977),(1201,1558308699096301594),(1203,842273747646120104),(1204,1040434330542112918),(1205,132506721845329),(1206,9187523497083960484006),(1207,136905506881717),(1208,12953387165),(1209,1121529911972421813),(1211,8966153550553756844200),(1212,9298280541963551113388),(1213,1058462474557808840),(1214,1121531011886751904),(1215,104575478007445987801645062),(1216,139104932790485),(1218,9335137998013805789356),(1219,1121529913046376658),(1220,132505111232685),(1221,132505111371949),(1222,9298140883638609731611),(1223,1094477525197996179),(1225,136905372786904),(1226,188024206614616),(1227,1053969871388852390),(1229,139104932790453),(1230,1139547611298881761),(1231,70372703944730),(1232,106115422847144),(1235,10470228001),(1236,74962367014719950362837190),(1237,1116992773347090489),(1238,1058448728716075162),(1239,1094503917571096746),(1240,123709890822301),(1241,1819489987075645487),(1242,102816485294234),(1243,133605831155925),(1244,71031845175179849388621963),(1245,1094503917571219669),(1246,1085463729074946190),(1247,119861331779730),(1248,8486322025257252274310),(1249,8966176092743968186543),(1251,1044962122311000233),(1252,8670987648019868237962),(1253,8302025739450220544153),(1254,128107668996300),(1255,1040428282691272873),(1256,12953542824),(1258,1288079523354746894),(1261,9150670557827942441133),(1262,8966135548799832473746),(1263,130304208887976),(1264,127005875363990),(1265,1085495065290580110),(1266,8523413684433464967302),(1267,1040450824424702118),(1268,576524531696025650),(1269,576487143736950822),(1270,1049465720260690092),(1271,1441220604597764128),(1272,1135039063265132714),(1273,127008760782983),(1276,11142914397693721042986),(1277,1085496717980573866),(1278,1504258905759932430),(1279,70374046162976),(1280,76170370280882236046180384),(1281,927843788289327131),(1282,15033958433),(1283,1135044011536818345),(1284,106390195055573522660458525),(1285,123158188261390),(1286,91281500304216125042147366),(1287,824256600088977543),(1288,102816283992218),(1289,1040455772562309254),(1290,1094503917571063974),(1291,1035933472713662528),(1292,15533198965827682361394),(1293,139104597278893),(1294,6862977020473640075402),(1295,9335169526511208620205),(1296,1139539913509036205),(1297,98967791927438),(1298,123709286932626),(1299,1085495068646342832),(1300,106114953052317),(1301,8264979100320718872634),(1302,9335137998015349260457),(1303,9297978721614351261750),(1304,128648968003659),(1305,9298276038911934242894),(1306,138554706436213),(1307,8486321992267675230262),(1308,71032730812578761746538634),(1309,106115422888111),(1310,1058470170803527855),(1311,96768768532615),(1312,127005875372207),(1313,100617126535334),(1315,132503232192687),(1316,1085496717980590253),(1317,1121530463741853863),(1319,130303873360038),(1320,12987016787981905813536),(1321,8633913992795529773222),(1322,9298244509318174744777),(1323,1139543212648267957),(1324,1121528814205984944),(1325,12765628834750780792858),(1326,109412398870107956040917039),(1327,1094503917571219657),(1328,1121523315976298665),(1329,8043735295270669844679),(1330,9187564022332707479729),(1331,1116992773347287094),(1332,136354475475033),(1333,106114617516192),(1334,9298212923638247186507),(1336,12618554836696934580288),(1338,1089973376687440038),(1340,12618608894186114187343),(1341,1085491219280551951),(1342,128104850071694),(1343,9298280541963685331113),(1344,157234122432537),(1345,127558382452825),(1346,8634098642579275219111),(1347,65289373713512167852114057),(1348,7969808679346547925128),(1349,74961998034765641493454996),(1350,123159866613912),(1351,1049437680969285774),(1352,13208386729564038815782),(1353,130305752514731),(1354,824256598545416326),(1355,13208337187767436369967),(1356,981899631557959818),(1357,1504328724748296206),(1358,1135033563760001095),(1359,62266800977621354961772678),(1360,12282093703),(1361,9187577550172543221911),(1362,9187559513235387703463),(1363,96768432914478),(1364,9298276032309361516649),(1365,74962256293718160435437736),(1366,8707921672960638042284),(1367,16712007861),(1368,133602945179814),(1369,9298240006267967209642),(1370,9150639029324163661929),(1371,12618581872588350029912),(1373,563003285104230429),(1374,981870491076845706),(1375,1058442681200779430),(1376,1117015865373171770),(1377,138546787336270),(1378,927837742116716678),(1379,1094477526070108243),(1380,133603213631623),(1381,842273747176325270),(1382,842273747176317063),(1383,1008911878237716527),(1384,1540297600732454937),(1388,842270998598623371),(1389,824254950485975175),(1390,96218878623883),(1391,623994324019996184319710838956),(1392,9298240006267967250602),(1393,127005875388591),(1394,8523413688831578546310),(1397,8671010152272834715817),(1399,120409946644614),(1400,576504187979350030),(1401,8855274888140710928435),(1402,15168086130),(1403,102261762416683),(1404,126456051392551),(1405,188024206614598),(1406,10552519480646496944142),(1407,623997044324487282064853745838),(1408,139104933011688),(1409,106115422871712),(1410,8486484121854260568154),(1411,4243016880121228558365),(1412,238050374557721),(1413,102265051111451),(1414,1117024664016519257),(1415,1932094271880691726),(1416,15033663521),(1417,28110587830386968389304326),(1418,132504104591520),(1419,1504258905692782639),(1420,797233352721899662),(1421,11806492730053185888288),(1422,1441222253865263129),(1423,1819518574713471015),(1424,132504104468526),(1425,15828396409512551776344),(1426,16711065689),(1427,460560847444055918955574280224),(1428,100953940049925979601756174),(1429,837769598330101899),(1430,1035911484024561697),(1431,1135030259722166361),(1432,1099011913835569335),(1433,1837537373954220104),(1434,1058470171944280203),(1435,127005875183751),(1436,837770148085809267),(1437,222109000056931),(1438,1558357077675171899),(1439,1089956881932107809),(1440,13208337187768711438383),(1441,842273745901011078),(1442,1058470169058599051),(1443,1914089222441812010),(1444,932341891634380939),(1445,1040455772562309263),(1446,824255500577259655),(1447,136905574195431),(1448,136905574064281),(1449,1094498968896159890),(1450,96768768655375),(1451,579425760714622238660811366566),(1452,136904768757969),(1454,32438411804686),(1455,128104380047494),(1456,8523413689380864647334),(1457,842273747377684630),(1458,65288709594695068021751942),(1459,9335137998014611030184),(1460,136904768585881),(1461,1121528812057993369),(1462,8855306447427124650144),(1463,172634801659930),(1464,2176950012070290743302),(1465,932341341542989959),(1466,1058442681200779406),(1467,9003105606937009897652),(1468,1139543212648169648),(1469,8966176092742692946054),(1470,4243192539749961654322),(1471,1062978718233125037),(1472,129206173704365),(1474,13651108587333000847410),(1475,1089973376687399081),(1476,1612380482799722566),(1477,136904701452441),(1478,576519582752784426),(1479,4722884455657577725994),(1480,563012080190742560),(1481,1085495617529675945),(1482,15033811072),(1484,9150404801458388541468),(1485,9298276025712023183453),(1488,75264229273503114548084790),(1489,127558852329543),(1490,106115422937263),(1491,916148777717380262761379512370),(1493,16912490593),(1494,157240632500256),(1495,16643792985),(1496,106394770402078995073736736),(1497,131955220553809),(1498,134705812177063),(1499,106114617417881),(1500,1085468127255666827),(1501,1121523314097250473),(1502,12885696545),(1503,1080969475833340076),(1504,1049461873043996824),(1505,1121530462668038296),(1506,10201342041),(1507,157235464757280),(1508,62126769430560),(1509,9335174031210079535316),(1511,1121528813467672785),(1512,4722830383871055749134),(1513,70374851346461),(1514,1094477526070583465),(1515,1139544308938367151),(1516,136351656190009),(1517,11807033199945849511968),(1518,1116998264395530272),(1519,1080983767806246939),(1520,7969898756286629200020),(1521,71031291808897980798419078),(1522,70374851567648),(1523,12618662943984819331160),(1524,13872528070710124879897),(1526,119859250724896),(1527,95666102198304),(1528,1288072928499720217),(1529,1085468127255675049),(1530,133053390676114),(1531,576519580135317530),(1532,1035941176878358592),(1533,1094501715594895529),(1534,563016480385097760),(1535,119857237680263),(1536,28790423634),(1537,133605830647955),(1538,76169041687463665823301664),(1539,837769592356388891),(1540,7969817691493806317718),(1541,8966135553197677625497),(1542,28789915662),(1543,8590147598),(1545,576523978181894170),(1546,70729023424472431063023751),(1547,1121528813870399694),(1549,100615582834826),(1550,9150512902143969075257),(1551,1062978719843827886),(1552,1121529914053157045),(1553,986403777450582091),(1554,136905507012789),(1555,990912328102002771),(1556,74962367014719950362878150),(1557,70729798237268071574225031),(1558,927825091357057057),(1559,842270998598467723),(1560,108203104088588605979025455),(1563,69520134529876093897367686),(1565,856730678146176996341057290266),(1566,70729761343779924155121798),(1567,136355549028477),(1568,131956429406289),(1569,1558296054712647739),(1570,414381199000559648),(1571,981890282352754721),(1572,9003105598140916875410),(1573,109412398870107956041179215),(1574,123158255607961),(1576,123158188458017),(1577,1117024664687747178),(1578,1117024663614005338),(1579,16644964481),(1580,172629432950834),(1581,9187577555674530742444),(1582,1843278),(1583,100617126535337),(1584,1044962122311278798),(1585,1135030265225158734),(1587,12886179873),(1588,136903694581928),(1590,8523238035800989048979),(1591,9150512907648506642489),(1592,188024609194009),(1593,157234525061145),(1594,927827290380312609),(1595,4722875425365424463904),(1596,1843290),(1597,136904701575369),(1598,157235464757274),(1599,157241840361498),(1600,73147133304609020432064603),(1601,12618861020996040220698),(1602,104584702257691367655989274),(1603,8965932857125894070363),(1604,981897981417857177),(1605,106390195055573522862243872),(1606,1085494517749383337),(1609,626472924476872039954143109290),(1610,1040445325121503367),(1611,108207716328554185647472710),(1612,11611144321),(1613,73450914551754740368490634),(1614,3408064),(1615,9150449853946866901047),(1616,1080983769819512859),(1617,136354475647105),(1618,4722884429266077171738),(1619,1085494515534741673)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2088325,get4 s2088325 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2088325 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x185a0fdcb0f0ecd 0x7c031421b84de 0x5d43e28766853b 0x1fd4469867682eb) (w 0x9c410d826f0802 0x94423e872285d7 0x2ec21d83130fee 0x1c6c2278329106e)) (q (w 0x134426986d50d52 0x257c6318545124a 0x48409d82eb0ed2 0x66c31081b300a2) (w 0x5d4138826f0322 0x159c2da86110bba 0x1dc2bd857d0afe 0x14410641758396))) (q (q (w 0x9bc32e86630c42 0x19ac0ba80770436 0x86e10a822e82eb 0x1144263856d1765) (w 0x19b429f85650ce2 0x67433a81f10f8e 0x9be0e981bb0cd6 0xd54175c3d11889)) (q (w 0x19d41ce8a088693 0xf842bc88d30bfe 0x1c6c34f88810a8a 0xdee33580770d96) (w 0x3c439684011405 0x1a64200869a878f 0xf1c2bc85ff1412 0x2b0a1e3c39d0936)))) (q (q (q (w 0xf1e1ce83c70936 0xf1c36a8ac1164d 0x19d40f887c501f2 0xdec335819d00ee) (w 0x2a8c07c826d04d6 0x7c610e826b0436 0x7c60f887d31481 0x8743e98a4b04dd)) (q (w 0x7c4590828b0706 0x5d40a241f1833a 0x257c49d414583e2 0x51408f865f0b02) (w 0x54445b8a7482eb 0x44a10dc0d103e3 0x9cc14581450032 0x1dc08f88710436))) (q (q (w 0x9c433b407782ea 0x1dc33580990a8a 0x24ea03bc1450cbe 0x51432f80770f8e) (w 0x642d487c482eb 0x264651811f0f0a 0x1dc0a2865f0cd6 0x1aac04c407782ea)) (q (w 0x5d6438866b0cbe 0x5d43358bab0131 0x2ab204cc1450cbe 0x9b44af41758862) (w 0x14b203bc09900ee 0x27cc50e40998762 0x86e09d8a130006 0xdf43f98841076d))))) (q (q (q (q (w 0x9be5a7899310ea 0x7721bdc8390a59 0x2db414541dd8ace 0x2464552838286fb) (w 0xf463e68676878f 0xf8633b85410ce9 0x19d4205c54b0cd5 0xa2c53288ce88b3)) (q (w 0x1dc5ca446f8f0a 0x11f662e847b828a 0x10220d8c1b10459 0x2e4c5134409803a) (w 0x13f61ce840c89c3 0x13fe1fe8ae30031 0x13b203bc0770ba5 0xc042e9450d8a0a))) (q (q (w 0x15b62a88b1a8603 0x2b3a2c0c5451915 0x153c17c407780ee 0x16a60cd810485f3) (w 0x1e8a354c541120d 0x8fc1f546ab8a82 0xcee438833a87d7 0x174a371c3b10ef1)) (q (w 0x40c02547179342 0x1cb62a1874c8097 0x11222a8c55111a1 0x154c291444983a2) (w 0x15362a6890a8a47 0x16f413e85d30509 0x111a2a9c0f50af2 0x6d2223c463026e)))) (q (q (q (w 0x15242bb474582ee 0x151e2a386488aef 0x25e2324c1cf153d 0x118c217474d88b6) (w 0x1de6489838c8eab 0x251206bc0d7185d 0x684113479b88c6 0x1e960dd8b548f47)) (q (w 0x19d420581451729 0x19723e2c3fd0817 0x2c242c447cd821e 0x1f323e9c65b0cba) (w 0x19a23e6c0f913aa 0x43c08887c50fa6 0x1f8e1f087d38816 0x1f9638185410e09))) (q (q (w 0x14402d8b750cbd 0x20663e286688fcf 0x21ec07783d90671 0xa6c337857b0f7e) (w 0xe94638859d06a2 0x1e742a480f908fa 0x1f34202865b0afa 0x197420581111032)) (q (w 0x2612077c40b021e 0x315c20e826d0fee 0x102c23e831305a2 0xa245bc43398fc6) (w 0xa263f1832918ae 0x3e419c80e30bc1 0x38e144840b021e 0x19a2144c8db16f1)))))) (q (q (q (q (q (w 0x38e3e280ef01c6 0x19d2077cb290c71 0x1da43e640e381c6 0x1f14334840b01c6) (w 0x6dc09d84b081c7 0x74c3f6826d023e 0x16c32f87d318ae 0x11f43f180e300a2)) (q (w 0x1e143c383e081c7 0x9c41f0433981c6 0x320219ccc570672 0x9b43348677190e) (w 0x29ac3e2811f04d6 0x11f418584930cbe 0x197c31080e30672 0x14423e830b0926))) (q (q (w 0x1b4c2a086d48673 0x26342a086a687b3 0x211a05fc7e5017e 0x6ec3d4440b81c6) (w 0xce413d828b0706 0x2744071840b1642 0x10da258c0e30f0a 0x6ec19c83830242)) (q (w 0x47c59080e30516 0x1e1438b83d9017e 0x1f14258840b01c6 0x38c20587850f0e) (w 0x38c3c2840b122e 0x2f42ab86a6817f 0x19cc07b866906aa 0x1d9c31685670cee)))) (q (q (q (w 0x19fc11681e1110e 0xdf412f825d127e 0x96412d811f14d6 0x2fc19c80e30f8a) (w 0x1d9c0648c0c81c7 0x30fc19c86690cc6 0x38e3e280e3017e 0x315c32e80bd181d)) (q (w 0x2fc19c87c50cd2 0x38c1398676817f 0x152436940bf817e 0x9c442f40e38d9e) (w 0x55412f8a748673 0x266c296858d023e 0x2fc07c859d0726 0x46c0f880be87b3))) (q (q (w 0x11f414f83d883e3 0x102e2a7866a87b3 0xa2c13681f1023d 0x10d405f83d90b92) (w 0x197a19cc33910be 0x34405f43d98262 0x47c12f866d01a3 0x3440f8443784da)) (q (w 0xa2c136811f03e3 0xce421b885e8963 0xce62a1867704e2 0x9b453a85050c29) (w 0x124c1ec4437817e 0xf6623e830b086e 0x256c2a0c21515c5 0xf64249811f0cbe))))) (q (q (q (q (w 0x19ac05f847d0616 0xf1a1ecc67704e2 0x326425887910236 0x150c2a780bf07b2) (w 0xf6412f867687b3 0x19c406e85430672 0xce4139865c8673 0xf1c08f433990b6)) (q (w 0xf1e05f828b032a 0x111c23e839309dd 0x8b40ac852909ce 0x20f41458151140e) (w 0xf1e19c80bf078e 0x3e408780e90cb9 0x3a63318339078e 0x124c07c83390fdd))) (q (q (w 0x5cc4e443398cbe 0x14b20b8c17102e7 0x6c44e881550836 0x3a605f83c701d2) (w 0x9c408f81310671 0x97c145843704da 0xce623e830b01d2 0x2fc0f8895b104d)) (q (w 0x7c6074833904be 0x97c13880d1023d 0x34607481f104da 0x3440a240e9873e) (w 0x2aec3c440d181d2 0x1d32074c7570552 0xf442041459182 0x66c269841f007b)))) (q (q (q (w 0x11ec10a8209023e 0x3440e9828b174a 0x18c0038a95017e 0x1f3c23e830b0c92) (w 0x7c605f8aa108f6 0x826068846f017d 0xc0407c89ff08f9 0x8240e9865f017e)) (q (w 0x26f2154c0d108f6 0x7c60c880d103e2 0x21c423e827b17de 0x824087830101f2) (w 0x2fc10a80d108f6 0x21c412d80528673 0x14e19c80bf01a2 0x344296841f09a9))) (q (q (w 0x2fc154847b0412 0x11a430c811e8673 0x11ec10480d10672 0x7c44504209817e) (w 0x14c0a282090232 0x2fc06888710552 0xd0441c803c80a7 0xf60cd819509a6)) (q (w 0x424335836f0cb5 0xca42e980770032 0xf40cd819509a6 0x46408e87250cbe) (w 0x1cd201ec0531182 0x2fe383870d0e3e 0x174c05f8a0501d1 0x640d8812100a6))))))) (q (q (q (q (q (q (w 0x464460826512ee 0x18b40778ba681a3 0x124c32188870bbe 0x34419f83fd0cbe) (w 0xf44bb84310622 0x14c2e984d30652 0x7840cd8195023a 0x113c46081191142)) (q (w 0x66c0ca84d0807b 0xc1445a403d807a 0xf413387250b1a 0x23040ca8119023a) (w 0x1d5c335403d8336 0x2f3c02985d3140a 0x66c0ca84d30652 0x14c28040d18726))) (q (q (w 0x141c4208a0501d3 0x14402980d10a56 0xf42698191137a 0x199a068c1950336) (w 0x1d9c2ef810981de 0x7c6194833f0ba6 0x123c0f885d31415 0x26f402880d10862)) (q (w 0x6440cd805309a6 0x7c6460803d032a 0xff405f8bbd01d1 0x1440d981210ba6) (w 0x10c424784d1089e 0xf44de819501a2 0x7c446081910336 0xf943ed403d80a6)))) (q (q (q (w 0x422068c9e90c5a 0x4262ef80e98926 0x7c651c88170ee1 0x292408f845f138d) (w 0x326c595882e8413 0x2aac0b785a91442 0x8262168209023e 0x7342698a990921)) (q (w 0xaa6253816f0eee 0x6d2182c4bb1195 0x30ea188c81715c2 0x91c36943398902) (w 0x8fc3a7433f8cfa 0x1ba406486c48683 0xe7e0b78c9a86df 0xf1e37c8be50d91))) (q (q (w 0x47c1ecc16f0555 0x2bf42f180f287cb 0xc4618889c881e7 0x36a20fcb910de1) (w 0x5b40dc40db807e 0x300c06d4437901a 0x14003806281b7 0x23e075808f088f)) (q (w 0x1ab2237ca6d0e09 0x8ec393447b993e 0x47a23ec6bb0dc2 0x2c64428448f9442) (w 0x12c612b80d9007e 0x1e02280c19b1169 0x152626984d5090e 0x155e2698159099d))))) (q (q (q (q (w 0x1bc21bfc11506fd 0x1443b8459d80b6 0x2d5a2e4c0f50cbe 0x73c08c842f150a) (w 0x5c00981b68bc3 0x18561358b108bc7 0x123624689df0929 0x186630487650011)) (q (w 0x1ba0bfc17f0de1 0x29ac502406f8052 0x22a4458463981f2 0x113c5c446498a12) (w 0x1bc6324848c8cff 0x2cca386c82b0e79 0xcbe2068411065e 0x93c12680350311))) (q (q (w 0x9360e88c5e8313 0x291a0aec25f02b9 0x1c5e5208ae303ea 0x46c43b806f0f29) (w 0x1c961f983ef07ee 0x197a084c1090c85 0x2c1c35942f385e6 0x1d3616b83128e6b)) (q (w 0x1da614f84251145 0x76a037c06f023d 0x31e41fb8c67017a 0x47a0edc3f70cba) (w 0x105c0ed826d0e4a 0x76c1fe83ff1912 0x160c4d380f08e4b 0x1c941e783c10bf2)))) (q (q (q (w 0xa6c46343c187ee 0x1e843df82a10786 0x1a3407883a50af6 0xf041aa8b3f0de6) (w 0xffc1fb8725079e 0x1b4c07d8c448783 0x31c22fcc6a70d1e 0x97c1a786070f3e)) (q (w 0x1c040f086f389e2 0x8fc36387350c96 0x3ec381853b07f6 0x1acc08f8683107a) (w 0x892325c0530d36 0x158c62c86ad047e 0x15ec2be81e10b6a 0x196c02986070de6))) (q (q (w 0x14ec1fd8675134e 0x9b4325811f107a 0x105c209872504e2 0xff41fb83ef07e6) (w 0x1cac1aa85f88a77 0x20f41fd8b0b0782 0x9c4136864b079e 0xfcc20b84130e4a)) (q (w 0x14ec1fe83f707de 0xf06138826d023e 0x76a1f7c4fb01e1 0x2f1c2e441db8782) (w 0x159c63386068783 0xfce2e983fd0ece 0xb562e988eb05a9 0x1c0c1fbc29f1145)))))) (q (q (q (q (q (w 0x16c55343fb8df6 0x210414444fb80a2 0x76c2518a57119a 0x14ee42085568513) (w 0x3154071881f18a5 0x231462b8c0e8aaf 0x73c2e4c65f00b6 0x192e62b8bec8bf3)) (q (w 0x192a23bc13308ed 0x31742fc8453134e 0x9c429c811f0a76 0x9b41fe85050a16) (w 0x107414545f987e6 0x155a356c1d7191a 0x15ec30f86ad129e 0x197c02d80f3181e))) (q (q (w 0xff4462842d0bc2 0x1632079c05316ee 0xa24254864b1072 0x14c5bb80f3085e) (w 0x286c08f853d092e 0xfcc13683fd0bf2 0x1bc1a340f383b6 0x3e421089a71192)) (q (w 0x21dc4d3406f87fe 0x14f414484a900de 0xfcc13685f91436 0x1722037c0f303b6) (w 0x14c5bb806f0bc2 0xff42fc8a1b023e 0x1be0ed83f304da 0x1bc0eb8453134d)))) (q (q (q (w 0x9b42fc8a1b023e 0x1be07981db07e6 0x3cc0378b51134d 0x1afa037cc5d0bf2) (w 0x14c12986b315a2 0x112a079c57d0f3a 0x89c14c845f0242 0xe9411f87a117ce)) (q (w 0x3cc38086bd0e56 0x2a042be85630f3a 0x3da144c05301f6 0x14741f583c5061e) (w 0x1a9c349835501e6 0x14c144869b0d4a 0x94c4d3860681e7 0xffc079867b0d1a))) (q (q (w 0x14c1fe806f118a 0xfcc438845318ba 0x1e8418785f281e7 0x212c1aa80fb0c06) (w 0x19f436386d10d2a 0x1bc462887101e6 0xfcc2298c5d07fa 0xa7c45386ca81e7)) (q (w 0x38c4ca83910726 0x3ec2be89010f3a 0x1b4434a858506aa 0xff4462867d0d8e) (w 0xfcc2298c5d00de 0x94c33040e381e6 0x231414580f90c0e 0x38c339805307fa))))) (q (q (q (q (w 0xcd2071c06f07e6 0x207435940f38532 0x14b41c98673132a 0x15ec2da83fd18ae) (w 0x14c07b857d0f3a 0xd143318c5d00b6 0xff446283ff134e 0xcd419484208513)) (q (w 0x112c21982990dc6 0xd1608881db0b3e 0x7940f581230d6d 0x6a41a28673103a) (w 0x16d43cb85dd049e 0x15ec2bf816102c6 0xa2433180f716ba 0x16c0dd815102b2))) (q (q (w 0x75c62e81cf0cbe 0x14c462806f01c6 0xfca037c3fd07e6 0x1982037c06f1296) (w 0x109c2ed40e380a6 0x128c46689588247 0x1a0c11c86d882c3 0x7ae139806e82c7)) (q (w 0x17d2127c78301dd 0x29e05382310242 0x16c27d8b190cbd 0x267c0af80f700a2) (w 0x19a43b380c90ace 0xff462e85d30cc6 0x1bc13b811f03d6 0xa2660386b283d7)))) (q (q (q (w 0x197a037c27500dd 0x1bc0f5434594fa 0x200457d867280df 0x31742e987670bda) (w 0x19a403788a704be 0x98c08f858d07fa 0x1441a241eb80de 0x159c3f78bc7068b)) (q (w 0x1e6c21743eb8ece 0x14145e58b01133a 0x17921f9c06f07fa 0x118c28ec7670bda) (w 0xe9c1f9851c8aaf 0x1bc12f85d30726 0x12a4219457f87fa 0xffc2bf88af1072))) (q (q (w 0xe9c1f98557075a 0x1bc12f85d30726 0x1e3414e44a987fa 0x5dc09981b91776) (w 0x22bc41c843317de 0x14741c98557075a 0x174c1ff84a902ba 0xec41c9806f04be)) (q (w 0x31741fe83a707e6 0x1bc131811f03d6 0xfc020820682bb 0x564225801f0012) (w 0x10c42238133139e 0x7e0bb81f10ee2 0x1cc4633873d0cc9 0x7c32f82690ba6)))))))) (q (q (q (q (q (q (q (w 0xff4037811f07fe 0x145ff8206803f 0x1bc12f801e807f 0x1bf200fc06f04c6) (w 0x1c040f5c3fb160a 0x197c23b86fa853b 0x1bf46238bc90ed2 0x10cc38086d90e06)) (q (w 0x3f605e80fc874f 0xeb62e986df0d42 0x2eb21d3c3a70dfd 0xe9c3b3856718ce) (w 0x31742e986530c22 0x9a408f83ff07fa 0x57400f806f04c6 0x1a0a00fc06f04be))) (q (q (w 0x174c36c870317d2 0x1b5c07e8698874f 0xe1207ec5d30dd2 0xe1602d87670ace) (w 0xe1407c89cb020d 0x197c02d824f0652 0x174c1fe8bf3110a 0x6ec27d89d4870b)) (q (w 0x319c141873d1732 0x16f42198255070a 0x1d9c2b380fd0ad6 0xe161ff83fd0ba6) (w 0xbca16ac77f05a9 0x9340af8b8f110a 0x2f412b86a51732 0x319c48082830172)))) (q (q (q (w 0xb541c283ad05ae 0x3f42b585bd0866 0xff42e987670ace 0x9a408f866907fe) (w 0x1bc297826304be 0x76c00f851507fa 0x2f1c36b40bd82ba 0x6ec0e8873d0cbe)) (q (w 0x9a46338a2d0ace 0x174c08f84310ece 0x2f412f890f14ae 0xff41ff801f0a2a) (w 0x7e0ae806f03b6 0x95460e84fb01e9 0x138428588e11106 0x159c2e281bb0506))) (q (q (w 0x174c3b385890e7a 0x98c08f83ff18ce 0x97c134815d003e 0x1bc12f866500de) (w 0x17145fd8bda817b 0x2f4332842f0b12 0x7c0ae816118ce 0x174c131811f04d2)) (q (w 0x14ea05ec06f04be 0x47c05e8295095e 0x2f1a05ec06f04c6 0x188c3d040fd8af2) (w 0x90c0bf8bdf1366 0xa0c142856d0e4e 0x4c432f80fd0b7a 0xffc0fe8bfb045a))))) (q (q (q (q (w 0x5fe1788c5d07fa 0x97c2e9815d17b5 0x5fc436824380de 0x98c08f825f0ba6) (w 0x1bc0ae801f04d2 0x15b423e417f817a 0x16f2142c5d30506 0x12c2142c28501fa)) (q (w 0x319c0bf42d5888e 0x1994037825f04d2 0x20220bfc06f04be 0x2dc07c80fd1056) (w 0xde404b893f02a6 0x1ec4228a2517fe 0x2cc4243865f11de 0x7f44418bd5045e))) (q (q (w 0x3d207ecc5d07fa 0x16f412141538af2 0x197c3b8805102a6 0x12dc07e8c5d050a) (w 0x174c05e853902fe 0x9a4131811f04be 0x319c037815d003e 0x3f6037825f04d2)) (q (w 0x2294409887717c1 0x90a0a9c07b00ea 0x174c2c485c508ae 0x1bc12f826918ce) (w 0x8bc5fd89aa845f 0x240a984f3085e 0x171414182970ee6 0x574131811f0b12)))) (q (q (q (w 0x3f44668c670ba6 0x97c134817f003e 0x131425a415380de 0x2f5c04e422f9356) (w 0x21dc014870d0166 0x54c0038091045e 0x16242e28283052e 0x2f40ae8263023e)) (q (w 0x3f44668c670ba6 0x97c134817f003e 0x2b24121409180de 0x174c2c485c50122) (w 0x1bc134825f18ce 0xb543b84091803e 0x25043cc415382ee 0x197c41582850926))) (q (q (w 0x24446584e702a6 0xffc07e853d18ce 0x47c134801f02ba 0x174c1fe81db04c6) (w 0x2f462e806f04be 0x97c332401f82fe 0x1ba00fc01f00de 0x1c5200fc01f04ce)) (q (w 0x1be37f871d170a 0x196a048cc2d0dad 0x2cc433940bd8202 0x2964181887481fb) (w 0x150c05d8c1282a7 0x19c432e86630cc2 0x1514328415d8cee 0x1b3421286ca82ff)))))) (q (q (q (q (q (w 0x8be51b86b883b7 0x1a2121c2ab0031 0x1dcc4d640698572 0xae60ad8b5e850b) (w 0x124c3368bd10cc1 0x118405a83ff012a 0x281439885d3059a 0x1084194875c859b)) (q (w 0xec422780f91362 0x3e42e983b1059a 0x19c43988a0518ce 0xb5627a872c859b) (w 0xbce4dd8a5f052d 0x8b2181c0530cc9 0x31421c2c1b117ea 0x34444343ad80a6))) (q (q (w 0x19b45c2866e81a3 0x1d9c3ab8b2287e7 0x196c025866a87f7 0x14c2e9847d8cd2) (w 0x174c00c847c8953 0x11f620083ff00a6 0x5ac254809516c5 0x100423e813916e6)) (q (w 0x2654381447d87fe 0x12be080868e8953 0xc23e8a1d023d 0x9e2258c0610272) (w 0x5645c384e19602 0x11f450e80530962 0x18409c81b70006 0x12c409c83828963)))) (q (q (q (w 0x1c42285c0190963 0x198a28ac70b1722 0x31cc345451d88fa 0x1554078452f9942) (w 0x7040de82410ab6 0x17145e4873d0d16 0xc0c005851d0b12 0x197c32185670a16)) (q (w 0x12c602985d30962 0x47a28ec48101e1 0xf646b81f5007a 0x11f4002813517ea) (w 0x141c2413591ae 0x46423484e0870b 0x4d41c28ab1007a 0x19aa01ec47d00a6))) (q (q (w 0xffc2584135978a 0x142c1d6403d807a 0x12d201ec3ff007a 0x7f442c8b5300f6) (w 0xc02f8c36870b 0x5ac0e681b2875b 0x24dc1d0447d8272 0xe4c1c643a18a66)) (q (w 0x13862d48ab28963 0x1dbc3b080571675 0x1e9c214450b82ca 0x156c08b858b00ae) (w 0x297428581bf0386 0x13e409141bf82ca 0xb5c2ae82d30c1a 0x7d45a9412385b2))))) (q (q (q (q (w 0x71c31b836c8387 0x1d340dd84fa838f 0x9045b8436d911e 0x13860bb84e08853) (w 0x45a27cc3fd0031 0x30c4804117846e 0x4cc0e8831e846f 0x6c3af431f88be)) (q (w 0xd5c642450b8042 0x329c22f87c286af 0xc8c24a445f8892 0x116c6304495836a) (w 0x74422f4539832e 0x14ee22d864e88bf 0x112a085c10b14d5 0x242a2a1c15902a2))) (q (q (w 0x1e022a2c27d0ba6 0x91c2a645558996 0x155e06480f68a9b 0x19ca2adc13b0361) (w 0x79c0df457f942a 0x16841f481e903c6 0x6fe2c4853f1046 0x19c20f1c3a50ce9)) (q (w 0x153c35a440b8816 0x152c20845858d76 0x1a0c1d287028a97 0x167e1c7839106aa) (w 0x17262e9825f0b35 0x216a2f0c2590ba5 0xa2c2e485e111b6 0x17263378af70ba6)))) (q (q (q (w 0x216c2f0c25f0ba5 0x59633781650cc6 0x17962cd85e107a1 0x17942f9c30107c1) (w 0x5942e4859b0bc2 0x166e43883d082cb 0x17263b087391861 0x216a2f0c87108b1)) (q (w 0x316c28645e5803e 0x208410280810a0a 0x1f1c4af825f04e2 0x20610a85d300a6) (w 0x17cc102c28b0ba5 0x2bfc57c421587a2 0xf4401384d70866 0x14360ce85d300a6))) (q (q (w 0x1acc16b83ff0d61 0x1ae411783fd090a 0x8be01385d300a6 0x17242278aaf023d) (w 0x8bc337866d004e 0x14340d285990c3e 0x9c26b843315fe 0x7540eb819d00a6)) (q (w 0x174c10a83d10376 0x19ca0b2c3e102ca 0x7c0b241a589e6 0x174c2f08164842b) (w 0x94c0784165842a 0x8be4a585d2842b 0x94e367854f0d91 0xb5e351854f0d39))))))) (q (q (q (q (q (q (w 0xd3c21184db0349 0x59400f840a890b 0x1eec2828c5a89b7 0x59426d885a8a1b) (w 0x754253838a82cb 0x116c265817489b7 0x47c1458259155e 0x1e140b2819d09b6)) (q (w 0x179401384d70ba6 0x9c18085e4804f 0x174a0bac3e1004f 0x300226dc17504da) (w 0x9c62b454f869e 0x136c41385d28b33 0x315a26dc02707c2 0x59426d81750292))) (q (q (w 0xda20a4c0270ba6 0x166446f816104be 0x9c26d81750292 0x9e0b2819d0ba6) (w 0x102a0a4c1d708a5 0x174c013859b004e 0x5963bd867282c3 0x11620bac05b0aad)) (q (w 0x1162013c02702c2 0x3e44824161803e 0x9cc16b80bb0516 0x21c400f825f04a6) (w 0xbf464941d78ba6 0x2074128867302be 0xb5c05d81d70b6e 0x21c400f858504a6)))) (q (q (q (w 0x97c139805302c2 0x75e013865f0ba6 0x197c0eb81cf045d 0x197a0ebc5d3004e) (w 0x9b413880270b5e 0x3e410a422f8ba6 0x1434339822f040a 0x7c438808104e2)) (q (w 0x174c0eb826d02c2 0x58443882d70176 0x19842e98273003e 0x97c33185d300a6) (w 0x5861f080818ba6 0x174a0ebc08110b5 0x9e013865f162a 0x75c013830107a1))) (q (q (w 0x21ca013c1610102 0x288a040c82d1846 0x5860bb89b50ee2 0x17aa0ebc98f0ce5) (w 0xb540564205832e 0xdb41948421079e 0x312c241842302be 0x14fc1f485dd0932)) (q (w 0x31d436b422f804e 0xb5653e852c84a7 0x1bf416bc02717a5 0x23b433b42fd8d42) (w 0x197400f83fd0cd2 0xff4633866505fa 0x1ba416b869885fb 0xff41ff8c6705fa))))) (q (q (q (q (w 0x6dc55887fe85fb 0x197c4a6813b0fae 0xc061ff805100b6 0x197463382d718f1) (w 0x232c26581b486d3 0xa540bc88170eb6 0x7e447880090526 0x4cc21682090432)) (q (w 0xc42104cb7b0886 0x30a4182436d82de 0x20d448143d1885a 0x2aa0a6c42d029a) (w 0x28a2055c4050032 0x281430b86150c72 0x2d42055c0ab080a 0x23b432e43e18a22))) (q (q (w 0x18c4332866f0cd2 0x29ec08f865f13c6 0xca425980ef00a2 0x177c64e87bf097a) (w 0x7c1ff83fd0ece 0x201c05b43e9804e 0x288c074865e8817 0x177c1f4808b0816)) (q (w 0x19cc219891d0ece 0x25841f082930652 0xa2c20c83ff1192 0x3a601383fd083a) (w 0x102c51181090cbd 0x3a447382fd0116 0x25841f0832907fa 0xa2c20c83ff1192)))) (q (q (q (w 0x177c54d40e9883a 0x3174084c0270ece 0x129c32f8a590926 0xff4074811f0552) (w 0x23244b083e10652 0x14b2074c41907fe 0xffc46480e9099a 0x89c33040e98832)) (q (w 0x5640ca81de87c3 0xfa4644883087d3 0x21041fe83ff16a2 0xfa65ac815901d2) (w 0x1132205c4e711f9 0x289420584f30456 0x2cdc15687cb0126 0xb1420e841907fe))) (q (q (w 0x46449f82788817 0x145c20584731172 0xfa414580e9003e 0x2641628b51083a) (w 0x87c46b88908817 0x102a221c11b0432 0x2d4416284431082 0x3a420c841d0132)) (q (w 0x197c2498108858b 0x2d4042809d147e 0x11cc1b4815b016e 0xfa4145832907fe) (w 0x210462e82c3083a 0x3a416284190a5a 0x197c16685a2810b 0x9c1ff8a3f016f)))))) (q (q (q (q (q (w 0x2d42f180b68213 0x10741f4828b0212 0x3a420c852d1082 0x2d9205bc02707fe) (w 0xa2c1b480b70056 0xb0c162841d07d2 0x21620c8085114e 0xda205bc52f0dc1)) (q (w 0x3122074c26504b6 0x27fa084c053144a 0x18ac37f415b804e 0xb16013871d0e52) (w 0x1fba166c0270eb9 0x288c32f43e9804e 0xe2c127805114f6 0x199c42085110a0e))) (q (q (w 0x14ac19483fd07fe 0x133423484c91326 0x93e01384190a5a 0x1b7c211817115bd) (w 0x1b641aa862b0bb6 0x13d400f83ff0dce 0x93c62e84190a56 0x5c601383fd0ce6)) (q (w 0x1fbc0aa8455020d 0x9c0dd84fb0366 0x1445a580ee820f 0x3be1fe83ff036e) (w 0x3174083816b1769 0x125c32f889301de 0xb3426081bb038a 0x14ac042832907fe)))) (q (q (q (w 0x317420c852d089e 0x177c2b5862502e2 0x3be01383fd0ece 0x2fc456f85a90cbd) (w 0x159c077868b058a 0x21400f83ff0ece 0xff4339824f18ba 0x1fda077c02702e2)) (q (w 0x8743af811f0636 0x2fc4341410787fa 0x1d9c2ed856706aa 0x118c22081070cbe) (w 0x3bc21184330862 0x13d4296808502e2 0x19cc62e84190a56 0x1b62077c02707fa))) (q (q (w 0xb340e286c302ea 0x197c3b38567016e 0x258a083c027089e 0x1b6406483551906) (w 0x32743df86730d86 0x1d9c2b386530f3a 0x10a43664171804e 0x246c0db84411126)) (q (w 0x1474239805100b2 0x40463983eb0fde 0x16f416183fd07fe 0x125c0dd87670ace) (w 0x15ac31284c1031a 0x93c62e82cd0392 0xca420c852d089e 0x5a218dc027003e))))) (q (q (q (q (w 0x225c4b1803903ca 0x1a0c48d80c904a2 0x19cc18d867d0d22 0x1efc2da8107033a) (w 0x1894260818d193a 0xb340b881c90ad6 0x1064296844f18ba 0x1d9c2b380b70652)) (q (w 0x21412780ef003e 0x10744be802707fa 0x196201cc4190a56 0x142420e828b107a) (w 0x3be20c852b0072 0x6d422080db011d 0x9940c881070366 0xffc239811f032a))) (q (q (w 0x1054194801f07fa 0xb0c2968085083a 0x141c284824f18ba 0x3bc1b484190a56) (w 0xcd41a240398072 0x1d9c2ef8801062a 0xe42318c5d0652 0xe601384190a5a)) (q (w 0x16ec06481a101ed 0x2f6433b8663044e 0x7c13c4085803e 0x9c1fe8bec811f) (w 0x2241638a8681b7 0x199405e811b1512 0x107420c808f01b6 0xfdc336408f86d2)))) (q (q (q (w 0x194c3378611085a 0x19d43388677045e 0x23c462e84230cd2 0x23c08e85191082) (w 0x7c01c841d0832 0xe82047c02707fa 0x18ec32381e507aa 0x15ac4f488650b7a)) (q (w 0x19dc33184f70192 0xd5433a86650ce2 0xff43398669004e 0x23c420801f0072) (w 0x9ac4d3802e811f 0x1ec1fe84190162 0x4240fc84f100ea 0x23c00f80391006))) (q (q (w 0x265a017c027083a 0x56419a84910532 0x25c432f817d06fa 0xa2c3c88645032a) (w 0x2a6401787670bbe 0xffc4788109000e 0x20fc62e83fd0652 0xe404788031082)) (q (w 0xbe013801f083a 0x73c2a180f30cbd 0x47c135815c80eb 0xca4145819500ea) (w 0x19cc4208c5d083a 0x23c02987670bbe 0x9c0178431003e 0x2aa43158ab481df))))))))) (q (q (q (q (q (q (q (q (w 0x131c2278c61053a 0x224c162828b0376 0x194c312861101de 0xff419483ff0ad6) (w 0x210441f8c5d0072 0x19cc00f841d011e 0x13a017c027005e 0x8741c3836100fe)) (q (w 0x8ca027c295011a 0x23660480af126a 0x26f40158a8904f1 0x2432f80511772) (w 0x254049817501ee 0x107420c808b011a 0x267c0af88c90526 0x31cc32d889703c2))) (q (q (w 0x19a406487670ace 0x7c01780530cca 0x23e01383ff07fa 0x23c63382d70cb9) (w 0x199c1fe80530cd2 0x1992047c66307fe 0x5d4042865f162a 0x199c33486630cc2)) (q (w 0x1d9c2de85630ace 0x2324047856b0ca6 0x10741fe83ff005e 0xa02017c0270072) (w 0x198411d83e10342 0x194c2b1856b0b7a 0x8bc3394085804e 0x107420c862b011f)))) (q (q (q (w 0x28ec3a240af804e 0x2c5433880af0cde 0x124c32f80850cca 0x19d4017841d00a2) (w 0x19dc1ff86670072 0x2161fe8669003e 0x30c16983970719 0x303c14d82a1077a)) (q (w 0x177c04283150626 0xca432987670f3a 0xffc33380390cea 0x21601383fd0cd2) (w 0x20ea057c5f10cb9 0x17bc3208c71158e 0x91c35586731222 0x99401740ef804e))) (q (q (w 0x19d427b80ae81e7 0xd5401c80f3015f 0xe405740f38ce6 0xd82057c67306aa) (w 0x144c1c38c090126 0xff4027808b023e 0x107420c8415003e 0x2bc42080850072)) (q (w 0x8ac434404f81e6 0xbec1a385fd04ae 0x25a404a800902f6 0x19bc56f843118da) (w 0x18ac079804f0ff2 0x214017801f07fe 0x9c33983fd18ba 0x2112027c01f0cee))))) (q (q (q (q (w 0x24c00480cd11ca 0x2104045808d012a 0x107420c84150686 0xbc0fe805306d2) (w 0x2894598408b810a 0x7c25a80931006 0xe41ff808b1192 0x19a2045c085005e)) (q (w 0x199404583fd009e 0x196a027c08500a6 0x7c33a867701de 0xe40428303005e) (w 0xbe1fe8669009e 0x9c1aa84f70bb5 0xf5c24e86508073 0x154189404f804e))) (q (q (w 0xa8414d88c710ba 0x31c16c83c4810b 0x23606183568117 0x53c0f482350311) (w 0x3be0e68abe815f 0x3ce30c824d023d 0x32940f481a31139 0x1ef43394107804e)) (q (w 0x57621686488213 0x19ca0b4c1f50ce5 0x1424339417183f2 0x626276867282fb) (w 0x19ca0c6c4f10ce5 0x135c21941a3885a 0x79627386728393 0x19ca0fac4eb0ce5)))) (q (q (q (w 0x9c14341f989ca 0x93e0138410845f 0x19ca128c0270819 0x9c29042658a0a) (w 0xa1e013851e8503 0xd8214ec35d0ce5 0x9c26042c389ae 0xb360138530858f)) (q (w 0x130a16bc0270a6d 0x9c29942d9804e 0xc4e013840e85f7 0x19ca18ac0270a69) (w 0x141c33941fd83fa 0x80610086728637 0xa0a0ffc1ff0ce5 0x1ed43394283804e))) (q (q (w 0xd0e26b8430866b 0x19ca1a2c02710c5 0x9c2e34347917e 0xd76421867286af) (w 0x1e2a1b0c8bb0ce5 0x9c32b437d804e 0xe2e4938672870f 0x189a1cbc7490ce5)) (q (w 0x9c2b543a1804e 0xf86013874e878b 0x194a205c0270b11 0x9c443440d804e) (w 0x10460138766881f 0x226220ac0270a7d 0x213c3394419804e 0x10a64708672883b)))))) (q (q (q (q (q (w 0x19ca216c0271201 0x23c433944319252 0x110e4b786728867 0x19ca22cc9a90ce5) (w 0x9c1204469936e 0x11ce45886728483 0x19ca241c0270ead 0x9c281449d912a)) (q (w 0xe0626b83808983 0x176a261c0270eb1 0x135c51a44c7804e 0x136e41786728993) (w 0x1d4a272c8ad0ce5 0x2b2433944e7804e 0x13b649f867289d7 0x20a2278c89f0ce5))) (q (q (w 0x9c32844f389ae 0x14164b986728a07 0x225a283c9dd0ce5 0x9c58e4509804e) (w 0x14460138af08a1b 0x19ca289c58d0ce5 0x26bc339451796a6 0x148601389ea8a3f)) (q (w 0x2a2297c02717c9 0x9c5e840a9804e 0x14ce013899e8a63 0x2ec229ac0270bd1) (w 0x9c0254537804e 0x14fe60586728097 0x304a0ecc1d90ce5 0x135c3264557804e)))) (q (q (q (w 0xc1e18386728ad7 0x2e1a2c2c5970ce5 0x12d4339458989ae 0x16366018672896b) (w 0xf6e339802707b5 0x28ca274c4e90ce5 0x22dc339459789ae 0x166e01388648b33)) (q (w 0x23ca2d1c8450ce5 0x2f2c33945af804e 0x171e4e186728b6f 0x244224dc0270935) (w 0x9c31545c9804e 0x176e61286728ba7 0x19ca2f0c0271719 0x9c27e45e390ce))) (q (q (w 0x17960138c0e89fb 0x19ca277c02709dd 0x2b433945e99842 0x81e26b8206815b) (w 0x2fe01384d7017d 0x27a22f5c0270fd1 0x102433945ef804e 0x17c64c386728813)) (q (w 0x19ca280c5010ce5 0x135c01f439f873e 0x17ce3248672807f 0xd021f5c02707d5) (w 0x9c0fd4341804e 0xcbe013832e83f7 0x19ca1e3c027078d 0x70c33945f58de2))))) (q (q (q (q (w 0x17e60138bf68387 0x31da179c2f30ce5 0x9c06845fd804e 0xa1433940d189ae) (w 0x48e0138122850b 0x19ca0e3c027038d 0x135c1fd4385870a 0x9c11b43fb804e)) (q (w 0x135e38b8672846f 0x6fa301cb7b0ce5 0x9c1ee41bf804e 0x8161028672804f) (w 0x19ca180c3010ce5 0xf4433942098412 0x5360a6867287a3 0x19920aec15d0ce5))) (q (q (w 0x74c0a243dd97b2 0x10945a3414590e2 0xe743814607882a 0x173c1a246178df2) (w 0x16407b45cf8d92 0x26543ce840c81ef 0x189e1d884428c47 0x632315c07f1449)) (q (w 0xd3c0c4463183c2 0x190627085908c6f 0x2f72322c62505b1 0xae405946498376) (w 0x5b60b68b488573 0x192e08c816b0555 0x281216bc4a105ad 0xafc4f344a18c2a)))) (q (q (q (w 0x41e08385e4857f 0xb6230ac6050821 0x15b40e285c30aca 0xb6627a8630838b) (w 0x1c14381823f10c1 0x24341df45658c46 0x117c0e484488adb 0x117e3d6854a8893)) (q (w 0x2450981790391 0xed40a982968a97 0x54e3f988750696 0xafe23082bf0a59) (w 0xa0a1a5c1c90889 0x8743c843b58476 0x8ec1ce8522888b 0x2f605e866488c3))) (q (q (w 0x10343ce89510719 0x1ec1a78097007a 0x77420845c39836 0xd345dc889083bb) (w 0xde414989bf0006 0x131400c807b06be 0x26e21bcc5c307fe 0x70c21780e501c2)) (q (w 0x135c23a89e3023e 0x14c1a681151772 0x10bc28b40e18526 0x14ac07040e58456) (w 0xddc4df832706f2 0x17c03d82c306be 0x170c1ff84c50032 0x1f5c07281b881c3))))))) (q (q (q (q (q (q (w 0x17c07082e90092 0x170c26283ff0032 0x386200807b0586 0x38414c834f0741) (w 0x396597872e81c3 0xba61ce845f0719 0xd3619383ff0699 0x142c24588210851)) (q (w 0xbbc1ff801916e6 0x840018067069a 0x38404e801b0046 0x10041af82950586) (w 0x14ac31f434d80f6 0x15fc00d83271526 0x2e6a1bcc0230042 0x17fc1c68313073a))) (q (q (w 0x117e2be85790f3a 0xba423ac7430dc9 0x3242d942e988be 0x1be436d87110d92) (w 0xca4266852705d2 0x74c0af8a0506f2 0x8451f8b730376 0x19c1a787d50a16)) (q (w 0x206c4df83ff0526 0xdd41af8377069a 0x1ec04e84010586 0x10bc57a41d381c2) (w 0x74426687ff0896 0xc9c00c8a3f16e6 0x8c010800305de 0xd341ff81d30036)))) (q (q (q (w 0xb0c070809d00ce 0x1ec200835f052a 0x386297866880cf 0x1bec36580c9020d) (w 0x124c2f241d38d6e 0x1b447a835a8587 0xa7c24d83a106c6 0xfa4216803100b2)) (q (w 0x28c03480a485d3 0x2b340d8406985ee 0xc9e308840c85df 0x6da1a6c4a716fd) (w 0x11a4219435b83a2 0x8bc3d280f486c7 0x2f8a117c5c50b06 0x35609c8b3501aa))) (q (q (w 0x86449780e90405 0xbb40a6888886ef 0x10cc149829508b2 0x68c1ff851706ee) (w 0x4f409f839702aa 0xde600180050afe 0xde423983770a2d 0x141cb81550346)) (q (w 0x8221bbc57f027e 0x68c283851709d2 0x10a422e83d08413 0x47c0d6817102ba) (w 0x824003839f1392 0xbc1ff801f0b8e 0xe5c0aa81a313ca 0x307a0b8c3770afe))))) (q (q (q (q (w 0xe1444489c90912 0x1244fd89f08413 0x1c0e1848d023e 0x68c1ff801f0412) (w 0x5c409d839702aa 0x12ac1c541718afe 0x42409b892f06f6 0x68c17f82971262)) (q (w 0x229c10286408213 0x424283801f0716 0x10cc003851706be 0xa9c15e82c105da) (w 0xbfc179851f052e 0x22aa084c1710346 0x5c417f851f07fe 0x4260d181090526))) (q (q (w 0x9e20e1c2a712f5 0x1392104c21d0322 0x298c0c4838b0a4a 0x62600f81710346) (w 0x9401182310405 0xab407481a5000a 0x17cc453811f14c6 0x8e0c481710346)) (q (w 0x8e0118a630715 0x68c0e188cb0522 0x626218801f02e2 0x62414a83ff1195) (w 0x6dc44441898346 0x27cc01284cb029a 0x5c415684e50006 0xa5424e83ff0526)))) (q (q (q (w 0x4240c48489003e 0x8c0b840258346 0x1d42011c025003e 0x24bc2c88517070a) (w 0x289c2198151035a 0xa4449882c1093a 0x122400f81710346 0x9408481890326)) (q (w 0x941ff8022804b 0x6041c289328047 0x21344534025830a 0x822084c9e50282) (w 0x21f40848053070a 0x145c1af8219068e 0xffc2198003000e 0xe1409d81848213))) (q (q (w 0x5364d883688283 0x145c1af82550a0d 0x50601181090282 0x2bd41008a11023d) (w 0x18840c141718b1a 0x9409981af02e2 0x8c0848141000a 0x42663d8296804b)) (q (w 0x5061fa8413068e 0x2b420b844506d1 0x1ebc18a833882e3 0xf3c208840f0bee) (w 0x14509802503ae 0xffc20e835f0c56 0xff401180ad09ea 0x8040a08170804b)))))) (q (q (q (q (q (w 0x50620e8025034a 0x141c0b8c0e9023d 0x229c05681a50432 0x107401283470826) (w 0x31ec0a641418282 0x941a3814100a6 0x15d2012c41d0826 0xdc06582df0bb2)) (q (w 0x50630385e105ea 0x5362f78b250c45 0x3320c0c13306b5 0x1dc40a3418589d6) (w 0x14bc37c41898ebe 0x6b61a283c6834b 0x6be2028a691135 0xe320e1c11907b1))) (q (q (w 0x404341420986ca 0x11b44d842938db2 0xec414ac52d0842 0x112c27742a786d2) (w 0x10343ce838f0532 0x5440ac88ff18ba 0x3e441e828b0726 0xbc15342ad817a)) (q (w 0xab407c883d140a 0xec431c8018857b 0x19aa156c2ad057a 0xb061c982bd85c2) (w 0xb0216ac05105a9 0xab453e852d0f1e 0xab41f442c18032 0xa9a160c2c100a2)))) (q (q (q (w 0x5642298369021a 0xb0401783b10a5a 0xb061f5852c854f 0x13c04242e198ba) (w 0xe3c38a871b061a 0x1e7424d83e9071a 0x13d420a85dd081a 0xb841c984690866)) (q (w 0x7c1568669085e 0x159c47c404f98ba 0x21620684110f3a 0x118c09b896d0895) (w 0xe4c1788084826f 0x118c62e82e106f6 0x29fc1568669009e 0xe4c277404f803e))) (q (q (w 0x317402781590a5a 0x112c14c8386810b 0x14b41c98151010a 0xa52027c04f02b2) (w 0x56c62e4085805e 0x1443b886ca852b 0x31741f4852f0936 0x2141c982950cbe)) (q (w 0xab4027802306d2 0x106c17040858cd2 0x1eda042c2ad010a 0x43c20d827b066a) (w 0x46408d81cf14d6 0xa5432f410f803e 0x13c042810f04f7 0x14bc331404f855a))))) (q (q (q (q (w 0xab4334811304ba 0x216153804f0516 0x2140ac8a830579 0x216153804f055a) (w 0x16d40b281e118b1 0x173c1db840f06e6 0x97c139839308da 0x19a404285130f1e)) (q (w 0x216153804f055a 0x13c18387550f1d 0x11a42db410f854e 0x15141ab86ae8227) (w 0x1b745a086ae84e7 0x1a2c11c8ba08517 0x1034308828b1792 0x113c08c811b04e6))) (q (q (w 0x1a2c025870a84e7 0x197c1398077038a 0x1e3c2c2844f0366 0x59424b848703c2) (w 0xab433483731092 0x16640898423010a 0x2a34087833d05e6 0x43e28982a7009e)) (q (w 0x43c1db82c90f1d 0x43e02782a70a26 0x182a089cc050d69 0x59633482ad0726) (w 0x1a1411c85c90815 0x21433081650db6 0x1a420b2c2a7009e 0x19a40b287110096)))) (q (q (q (w 0x596087804f054e 0x14520e2c10f0ced 0xedc3f982738c16 0x14a432f831b00ee) (w 0x85c11881550262 0x21415681ff012e 0x19a40e28393021e 0x13c201803d054e)) (q (w 0x9cc03b403d82ca 0x4c432f8979042f 0xf4116815502a2 0x21415686690232) (w 0x5940e28393021e 0x85c32f403d809e 0x5445c8876a82a3 0x317c33b865f00ee))) (q (q (w 0x19a44b0852d02b2 0x21402782a7055a 0xb3203bc03d021e 0x13d443540858c02) (w 0x19a40e2803d0a56 0x1b9a01ec04f0cd6 0x1ca438880e50a46 0x28042c081130476)) (q (w 0xf42088605073a 0x1dc419181f0821f 0x2bd451e85a9023e 0x54600882a48227) (w 0xe841cd80310186 0xd5431183e9085a 0x59657081c282b3 0x26f20e1c2e90cd9)))))))) (q (q (q (q (q (q (w 0x5bc154834d0646 0xa5c18d818c838b 0x1fac492834303fe 0xf2409d81390012) (w 0x3bc0e681c505ca 0x4643bb834d1492 0xc9c21d40ef894e 0x9e5888026838b)) (q (w 0x160c205421787fa 0x57c27d820c84e7 0x18cc29985670376 0x1c6a05dc0bb0822) (w 0x100c106c01f0ba6 0xa2e38986ed0df6 0x55629681550361 0x5820f9c1f31671))) (q (q (w 0x3d407880510172 0xe1c1868482852b 0x2c7c096855c852f 0x139a152c2250452) (w 0x4bc195829f1256 0x15742af858f0ba2 0xfa40628059052e 0x10442ef815b085a)) (q (w 0x4be1c98386818b 0xf541eb842111d2 0xaec64b42a7879e 0x231c2158023070e) (w 0xf0c52d88fb061e 0x157c30782a71886 0x179407b80f900aa 0x1bfc3678ca10e7e)))) (q (q (q (w 0x10442fb840b0b06 0x168a156c4150c26 0xb641ab4185830a 0x42c51442bb87c2) (w 0xaf62a4842e8217 0xfa2164c4c90ce9 0x2e421642cd80a2 0x113c0908a9085b3)) (q (w 0x5a2170c52d03e6 0x13fc04987ff0a96 0x4dc59b89e11482 0xba627c87d70276) (w 0x1fc4004803b01ad 0x26fa01dc4f90eca 0xbb62218361114a 0xc9c5484307823e))) (q (q (w 0x104426c8c00861b 0xc6e11f834106ae 0x8ec14084d90449 0x8ac2618516844b) (w 0x3164331422b8242 0xff420785b50cd2 0x6c00e823303c2 0x15dc62c884a8037)) (q (w 0x762578293165a 0x16bc32f81bb1699 0x14c05b801d0bfa 0x103c2da84110ace) (w 0x16c41581a8803b 0x25432f82310242 0x1a0a05bcc5d0eca 0x14bc381428198b2))))) (q (q (q (q (w 0xcfc14082470202 0x1e5c00d80b7003a 0xff420785b5082a 0x31fa00ec8d703c2) (w 0x48420c815f0372 0x1b9436c87e10192 0x285c36186dd0dc2 0x184c46b81e1003a)) (q (w 0x14c20884150ace 0x7662e801b07fa 0x31f432f8b6f0371 0x104420785670b6a) (w 0x3174064813f0036 0xff43348663003a 0x2de24981a8803b 0x5d462e42818376))) (q (q (w 0x14c32185670cd2 0x16cc33b432787fa 0x1ffc30c80bd0cca 0x6dc0af81bb03a2) (w 0xc9c32f81390372 0xc02986690192 0x7400d801f07fa 0x43405a401d8cc6)) (q (w 0x8c43b2865506d2 0x14c59b80950762 0x67c3344327803a 0x14c32185670a3a) (w 0x7c1fe8053017a 0x2fc433e419f864e 0x159c0cf832b8d8a 0xffc19380530c86)))) (q (q (q (w 0x13a0cfc7630cbe 0x28741c1811f0b12 0x7400d83fd0006 0x2f4070401b8042) (w 0x197c20885670656 0xffc029819f0036 0x6e181832707fa 0x7647483d7077d)) (q (w 0x1bdc348827317e1 0x13740f684e281c3 0x157430785a5084e 0x174c046808b0abe) (w 0x17dc2f6856706aa 0x884206862f0822 0x10d400d824b0016 0xffc1818b3701c2))) (q (q (w 0x1a0a005cc5d003e 0x10442b38bf1166e 0xc0c1ff800b0dd2 0x724226400b87fa) (w 0x4fc4f081430a16 0x13b400d800b0cbe 0xfa2005c01b027e 0x14c04a8493017a)) (q (w 0x134c2ce40e187fe 0x16840dd8a0d0356 0x57c243840b0a42 0xda40c28121085e) (w 0xff4029835d070a 0xffc005801b005e 0x384118413f81c2 0x6c4468aca8287)))))) (q (q (q (q (q (w 0xb24068419f81c2 0x38411981e1003e 0x34600583fd027e 0xffc20585a10501) (w 0x102c2d080b681c3 0x262439840b787fe 0x34409080e1016e 0x5cc0cf802f00a6)) (q (w 0xffc1fe8003033e 0x2c09f83430036 0xc34032843c81a3 0x1cc426a844f00cb) (w 0x50c09080e1016e 0x34417781730516 0x4fc1a184150c26 0xbc1fe800300a6))) (q (q (w 0x2de005801b07fe 0x8cc33481e107e5 0x197c09c816b15b6 0xe14206862f016e) (w 0xff4005801b085e 0x19c41e981ea81a3 0x10442f6828b18ba 0x10bc1c284150c26)) (q (w 0xbbc1fe800b07fe 0x47a070c01b01a2 0x4e40db81d10706 0x197c06880e11542) (w 0xd0c20440d1816e 0x4e40688a390ebe 0x6c00580b70cbe 0x2e00183fd07fe)))) (q (q (q (w 0x18da00dc0530179 0x2de3a5893909ea 0x1aea068c29f0a21 0x28841b640e195e6) (w 0x1b6406486c28273 0x7a42d38632827f 0x1a3a0a1c40b0b5a 0x16e433b41038206)) (q (w 0x4ac2f241738cea 0x4841144107820e 0x67e07b82d28257 0xc5a0d5c4af0dc9) (w 0xc0c40941ed9462 0xb5c1474231848e 0x92612485870b62 0xe6c12482110629))) (q (q (w 0x13f4128814b072a 0x158c2ff849f0452 0x15ec2be85790f5e 0xad4127414b83d2) (w 0xf7c59985d1071e 0x3c00884c28423 0x11fc14682de801f 0x204151818b1186)) (q (w 0x176437b882502ce 0x15d413485cd0b26 0x5040f780cb0ae6 0x1b1437480b901ba) (w 0x184430f83c50c8e 0x1b426f834f081a 0x103c316842509c6 0xd1430d86f48103))))) (q (q (q (q (w 0xff437580ff09fa 0x1ba416883cd079e 0xfa402982528197 0x165400782a50d62) (w 0x2e4065847f0316 0x16b430f84110c0a 0x138c036834f0816 0x103c31684df09ea)) (q (w 0x2060408699084a 0x1bac151839b071d 0x175c1fe85590b96 0x181c2f082f505be) (w 0x10442f686e90102 0x138c03684df06ce 0x206207862d084a 0xde01a80370bc1))) (q (q (w 0x10fc129812d01c5 0x156400782a301ea 0xbd406e82df0bae 0x57c30385e10282) (w 0x2040f0806b04ae 0x10342b38611006e 0x1b1405c84250822 0x1ae2a286da801f)) (q (w 0x14aa040c7b91029 0x8f408b40cb843a 0x78432f835700ae 0x2e40288a110c42) (w 0x159c21680f5046e 0x10da02bc1870822 0x1442df40ff8276 0xefa08bc3e902b6)))) (q (q (w 0x174c2fd4141854e 0x1a04408803907a6 0x19d41d286830d22 0xfa4216859f0022) (w 0xffc00f84110bda 0x47a01cc13507fa 0xb4c00e4167822e 0x17b41aa808d0742)) (q (w 0x159c07880310bee 0x19a41f480590822 0x159c1ff80f106de 0x7c28e83fd0822) (w 0x4d41fe84110ace 0xec3990746 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17531416866987303042629638),(5,15100993671),(7,4178461136903845854133726464032795),(10,1121499123834839191),(12,15033811097),(13,12282167329),(14,6862873405791205064729),(15,2072801),(17,1058472921126355058),(18,9298199468923451842674),(19,15033909404),(22,1085496716772851885),(23,1843409),(25,6937411063155642406598052764311628),(27,58830448975883),(28,1116976278189842464),(29,9298280529865903366297),(30,136903828775026),(31,65893357071029458533671027),(32,102816619552937),(35,129207784136843),(37,6510305305),(39,1121520016904495218),(41,1581239),(43,6899861456334377713689),(46,2877899250978160459782),(50,108207494859540559343444006),(51,14161666199),(52,46524866334467124885236265115845738502),(53,1008911876090167328),(55,916148173254470455440685531186),(58,100953829202875636104429647),(59,1121516166264987762),(64,5132066194895909285793383432183977),(66,1589839395724034140),(69,1558295504352829451),(70,12766687287315840753683),(71,4564076999280242113742969445769295),(72,927847086555775009),(76,136904768757913),(77,13577366650333038239821),(83,6125867121832278753132629807456270),(84,53332421574685),(85,794657),(86,134155587002482),(87,6368961373794592712843636861444142),(91,7627032830268672713277070407041103),(93,355820108649857053),(94,12886147105),(95,70730646958599258543751206),(98,29319365976952774460702738),(101,16711876789),(102,102814874558598),(103,120407060603014),(104,56630151036942),(106,71032730817071915745009831),(107,986391134678147211),(109,15101018144),(112,8855274924974552252467),(113,1581110),(114,1135043460572610649),(115,106115422912680),(116,15101026477),(117,5111711971772808855189187672096916),(119,1085496715094909101),(121,8892154898478624088202),(123,157235464585223),(126,1098993770350174322),(127,70730683680988008283480206),(129,1116976278525452321),(130,1062978719843836079),(131,7600896291124636147738),(132,1121523315305513164),(133,869293695874343065),(135,2810220603309908539453653293358832571992727584),(137,8670987648018593210482),(139,11610480672),(145,20771520163811004558456401839370944518),(149,170435509936178),(151,1777734),(154,15033630809),(155,1121523314634186921),(156,72544220164525770350649517),(159,981890284365807643),(160,470988184575097660346644185845315544432650),(161,4243043903368260222991),(162,1121528813870129327),(164,1085491218207809689),(165,47688589934739842280479362056246788120),(166,1121459535241429042),(168,30830486416546749686603786),(169,75264524642108867918545072),(170,1121515067021910185),(171,86447494243346117275418638),(172,4243210557447610155040),(173,5301985312),(174,1121525515335147634),(176,1058448728514576526),(177,8043645190834743615543),(178,5111761502371956351913612400763050),(179,98967321436192),(180,100617462112370),(182,932341891634405515),(184,123707608957096),(185,138555109040220),(186,1288079526509109295),(190,136905640812658),(191,563013732344275036),(192,1085494515534733454),(194,842273747042017394),(196,71032878246906568029356166),(198,134154512908402),(203,1121528813870252205),(204,119857237205085),(207,708129208633042580046308655122),(208,3288653839),(209,129208120270962),(210,1008926169741352992),(213,1116998270905679905),(214,8265123232001402011680),(215,9150269661035786412057),(216,136901748514982),(223,4612194984013112729647),(225,1035890592498442272),(226,57181517660198),(227,309521281802300122541683277873),(228,15705333875),(233,69521278246026908877504559),(235,842266599142613106),(236,1058472919582482546),(237,8634112156672665083962),(238,14631256096),(241,16643727385),(242,134705409581170),(245,7261716727097430491967127309467727),(246,12323478933583866413070),(247,27202970889757340920266758),(248,71032730812578761746538665),(249,837770147146129523),(250,124808731189362),(251,102816485367922),(252,134705409843314),(253,50031738748942),(254,102816619585650),(255,100617327632498),(256,102816350888050),(258,75264524642104469267742834),(259,6899902032168378056819),(260,846779097643475418288104751110),(262,69521536180647134709375055),(264,123323421648819865892134944),(266,517946396431876122),(267,14698365084),(269,69823804938909941658673325),(273,1396179110363324454),(274,931024605758256128664122433591),(277,4584364367596924081625653805113414),(279,15975668589031089176608),(280,9150449835259397087257),(283,6107168787),(288,1441187618443493401),(289,69521499588938100039286937),(290,940931148534689195368192213057),(294,132503433502889),(306,139104933027954),(311,1121528813869990040),(317,15100919840),(321,175926222979104),(322,71031291772857637833588850),(323,1693419988130267224),(324,981886985562406939),(325,8634112174270958166118),(329,981890282084319265),(330,1288158698595016736),(331,436897547668422671),(334,120410819158130),(339,4564057192239613453070882377449482),(340,8892389109301029232813),(341,8486322025807343861928),(342,39881403955513025946757168566106710034),(343,69520909405732027682111622),(348,8597155599990870147206),(349,7748177509190992330807),(350,72846267156486791007436975),(351,136904701452454),(352,1121515065813098528),(353,13824811034),(354,76171182126839185881825359),(355,1657386792527921232),(357,6198826668829495689350),(358,1171488),(362,1121515066216488975),(364,1269792),(366,1558304301049856011),(368,7261719197535719403374964743430247),(369,1085496717980852429),(372,75264155653174300312281230),(373,4612122917624525316128),(374,1121516166265086066),(377,1058472920589369458),(380,15200626076826045120544),(381,208915598835820),(382,128657961517212),(383,129207784546474),(384,75264155680183249061666831),(385,1499200),(386,623994324019996184319509495980),(387,9187460434042981515378),(390,517972787999858726),(392,623994324019996184319509258410),(393,1585320401323032608),(397,544998782736457753),(399,8892371099300633370793),(407,123323420671523352985853984),(412,856730678146176996345218302044),(413,9335174030111171772494),(417,15436898419),(418,53332488683552),(419,9298276030116244635762),(420,4612203985716956848160),(421,1053969871657287795),(427,3758546994),(428,4243124977508542398470),(432,1121511768218574962),(433,1099002568523849842),(436,15101067420),(439,981897980947316763),(442,121510666330258),(446,29319845736440270149648410),(447,554655172680722377555208978568),(448,16443482227),(450,1017933375104016498),(451,720966),(464,671814),(467,113648177610725984444514394),(470,8486434621845811880075),(473,517963990832734240),(474,1441218405574565920),(480,10552596058889974833184),(482,413),(483,1008926175781453856),(489,1540294301392265295),(493,563012631691485213),(494,136352328237113),(496,66528238829624),(497,37480131907821365780611100),(498,71032878224387470448255144),(499,121510733349021),(500,262158),(503,414381199000338458),(507,13208413754460270772303),(508,1008927827197239452),(509,8265123192968470724640),(517,432),(518,420),(519,416),(520,428),(527,72543149798428957554892832),(534,262170),(537,1099002568523808882),(539,8633913992245639692430),(545,136903694655602),(547,13825630351),(548,8892371088303369560179),(553,123708011577497),(554,12550733981),(555,100617260572810),(560,4464621025926280831008),(567,9298212975317508284491),(568,1117024664621465777),(570,86447346669396830295359585),(571,74962256293718161978941609),(573,9150449853955188408377),(574,8892172917275381571719),(576,1135026965348057115),(577,53332220182560),(578,97863179329587),(582,1058470170803470504),(583,9335110971466360152232),(586,8670987641970541060266),(589,6912933967),(591,1396179110363332663),(592,15033868321),(596,12618689958979742621784),(600,22953009234),(601,104581381537576552160452686),(602,102816619348082),(604,9298244509318174605513),(608,7626493056676983223126425174900808),(609,517972787932479526),(611,63779392733266),(621,9298276030114096889970),(624,9298240006267967332527),(627,53332488618016),(630,102816619479154),(631,15435759695),(632,76171477274727327368290418),(633,1135044010798555251),(636,14698266777),(638,1585333595798208544),(639,1040451922728206489),(640,1139547609687761010),(641,68727262249052),(642,1121511768487010418),(644,3959832602),(645,1058448728514551943),(646,175926222970905),(651,1017933374499733618),(654,10552672637127211581472),(657,36574175444400737622622240),(663,6107389984),(664,463901001410535438),(666,4243188036700694315040),(667,12987642871347533324320),(668,9187564043226314293421),(669,76171514199766513923522731),(671,8338910206652744671346),(672,127005875413167),(673,127006882013353),(675,68726725247041),(677,571990564286686473009780277363),(678,66524815818777),(679,28791431256),(680,11806956639300933394464),(681,35737349390350),(682,72846525437937515333279914),(683,63225878470682),(685,1121523313359118511),(686,222652312666118),(687,224851335921670),(688,224853617901608),(689,3449143),(690,76171477202630144535486489),(691,3514655),(692,3547451),(693,623997044287575754777027838067),(694,7017941531336868295232132231610374),(695,152283568488454),(696,3514649),(700,3383583),(705,3547423),(708,837770147750289523),(709,3187043),(710,124255217016946),(715,9298276019114752237646),(717,63228093358106),(719,12618689958981890105414),(720,3547439),(724,1058470169796796589),(725,1058470171138973835),(726,3547447),(727,35737886392352),(730,3416379),(732,68727597850716),(733,1441220604597829680),(738,3547457),(745,563013182521303119),(746,9187582063122851659957),(749,136904768397426),(751,3514703),(753,14094344306),(754,213006),(755,932356183070220359),(756,1121528813870030962),(757,1134992874514612256),(758,3514711),(760,1121520566325100658),(762,9187537018878160076914),(763,3514715),(764,58827831894042),(769,8671010159418250674290),(770,3514721),(772,100617461899411),(776,3449191),(778,353),(779,1117015867520663641),(780,824258249356419210),(782,198463056855046),(783,3416427),(784,11745468558),(785,7718264920),(787,1121520014421336178),(788,96218677321870),(790,3416435),(793,4362469408),(794,1121523315976560841),(798,3449209),(799,9150670557827942711496),(802,1855545176132223024),(804,1116998272582869024),(805,8486344547104082747565),(831,1612416770911297606),(843,68727060914268),(852,37783396492986989851140125),(853,4612231017210325696537),(911,8634112177563386011744),(920,131954280636463),(921,12322934004627232383050),(923,1139543212648169641),(925,9150621011627119288416),(927,157236270161952),(928,1288082825849348155),(931,1008908577555570715),(941,9150666051479267770566),(943,1058448728514674830),(946,100617059246215),(948,108203325485551235583762511),(950,114856808354507320143347802),(952,1058448728514699406),(954,1062978716488294539),(956,4464508427689259368480),(958,1139543212648317130),(969,3099395317540793450536),(974,3449175),(977,1396146674501820431),(981,1117015865104736310),(983,3416445),(984,9150593972441799458873),(985,213310893555784),(991,3416411),(992,9298280537558256320614),(996,1085494517078286505),(1000,8154433755417255608473),(1002,13892960409),(1003,1040432130981970062),(1004,1035947768780996691),(1006,842269348726947979),(1007,856725237389638863760793190426),(1011,1058442681065791503),(1018,1135030266030686301),(1019,15772237997),(1021,14631010331),(1022,1085495066498597032),(1025,138555110105300),(1026,12618554831199376441398),(1029,9150639008432972570679),(1031,1085466478122492076),(1064,792729753094414482),(1065,1135043461982658740),(1066,13577366650333038387277),(1070,3357681261970483920902),(1079,1441220604597829664),(1083,123709622419609),(1084,132502963167313),(1087,8892375597952793968813),(1104,1035928531555958952),(1105,13208413754460270772294),(1107,136904701575337),(1111,1044962122311254216),(1113,1121530463808970968),(1118,1558296054712582203),(1121,891425031574052344718489616454),(1122,119859250954267),(1123,3357681263619953197062),(1130,9187564045425672847533),(1132,100616656593031),(1134,157236269940765),(1137,1121515066753458342),(1147,544971292731113504),(1151,15033630753),(1156,9298240005718076661856),(1158,27506161805062803942424582),(1162,195171434831948),(1163,106114416181405),(1167,13651712129607257571410),(1168,1558331241366511698),(1169,25390357139784014084825098),(1173,1504253408134668358),(1174,1085496717980950733),(1182,68723839205408),(1187,102816418168989),(1188,188024206442515),(1192,16644243545),(1193,1044962122311344334),(1194,136903761952921),(1195,136905372664009),(1198,842273746773524627),(1200,136905372663977),(1203,842273747646120104),(1205,132506721845329),(1215,104575478007445987801645062),(1216,139104932790485),(1220,132505111232685),(1221,132505111371949),(1226,188024206614616),(1229,139104932790453),(1232,106115422847144),(1238,1058448728716075162),(1240,123709890822301),(1242,102816485294234),(1246,1085463729074946190),(1247,119861331779730),(1248,8486322025257252274310),(1254,128107668996300),(1256,12953542824),(1261,9150670557827942441133),(1264,127005875363990),(1265,1085495065290580110),(1270,1049465720260690092),(1271,1441220604597764128),(1276,11142914397693721042986),(1278,1504258905759932430),(1282,15033958433),(1287,824256600088977543),(1288,102816283992218),(1289,1040455772562309254),(1292,15533198965827682361394),(1295,9335169526511208620205),(1296,1139539913509036205),(1297,98967791927438),(1300,106114953052317),(1301,8264979100320718872634),(1303,9297978721614351261750),(1308,71032730812578761746538634),(1310,1058470170803527855),(1312,127005875372207),(1313,100617126535334),(1316,1085496717980590253),(1317,1121530463741853863),(1319,130303873360038),(1320,12987016787981905813536),(1321,8633913992795529773222),(1322,9298244509318174744777),(1328,1121523315976298665),(1331,1116992773347287094),(1333,106114617516192),(1336,12618554836696934580288),(1340,12618608894186114187343),(1344,157234122432537),(1349,74961998034765641493454996),(1350,123159866613912),(1351,1049437680969285774),(1352,13208386729564038815782),(1355,13208337187767436369967),(1358,1135033563760001095),(1371,12618581872588350029912),(1374,981870491076845706),(1376,1117015865373171770),(1378,927837742116716678),(1381,842273747176325270),(1388,842270998598623371),(1389,824254950485975175),(1390,96218878623883),(1392,9298240006267967250602),(1393,127005875388591),(1394,8523413688831578546310),(1397,8671010152272834715817),(1399,120409946644614),(1402,15168086130),(1409,106115422871712),(1414,1117024664016519257),(1416,15033663521),(1417,28110587830386968389304326),(1418,132504104591520),(1419,1504258905692782639),(1430,1035911484024561697),(1434,1058470171944280203),(1435,127005875183751),(1436,837770148085809267),(1438,1558357077675171899),(1441,842273745901011078),(1442,1058470169058599051),(1448,136905574064281),(1456,8523413689380864647334),(1457,842273747377684630),(1459,9335137998014611030184),(1460,136904768585881),(1461,1121528812057993369),(1470,4243192539749961654322),(1472,129206173704365),(1474,13651108587333000847410),(1477,136904701452441),(1489,127558852329543),(1495,16643792985),(1499,106114617417881),(1501,1121523314097250473),(1503,1080969475833340076),(1504,1049461873043996824),(1505,1121530462668038296),(1507,157235464757280),(1528,1288072928499720217),(1532,1035941176878358592),(1534,563016480385097760),(1546,70729023424472431063023751),(1547,1121528813870399694),(1555,990912328102002771),(1557,70729798237268071574225031),(1566,70729761343779924155121798),(1568,131956429406289),(1569,1558296054712647739),(1573,109412398870107956041179215),(1574,123158255607961),(1576,123158188458017),(1582,1843278),(1587,12886179873),(1588,136903694581928),(1591,9150512907648506642489),(1596,1843290),(1598,157235464757274),(1604,981897981417857177),(1610,1040445325121503367),(1614,3408064),(1616,1080983769819512859)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2088325 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x56c0b38bbb0cbd 0xffc00f86f7153a 0x2eec389418b8532 0xf4c2e9865f0782) (w 0x17b42b38bc702ce 0xd541d082990822 0xd541d0818b18ba 0x741fe86690196)) (q (w 0x7609a80390726 0x2e432f81610d11 0x2f1c2e9867d00a2 0x1a0439f83e9085a) (w 0x159c00e86830d22 0xff41ff801f0822 0xe4c065401d826a 0x59e150856c8073))) (q (q (w 0x1bd42cf8355011a 0x62e1d283990e06 0x62c34785b90d21 0x10841e783ff003e) (w 0x159c1c9802f01f2 0xff420885f70bda 0x14aa0c5c01d026a 0xbc07c84210702)) (q (w 0x740c58393026a 0x62e04786cc803b 0x8f600f86d50d9e 0x14c221894706d1) (w 0x31a2124c3fd009e 0xff40278c5d022e 0x9460f08484849f 0x4d41c9824f03c5)))) (q (q (q (w 0xe820f1c65b003a 0x634046834f02ce 0x7842b385ed0bee 0xfc41ab84111006) (w 0x3ec02986a714ce 0xff438186f50356 0xf3c00e83ff003e 0x4d401780f90842)) (q (w 0xe641d280a10726 0x6c0f140fb83c6 0x310c07b88c68037 0x8f40b3c0c9117a) (w 0xf3c0118205047b 0xff4027802f0842 0x93e20885f70ace 0xf3c064819f1179))) (q (q (w 0x159c1c9802f0842 0x67e0f384110bee 0x31720f3cc790269 0xd5c33181e7033e) (w 0x28407c801b0cc2 0x4d40f183990746 0xda415f89b08037 0xbc0f180f90842)) (q (w 0x67e1c9813501f6 0xe82073c44301cd 0x1b745fc843904a2 0x39c296819f089e) (w 0x16b430882270242 0x4041ab840b081a 0xff402780a107fe 0x3ec00d82490cc2))))) (q (q (q (q (w 0x78c1c98135003a 0x19e415989b08037 0xf3c00e83db02ce 0xbc0f180f90842) (w 0x1a0434886830726 0x10442fb856707fe 0x4d400f83fd0036 0x108c625868a8143)) (q (w 0x8c01282050d12 0xbc0f180f90842 0x1a0434886830726 0x744a8804f07fe) (w 0xff400d840f0c3e 0x2f2012c135003e 0xd3c282811f04b6 0x94343829f0742))) (q (q (w 0x254402780a10cfa 0x740f1801b0d02 0x6e09a83fd07fe 0x6bc27b8a8107c5) (w 0x1c0c3638353056a 0x29c41fd8ab7074e 0x6c4ca838d071e 0x18ec20885ed0ace)) (q (w 0x201200ec053078a 0x17b4012c4a90636 0x6c00e80a18822 0x31440298024803b) (w 0x10442f6801b003a 0x1c0c1238282803b 0x16f400d899514e2 0x14c20885ed078a)))) (q (q (q (w 0x1982012c01b0142 0x3144029825f0aca 0x7600d801d004a 0x1c3c012c29707d1) (w 0x153418140e78dea 0x6c20080e701f7 0x9435a4135803a 0x4d4073831b0d62)) (q (w 0x7600e84010036 0x198418d81030e1d 0x6c00e8c5100a6 0x39e1aa8778803b) (w 0x17fc1208561065d 0x15e40de81c10b7a 0x40e02d8bc70aa6 0x14c62880fb0ce9))) (q (q (w 0x4d602586b281f7 0x67e208854f0575 0x6c33a81af847e 0x7607d8661003a) (w 0x1c1431d84f7074d 0x28431183c500a6 0x741fe8675003e 0x126c38c40fb8036)) (q (w 0x126c36e41bd8dea 0x126c35b41c18dae 0x7020f1c3ff0d62 0xffc01180530a9a) (w 0x6c0f1801b07fa 0x8c0de83fd0046 0x741ff83fd01f6 0xff42b241e38036)))))) (q (q (q (q (q (w 0x6c00e81e3003e 0x8c0d781bc83cf 0xff400d81e303ce 0x2820f1c01d07fe) (w 0xff400d81ab00a6 0x40437341ab803a 0x79c11886aa83cf 0xff400f80530526)) (q (w 0x6c05081ab003a 0x2cb2050c01d07fa 0x14c04881c10936 0xffc0f180a10046) (w 0x24600d801d07fa 0x2440d5c1af0cc1 0x78c0508023037a 0x741ff83fd0036))) (q (q (w 0x1cbc2e986f48123 0x20a050c7030e42 0x3410983710ade 0xc405280a3071e) (w 0xf8411b85710bda 0x374208842d07d2 0x342a686d8801b 0x1982006c2fd07fa)) (q (w 0x8c40064083833e 0x24400e801b0cea 0x761188674801b 0x7404181010605) (w 0x6c33a80fb001a 0x19d407d81aa801b 0x196c00680530036 0x1e74112838c801b)))) (q (q (q (w 0x15f400ec63d0ac6 0xc417b82088107 0xd142f682b50022 0x10441c3842d07d2) (w 0x24631183fb0df2 0x441a28b130905 0xe3421683e90062 0xe1c051c4110bda)) (q (w 0x152c0d881f2814b 0x29e432f87d70276 0x17b402886e917e2 0xfa41ff800b0ace) (w 0x3436c80910822 0x19aa07dc01b0c46 0x6c07d83fd014a 0x58c2de828281f7))) (q (q (w 0x40636c86b3078a 0x1b6c35a82390505 0xff41e280a50b7a 0x188c07d81010357) (w 0xbb400640fb8036 0x6be03b83068203 0x2a34294829d1399 0x47c221817d06c2)) (q (w 0x4220dec3fd001a 0xb941e482f30be2 0x7660d181d90213 0x78e006819504dd) (w 0x1e404b818f15b5 0x1e64f08a4115c6 0x1e432f8103083d 0x19dc200801b03c6))))) (q (q (q (q (w 0x14407f865e80f3 0x16f42bc80f5178e 0x7640f1870b0aa2 0x3ec00680790dd6) (w 0x6b203cc3fd0802 0x99428080fd079e 0x1be42af8210812f 0x18140d684810776)) (q (w 0x10b41c6806d0062 0x10442f6838f0022 0x7f450840fd87d2 0xe341a7809701fa) (w 0x104421685ed0172 0x1dc00d8101023e 0xc042774097801a 0x6c21683e906de))) (q (q (w 0xda422a800d07fe 0x1de0068077012e 0x17b437580a3071d 0x1c1a04bc4110936) (w 0x25e04b86ed004a 0x3400d81bd026e 0x3ec03b83fd0802 0x9945e1850081ff)) (q (w 0x6c04b830300f2 0x1dc1fe8401001a 0x284203bc0ff01f6 0x3fc03b81fd05b2) (w 0x9d4462407781f6 0x14a203cc42d01fa 0x141406583731782 0x340be801b00f2)))) (q (q (q (w 0x16f4286813e80f3 0x3fe33083c5085a 0x3ec03c836904c2 0xf3c280407980ee) (w 0x1ad207ec1ad01fa 0x1a202bc6f900ae 0xd14241813502c6 0xe3c00880570096)) (q (w 0xfa42b885ed0062 0x3f403b8411085a 0x3ec01e8079023e 0x3fa008c01b001a) (w 0x47c00880e900ee 0x3ec006803d00f2 0x68c4a988a68023 0x6ac008404b88c6))) (q (q (w 0x89a008c01b00ee 0x47a02bc22f0242 0x1a651e83230ee2 0x1de0b581950365) (w 0x12c0d181090919 0x2f4008404b8802 0x19ac00d80a48023 0x2f6620848280f3)) (q (w 0xff400d86230cd1 0x113207ec07901f7 0x3fe21182510256 0x178c08f811718b9) (w 0x10343ce838d069e 0xff407e804f0036 0xd2a027c00d00f2 0x65c0ea831d11aa))))))) (q (q (q (q (q (q (w 0x23fc027407988b6 0x1ff207dc0fb009f 0x3f601e845b0bb6 0x40633b8c4b0ce1) (w 0xe3414c80ff0cde 0x187c2d6879d071e 0x3174207840b081a 0x6c0118c7901fa)) (q (w 0x7c00880530cc2 0x3402783fd01f6 0x342778c5c801b 0x3632d801b009e) (w 0x3d402887dd1685 0x2b740044011801a 0xc415b81508037 0x3d407883a1046e))) (q (q (w 0x10442b3830b086a 0x13e201861706aa 0x2cdc4f080930a95 0x3407a80510fae) (w 0x3400c80fb8276 0x1b6c3d185ae81fb 0x3d420585ad0f62 0x2ebc07fc4110ace)) (q (w 0x10442b380fd0f56 0x3f2027c04f0802 0x1ad207ec4110ace 0x3f405280ff81fe) (w 0x100404840fd809e 0x13e02780fd0207 0x288a041c0830529 0xfa402880cb8196)))) (q (q (q (w 0x641c988a701fb 0x1b1a084c00d009e 0x137c26e81e906aa 0x21543d9858b084e) (w 0x14b4295844f09ea 0xf14312899b0902 0xb1a095c40f0c5a 0x113c27a817f080e)) (q (w 0x1204296852b0932 0xf14312899b0256 0x4ae1cd83950726 0x8a40f481590d8d) (w 0x4ac08f84370242 0x102c2d682891942 0x4ae1f48051085a 0x32a09ac7470df1))) (q (q (w 0x2eec1ac82f112aa 0x1bac14c82a10536 0xe1c1c680510062 0x6421683e9014a) (w 0x10442f6804f001a 0x13e08481030212 0x13a065c0af093d 0x111c103404f940a)) (q (w 0x1e74538410982c2 0x20e14a80830afa 0x1b4c361847b01cd 0x12a2073c6c71582) (w 0x1e74538879d003a 0x1b642e083b4803b 0x761d9801d0e06 0x125209bc4610dfd))))) (q (q (q (q (w 0x18820a8ca2115c2 0x28620b0c7f70646 0x1cfc5be857d0846 0x27ba0b1c1e906aa) (w 0x17142d685690196 0x47c0988b3882ff 0x2b6c031875e831f 0x63c0bb80d516c6)) (q (w 0x35659a800d0c32 0x5dc51e83cb0211 0xd0c06a83430cc6 0x19d41ce809681ab) (w 0x19ac0cbc04f0213 0x3ce079800c8347 0xccc14f892b0065 0x1754295403394a2))) (q (q (w 0x2dac4aa811f16d2 0x49406241ab801a 0x16b433686610446 0x306216840b0182) (w 0x1b7435b814301e9 0x6aa062c4110ace 0x640d18a49125a 0x13c1a18403001a)) (q (w 0x1624247856a824b 0x6b61a1800d0c32 0x6b406a80c10ccd 0x100c59a81a3024a) (w 0x3400c804f0686 0x1ad4065863281ab 0x103c2da86db0d92 0x592065c40b0b5a)))) (q (q (q (w 0x32c06a816f1442 0x68c23c819d035a 0x100c0068019166a 0x32e02781250686) (w 0x25544c08081023d 0x16a427082ff04c6 0x68c09280cb02ee 0xd0c00680190806)) (q (w 0x185429b4081809e 0x35630c818e8197 0x292404085ab01e5 0x3400c804f0686) (w 0x47c13a83f881e7 0xcec39b863f16ce 0xc2c251877d0632 0x20452482e30802))) (q (q (w 0x3400c804f0686 0x39e20080e6824b 0xdf2072c34901c9 0x394064801d145e) (w 0x74359416586aa 0x100407381650c2e 0x7609280f30102 0xd5436081e90299)) (q (w 0x6ac00e41258692 0xd0c524808105c6 0xf1c0068019009e 0x198200ec0810802) (w 0x22405983930106 0xfc28580170cea 0x15540c4875f16d2 0x28f408280690646)))))) (q (q (q (q (q (w 0x2924079801d02ee 0x64040840105c6 0x760278343001a 0x63a01fc16f02a1) (w 0x16ac006861900d2 0x1acc11d85228107 0x1b6430b87030dfe 0x20c20080e70a5e)) (q (w 0xd0c040801d007e 0x3ce0068019009e 0xfa415180c700b9 0x17b41c8842d046e) (w 0x640ce86cb0822 0x2a3a02ec355001a 0x266c0fd852d00a2 0x7401f8083024a))) (q (q (w 0x6402783430102 0xe4c1d94105801a 0x204185805d020a 0x2a3a082c0f3009e) (w 0x14b429587050a1e 0x244028817f0726 0x1b1c35983e90816 0x67407981050db2)) (q (w 0xfc041840108f2 0x13c1a18081003a 0x10041e3800d0032 0x2efc24a40838102) (w 0xfc041817700d2 0x3400c8081003a 0x126a00ec04f0686 0x238a01fc6c51582)))) (q (q (q (w 0x25a034c52d0cfe 0x103430880690726 0xe4c1c4891e8103 0x1bbc21280970107) (w 0x47c3368081053e 0x3400c8589032e 0x13c00e840f0c5a 0x3ce027866c8103)) (q (w 0xa7c4fe88790879 0x4142cb82fa820b 0x4844de805101e6 0x19dc24b8a4f0326) (w 0xf143238a1f13b6 0x103430884110bbe 0x6404081cd009e 0x113c4f14125801a))) (q (q (w 0xa7c082843d00a2 0x25ac2414105839a 0x130c5488083089e 0x3cc08286ef084a) (w 0x7340928b390242 0x3400c8081023a 0x103c31684110bbe 0x19ac00e840d0c22)) (q (w 0x266c17587c081e7 0xe4c1ce87190a5a 0x1f64365811f0766 0xe7423a41058df6) (w 0x5362088567024b 0x54607984010122 0x5960ed852f0df9 0xe4c0348083084a))))) (q (q (q (q (w 0x1034308840f0c5a 0x47c0a880910107 0x16240798401020a 0x7425e800d0032) (w 0x56437d4105809e 0x1004185804f02a3 0x2ff4390417781e6 0x1354227830d0dfa)) (q (w 0x26f4028832102ae 0x276c52781930242 0x640e68401143e 0x13c2088567001a) (w 0x78422b4157803a 0x14bc00686cd170a 0x21fa0bfc40f0c5a 0x2a44170844f0756))) (q (q (w 0x4840bf86fd0012 0x103430881571672 0x4742008765003a 0x3cc08281cd02da) (w 0xf1c0bb800d0032 0x22079c0f30802 0xe7433a801501ae 0x24c04a80970806)) (q (w 0x56006801916c6 0x99c0cd803b13b5 0x6400a8403001a 0x2584634403b801a) (w 0xe4c1ce8675020b 0x55e01d84010122 0x5ac0da83211311 0x6401d8157039a)))) (q (q (q (w 0x254008403b801a 0x6a04ac00d0032 0x2545b1895d08fa 0x200dc00d0032) (w 0xb74263820f046e 0x100437c8355170a 0x130c14f82a30dd6 0x17dc316801b0242)) (q (w 0x1c7c208840f0ace 0x92c01d87090e0e 0x74027822101e6 0x6e06286ca8003) (w 0x6c01f80c10de9 0xae201dc04f0002 0x47c295852d043e 0xe4c1ce803b12c2))) (q (q (w 0x4003809d001a 0xf3c61340078006 0x1240038345071a 0x100c20885ed008a) (w 0x6e40e88146807f 0xd3c1e68043036a 0x1c1a2838d079e 0xc01f821701a6)) (q (w 0x17b4000800d0032 0x1e201804f0822 0x305201fc1471879 0x5c0dc40218042) (w 0x22401080b30026 0x258410b803f023e 0x641c9839d0076 0x100c000804f001a)))))))) (q (q (q (q (q (q (q (w 0x25c00e80070306 0x1d043724007809e 0xe7420080e70c2e 0x294c26682ae8027) (w 0x25840a3852d12ae 0x10442b383930026 0x17c4e08049003a 0xc0068019009e)) (q (w 0xe3a01dc001000e 0x12401d84830bce 0x64001805f1382 0x10442f68001001a) (w 0x2702001c007009e 0x13c0068019059a 0x45201dc01d0306 0x5c05a80b30112))) (q (q (w 0xec615811f0042 0x641c9801312c2 0x10442b38001001a 0xe00e8003000e) (w 0xe0018103000d 0x4640e681910485 0x13c00680190006 0x50c1f440038002)) (q (w 0x1b6c36486b5000f 0xe00080030027 0x42200bc39301f9 0x13c04b8393020a) (w 0xee0e6864a8043 0x400680190042 0x3f2001c04f0006 0x3400c867512c2)))) (q (q (q (w 0x2441ce80218726 0x5a001c0030802 0x3fc24d839312c2 0x4375800d0032) (w 0x5e02780030e0e 0x3fc1c6851b0041 0x5c20086f906aa 0x420885ed0006)) (q (w 0xe8449583588003 0x1bd4528829f00b2 0x177c1e285ff161a 0xc41cd839d0822) (w 0x15aa001c3e9085a 0x1c6405d869f04ee 0x47436e86ed0d96 0x113c0908064802f))) (q (q (w 0x5c001852d1672 0x10343088393073a 0x47400e804f0002 0x5e040804f012e) (w 0xa010c1170dd9 0x3400c839301fa 0x5408c8021017a 0xe0278001002e)) (q (w 0x10040a880830299 0x1624027811f0616 0xc00e800d0032 0x5600184010122) (w 0x4840e2830d02c9 0x4942968b39089e 0x54420885670726 0x74001830b0802))))) (q (q (q (q (w 0x24400a811d009e 0x3f200ac0030802 0xe4c1ce867502aa 0x3400c84010122) (w 0x2ce2001c003002a 0x113c11685290432 0x130c21c870f0242 0x69200ac29f0ed2)) (q (w 0x1b2400a86eb0802 0x6c200ac40d0c22 0x1da4261870f0242 0x2541194017853e) (w 0x2fc525873a8043 0x78427a80210242 0x1be41aa8b85098e 0x5400b86eb0802))) (q (q (w 0x1c24383870b0e3e 0x18b420885670006 0x42068611081e 0x1aea001c01d009e) (w 0x1e37086cf000e 0x252416d892313f9 0x1ccc19980331256 0xd6200aca51053e)) (q (w 0x138c0d0803105f2 0x3d40788223025a 0x1b14212801783d2 0x1c00a86ef0d62) (w 0xee404b83950736 0xf142ff801b0806 0x10442f685df0ace 0x102c2d6840f0c5a)))) (q (q (q (w 0xc00e804f0002 0x18b4070806e800f 0x1d04366401b881e 0x172010c6fd0dbe) (w 0x5c35940318a5e 0x8421280310d8e 0x16b42088567078a 0x544207862d0816)) (q (w 0x1c200801b0616 0x13c00e80010006 0xe6c19b8482802f 0x1c200801b002e) (w 0xc00e804f0002 0x3f2003c0030026 0x1872009c7190582 0x3d4461812d00aa))) (q (q (w 0x1c7435d84250986 0x4c14f80151292 0xe4c1ce83950736 0xf142ff800d0032) (w 0x10442f685df0ace 0x103430884030772 0x13c001801d0002 0x1bbc00780f08027)) (q (w 0xee404b80130dda 0x3400c819d0806 0x7402784110ace 0x3f2003c0070496) (w 0x10442b380f505aa 0x3400c8675001f 0x2441ce80138726 0x3a003c0070802)))))) (q (q (q (q (q (w 0x5e1c380158726 0x643b4829f0e1e 0x1c242068611001a 0x1c2c0278707003a) (w 0x3a000c0070002 0x1be41aa80ff0962 0x1c00086eb0802 0x6420885ed0006)) (q (w 0x3ea000ca05001a 0x4208856707fe 0x1e0ad865e8007 0x41ff86670006) (w 0x6e1aa83a08007 0x6ec5a2401d853e 0x743828009127a 0x342c4811f0c12))) (q (q (w 0x29241fe800b003e 0x259c02389ac8043 0xffc1fe8a3903e2 0x8400e86d88063) (w 0x292401883fd0cda 0x7600080030686 0xc400e836f0859 0x41fe83ff1492)) (q (w 0x199c00380030686 0x35200ec00107fe 0xc44270813902f2 0xffc00f83fd001a) (w 0xd0c00e8c5d000e 0x108200ec0010006 0x26c408682870726 0x3425985970dea)))) (q (q (q (w 0xffc00f802f07fa 0x104431d85f7000e 0x4ec457844f078a 0x7c5098a55182e) (w 0x724000800b07fe 0xf4c3344021803a 0x17b400e83ff0516 0x41fe80210822)) (q (w 0x13d45a885968063 0x1bbc1aa842509ba 0xffc00f800d0dd2 0x103c316803107fa) (w 0xff41ff80210516 0x15aa010c01d0002 0x126c0f5839300d2 0x184420885ed07a6))) (q (q (w 0xa2c162829f081a 0x317400f83ff0006 0x8400e800107fa 0x24c11580108043) (w 0x45c1e98b630dfa 0x17b42b381c9001a 0xa2c005829f0822 0x740018c5d07fe)) (q (w 0x1c010800107fa 0x21ba001c00118ba 0xf142de893d015e 0x1e8a003c40f0b6a) (w 0x1b9c07a88f70476 0x16b420885670d82 0xf4c38240118816 0x8614a851c803b))))) (q (q (q (q (w 0xe84153830f077d 0x4343638355011a 0x15409f88c5000e 0x198407a80f1052a) (w 0xbc00684790042 0x197c2fb85ed003e 0x10442b38c5d178e 0x1e000800307fa)) (q (w 0x2841d88a6101f9 0xffc00f800d0022 0x159c62e8bc70cbe 0x400183fd0822) (w 0x502001c0070392 0xe84350830f021a 0xd5446e85d3011a 0x17dc2f6802f001a))) (q (q (w 0x10442b380f500aa 0xff462e80070cd2 0xc10640118002 0x443828723003a) (w 0x10442f6801f000e 0xe0008c5d07fa 0xf3c21083930c45 0x1bdc2378355077e)) (q (w 0x10442fb80f90e0a 0x13741b5890c800f 0x18341e78427077e 0xa841c9855d0842) (w 0x6c311808d0116 0x1c1437b801d06aa 0x17dc2f6856701f2 0x46207862d0822)))) (q (q (q (w 0x17b41e982a10245 0xd5431182b70822 0xefc0618667003b 0xe4c21083cf0b36) (w 0x3e41aa801b0c46 0x11e400884110bee 0xbc00f83ff0006 0xff4334800107fa)) (q (w 0x7462e40118002 0xf3c2cd83bf0186 0x6c31183930842 0x10442fb80f906aa) (w 0xbc00f83ff000e 0x44334800787fa 0x600083fd0006 0x4d2001ca2b07dd))) (q (q (w 0x10442b380f102b2 0x6e07180008023 0x58c5db88c50005 0x41aa800d0036) (w 0x96c57589a08007 0x85200ec0010037 0x14c35986c7118a 0x740018bb70002)) (q (w 0x32001c001001a 0x6c10b401d976e 0xe0008003003a 0x29ac2508a291621) (w 0x4001801b81f2 0x340888b148007 0x340888b028043 0x198c1aa86a88063))))))) (q (q (q (q (q (q (w 0x197433b86690cea 0x7c1fe821d16a2 0x1f9c2f24033801a 0x2314019811f0396) (w 0x745358c5d0062 0x3400183fd0222 0x39456040038002 0x3c201fc35506fa)) (q (w 0x1acc36387050296 0x9b401fc7f5007e 0x14c13e809f028a 0x345db88c50cd6) (w 0x9c401f40458002 0x2314022811f00f2 0x19ac029827d013e 0xc7c000800d176e))) (q (q (w 0x274400181c90806 0xc0e48001063e 0x229c095403f8806 0x4404883930c2e) (w 0xc335843500a6 0xfc201830b0002 0x19745d780a88023 0xfc01c8534807f)) (q (w 0x412f87f50cd2 0xfe12d80008073 0x448b8039023d 0x4cc0e78b608073) (w 0x100c008803f0072 0x4001866b0392 0x400e82168023 0x1004000844913a2)))) (q (q (q (w 0x11612c80008073 0x11408f84f308ed 0xe410b825f007e 0x7240088401003a) (w 0x400d80030002 0x29ac01f89a08023 0xe600680010222 0x3c42ab80070d8d)) (q (w 0x17dc01c88c50fbe 0xffc00e84110ace 0x14c001801107fa 0x262c08f40038002) (w 0x1e017800d0292 0x34001827b0031 0x9ac46282c28023 0x1f5432f80070073))) (q (q (w 0x34001801909f2 0x3224000403f8002 0xd641d04045801a 0xcb41988035024e) (w 0x1d40d381a90532 0x47c22981bb0a86 0x328462e805b008a 0x168420885df0032)) (q (w 0x41c462826b0816 0x1f5432f803f0cc2 0x14c006800309f2 0x6fc36340358002) (w 0x37c0b9403f8dfa 0x47c279825d0cba 0x317402d85e504b6 0x7c008803504b2))))) (q (q (q (q (w 0x34001865f0032 0x231421640038002 0x640008bb70023 0x2edc10b4035801a) (w 0x3400c8001006a 0x3400d8018806b 0xd1427e8012808b 0x1141e285ff0cd6)) (q (w 0x9743fa40138002 0x11401a825f0026 0x3c08440138002 0x100433580970726) (w 0x3400c80450026 0xca009c0030002 0xce009800104d6 0xcc01acc89023d))) (q (q (w 0x3408883ff14d6 0xce000801307fa 0xf4c09482230d8d 0x17b42d68c5d03a6) (w 0xcc32f84110816 0xc00080530cc2 0x114a019c01307fa 0x96c210811f0fa2)) (q (w 0x10442f68a790726 0x444019825918ba 0xc00983fd005e 0x17a4000c001001a) (w 0x4e0e684d28007 0x1f22019c5ad00ad 0x772023c181064a 0x9ac0084049940a)))) (q (q (q (w 0x42c008404f8092 0x1240068019009e 0x2f2008c049008a 0x4ec27640498156) (w 0x2374353404f8002 0x102c30b839d0b06 0x4541654055868a 0x319c0cc805480af)) (q (w 0x164130801080b3 0x442018047128e 0x11e02c800d0032 0x43c36c81370d65) (w 0x115450282690cea 0x40278059008e 0x11e008800d0032 0x15a02ec11b08a9))) (q (q (w 0x19c4df8005010e 0xf400885050886 0x3402380010806 0x3640388056800b) (w 0x7945088ad9157a 0x325403b84410a52 0x100c01e811f02d6 0x3400c80050002)) (q (w 0x75a02bc011008e 0xdfa02fc0010b1a 0x5ac02f809d0056 0x64000803d023e) (w 0x15c31a8011001a 0x1408f816b192a 0x4400c855b0806 0x4023803d001a)))))) (q (q (q (q (q (w 0x11c01e801108aa 0x2b2c1d640058002 0x63403f806701b2 0x7dc217821d135a) (w 0x408d811d15ea 0xe140b0842e8057 0x65415540478002 0xac08f816b008e)) (q (w 0x4400680190806 0x140008059007a 0x11e00884550057 0x1dc403080cd0509) (w 0x9543144057885e 0x15c28b800900c2 0x100c0238041075a 0x400880050056))) (q (q (w 0x136a02cc00d0032 0x15c02c820104d2 0x11c01e8041075a 0xac13080010806) (w 0x3400c8011000a 0x96400840058cd6 0xf402a402b800a 0x412d802b023e)) (q (w 0x1412f87f5008a 0x1412e866b0022 0xe7405240058022 0xae50280118cea) (w 0x110c00183930091 0x400284010056 0x1ec4502806a8083 0x3400c85410082)))) (q (q (q (w 0x19dc0e38644808b 0x1c2c48483c5089e 0x5f4001852904ea 0x1b6c022851b02ba) (w 0x9c000820b0082 0xc4c19484b88007 0x19aa020c3cf07ce 0x10c1e6402b8056)) (q (w 0x7fc00481f5019e 0x86c17484ff07ce 0x640008b371716 0x1160028401001a) (w 0xf341e780850081 0x13d40fc80630086 0x293c4598851027a 0x54c29d8447092e))) (q (q (w 0x116c0e689e309a2 0x100400680190a72 0x405580050cee 0x8d43c9404184ee) (w 0x643198033029e 0x139c1ef840b001a 0x19dc05584011882 0xe541cd8665000a)) (q (w 0x61c02080bd0cc2 0x11413b804b0156 0xc08f80270002 0x19ac01580050802) (w 0xae1f6853c8007 0x12dc015893d0ced 0x6ec2a18aef0522 0x13fc520860303ca))))) (q (q (q (q (w 0xc0c46c824d15ca 0x46400284010002 0xae00680190266 0x9c015801101fd) (w 0x4ba008c003140a 0x445dd88a70532 0xe00680190006 0x141dc80010385)) (q (w 0xc00284010cce 0x24c25a4003940a 0x7f406b8a0f0012 0x1400680190002) (w 0x465d780248013 0x1ac4637839d033d 0x100400080110dea 0x19ac0018009000a))) (q (q (w 0x3400780188007 0x6405180168013 0xc0048393001a 0x32a001ca050cd6) (w 0x6400e802704be 0x263358003001a 0x85c0018c4d0019 0x542f54005800a)) (q (w 0x97c004825d0cd6 0xc0068019000a 0x3400c80030036 0x2da002c0db0007) (w 0x26c211842b122a 0x19c414f84511146 0x436986cb0daa 0x260018c5d003e)))) (q (q (q (w 0xff4000853f0019 0x19240db40118006 0x17408f803d0266 0x19841f480510c42) (w 0xff41b48005009e 0x13c200ac0010006 0x3345088455035e 0x8c00f800b03fa)) (q (w 0x5e000800307fa 0x56001801504f5 0x614217817b08ad 0x4006838503fa) (w 0xd5a00cc00307fa 0x10bc26d81e107ba 0x19842088567052a 0x141b482610032))) (q (q (w 0x4001801f002a 0xec40782bc802b 0x3a00dc003005e 0xc00680150762) (w 0xa007c00304f6 0xc13d80158062 0xa002c00f000a 0x5c00c4007800e)) (q (w 0x14240f08ae2801f 0xff433486630192 0xd3c2f140178006 0x42108393071a) (w 0x1407c8003005e 0xab412286748033 0x159c0178001011a 0x102c2e284110bda))))))))) (q (q (q (q (q (q (q (w 0xffc00f83fd0672 0x23c36f40258006 0x1db40468025055a 0x26c419c82b30972) (w 0xffc01783cf0826 0x1efc011836901f2 0x17b42b38c9d0f5e 0xff400280010822)) (q (w 0x3aa012c003003e 0x634101807300fa 0xe4c429838d069e 0x7c01784210032) (w 0xc000836901f2 0x9462e4027800a 0xc20885ed004e 0xacc127876c804b))) (q (q (w 0xf3c4d88c5d0672 0xec401e8421040a 0x32743df87af004a 0x3e41ff802f001a) (w 0x8c00f8369000a 0x96000800307fa 0x31f405c80a701d5 0x16842b3805b001a)) (q (w 0x10442f680190816 0xff401180170cbe 0x7c0008369004a 0x3e4001802f0842) (w 0x12e44d8802b800a 0x40118369005e 0xc6001801f07fa 0x31f40ba818b1941)))) (q (q (q (w 0x3e400183fd0002 0xce43b68033800a 0x8c1ff83cf0826 0x32743d787bf0002) (w 0x7c1fe84110ace 0x9400b865f0006 0x1bba015c0310056 0xac362836f0bf2)) (q (w 0xc1fe802307fe 0x9400b865f0002 0x13d424b8502802f 0xdd4545818d099e) (w 0x47c30481690112 0x34126867701de 0x7c01783fd0002 0xf3c00280f90006))) (q (q (w 0x12ec0ef8774804b 0x3408d811d0c32 0x1ca2015c003003e 0x2a74397871b1146) (w 0xc600183ff003e 0x5bc2488b3d0cd1 0xee00183fd023e 0xa45218471059d)) (q (w 0xac4017800d0262 0x10600183ff0016 0xec24b85470cc9 0x10cc21180310082) (w 0x94004802b0a32 0x104c1f883f51362 0x1efc0008369079e 0x189420885ed193a))))) (q (q (q (q (w 0x103430883c50c76 0xc00b801f07fa 0x129431f400988f2 0xc1d78877005e) (w 0xb9c5624025801a 0xffc256804d0612 0xbc21088770016 0x34001800501f2)) (q (w 0xda4004801904f2 0xc00f84110bda 0x46c0b488a08013 0x22f436540198002) (w 0xb433482d1162e 0xae001802f07fa 0x47c014846b059d 0xc017800d0056))) (q (q (w 0x19b41fb86748053 0x108c014802b8ce2 0xfc44d885190866 0x41b483cf0826) (w 0x10442ef8c9d0f7e 0x7c1fe840d0c22 0xc1ff800b0562 0x5c00480190cbe)) (q (w 0xa6211802a8017 0x1084012885306c6 0xbc00480190016 0x1844000800501f2) (w 0x7c1fe8017081a 0x146405640098006 0xc00f800107e2 0x108442983628017)))) (q (q (q (w 0x440b480198016 0x7c01783fd0002 0x4600280f90006 0x44217800918b9) (w 0x26001801706d2 0x1b0a008c3dd0b75 0x19a433b801102ce 0x159c64e87bf0376)) (q (w 0x2420585c50822 0x26c415983cf07fa 0x460018369003e 0xbc0088a8b09a9) (w 0x46c00b800501f2 0xc1b4800d0112 0x940148304804b 0x103430883ff023a))) (q (q (w 0x7c1fa83fd002e 0xaf2012c00306d2 0x5c001802f0022 0x2c211802b0012) (w 0x5c2068611004a 0x1b2a008c00306d2 0x89a012c6fb02ea 0x94094853104fe)) (q (w 0xff402d8c7d027e 0xaea014c0050006 0x126c1a787190476 0x10841c9838d0382) (w 0xbc014865f0022 0x17b42b380f907fe 0x5c20585ad0822 0xc00080090cc2)))))) (q (q (q (q (q (w 0x1e8c2dd4011800a 0xdbc37b8c6f0bca 0x16b42e283ff0dae 0x198400f83fd0816) (w 0x2c2016c0030012 0x87c1a3851700f6 0x2c20983f10432 0x442178027015a)) (q (w 0x10442f68009005a 0xda400280f9001a 0xc00f83fd0002 0x7143364009802e) (w 0x108c0f2822d0242 0xff400082a90272 0x19b2005c00307fe 0x7942fa82d101a2))) (q (q (w 0x2c32f88a100b6 0x4313803d023e 0x2642278b5107fa 0x26c2005c00d0006) (w 0xbc1d8842108ce 0x3404c800501f2 0x1a5c33b40118006 0xda400886710cde)) (q (w 0xbc1d88421079e 0x7c005800501f2 0x240068003002e 0x198a005c00318ba) (w 0x2e0433482d1117a 0x189c01e811f07ca 0x241d88421079e 0x1407c802f001a)))) (q (q (q (w 0xa432f8c9d0f7e 0x102c2d680010cc2 0xff400584110ace 0x1db2008c0170006) (w 0x140c24b8013047a 0x10bc19c80ad09ea 0xffc014865f0022 0xf3c313803d023e)) (q (w 0x10844d882b30cc2 0xbc00680090762 0x41b4800501f2 0x159c64e87af0f7e) (w 0x2c20585ad0822 0xc00f83fd002e 0x1152004c00318ba 0xe4c1c382990f92))) (q (q (w 0xbc25c89b10842 0xff400f802301f2 0xc00083690012 0x3dc4bf400b800a) (w 0x4cc2328ba28023 0x44076845503da 0x32743df80230cd2 0xff420885df0ace)) (q (w 0xc00083690012 0xf3c4d882b3000a 0x202a008c00306d2 0x19d40cf84c11896) (w 0x8c334867106a2 0xf1431d8c9d0c3e 0xbc420885ed071a 0x1d6c211829b10ee))))) (q (q (q (q (w 0x112c227800d075e 0xe1c14c84550266 0x2c00884210726 0x3c33080f9005e) (w 0xff400283690012 0x2172005c0010006 0xdc0f74011818e 0xd1c21180110dfa)) (q (w 0xa6c150834f00da 0xea41c3838d05e2 0x8c006839310ee 0xff400f84110bda) (w 0x27b2008c0010006 0xa644da844b01d2 0x6a40f6815f0242 0xffc334873113f2))) (q (q (w 0x102c2d084110bbe 0x8c00f802f0972 0x26c4000800307fa 0x31f405c80110842) (w 0xbc005865f00b6 0x159c12580dd01f2 0xc1b480090822 0x2e0018c5d000a)) (q (w 0x2c20686110055 0xff408984230036 0xc1b48261001e 0x3e00580090002) (w 0x984007842f0031 0x3e400f802f07fa 0x40018369000a 0x342007c00b0012)))) (q (q (q (w 0xa7c1d085e5077a 0xc1fe86690cda 0x2c007865f00b6 0x5c2005c00318ba) (w 0xda40058261007a 0x4001800907fa 0x1c01c865e8013 0xc1fe83ff0042)) (q (w 0x40433440078012 0x47c57a84230cde 0x14432f862114d6 0x446285e518fa) (w 0x187c208856701f2 0x2400f83fd081e 0xc0038c5d000a 0x328401f84808017))) (q (q (w 0x2c00e865f18fa 0x10442b380010046 0x240298661003e 0xc1fe800718ba) (w 0xcc0ba8010801f 0x197c63e8481001e 0x8c00580dd003a 0xff420885670002)) (q (w 0x1c62e8009003e 0x248433b400b8006 0x47c2f1834f0cd2 0x14432f862114d6) (w 0x446285e518fa 0x10442fb856701f2 0x14004801f07fa 0x22002c00318ba))))))) (q (q (w 0x12fc650400f803a 0x16c63e81a913fa 0x197c0128129152e 0x31740058005001e) (w 0x10442ef8567000e 0x1034308840b0b42 0x14c330800307fa 0x1fec2f240058012)) (q (w 0x197c02d800307fa 0xc0048c5d002a 0x16004800504ba 0x1401e86270069) (w 0xc1fe83ff0012 0xd0002 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h8 h11 h31 h55 h59 h61 h72 h79 h92 h94 h95 h107 h119 h123 h125 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3897 u8 8) u72 72) u79 79)
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u43 := (R (R (R Z3907 u8 8) u72 72) u107 107)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have u47 := (R u111 Z2382 111)
  have good : Claims4 f s2088325 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1280,(R u127 (R u111 Z2422 111) 127),Z3759⟩,⟨(R u65 Z452 65),(R (R Z1628 u30 30) u31 31),(R (R Z2722 u55 55) u61 61),Z3928⟩,⟨(R u15 Z783 15),(R u98 Z1942 98),(R Z2989 u50 50),Z4130⟩,⟨(R Z1072 u81 81),(R u98 Z2160 98),Z3465,(R Z1072 u81 81)⟩⟩,⟨⟨(R u65 Z128 65),Z1341,(R Z2487 u128 128),Z3806⟩,⟨Z584,(R u43 Z1764 43),Z2773,Z3956⟩,⟨Z917,(R u111 Z1993 111),(R Z3094 u59 59),Z4160⟩,⟨Z1135,(R u43 Z2231 43),Z3543,Z1135⟩⟩,⟨⟨(R u65 Z232 65),Z1406,Z2624,Z3864⟩,⟨(R u15 Z630 15),(R u98 Z1828 98),(R Z2880 u55 55),Z4049⟩,⟨(R Z964 u81 81),Z2051,(R u63 Z3265 63),(R Z964 u81 81)⟩,⟨Z1187,(R (R Z2299 u47 47) u61 61),Z3616,Z1187⟩⟩,⟨⟨Z345,(R u94 Z1532 94),Z2681,(R (R Z3901 u8 8) u72 72)⟩,⟨(R u94 Z700 94),(R Z1877 u33 33),(R (R Z2935 u59 59) u61 61),Z4075⟩,⟨Z1025,(R (R Z2116 u97 97) u107 107),Z3328,Z1025⟩,⟨Z1235,Z2345,Z3688,Z1235⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1286 u81 81),Z2448,Z3764⟩,⟨Z497,(R u94 Z1646 94),Z2736,Z3935⟩,⟨Z796,Z1955,Z2995,Z4136⟩,⟨(R u18 Z1077 18),(R u43 Z2172 43),Z3491,(R u18 Z1077 18)⟩⟩,⟨⟨Z187,(R (R (R Z1367 u11 11) u31 31) u59 59),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3830⟩,⟨Z596,Z1782,Z2787,Z3960⟩,⟨Z935,Z2011,(R (R (R Z3119 u92 92) u123 123) u128 128),Z4164⟩,⟨(R (R Z1154 u31 31) u55 55),Z2262,Z3575,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z239 65),Z1420,(R Z2643 u119 119),Z3874⟩,⟨(R u15 Z634 15),(R u98 Z1839 98),Z2897,Z4056⟩,⟨Z970,(R Z2061 u72 72),(R u63 Z3269 63),Z970⟩,⟨Z1200,(R u111 Z2313 111),Z3632,Z1200⟩⟩,⟨⟨(R u1 Z411 1),(R u94 Z1536 94),Z2691,(R (R Z3908 u8 8) u72 72)⟩,⟨(R u94 Z716 94),Z1894,Z2948,Z4104⟩,⟨(R Z1046 u17 17),(R u34 Z2128 34),Z3339,(R Z1046 u17 17)⟩,⟨Z1248,Z2363,Z3719,Z1248⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1303 18),(R Z2460 u47 47),Z3787⟩,⟨(R Z510 u66 66),(R u98 Z1735 98),(R (R Z2750 u119 119) u125 125),Z3939⟩,⟨Z822,(R (R Z1979 u47 47) u55 55),Z3007,Z4140⟩,⟨(R u94 (R u82 Z1107 82) 94),(R (R (R u43 (R Z2196 u11 11) 43) u47 47) u59 59),Z3521,(R u94 (R u82 Z1107 82) 94)⟩⟩,⟨⟨(R u1 Z205 1),(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3840⟩,⟨(R Z614 u92 92),(R (R Z1798 u97 97) u107 107),Z2794,Z4038⟩,⟨Z948,Z2017,(R Z3198 u61 61),Z948⟩,⟨(R Z1176 u95 95),Z2268,Z3585,(R Z1176 u95 95)⟩⟩,⟨⟨Z300,(R (R (R Z1471 u30 30) u31 31) u61 61),Z2652,Z3882⟩,⟨Z652,Z1852,(R (R Z2907 u119 119) u128 128),Z4062⟩,⟨(R u82 Z997 82),(R u43 Z2065 43),(R u63 Z3273 63),(R u82 Z997 82)⟩,⟨Z1215,Z2332,Z3641,Z1215⟩⟩,⟨⟨(R u65 Z437 65),(R u94 Z1541 94),(R Z2695 u114 114),(R (R Z3914 u8 8) u72 72)⟩,⟨(R (R (R u15 (R Z747 u11 11) 15) u31 31) u47 47),Z1905,(R (R Z2961 u123 123) u125 125),Z4110⟩,⟨Z1057,(R u34 Z2137 34),Z3437,Z1057⟩,⟨Z1262,Z2368,Z3733,Z1262⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1323 82),(R u111 Z2466 111),Z3795⟩,⟨(R (R Z561 u79 79) u107 107),Z1746,Z2755,Z3949⟩,⟨(R u82 Z906 82),(R u111 Z1986 111),(R Z3017 u114 114),Z4156⟩,⟨(R u94 (R u82 Z1119 82) 94),(R u43 Z2227 43),Z3538,(R u94 (R u82 Z1119 82) 94)⟩⟩,⟨⟨(R u1 Z213 1),Z1400,(R (R Z2615 u55 55) u59 59),Z3854⟩,⟨Z618,(R u34 Z1812 34),(R Z2804 u114 114),Z4045⟩,⟨Z960,(R Z2037 u8 8),(R u94 Z3221 94),Z960⟩,⟨(R (R Z1181 u95 95) u119 119),Z2276,Z3596,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u15 Z318 15),(R u94 Z1527 94),(R Z2673 u50 50),Z3886⟩,⟨(R Z666 u79 79),Z1867,Z2922,Z4069⟩,⟨(R u82 Z1009 82),(R u43 Z2080 43),Z3321,(R u82 Z1009 82)⟩,⟨(R Z1231 u72 72),Z2338,Z3666,(R Z1231 u72 72)⟩⟩,⟨⟨(R u65 Z446 65),(R u94 Z1548 94),Z2700,Z3918⟩,⟨Z777,(R u34 Z1922 34),Z2971,Z4124⟩,⟨Z1065,(R u98 Z2152 98),Z3460,Z1065⟩,⟨Z1271,Z2377,Z3741,Z1271⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1282 u81 81),(R u111 (R (R Z2430 u79 79) u107 107) 111),Z3760⟩,⟨(R Z484 u2 2),(R (R Z1629 u30 30) u31 31),(R (R Z2724 u55 55) u61 61),Z3930⟩,⟨(R u15 Z784 15),(R u98 Z1943 98),(R Z2990 u50 50),Z4131⟩,⟨(R Z1074 u81 81),(R u98 Z2161 98),Z3467,(R Z1074 u81 81)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1363 u31 31) u59 59),Z2488,Z3823⟩,⟨(R Z588 u11 11),(R u43 Z1766 43),Z2781,Z3957⟩,⟨Z924,(R u111 Z1999 111),(R Z3096 u59 59),Z4161⟩,⟨Z1141,(R u43 Z2232 43),Z3559,Z1141⟩⟩,⟨⟨(R u65 Z233 65),Z1407,Z2630,Z3866⟩,⟨(R u15 Z631 15),(R u98 Z1836 98),(R Z2881 u55 55),Z4050⟩,⟨(R Z965 u81 81),Z2054,(R u63 Z3266 63),(R Z965 u81 81)⟩,⟨Z1189,(R (R Z2300 u47 47) u61 61),Z3617,Z1189⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),(R u94 Z1533 94),Z2682,(R (R Z3902 u8 8) u72 72)⟩,⟨(R u94 Z703 94),Z1881,(R (R Z2938 u59 59) u61 61),Z4076⟩,⟨Z1037,(R u34 Z2119 34),Z3333,Z1037⟩,⟨Z1236,Z2354,Z3691,Z1236⟩⟩⟩,⟨⟨⟨Z88,Z1288,(R Z2456 u47 47),Z3765⟩,⟨Z498,(R (R (R Z1657 u92 92) u95 95) u128 128),Z2745,Z3936⟩,⟨Z815,Z1958,Z2997,Z4137⟩,⟨(R u18 Z1083 18),(R (R (R u43 Z2191 43) u47 47) u59 59),Z3495,(R u18 Z1083 18)⟩⟩,⟨⟨(R (R Z190 u66 66) u72 72),Z1381,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3833⟩,⟨Z598,(R (R Z1793 u97 97) u107 107),Z2788,Z4032⟩,⟨Z936,Z2013,(R (R (R Z3120 u92 92) u123 123) u128 128),Z4165⟩,⟨(R (R Z1155 u31 31) u55 55),Z2265,Z3578,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z244,Z1447,(R (R Z2645 u119 119) u123 123),Z3875⟩,⟨Z643,(R u98 Z1840 98),Z2898,Z4059⟩,⟨(R u18 Z972 18),(R Z2062 u72 72),(R u63 Z3270 63),(R u18 Z972 18)⟩,⟨Z1210,(R u111 Z2317 111),Z3635,Z1210⟩⟩,⟨⟨(R u1 Z423 1),(R u94 Z1538 94),Z2692,(R (R Z3909 u8 8) u72 72)⟩,⟨Z719,Z1898,Z2958,Z4105⟩,⟨Z1051,(R u34 Z2131 34),Z3341,Z1051⟩,⟨Z1254,Z2364,Z3721,Z1254⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u18 Z1308 18),(R u111 Z2462 111),Z3789⟩,⟨Z541,(R u98 Z1736 98),(R Z2751 u125 125),Z3944⟩,⟨(R (R Z825 u72 72) u79 79),(R (R Z1982 u47 47) u55 55),(R Z3013 u114 114),Z4153⟩,⟨(R u82 Z1109 82),Z2223,Z3522,(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1393 u95 95) u123 123),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3841⟩,⟨(R Z615 u92 92),Z1799,Z2795,Z4040⟩,⟨Z950,Z2019,(R (R Z3199 u30 30) u61 61),Z950⟩,⟨(R (R Z1177 u95 95) u119 119),Z2269,Z3589,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z1473 u31 31) u61 61),Z2664,Z3883⟩,⟨Z653,Z1854,(R (R Z2909 u119 119) u128 128),Z4063⟩,⟨(R u82 Z999 82),(R u43 Z2067 43),(R u63 Z3274 63),(R u82 Z999 82)⟩,⟨Z1217,Z2333,Z3651,Z1217⟩⟩,⟨⟨(R u65 Z440 65),(R u94 Z1542 94),(R Z2696 u114 114),(R (R Z3915 u8 8) u72 72)⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R u34 Z1910 34),(R (R Z2964 u123 123) u125 125),Z4111⟩,⟨Z1058,(R u98 Z2145 98),Z3445,Z1058⟩,⟨Z1264,Z2369,Z3735,Z1264⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u94 (R u82 Z1331 82) 94),(R u111 Z2468 111),Z3799⟩,⟨(R (R Z563 u79 79) u107 107),(R u43 Z1751 43),Z2762,Z3951⟩,⟨(R u82 Z907 82),Z1988,Z3071,Z4157⟩,⟨(R u94 (R u82 Z1120 82) 94),(R u43 Z2228 43),Z3539,(R u94 (R u82 Z1120 82) 94)⟩⟩,⟨⟨(R u65 Z221 65),Z1401,(R (R Z2616 u55 55) u59 59),Z3858⟩,⟨(R u15 Z621 15),(R u34 Z1813 34),(R Z2805 u114 114),Z4046⟩,⟨Z961,Z2040,(R u94 Z3222 94),Z961⟩,⟨Z1182,Z2283,Z3613,Z1182⟩⟩,⟨⟨(R u15 Z320 15),(R u94 Z1528 94),Z2678,(R (R Z3895 u8 8) u72 72)⟩,⟨(R Z670 u79 79),Z1868,Z2932,Z4070⟩,⟨(R u82 Z1012 82),(R Z2089 u33 33),Z3323,(R u82 Z1012 82)⟩,⟨(R Z1232 u72 72),Z2339,Z3670,(R Z1232 u72 72)⟩⟩,⟨⟨(R u65 Z447 65),(R u94 Z1551 94),Z2710,Z3923⟩,⟨(R u15 Z778 15),(R u98 Z1932 98),Z2972,Z4127⟩,⟨Z1069,(R u98 Z2154 98),Z3462,Z1069⟩,⟨Z1273,Z2380,Z3745,Z1273⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1283 u81 81),Z2435,Z3762⟩,⟨Z486,(R (R Z1630 u30 30) u31 31),(R (R Z2726 u55 55) u61 61),Z3931⟩,⟨(R u15 Z787 15),(R u98 Z1948 98),Z2992,Z4132⟩,⟨(R Z1075 u81 81),(R u98 Z2163 98),Z3488,(R Z1075 u81 81)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1364 u11 11) u31 31) u59 59),Z2499,Z3826⟩,⟨(R Z590 u11 11),(R Z1769 u33 33),Z2782,Z3958⟩,⟨Z926,(R u111 Z2002 111),Z3111,Z4162⟩,⟨(R (R Z1151 u31 31) u55 55),(R u43 Z2233 43),Z3560,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z237 65),Z1412,(R (R Z2641 u119 119) u123 123),Z3868⟩,⟨(R u15 Z632 15),(R u98 Z1837 98),(R Z2883 u55 55),Z4053⟩,⟨(R Z966 u81 81),(R Z2059 u72 72),(R u63 Z3267 63),(R Z966 u81 81)⟩,⟨Z1191,(R (R Z2302 u47 47) u61 61),Z3619,Z1191⟩⟩,⟨⟨(R (R Z350 u72 72) u79 79),(R u94 Z1534 94),Z2683,(R (R Z3903 u8 8) u72 72)⟩,⟨(R u94 Z711 94),Z1886,Z2946,Z4077⟩,⟨Z1038,(R u34 Z2122 34),Z3335,Z1038⟩,⟨Z1242,Z2361,Z3706,Z1242⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u18 Z1290 18),(R Z2458 u47 47),Z3773⟩,⟨Z504,(R u34 Z1719 34),(R (R Z2747 u119 119) u125 125),Z3937⟩,⟨Z816,Z1965,Z3003,Z4138⟩,⟨(R u18 Z1089 18),(R (R (R u43 (R Z2193 u11 11) 43) u47 47) u59 59),Z3496,(R u18 Z1089 18)⟩⟩,⟨⟨(R (R Z193 u66 66) u72 72),(R (R (R Z1389 u92 92) u95 95) u123 123),Z2525,Z3835⟩,⟨(R Z612 u92 92),(R (R Z1794 u97 97) u107 107),Z2789,Z4034⟩,⟨Z937,Z2014,(R (R (R Z3122 u92 92) u123 123) u128 128),Z4166⟩,⟨Z1156,Z2266,Z3579,Z1156⟩⟩,⟨⟨Z293,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R Z2646 u119 119) u123 123),Z3880⟩,⟨Z650,(R u98 Z1841 98),Z2904,Z4060⟩,⟨(R u18 Z974 18),(R Z2063 u72 72),(R u63 Z3271 63),(R u18 Z974 18)⟩,⟨Z1212,(R Z2327 u125 125),Z3637,Z1212⟩⟩,⟨⟨(R u1 Z424 1),(R u94 Z1539 94),Z2693,(R (R Z3912 u8 8) u72 72)⟩,⟨(R u15 Z726 15),(R Z1900 u97 97),(R (R Z2959 u123 123) u125 125),Z4108⟩,⟨Z1052,(R u34 Z2134 34),Z3385,Z1052⟩,⟨(R Z1256 u17 17),Z2365,Z3722,(R Z1256 u17 17)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u94 (R u82 Z1319 82) 94),(R u111 Z2463 111),Z3791⟩,⟨Z546,(R u98 Z1739 98),(R (R Z2752 u119 119) u125 125),Z3945⟩,⟨(R (R Z827 u72 72) u79 79),(R (R Z1983 u47 47) u55 55),(R Z3015 u114 114),Z4154⟩,⟨(R u94 (R u82 Z1113 82) 94),(R u43 Z2224 43),Z3524,(R u94 (R u82 Z1113 82) 94)⟩⟩,⟨⟨(R u1 Z211 1),Z1395,Z2594,Z3848⟩,⟨(R Z616 u92 92),(R u34 Z1800 34),(R Z2801 u114 114),Z4041⟩,⟨Z951,Z2025,(R (R Z3200 u30 30) u61 61),Z951⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2270 u107 107),Z3591,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u15 Z315 15),(R u94 Z1478 94),Z2665,Z3884⟩,⟨Z663,Z1855,(R (R Z2910 u119 119) u128 128),Z4064⟩,⟨(R u82 Z1000 82),(R u43 Z2076 43),Z3317,(R u82 Z1000 82)⟩,⟨Z1223,Z2335,Z3661,Z1223⟩⟩,⟨⟨(R u65 Z441 65),(R u94 Z1545 94),(R Z2697 u114 114),(R (R Z3916 u8 8) u72 72)⟩,⟨(R (R (R u15 (R Z749 u11 11) 15) u31 31) u47 47),(R u34 Z1911 34),Z2965,Z4112⟩,⟨Z1063,(R u98 Z2148 98),Z3446,Z1063⟩,⟨Z1265,Z2370,Z3737,Z1265⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u94 (R u82 Z1332 82) 94),(R u111 Z2470 111),Z3800⟩,⟨(R (R Z564 u79 79) u107 107),(R u43 Z1754 43),Z2767,Z3952⟩,⟨(R u82 Z910 82),(R u111 Z1989 111),Z3087,Z4158⟩,⟨Z1129,(R u43 Z2229 43),Z3540,Z1129⟩⟩,⟨⟨(R u65 Z226 65),Z1402,(R (R Z2619 u55 55) u59 59),Z3860⟩,⟨(R u15 Z622 15),(R u98 Z1826 98),Z2859,Z4047⟩,⟨Z962,Z2043,(R (R Z3224 u125 125) u128 128),Z962⟩,⟨Z1184,Z2294,Z3614,Z1184⟩⟩,⟨⟨(R Z323 u8 8),(R u94 Z1529 94),Z2679,(R (R Z3896 u8 8) u72 72)⟩,⟨Z671,Z1872,(R (R Z2933 u59 59) u61 61),Z4073⟩,⟨(R Z1021 u92 92),Z2096,Z3325,(R Z1021 u92 92)⟩,⟨(R Z1233 u72 72),Z2341,Z3684,(R Z1233 u72 72)⟩⟩,⟨⟨(R u65 Z449 65),Z1606,Z2719,Z3924⟩,⟨(R u15 Z780 15),(R u98 Z1936 98),Z2977,Z4128⟩,⟨(R Z1070 u81 81),(R u98 Z2157 98),Z3463,(R Z1070 u81 81)⟩,⟨Z1274,(R u127 (R u111 Z2411 111) 127),Z3756,Z1274⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z1285 u81 81),Z2446,Z3763⟩,⟨Z488,(R Z1631 u31 31),Z2733,Z3934⟩,⟨Z789,(R u98 Z1950 98),Z2994,Z4135⟩,⟨Z1076,Z2166,Z3489,Z1076⟩⟩,⟨⟨Z139,(R (R (R Z1366 u11 11) u31 31) u59 59),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3829⟩,⟨Z595,Z1778,Z2783,Z3959⟩,⟨Z934,(R Z2007 u119 119),(R (R Z3118 u123 123) u128 128),Z4163⟩,⟨(R (R Z1153 u31 31) u55 55),Z2261,Z3572,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z238 65),Z1413,(R (R Z2642 u119 119) u123 123),Z3873⟩,⟨(R u15 Z633 15),(R u98 Z1838 98),(R Z2884 u55 55),Z4055⟩,⟨(R Z967 u81 81),(R Z2060 u72 72),(R u63 Z3268 63),(R Z967 u81 81)⟩,⟨Z1197,(R u111 Z2303 111),Z3620,Z1197⟩⟩,⟨⟨(R (R Z351 u72 72) u79 79),(R u94 Z1535 94),Z2690,(R (R Z3906 u8 8) u72 72)⟩,⟨(R u94 Z714 94),Z1888,Z2947,Z4078⟩,⟨(R Z1044 u17 17),(R u34 Z2125 34),Z3337,(R Z1044 u17 17)⟩,⟨Z1247,Z2362,Z3716,Z1247⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1297 18),(R Z2459 u47 47),Z3774⟩,⟨(R Z509 u66 66),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2748 u119 119) u125 125),Z3938⟩,⟨Z819,Z1971,Z3004,Z4139⟩,⟨(R u82 Z1103 82),(R (R (R u43 (R Z2195 u11 11) 43) u47 47) u59 59),Z3505,(R u82 Z1103 82)⟩⟩,⟨⟨Z194,(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3837⟩,⟨Z613,(R (R Z1796 u97 97) u107 107),Z2793,Z4035⟩,⟨(R Z940 u17 17),Z2016,Z3177,Z4167⟩,⟨Z1167,Z2267,Z3582,Z1167⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),(R (R (R Z1470 u30 30) u31 31) u61 61),Z2647,Z3881⟩,⟨Z651,Z1850,(R (R Z2906 u119 119) u128 128),Z4061⟩,⟨(R u18 Z981 18),Z2064,(R u63 Z3272 63),(R u18 Z981 18)⟩,⟨Z1213,Z2329,Z3639,Z1213⟩⟩,⟨⟨(R u65 Z434 65),(R u94 Z1540 94),(R Z2694 u114 114),(R (R Z3913 u8 8) u72 72)⟩,⟨(R (R u15 (R Z746 u11 11) 15) u47 47),(R Z1903 u97 97),(R (R Z2960 u123 123) u125 125),Z4109⟩,⟨Z1053,(R u34 Z2135 34),Z3417,Z1053⟩,⟨(R Z1260 u17 17),Z2367,Z3724,(R Z1260 u17 17)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1322 82),(R u111 Z2465 111),Z3792⟩,⟨(R (R Z560 u79 79) u107 107),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2753,Z3946⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z1984 u47 47) u55 55),(R Z3016 u114 114),Z4155⟩,⟨(R u82 Z1115 82),(R u43 Z2226 43),Z3536,(R u82 Z1115 82)⟩⟩,⟨⟨(R u1 Z212 1),Z1397,Z2604,Z3849⟩,⟨(R Z617 u92 92),(R u34 Z1801 34),(R Z2802 u114 114),Z4044⟩,⟨Z952,Z2028,(R (R Z3201 u30 30) u61 61),Z952⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2271 u107 107),Z3595,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z1499 u95 95) u125 125),(R Z2671 u50 50),Z3885⟩,⟨Z664,Z1866,Z2912,Z4067⟩,⟨(R u82 Z1008 82),(R u43 Z2077 43),Z3318,(R u82 Z1008 82)⟩,⟨Z1226,Z2337,Z3665,Z1226⟩⟩,⟨⟨(R u65 Z443 65),(R u94 Z1546 94),(R Z2699 u114 114),(R (R Z3917 u8 8) u72 72)⟩,⟨(R (R (R u15 (R Z750 u11 11) 15) u31 31) u47 47),(R u34 Z1916 34),Z2966,Z4113⟩,⟨Z1064,(R u98 Z2151 98),Z3449,Z1064⟩,⟨Z1268,Z2371,Z3739,Z1268⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u82 Z1334 82),Z2479,Z3803⟩,⟨Z565,(R u43 Z1763 43),Z2768,Z3955⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1991,(R Z3092 u59 59),Z4159⟩,⟨Z1132,(R u43 Z2230 43),Z3542,Z1132⟩⟩,⟨⟨(R u65 Z231 65),Z1404,(R (R Z2620 u55 55) u59 59),Z3861⟩,⟨Z628,(R u98 Z1827 98),Z2878,Z4048⟩,⟨Z963,Z2045,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z963⟩,⟨Z1186,(R (R Z2297 u47 47) u61 61),Z3615,Z1186⟩⟩,⟨⟨Z342,(R u94 Z1530 94),Z2680,(R (R Z3900 u8 8) u72 72)⟩,⟨Z675,(R Z1874 u33 33),(R (R Z2934 u59 59) u61 61),Z4074⟩,⟨Z1023,(R (R Z2112 u97 97) u107 107),Z3327,Z1023⟩,⟨(R Z1234 u72 72),Z2343,Z3686,(R Z1234 u72 72)⟩⟩,⟨⟨(R u65 Z450 65),Z1623,(R (R Z2721 u55 55) u61 61),Z3925⟩,⟨(R u15 Z781 15),(R u98 Z1937 98),Z2978,Z4129⟩,⟨(R Z1071 u81 81),(R u98 Z2158 98),Z3464,(R Z1071 u81 81)⟩,⟨Z1277,(R u127 (R u111 Z2416 111) 127),Z3758,Z1277⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
