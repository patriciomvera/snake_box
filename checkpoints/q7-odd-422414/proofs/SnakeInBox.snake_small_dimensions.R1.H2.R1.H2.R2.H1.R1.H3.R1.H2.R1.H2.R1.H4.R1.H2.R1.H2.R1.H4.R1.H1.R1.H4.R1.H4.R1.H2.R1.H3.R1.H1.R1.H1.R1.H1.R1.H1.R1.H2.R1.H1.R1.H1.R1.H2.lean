import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 131403384971431) (lf 63228026200147) (lf 1121530463204868280)) (node (lf 1187857) (lf 31339772796951) (lf 12765570287405265141786) (lf 3391803)) (node (lf 121506572230805) (lf 3825606689) (lf 128108608413863) (lf 3449251)) (node (lf 7046832169) (lf 7315529805) (lf 16040911055) (lf 136351656640566))) (node (node (lf 13355835527) (lf 7583703057) (lf 7852466261) (lf 8658034785)) (node (lf 3422773267) (lf 66524279136281) (lf 12839352759550854397980) (lf 3342661)) (node (lf 2214830105) (lf 113812943986823) (lf 13282160193960348811304) (lf 102264245534736)) (node (lf 32438747488267) (lf 12322848423588720623686) (lf 1085498367919587504) (lf 133054732320846))) (node (node (lf 10403029131) (lf 63225878470707) (lf 14497235142) (lf 3383707)) (node (lf 1253401) (lf 1116994424494424216) (lf 1843297) (lf 3490145)) (node (lf 123705863905425) (lf 15638012103) (lf 1630362445917470762) (lf 123155503644696)) (node (lf 837765199746654346) (lf 53331750412365) (lf 138005018468531) (lf 128658296356966))) (node (node (lf 9731956875) (lf 7852171315) (lf 16711950553) (lf 3309867)) (node (lf 14698127515) (lf 1126003273486385306) (lf 63229100089443) (lf 3342701)) (node (lf 10847144912192706764806) (lf 120410282221707) (lf 62129722712109) (lf 100067235512366)) (node (lf 15906218155) (lf 132506252353743) (lf 136355885252788) (lf 15906218155)))) (node (node (node (lf 9799024774) (lf 1071953480082866318) (lf 14295916691) (lf 16846315707)) (node (lf 114909770817679) (lf 11437260579116744491030) (lf 120410684874907) (lf 3350935)) (node (lf 8117288054694580748428) (lf 11806492702015303843872) (lf 1071984270166999238) (lf 3416479)) (node (lf 11342766217) (lf 14832738507) (lf 1974385) (lf 123157785346106))) (node (node (lf 84122371432583) (lf 97318524493969) (lf 14832804051) (lf 1056865)) (node (lf 14161191059) (lf 8120639529) (lf 121510733455517) (lf 3440975)) (node (lf 53328528744465) (lf 13893165191) (lf 132506789404873) (lf 126453501706256)) (node (lf 10994520702001000833034) (lf 12322848423038629232654) (lf 1085497268139327664) (lf 126458467762266))) (node (node (lf 13624270987) (lf 100617462112403) (lf 66526963769429) (lf 3391773)) (node (lf 972865490711117960) (lf 32439015923739) (lf 106390194929471084095471648) (lf 3342691)) (node (lf 1482921) (lf 15638143177) (lf 138004616011947) (lf 136349643374616)) (node (lf 1417261) (lf 62127843434513) (lf 1126034063570387122) (lf 131957099724906))) (node (node (lf 113809185431687) (lf 93091568025198314593337364) (lf 16711884953) (lf 3457327)) (node (lf 12550627475) (lf 4094124077) (lf 15705358563) (lf 3482023)) (node (lf 127005875314855) (lf 129206509461643) (lf 132507057873069) (lf 123156980039726)) (node (lf 12684992653) (lf 123709085556881) (lf 66528305946681) (lf 12684992653)))) (node (node (node (lf 2617368583) (lf 3288719405) (lf 14698569875) (lf 1130536563082215610)) (node (lf 7674566190327676371080) (lf 101167352135846) (lf 990912328639266970) (lf 3473729)) (node (lf 10805797007) (lf 1745097) (lf 1071983720075411622) (lf 3441023)) (node (lf 15637815465) (lf 15906513101) (lf 13577380161132188794928) (lf 133053390143546))) (node (node (lf 900803498022609030) (lf 132503030800529) (lf 16443449557) (lf 3293443)) (node (lf 945853788618653843) (lf 101717107875993) (lf 1008927827197329612) (lf 3211609)) (node (lf 10805813393) (lf 1646665) (lf 136905372803273) (lf 136349106503696)) (node (lf 96218878664843) (lf 113813078204559) (lf 1666395641519685682) (lf 136354072559706))) (node (node (lf 7453250302387237781643) (lf 133603213631667) (lf 53332287234073) (lf 3227941)) (node (lf 1269787) (lf 11584834533905444192282) (lf 123709890961569) (lf 3539303)) (node (lf 56628003282983) (lf 1663051) (lf 9224444023324234498250) (lf 113260167282716)) (node (lf 7315234859) (lf 62127843385361) (lf 66528306159701) (lf 133057014022256))) (node (node (lf 11745222795) (lf 16443154611) (lf 123709622395033) (lf 3162419)) (node (lf 14698373275) (lf 103916399599773) (lf 57731273252903) (lf 3391859)) (node (lf 127005875298439) (lf 1053955576194228362) (lf 131957301805228) (lf 1425454)) (node (lf 25841409253391) (lf 132506252353681) (lf 13872528070710125068344) (lf 25841409253391)))) (node (node (node (lf 9597689991) (lf 62125695688721) (lf 1744981) (lf 210015311609918)) (node (lf 1204243) (lf 3825655861) (lf 1810525) (lf 3178821)) (node (lf 10738679950) (lf 56630151012359) (lf 66527500755017) (lf 83572547584016)) (node (lf 8560118009301034123400) (lf 15906480269) (lf 132507057856689) (lf 123159127523406))) (node (node (lf 2885787659) (lf 1080961228892078224) (lf 14564352199) (lf 3449251)) (node (lf 954862087519248530) (lf 136901614182553) (lf 1008927826794610844) (lf 3490139)) (node (lf 15100813457) (lf 7047159881) (lf 1117024664621220008) (lf 100065759117336)) (node (lf 102816082649227) (lf 1071971074416656526) (lf 134706483716307) (lf 131956428636256))) (node (node (lf 918828891648401546) (lf 1089971177462849682) (lf 15101272277) (lf 3162407)) (node (lf 50031738707979) (lf 138001260044443) (lf 123709823844512) (lf 3391851)) (node (lf 56628003266567) (lf 58829174300683) (lf 9224435015574619766954) (lf 128653330300956)) (node (lf 7315365933) (lf 114912858316945) (lf 136905641320661) (lf 1982578))) (node (node (lf 13892706439) (lf 16443220149) (lf 51133398212635) (lf 3424567)) (node (lf 1286173) (lf 516151) (lf 1612345298024710182) (lf 3342709)) (node (lf 1035927981531652230) (lf 5436448843) (lf 16175194287) (lf 123157516910646)) (node (lf 11142112669538808283150) (lf 8855446076609906966672) (lf 136904835801273) (lf 11142112669538808283150))))) (node (node (node (node (lf 1138823) (lf 131403384971407) (lf 63228026183699) (lf 136904768684216)) (node (lf 82209907429036952849072140) (lf 11437260579666835947558) (lf 138003542139091) (lf 3473723)) (node (lf 121508719730843) (lf 11806195463340117327904) (lf 131407143526599) (lf 3539321)) (node (lf 7046897705) (lf 5436448781) (lf 16040911023) (lf 1490998))) (node (node (lf 13356032135) (lf 91882494582086001678942224) (lf 5973385237) (lf 1056889)) (node (lf 5570453523) (lf 3825639449) (lf 123709890978005) (lf 3211591)) (node (lf 2214830097) (lf 15503794375) (lf 13282196222757367775272) (lf 113259361976336)) (node (lf 58827831894059) (lf 12322785372643846045710) (lf 8892402629997261095088) (lf 136353267253326))) (node (node (lf 11476770955) (lf 11289920813158069854226) (lf 1769670) (lf 3293449)) (node (lf 119309428007061) (lf 1531963) (lf 53332287299617) (lf 3514795)) (node (lf 1008894837687255184) (lf 13490512009) (lf 1630362445917274154) (lf 126454038577176)) (node (lf 1053937981860438154) (lf 53331750412361) (lf 133605898215603) (lf 131956831289446))) (node (node (lf 96216999387275) (lf 4094107701) (lf 15101272217) (lf 3359023)) (node (lf 102814874558611) (lf 1126002723126591642) (lf 194620672491619) (lf 3285391)) (node (lf 100617059377319) (lf 129206375243915) (lf 1639370194860736556) (lf 102266258800686)) (node (lf 12685025453) (lf 123709085573265) (lf 2039929) (lf 12685025453)))) (node (node (node (lf 1105927) (lf 1071953480082833550) (lf 120410819158163) (lf 16846250203)) (node (lf 114910844559497) (lf 101717107957927) (lf 138003407855771) (lf 3375425)) (node (lf 8117414157133615939724) (lf 11806492702015035408416) (lf 1071984270166999206) (lf 3359103)) (node (lf 15637749927) (lf 15906480331) (lf 62129454063665) (lf 126456320278586))) (node (node (lf 92919001391241) (lf 132503030849705) (lf 16443416787) (lf 3162371)) (node (lf 12013756563) (lf 8120639513) (lf 121510733389981) (lf 3457359)) (node (lf 6509830169) (lf 127007486173319) (lf 132506789404841) (lf 128652524994576)) (node (lf 10994736874783114616842) (lf 114912858300615) (lf 1990771) (lf 128657491050586))) (node (node (lf 11476885643) (lf 133602945179827) (lf 53332287332377) (lf 3490077)) (node (lf 972878685320454292) (lf 11584834534455804051498) (lf 106390194929471083827036192) (lf 3359079)) (node (lf 1482925) (lf 14564270217) (lf 130307900137643) (lf 1245208)) (node (lf 3288703019) (lf 62128917192781) (lf 1099011914909499570) (lf 133056611369066))) (node (node (lf 11745239183) (lf 12416622771) (lf 136904298930389) (lf 3506479)) (node (lf 14698111123) (lf 4094124061) (lf 16242229475) (lf 3506545)) (node (lf 100617059360903) (lf 129207314768011) (lf 132507057627309) (lf 126455514972206)) (node (lf 15906349229) (lf 132505178579089) (lf 66527500640313) (lf 15906349229)))) (node (node (node (lf 2617434119) (lf 3288719401) (lf 16309182611) (lf 1056863)) (node (lf 7674638247921714299016) (lf 12349530278) (lf 1126020867820241050) (lf 3506497)) (node (lf 10738679950) (lf 1745101) (lf 1908841) (lf 3473791)) (node (lf 12416524425) (lf 14027432077) (lf 13577380161131920359472) (lf 136351925076026))) (node (node (lf 900812294115631238) (lf 797232803100295312) (lf 14564368533) (lf 3326211)) (node (lf 29139004497941) (lf 136901614297257) (lf 1008927827197329564) (lf 3359067)) (node (lf 15100813469) (lf 7047028807) (lf 136905372803241) (lf 1179664)) (node (lf 129204361732267) (lf 131405532684431) (lf 1666395090623021106) (lf 1785946))) (node (node (lf 1155085) (lf 133602945163411) (lf 66526963769369) (lf 3260709)) (node (lf 32437539397643) (lf 102816351084699) (lf 123709890896033) (lf 3211625)) (node (lf 56628540153895) (lf 50033081294923) (lf 9224444023324234498218) (lf 119857237147676)) (node (lf 4094042157) (lf 62128917192721) (lf 66528306159669) (lf 136355548954736))) (node (node (lf 13892706443) (lf 12685090997) (lf 136904298930329) (lf 3277107)) (node (lf 120409073868947) (lf 103916332548268) (lf 1612345848116297798) (lf 3424627)) (node (lf 819750800968704134) (lf 1053962173263995018) (lf 16175194347) (lf 102266795671606)) (node (lf 11142112670088899674150) (lf 8855446076609906966728) (lf 13872528070709319761976) (lf 11142112670088899674150)))) (node (node (node (lf 11208302727) (lf 7583703085) (lf 5973385299) (lf 2056431)) (node (lf 1812127763) (lf 3825655849) (lf 53332555817045) (lf 3195205)) (node (lf 1310862) (lf 1468216364308684806) (lf 66527500754985) (lf 85771570872336)) (node (lf 1400875) (lf 8707854109071898132620) (lf 132507057660081) (lf 126457662455886))) (node (node (lf 2885804043) (lf 1466419) (lf 14497235142) (lf 3482023)) (node (lf 954862087519273109) (lf 833265998702641304) (lf 6510338139) (lf 3244381)) (node (lf 88521223381137) (lf 5973286921) (lf 1925227) (lf 102264782405656)) (node (lf 129205167055019) (lf 1071971074416623758) (lf 134706483716275) (lf 133055940280416))) (node (node (lf 918828892453707914) (lf 1089973376486105234) (lf 16711885013) (lf 3211559)) (node (lf 10537361555) (lf 846779546229620890) (lf 123709823778976) (lf 3457387)) (node (lf 56628540137479) (lf 120410416455883) (lf 9224444022773874507946) (lf 131951865233436)) (node (lf 11879686315) (lf 123709085573321) (lf 136905641320629) (lf 2031736))) (node (node (lf 113811198697607) (lf 16443154581) (lf 12765570287955625001034) (lf 3506487)) (node (lf 85837127663781805736280084) (lf 516143) (lf 128108608643271) (lf 3252619)) (node (lf 3288670247) (lf 6241755211) (lf 16040943847) (lf 126456051843126)) (node (lf 97318524510351) (lf 8855446076609906933904) (lf 136905574121688) (lf 97318524510351))))) (node (node (node (node (lf 1204359) (lf 792729753094504590) (lf 14698586323) (lf 16846315755)) (node (lf 82209907429036952849072136) (lf 11437260579666835947542) (lf 121510733439131) (lf 3506491)) (node (lf 121508719763613) (lf 11806492702015303909424) (lf 131407143526567) (lf 3187075)) (node (lf 11879653543) (lf 7315628109) (lf 16040714415) (lf 113262180548666))) (node (node (lf 891803995215036551) (lf 97318524526737) (lf 7852499029) (lf 8657969249)) (node (lf 10403094675) (lf 8120639541) (lf 123709890977997) (lf 3359055)) (node (lf 6509830173) (lf 13490512007) (lf 13282196226605859799080) (lf 119856431841296)) (node (lf 58827026554891) (lf 12322848423588720623630) (lf 1085498367919390896) (lf 1687630))) (node (node (lf 10403045515) (lf 11289920815357093109778) (lf 1720518) (lf 3490065)) (node (lf 119309428072601) (lf 33539064487979) (lf 106390194929471084095537232) (lf 3539297)) (node (lf 160532187676712) (lf 14564335817) (lf 1630361895557480490) (lf 128653061865496)) (node (lf 1053944578930204810) (lf 62128917192783) (lf 1126034063570518226) (lf 136354877866086))) (node (node (lf 9731956871) (lf 3825639445) (lf 16711885001) (lf 3408175)) (node (lf 102814874558603) (lf 1548349) (lf 194621209395299) (lf 3375473)) (node (lf 96218610196615) (lf 129207314800843) (lf 1639371844329504812) (lf 113261375242286)) (node (lf 11879686285) (lf 132505178595473) (lf 66528306077785) (lf 11879686285)))) (node (node (node (lf 2617319431) (lf 1071952929991475342) (lf 133604958691475) (lf 16846250171)) (node (lf 114910844690577) (lf 101167352135846) (lf 138003407790235) (lf 3408193)) (node (lf 8117414155484147122316) (lf 178126521466952) (lf 1044962122311188646) (lf 3383707)) (node (lf 12416589993) (lf 13758980237) (lf 13577380161132188991568) (lf 128655343566906))) (node (node (lf 110511187435657) (lf 132503030849681) (lf 14295916693) (lf 3219847)) (node (lf 14161240211) (lf 101717107974297) (lf 123709890928797) (lf 3490127)) (node (lf 6509830161) (lf 15503777927) (lf 136904835915977) (lf 131951059927056)) (node (lf 10994736881380184383498) (lf 131405666967751) (lf 1666395641519816786) (lf 131956025983066))) (node (node (lf 13624369291) (lf 133603213615283) (lf 66526426865689) (lf 3178789)) (node (lf 972878684850651272) (lf 11584834534455804051482) (lf 106390194929469984315408416) (lf 3424615)) (node (lf 12081004712) (lf 15638012041) (lf 131407411962027) (lf 100066027552796)) (node (lf 4094009387) (lf 62127843418129) (lf 1126033512673722546) (lf 136355146301546))) (node (node (lf 13892722831) (lf 12685058227) (lf 123709622493337) (lf 3522863)) (node (lf 12550627467) (lf 4094074909) (lf 16242262243) (lf 3539313)) (node (lf 127005875364007) (lf 1053962173398221003) (lf 131957302050988) (lf 131953073193006)) (node (lf 8707709976289488486540) (lf 132506252353737) (lf 13872528070710125199448) (lf 8707709976289488486540)))) (node (node (node (lf 4764917767) (lf 3288719377) (lf 133605361344659) (lf 1056831)) (node (lf 7674638256168252850316) (lf 12282380454) (lf 1126020867820175514) (lf 3522881)) (node (lf 10738679950) (lf 14228750536) (lf 66528037642343) (lf 3506559)) (node (lf 15637881001) (lf 15906611405) (lf 132507192074449) (lf 1523770))) (node (node (lf 900812294652502150) (lf 1080961229026328720) (lf 16443482325) (lf 3350935)) (node (lf 99516339626131) (lf 136901614297241) (lf 1008927827197264028) (lf 3391835)) (node (lf 10805780625) (lf 5973352521) (lf 1080992019110232232) (lf 85772107743256)) (node (lf 102815948431499) (lf 1071971074416656582) (lf 138005152948451) (lf 126458870415456))) (node (node (lf 112711552868493) (lf 133603213598867) (lf 66526426767385) (lf 3309861)) (node (lf 50031738724379) (lf 138001260109995) (lf 123709622460577) (lf 3342697)) (node (lf 30239724199943) (lf 58829979639883) (lf 8781713157805590528170) (lf 123155772080156)) (node (lf 3288702989) (lf 123709085573325) (lf 1675403390463148084) (lf 1966192))) (node (node (lf 113811198697611) (lf 12416622741) (lf 9150593986187708924056) (lf 3391797)) (node (lf 120409073868939) (lf 103915929829532) (lf 1612345848116297766) (lf 3277173)) (node (lf 1035923583082487942) (lf 1053962173398212746) (lf 16175194343) (lf 113261912113206)) (node (lf 11142112670088899674126) (lf 8265082710607389065360) (lf 136905641238745) (lf 11142112670088899674126)))) (node (node (node (lf 13355786375) (lf 3288670225) (lf 7852433491) (lf 2048238)) (node (lf 3422740499) (lf 3825655833) (lf 53332555817037) (lf 3227973)) (node (lf 1261710) (lf 13893181639) (lf 66528037642313) (lf 95667175669776)) (node (lf 32438747504683) (lf 1695823) (lf 132506789224625) (lf 128656685744206))) (node (node (lf 2885902347) (lf 63225610018867) (lf 14497235142) (lf 3514795)) (node (lf 30238247673875) (lf 1116994424628740248) (lf 6510338127) (lf 3318163)) (node (lf 123705863938201) (lf 14027399367) (lf 59930564976683) (lf 113259898847256)) (node (lf 129204361715851) (lf 1071970524325265550) (lf 134706483585203) (lf 136354475212896))) (node (node (lf 1171471) (lf 3825639475) (lf 14564368537) (lf 3162411)) (node (lf 10537361547) (lf 1126003273486450858) (lf 123709555343520) (lf 3244397)) (node (lf 10846928735012546469894) (lf 129206509478091) (lf 1941613) (lf 136349911810076)) (node (lf 12684992683) (lf 132505178595529) (lf 136905641074869) (lf 12684992683))) (node (node (lf 13892968591) (lf 1499191) (lf 12765570287955625000986) (lf 3522871)) (node (lf 85837127663781805736280076) (lf 4228309039) (lf 128108608643239) (lf 3375481)) (node (lf 3825541159) (lf 7315497035) (lf 16040943823) (lf 128655075131446)) (node (lf 97318524477583) (lf 8855446076609772716176) (lf 136905574121656) (lf 97318524477583))))) (node (node (node (node (lf 1204363) (lf 1071953480082866342) (lf 16309199059) (lf 16846315739)) (node (lf 97317584773263) (lf 11437260579666835849238) (lf 138003407855819) (lf 3522875)) (node (lf 6936696433977169445004) (lf 11806492702015303909408) (lf 127008828350631) (lf 3219847)) (node (lf 12416524455) (lf 14027432139) (lf 8855513644349823500462) (lf 119859250413626))) (node (node (lf 9740205152083657170950) (lf 132503030849709) (lf 14564368595) (lf 1056881)) (node (lf 12013707411) (lf 3825541145) (lf 123709890977949) (lf 3408207)) (node (lf 2214797329) (lf 15503843527) (lf 136905372803303) (lf 123154966773776)) (node (lf 58827831861259) (lf 12322848423588720590862) (lf 1085498367650955440) (lf 123159932829786))) (node (node (lf 11476787339) (lf 102816619602099) (lf 1777753) (lf 3375389)) (node (lf 119309428007049) (lf 33539064422427) (lf 106390194929471084095537184) (lf 3162467)) (node (lf 1417385) (lf 15638077641) (lf 130307900334251) (lf 131951596797976)) (node (lf 1053944579064422538) (lf 53331750412305) (lf 1126034063570518194) (lf 1884262))) (node (node (lf 96216999387271) (lf 7852204085) (lf 14564270233) (lf 3440943)) (node (lf 120409073885339) (lf 4094124085) (lf 133606435250403) (lf 3457393)) (node (lf 100616656707719) (lf 120410416439435) (lf 132507057873101) (lf 119858445107246)) (node (lf 15906250925) (lf 132506252353741) (lf 66528306077753) (lf 15906250925)))) (node (node (node (lf 1543626759) (lf 1450033) (lf 16309248211) (lf 16846119099)) (node (lf 6493974569610265067656) (lf 12349530290) (lf 1126020867820241098) (lf 3440961)) (node (lf 8117414157133615890572) (lf 1679561) (lf 1071984270166769830) (lf 3408255)) (node (lf 11879653513) (lf 14832771277) (lf 13577380161132188991536) (lf 131953878499386))) (node (node (lf 756688309946753158) (lf 132503030833297) (lf 14832836821) (lf 3285391)) (node (lf 14161436819) (lf 136901614297269) (lf 123709890863261) (lf 3539279)) (node (lf 10805813401) (lf 1035941177416278150) (lf 136904835915945) (lf 133050571571216)) (node (lf 102816082665643) (lf 114912858267791) (lf 1666395641519816754) (lf 133055537627226))) (node (node (lf 13624500363) (lf 102816619585683) (lf 66526963769417) (lf 3195173)) (node (lf 972878685320454280) (lf 11584834534455803985946) (lf 123709890961617) (lf 3457383)) (node (lf 1368103) (lf 8560262142083443769480) (lf 138004481532075) (lf 102265050841116)) (node (lf 3020251149) (lf 62128917192777) (lf 2007157) (lf 1917034))) (node (node (lf 113811198713999) (lf 12148170901) (lf 136904298930377) (lf 3211569)) (node (lf 14698111115) (lf 103916399665309) (lf 1892455) (lf 3359091)) (node (lf 127005338427527) (lf 981897982156300426) (lf 130307833036972) (lf 136351119769646)) (node (lf 1433647) (lf 123709085524113) (lf 13872528070710125199416) (lf 1433647)))) (node (node (node (lf 4765048839) (lf 7583703087) (lf 1089990970819895442) (lf 778303)) (node (lf 7674638256168252833928) (lf 1515577) (lf 1126020317460381850) (lf 3547567)) (node (lf 1310874) (lf 1630279) (lf 62129454243913) (lf 3539327)) (node (lf 15637749897) (lf 14832738445) (lf 132507057856721) (lf 119860592590926))) (node (node (lf 900812294652559497) (lf 1080961229026295952) (lf 14832803989) (lf 3416479)) (node (lf 954862087250813074) (lf 136901614280857) (lf 995415378645057692) (lf 3473755)) (node (lf 15100813465) (lf 7047094345) (lf 1117020816129196200) (lf 95667712540696)) (node (lf 129205167038635) (lf 936862535504150670) (lf 138005152948435) (lf 128657893703776))) (node (node (lf 774704907479523466) (lf 837769598330101906) (lf 12691900403601361141784) (lf 3326245)) (node (lf 50031738707987) (lf 138001260109979) (lf 123709823844560) (lf 3359083)) (node (lf 56628540203047) (lf 50033081278475) (lf 9224444023324234301610) (lf 126454307012636)) (node (lf 7315267629) (lf 132505178595533) (lf 1675405039931916340) (lf 136355683172466))) (node (node (lf 11745222791) (lf 16443187381) (lf 1794139) (lf 3359031)) (node (lf 8043618171440365453450) (lf 516155) (lf 1612345848116068390) (lf 3309941)) (node (lf 1035927981128999046) (lf 1679437) (lf 16175194319) (lf 119858981978166)) (node (lf 11142112670088899641358) (lf 8855378520966094717072) (lf 136905641107641) (lf 11142112670088899641358)))) (node (node (node (lf 11208351879) (lf 7583703081) (lf 6241853525) (lf 8658034801)) (node (lf 5570224147) (lf 8120639543) (lf 53332555816989) (lf 3293509)) (node (lf 1318945) (lf 127007486189767) (lf 66528037642281) (lf 100065222246416)) (node (lf 58827831877675) (lf 52232104534087) (lf 1085498367919587536) (lf 131955220676686))) (node (node (lf 9597722763) (lf 63225878454323) (lf 1769682) (lf 3547567)) (node (lf 30238247673863) (lf 1116994424628641944) (lf 6376087631) (lf 3375457)) (node (lf 123705863938193) (lf 14564270279) (lf 1630362445917470794) (lf 119856968712216)) (node (lf 129205167022219) (lf 1712209) (lf 138005018599635) (lf 1835104))) (node (node (lf 43433863553039) (lf 4094074931) (lf 15101272265) (lf 3244331)) (node (lf 12550643867) (lf 1126003273486450842) (lf 1859683) (lf 3309933)) (node (lf 10847144907794660253702) (lf 129207314784459) (lf 62129722712141) (lf 1277980)) (node (lf 11611234445) (lf 114912858284177) (lf 134706416484532) (lf 11611234445))) (node (node (lf 7600842263877932630150) (lf 31339772796967) (lf 12765570287955624935450) (lf 3359035)) (node (lf 121506840682651) (lf 4094107697) (lf 131407277777095) (lf 3424633)) (node (lf 3825606697) (lf 6241787981) (lf 16040943791) (lf 131953610063926)) (node (lf 96218744414351) (lf 1728595) (lf 136905573990584) (lf 96218744414351))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c723eec40f0875 0xe8238ec221042e 0x10fa3efc3c5097a 0xd1418a47e18b7a) (w 0x1b2e38686ca8fc7 0x14543de47e58d16 0x1c3434547e78f6a 0x1a5631f86948fd3)) (q (w 0x1a3c37fc7010dfd 0x1fb6110830a8fd7 0x14223f7c34508e9 0x119c18a47f189ce) (w 0x1fce386866288cf 0x1fd617d82f90ec1 0x18623fbc5150bd9 0x1afa320c6410e16))) (q (q (w 0x1c3438547f98e1a 0x1ff630c86bf0ff7 0x1c3433f47ff8996 0x1a7c35e86548cff) (w 0x200e1868801828a 0x13e4367c63b0d9d 0x201e0c3828e900b 0x18643fdc7fb0df9)) (q (w 0x198e3f486629013 0xa3a405c365091d 0x62c29c480d852e 0x2046207848e901f) (w 0xeec409c3870fc5 0x1c2c38686e4902b 0xf641ef8314902f 0x206605585cc87bf)))) (q (q (q (w 0x194436ec6fb0db9 0x1b7434e481b8ac6 0x191236ec30d0ac6 0x207637586458d86) (w 0xc2a40fc15703e5 0x127c3ad4821842e 0x1c5430c48238f5a 0x2096175875a8e2b)) (q (w 0x4a61e981290995 0x209e17b82f90ee5 0x7d240ac8150779 0xbdc3b148298346) (w 0x17ac2c9482b85f6 0x1afc372830b0996 0x954004482d8d16 0x20c609c811a905f))) (q (q (w 0x90c32687050ce1 0xa7c1414243828a 0xd0428085368ce3 0x20d613b85e09067) (w 0x186c2d383910b41 0x20e600d8034906f 0x20ee19e83450885 0xcf419783d70629)) (q (w 0x20fe1358256907b 0x204a420c67f0d15 0x136426d8813884e 0x142a421c4950926) (w 0x11a4301484582da 0x2126305861c908f 0x1372425c47109b9 0x1ac422b484d87c2))))) (q (q (q (q (w 0x161430e44578c5a 0x1ac609b81168c5b 0x213e3b0807d0ee9 0x1d84428c0710011) (w 0x2146428877090a7 0x137242ac2f70611 0x1b0c360485788be 0x132442dc69310b3)) (q (w 0x1aae37486aa90bb 0x1ab242fc3ed09b9 0x218633586ad8d86 0x1aca33cc6390cf1) (w 0x219635f88638e1a 0x18f635c863d0d09 0x219e07180e50011 0x2242ec85d0611))) (q (q (w 0xed2434c0db01ba 0x1c4430c486b864e 0x119e22e84668e23 0x21b63b3807d0f2d) (w 0x21be00480730f2d 0x7dc438c63b0cd1 0x1cc3cc48738d22 0xf5418a48758012)) (q (w 0x1efc25d87b290ef 0x19de386867690f3 0x1ba4389487b8d16 0x19a60fb86190cd2) (w 0xa52336c63f0cd9 0x160c30e487d82da 0x220623485fe90ff 0x220e3bc829f0f79)))) (q (q (q (w 0x19ca442c07d0411 0x91632982450c5e 0x18be0a286350cad 0x99618682651001) (w 0x125231ac60f0c39 0x1c408c465786ce 0x200607481168ce7 0xc22443c04705c5)) (q (w 0x6e4004488990b6 0x2236208843e9117 0x3b4447c0e90011 0x224e038811c9123) (w 0xbe4427489581da 0x6ec2ab489785f6 0xbe43bc48998c1a 0x227603e811c9137))) (q (q (w 0x154a40dc81b0289 0x21cc184489f89ce 0x228e07581169143 0x1a92452c0eb0011) (w 0x229e35f86a58e1a 0x1c2435a48a9874e 0x22ae1f087d48d6b 0x22b631486230f79)) (q (w 0x1a6a457c2970bfd 0x123a22bc30d08ae 0x5b410648b186ce 0x22d6175875e9167) (w 0x186418487e90e15 0x1e2c1758756916f 0x22ee28a84f69173 0x29421b81010171)))))) (q (q (q (q (q (w 0x22f627087b68203 0x822137c26f0171 0x169a45fc0750372 0x102421f48c1907a) (w 0x14da462c45d1187 0x231e2d285a1068e 0x169a464c24f051d 0xff2465c3450692)) (q (w 0xeec1de8345070e 0x233631d86e687fb 0x1b5a467c3910ae1 0x52415e46d78e1a) (w 0x85418542bd857e 0x854439830a857f 0x1bca468c6170c26 0x1c3437746f38e02))) (q (q (w 0x1c3609781168ddf 0x1c92469c18d0465 0x21b4036815711a2 0x17425e84bb0f2e) (w 0x235603c800890db 0x1b92468c15711a1 0x101418a48d78dde 0x236e06d811691b3)) (q (w 0xb7a46ec6fd0be5 0xc1a46fc26b04e6 0x210416648e18d16 0x1e9a471c3071083) (w 0x18aa472c799097e 0x4326862b8e0a 0x17442f848e7828a 0x1e14036872091d3)))) (q (q (q (w 0x2244032872491d7 0x114c2f848ed81e2 0x23c638486f091df 0x198e0fa86630611) (w 0x1992479c1db0389 0x1a0634088f58e12 0x23de14e829f0e91 0x23e63c981a30edd)) (q (w 0x1e863dd84bd0f41 0x23ee3bc84bd0ee9 0x23f63d284bd0f7d 0x239425d84bd0f2d) (w 0x23fe1ee831491cb 0x1a1a480c15703f1 0xa84477463f8c7e 0x1a1e0ab84f88543))) (q (q (w 0x156a477c0790235 0xef2481c04b009a 0x1242ad490586ca 0xa7c1854907808e) (w 0x242e28a85f29213 0x238a31dc63b0d21 0x238e30b861305d6 0x238a31dc63b0dcd)) (q (w 0x235c2d946e78482 0x2436208849691af 0xa12480c6171201 0x1bc243dc30710f6) (w 0x3cc24946f191ea 0x1b6e37486da91eb 0x1b62374c1850411 0xf741dd490f8e12))))) (q (q (q (q (w 0x244e27085449223 0x235248ac63f0595 0x12ec437491780e6 0x23941ce807910ea) (w 0x21d60ab828290df 0x24663c384bb0f11 0x1ea248dc0eb01d2 0x1eaa48ec7b50976)) (q (w 0x17c248fc7b70976 0xf8426b49218b9e 0x185c30987ec9247 0x1db410a872c8fdb) (w 0x24960f782170edb 0x242a3b6c71d0ed9 0x1e408e490b8c26 0x9d421980ba924f))) (q (q (w 0x116418a40bb8162 0x24a6222843f063a 0x117c495c31d0885 0x135c1d58442925b) (w 0x24a418a84270852 0xe7c27c492f925a 0x18e436c86cd0a8a 0x7e433286670c6e)) (q (w 0xe7e30b84e10346 0x5d231bc7010d99 0xc9c1de4639900e 0x160443546cd8b02) (w 0x1c0625283148db3 0xc52403c0230889 0x16141dc486b885e 0x8c1db493180fa)))) (q (q (q (w 0x8c2214933803e 0x1bc637885b2926b 0x47249bc33f087d 0x52c11c493981d6) (w 0x16940c885369277 0x117c18a493d8b3e 0x18724a0c459127f 0xca4222448d891a)) (q (w 0x251605680f69287 0xa524a3c46f0629 0x51c16049498476 0x25364a084429297) (w 0x177a4a7c4290629 0x25462fd860304ee 0x8d24a9c4a30e01 0xeda11ac237028e))) (q (q (w 0xeac21d423786b6 0x255e13582ba92ab 0x17ec2ff81950a69 0x6340c8860292b3) (w 0x82c10681b10472 0x256e0de820c8323 0xef243bc3db10ed 0xed24aec58500fa)) (q (w 0x15424afc57707c2 0x61c0ba49618c1a 0x259631c829492c7 0xc34000862b0d31) (w 0x160c2bf84e88c57 0x259e13c85e08d33 0x25a63d184bf0f61 0xc524b5c0ad0011))))))) (q (q (q (q (q (q (w 0x18408c496d87da 0x1cf425f873e92df 0x25ce128829492e3 0x25d626e838f09b1) (w 0x186c4bbc25105c5 0x136c1a284d892f3 0x1c8c10a876492f7 0x4624bec76d0aee)) (q (w 0x131a4bfc0610272 0xc4c25a48899112 0xf4c26544b38966 0x2606039811a896b) (w 0x1baa4c1c40f0925 0x103c21f46eb8d86 0x261e2338442930b 0x21524c4c4350b89))) (q (q (w 0x4dc40048419082 0x15f41b283b49317 0x17ec0ca85fe931b 0x24de49b8444931f) (w 0x227a122c2450289 0xe24249489f8af6 0x9442e64991892e 0x141c27549938c12)) (q (w 0x926124828e932b 0x188c3dc84610fa5 0x1fec2f849978c52 0x1ff426347fb8c32) (w 0x266e35a870e9333 0x18aa4cec61908f6 0x10fa1a9c35306ae 0x1341b8435788c2)))) (q (q (q (w 0xfda4cfc493091e 0xc4426b84d9027e 0xe542b749a18626 0x151416485b29347) (w 0xe9445384c4934b 0x149c2d349a7878a 0x11c423683149353 0x26b628985a69357)) (q (w 0xaac18585f3041e 0x251e2358946935f 0x268a4b6c3e712d9 0x268e2d3859f03ce) (w 0x26c6138827905b9 0x11124d9c6090c39 0x1ba410649b5864e 0xee24dbc5850dd3))) (q (q (w 0x131a4dcc04d008a 0xca4ddc47d10ca 0x4d408d40338326 0x1b024dfc06d137b) (w 0x9442e346c18dd6 0x18409a81128dd7 0x18140df89768227 0x5a4295850a92ef)) (q (w 0x270e1e184ca9383 0x18624e2c453098d 0x1a84186470f8e1e 0x271e302861c8d43) (w 0x1cc08e49c98afa 0x165e2cb85fa9397 0x13124e6c11f022d 0x20ba385c70b0ff2))))) (q (q (q (q (w 0x18fc38b47f9837e 0xb4630c82d1139f 0x266233ec6970cf9 0x841da46978256) (w 0x274e1f089d18772 0xa4a4eac57b0c39 0xacc30149d78046 0x276e230895893b3)) (q (w 0x10fa4eec46109ad 0x20243fb49df888e 0x202643284c88fef 0x21961ca839109ad) (w 0x18624f0c42b12b1 0x14542794817902e 0x27960c6829293c7 0xc324f3c57b138d))) (q (q (w 0xcac288469d8d3a 0x1424407851093d3 0x27ae29385fa901f 0xa3a4f6c42b0bf5) (w 0x129424749ef8bee 0x62c29a49f186be 0x1a7e34f830c93e7 0x17824fac35f091d)) (q (w 0x27de2e285cd04e2 0x271a4fcc1d70db9 0x1c2c30c49fb8ae6 0x27f603280088e17) (w 0x27fe1d288a70991 0x132a500c5730c39 0x1b0c35c48a99152 0x273e4e786188d73)))) (q (q (q (w 0x24f2359c7e90d65 0x116421f47e98ae6 0x1544027836e9407 0x273c1664a058aa6) (w 0x1ff63fe84c8939f 0x266e30c899b08f9 0x10bc26e4a0781aa 0xc9c21d4a0989b6)) (q (w 0x2836293859e9417 0x45c507c0450235 0x284e18b83a69423 0x20e250ac29d0615) (w 0x29c13748398312 0x9be302889e814f 0x265a44fc43512cd 0x161445f49678c4e))) (q (q (w 0xa8631082a0917f 0x4a24adc07112b5 0xbe433841298c4a 0x12d631284b48ce3) (w 0x26824cbc625134d 0x18a444449a1895a 0x269e25d89ba9113 0x642416c6231059)) (q (w 0xf4c266419180e2 0x18c631880009377 0x512000c6330001 0x193c0a246338c9a) (w 0x193e32881448c9b 0x512328c6530289 0x19d413441458caa 0xc3634d830c84d3)))))) (q (q (q (q (q (w 0x1862329c7170c31 0x1c2432446198e26 0x9a638482688c93 0x1b1a325c6c30c95) (w 0x1c1432c46558e0a 0x1976382865c8cb3 0xc32326c7070c99 0x1bec327430d8e0e)) (q (w 0x19d637d869c8c9f 0x190a328c6e30ca1 0x1af431846438d7a 0x1a6e35e869e8c63) (w 0x20ca000c6890001 0x15fc4ad46898316 0x1a7e2bb89d28d3b 0x265a35ec60b1015))) (q (q (w 0x16542fd46c3897a 0x51c29b85a68d8f 0x24f4371c56f03ce 0x6e00d81748df7) (w 0xc1a382c01f0529 0x1ad4387470785d6 0x1c4e1aa899c8e13 0x200a38bc3950b49)) (q (w 0x259228cc5190a36 0x77417a480b800a 0xb7c0ee81c29067 0x1c056895b85c6) (w 0x2676320868a932f 0x27da4e9c97d0611 0x10a44c44a1793ba 0x171c21585cc9313)))) (q (q (q (w 0x17406881189433 0x28762ba861c9437 0xed450fc04906e5 0x140c30e4a218776) (w 0x79c2b74a238876 0x1642512c59f0b4e 0x17644f54a278442 0x28ae00086c89453)) (q (w 0x12bc1f4813f09b5 0x28be02381c2945b 0x1872518c99d0615 0x1fac2f94a338b02) (w 0x83c2898a358616 0x172251bc5a50b3e 0x3da51cc23b07fe 0x94c1474a3b800a))) (q (q (w 0x28fe29389a2947b 0x2042520c23b1019 0xe1c24748118c0e 0x291620984449487) (w 0xd4a523c32d0889 0x15dc30e43538806 0x29260f085708807 0x22525c5510ab6)) (q (w 0x49c1854a4d803e 0x19343698520949f 0x1b4e02480088a43 0x10fa528c0650235) (w 0x1741de4a53880a 0x295e09b811a94ab 0x136252cc0ef1149 0x16544f64a5b88b2))))) (q (q (q (q (w 0x27b61b28a4a8b2b 0x164a525c3ff087d 0x202a31dc30b0c76 0x297620b880b815e) (w 0x43c08580a5016d 0x297e0108444814b 0xc5c530c3ff0875 0x53c285447b88f6)) (q (w 0xf143854a638a26 0x299e31786e094cb 0x1f7a534c12b060d 0xc8c2214a6b88f6) (w 0x15d4294850894db 0xffc23e4a6f8646 0x29ce306861c94e3 0x110a53ac3230a11))) (q (q (w 0x15ec3f84a77865a 0x29e627385508fe3 0x99e2f982670ba9 0x29ee21884070b89) (w 0xe82133c2670bd9 0x128253ec37f06f6 0x1542250c6750d76 0x2233ac56706be)) (q (w 0xe144fc46bb8822 0x27e628a858d0b26 0x14fa53fc3170885 0x1b52540c38506f6) (w 0x216c2634a838c5e 0x2a1e0b88294950b 0x1252544c0f1022d 0x332545c0f506d6)))) (q (q (q (w 0xd0428540a7814e 0x25e44d94a8d8a22 0x2a3e41a828e92f3 0x139c53c83891409) (w 0xb84136825894f3 0xc52549c2e31523 0x20bc1714a95864a 0x2a6607282e0952f)) (q (w 0xa3a54dc68b0615 0x25b426d4a9d8156 0x2a860578996953f 0x289252dca5b153d) (w 0x2a8e18785750a52 0x164a552c3ff0b61 0xa32553c3c90442 0x12a418a4aa984a2))) (q (q (w 0x182c4ea44a98956 0x156c1ca8a489557 0x197c0d54a498aa2 0x182c50041ab8c9e) (w 0x197e02e81188c9f 0x142c284802302e5 0xa4c135825a955b 0x2ac60b88aaf852a)) (q (w 0x110a51fc575147d 0x284a559c32308ca 0x284e08e844300ba 0x19d255ac5670aa1) (w 0x14c418a46758c16 0x119422d8314956f 0x2aee29685089573 0x254253ac52d14e9)))))))) (q (q (q (q (q (q (q (w 0x149c4f58abd886a 0x10bc1c787e2957f 0xc4429889508fc7 0x2b0e4a7843e9583) (w 0x532562c5670b3d 0x14041494ac7831a 0x962564c6030886 0x2b2e16e82e10156)) (q (w 0x2542566c57b09d5 0x16b2567c311068e 0xa52568c7110de6 0x14bc4ec4ad3849e) (w 0x2b560ed823293b3 0x2b5e1c3838913b9 0x2b6629a81490bbd 0xa4a1a9c40106a5))) (q (q (w 0x2b12200c5f909fa 0x27bc2e344fd92da 0x15ac11785a893df 0x2b6e1a28aa2958b) (w 0x132256ec5870c39 0x218c5354adf8d82 0xe3c18a4a6b8d4a 0x2b8e12882de95c3)) (q (w 0x2b962ed824d0b91 0xa3a573c8170b25 0x15ec53a4ae984a2 0x4c408c4aeb89ce) (w 0xc9c2844aed80da 0x1b408c4aef8b02 0x1af621386bc95e3 0x17fa579c1e10381)))) (q (q (q (w 0x193433745dd8bba 0xca422142238446 0x2bd62c5830a8cdf 0x17ea57bc42b0629) (w 0x9e416f4af9868e 0x2bee193844284f3 0x1af257ec0470771 0xd7455a46bd885e)) (q (w 0xc343514ab58afa 0x86c10f862e861b 0x2bfe12e82428d47 0x13ca580c1750525) (w 0x7c0b94b03862e 0x2c1e1c4886a960b 0x10fa584c3690771 0x18e44b94b0b8826))) (q (q (w 0xe2c2cf463984a2 0x15dc29386d9161b 0xd741da4b0f87ae 0x23fe1eb88fe9623) (w 0xc541ee85311449 0x6342d34b138aee 0x1b6450f83ba962b 0xc745104a1f864e)) (q (w 0x1b8e1c586e2962f 0x24f2586cb0d1449 0xe244a746e38dc6 0x1bde34d86f6929f) (w 0x16362c686c10995 0x2c6622283b10921 0x23661eb83dd11b1 0x151243dc24110f5))))) (q (q (q (q (w 0x5c44f44b1b834e 0x5c4195850e93d3 0x2c7e2138416963b 0x203a590c0ad1369) (w 0x180a591c5090692 0x2aea592c52f0572 0x5ca55dc581063e 0xe2c1da4b27830a)) (q (w 0x132c57a85f29653 0x190442c86ff0d16 0x164a57ac7150e22 0xf4c25a86c18d82) (w 0x2cb641782de9657 0xb3a597c94109b9 0xc7421d463d8c7a 0x10d418a4b31881e))) (q (q (w 0x2cd631f82ce9667 0x2cde18a83950b3d 0x251a59cc5270a11 0x10c42ef4b3b87aa) (w 0x2cfe036811a967b 0x6b25a0c0d508f9 0xb820d6c6330cba 0x292c23e465d8372)) (q (w 0xe0c21182649497 0x3f407d817f03aa 0x756231844281f7 0x104422283b1092d) (w 0xe0e155878084cb 0xef21d8c4e70ab5 0x108e4a183290912 0xca422184271029)))) (q (q (q (w 0x6fc1714b439286 0x8441098632968b 0x12bc2568314968f 0x28725a5c4d71693) (w 0xa8c1834b4d8c12 0x9b417142a385ce 0xf1c38f4b4f85c2 0x7c0fe8b2696a3)) (q (w 0x19e033820a964f 0x8225a9c22d0411 0x139c53d4b558b36 0x2d66113820896af) (w 0x2d6e4db81770419 0x1c02051c0a30485 0x23cc1064243885e 0x183c47a47018416))) (q (q (w 0x1254056848e91e7 0x11ac27e894691eb 0x2d762b3894089fb 0x37c5afc1330231) (w 0x2d8e03e83ba96c3 0xdba5b2c38706e5 0x2d9e2ad85530716 0xe923f2c7e509e9)) (q (w 0x1bdc1334b69914e 0x95612a82de84cf 0x1bde10b85151469 0x171a51ac18b02ed) (w 0x110a126c24d0bb6 0x2db608d8b6b8042 0x2dbe17080ab05b9 0x1d84427806b16a1)))))) (q (q (q (q (q (w 0x2d460228008909f 0xa7444184690e81 0x31c0c9803696e3 0xca403483b6806f) (w 0x2dce30385cc8327 0x17ea5bac63709e9 0x2b644ac4abd957a 0xf741da4ad992a2)) (q (w 0x2de62e7860096ef 0x231a5bdc27104b1 0x18725bec147044e 0x19b40fa448b8916) (w 0x15dc243861c96ff 0x10bc30584929703 0xbd25c1c31506e2 0x2e1e0f18b8584da))) (q (q (w 0x250c5c4cb1f0885 0x10a45704b8b8652 0x95a570c497092a 0x2e362e685c504e2) (w 0x20625c7c2b5051d 0x2d941dd48198826 0x834025870096cb 0xeec40984429723)) (q (w 0xca44a1895d1027 0x2e5607780089727 0x10fc5cbc33f065d 0x2e6e2088b99888a) (w 0x17325cec40f0b99 0x2e7e20785c504e2 0x103c5cf82570b99 0x2e8e52c88e49743)))) (q (q (q (w 0x2e9624b89911705 0x50a5d3c16d0525 0x22d43ca4ba98952 0x2eb649c80089757) (w 0x25725d7c89d11f9 0x2419489430912 0x23f45d780ef01d6 0x161403e8b92975f)) (q (w 0x2ebe5d788789727 0xee4193804f16b5 0x21ba5d8c5850776 0x239408d81171642) (w 0x14440c581729767 0x28ac2724bb58a12 0x684007809d0482 0xa1c14184f90346))) (q (q (w 0x19dc36581f303ee 0x184c185868b0fe6 0x21ba007c1570c2e 0x11a408d843f015a) (w 0xa7c39f87b1022e 0x21b408d41a1853a 0x4b459f872490db 0x1e9c47281a110da)) (q (w 0x25920d0cbb3123a 0x21bc03c886d8156 0x23945d7811b022e 0x1a041674a2b9766) (w 0x28ac0d087768d03 0x28ae437811a8343 0x53c0ab82950ef1 0x215434587f303ee))))) (q (q (q (q (w 0x1d5410a812305d6 0x246c06d80ab0e4e 0x46c08b805d00da 0x184c5d9891d1456) (w 0x12ec3b488e50c2e 0x21520d0cbaf0342 0x1de2472c2eb0246 0x109c221491b96e2)) (q (w 0x1fb2515c3291286 0x49c0074b71824e 0x2962007c29d042a 0x2ece0d0811711de) (w 0x8ec120829511f5 0x1e84345867f059a 0x111410a840f11ca 0x7c01082eb0e4e))) (q (q (w 0x2e8c3c4875500ca 0x184c06880f101c2 0x45c5d787690c2e 0x1e860d08bb30236) (w 0x15422b8c3950ae1 0x144247dc55b15e6 0xcf45704af3864e 0x4625d1c3bd0772)) (q (w 0xc8c18a4bb381de 0x2ee61938bb4976f 0x245a5ddc0730011 0x12f43d281a11146) (w 0x2e820d0c11b0f42 0x96c14747a18c0e 0x2abc0ba8149030e 0x2ef652c88789743)))) (q (q (q (w 0x7ca5dfcb890889 0x5444734bc1842e 0xf6418a415182b2 0xa3c062814302b3) (w 0x1f2a1ecc83b0342 0xb340d1877d0482 0x2154345867f059e 0xb323e5c8b5042e)) (q (w 0xf64345823b0cfe 0x184c45a87cb10aa 0x8640d0811f0c2e 0x20ec2be81590e66) (w 0x108c2078489076e 0x110c4a1887901c2 0x3445de8a2b0652 0xf6610c872082b3))) (q (q (w 0x21e407881590f29 0x15dc3ea8baf0ee2 0x5665de88790846 0xc6a211c57d14e5) (w 0x23c42d8430d861a 0x16c633681f28637 0x1f2e39384bb0e49 0x1d9e3b484bb0ecd)) (q (w 0x28523b4c2410505 0x12ec3bb4a15842e 0x2ebc3b34bbd8ef2 0x1b3440989b48ecf) (w 0x10e440a4813864e 0x12ec3d64bc3884e 0x12ec3d74bc58f72 0xa7414347af8f76))))))) (q (q (q (q (q (q (w 0x2f26193850e978f 0x4725e5c1570ee1 0xd04221415982b2 0x56447e4bcd8692) (w 0x2f3e2b988fa82b3 0x2e5a5e8c50309d1 0x2e5e222843f0042 0x2f4e5d0801f155d)) (q (w 0x144253fc44714fd 0xb825eac01f0042 0xc8c5d24bd78c1e 0x7da5ecc445087e) (w 0x24640ab82410de2 0x25944cb84e1177a 0x104c05782190f5e 0x21bc3e5891f123a))) (q (q (w 0x2ebc30b8767178a 0x15dc03c806d00ba 0xecc22283ff0b02 0x22378c15911fa) (w 0x18742be86f104ca 0x1e403981a10222 0x23f2378c15911fa 0x1f42437c159122e)) (q (w 0x1cbc4d184cd07a6 0x13dc27085130f76 0x19ac31b885909f2 0x184c0d189010cce) (w 0x1b402e81a1023e 0x126430d815911fa 0x133630387cf02ae 0x83c10c85a50f1d)))) (q (q (q (w 0x13e4368866d03ee 0x1e4418a84e1072a 0x55c266878d11d6 0xe740ac805d0c2e) (w 0x181c307861b11fa 0x10bc3e38baf0ee2 0xc7418b81111632 0x111c47e8445075e)) (q (w 0x5644378411087e 0x2ea2266c7830342 0xc742668293018a 0x104458c8445087e) (w 0x23f403681a10222 0x1336378886f02b2 0x10fa333c475087d 0x1cbe20486d1885e))) (q (q (w 0x21be187883b162d 0x1692266c4cd10f1 0x8645e283d71652 0x24063b3861b041e) (w 0x24045e288cb0629 0x1d9c30d820f0432 0x109c47e806d0f96 0x1d9e0ac8443088a)) (q (w 0x1bc4266860b10f1 0x90446b8592899b 0xf5c48c8bbd178a 0xa543b387af077e) (w 0x2bc2088b110c1a 0x144c5e6831509da 0x109c2df84df0012 0x1444287844307fe))))) (q (q (q (q (w 0x186c2668327136a 0x1e403986130de2 0x23aa266c15911fa 0xc2445a87891376) (w 0x19ac3f988590d16 0x12641ce86170c26 0x1f543b6843f088e 0x1cbc460831d0952)) (q (w 0x186c22281851632 0x10444da81750316 0x2443c82650c1e 0x44403c8073099a) (w 0x47c0ac88fd00da 0x1dc2254cbaf0342 0x1db425486f183ee 0x1cbc0c581851182))) (q (q (w 0x26d458c844502ea 0x21e413284110c36 0x1e4266814f0012 0x44447e807300da) (w 0x2ebc30b815900ba 0x13a42e341598342 0x9960ab87b48343 0xc862bb83211221)) (q (w 0xf7451283410775 0x149c28543dd8aee 0x13361df89ac8953 0x1d9e26e84ad10ed) (w 0x156a3d7c14f1291 0x5623e5c5530716 0xf14391487988c2 0x235e314859307a6)))) (q (q (q (w 0x2852480c3c90b25 0x11a43bc874112ce 0x1a2c37288d708c2 0x1f5438e81f50fe6) (w 0x474032805d0a26 0x1fd43b88117023e 0xb4c3fc861d0afa 0x52412b819b0376)) (q (w 0x171405783490a6a 0xf142c649118b8e 0x1e943ea87bf0c4a 0x42608482f48b1b) (w 0x1632334c1570cd1 0xe541cc8109023e 0x9943bc43998aba 0x24661e4872684cb))) (q (q (w 0x1a9446683a511ae 0x189c184868b0d22 0xb943d287d50e3a 0x247602e80650fea) (w 0x18941e28b690995 0x47c48e8024923f 0xe341b181090012 0xe642ac83510712)) (q (w 0x11a421c88fd016e 0x144c22382e108c2 0x95c0cb814713e6 0x171c05785350292) (w 0xc543e5857d0afe 0x4262e28a7b0692 0x15641a8891f0f7d 0x1e943ea858d0aba)))))) (q (q (q (q (q (w 0xd8e47e844700ba 0x941c6c0ed0011 0x95c230843906c6 0x171c2e280af0292) (w 0x27cc28987cb0afa 0x244429a8109032e 0x95e53d8349062a 0x19b40fb81570f8d)) (q (w 0x24642c943638dda 0xd8c3c1439991ae 0x235c1cc879886c7 0x1cb409687b88733) (w 0x1db44b383630732 0x2402e87f500ca 0x2bc230811b008a 0x47c3b885c70b8a))) (q (q (w 0x4242be851304ae 0xc5448887cb0afe 0x1252084ca7b0692 0x1dc212bc35f094a) (w 0x17121b1c7f510ea 0x23b408d4399881e 0x47c39f8129022e 0x1d7c06f81168253)) (q (w 0x132c08f8129093e 0x4a631283c5098a 0xbf4388458d8faa 0x16343cf87650c4a) (w 0x19ec33c88590f7e 0xc2a1b1c44706c6 0x1a543fa82170256 0x1ce431281290d8a)))) (q (q (q (w 0x1dd43bf87610ef2 0x28522c6c83f052e 0x4a436286950256 0x1f0c3a182fd0c4a) (w 0xd8c3cd87b50ed6 0x18744e4857f0b1a 0x21e41cc846108d2 0x4242fe8297107e)) (q (w 0x171c2e280af0476 0x52c0e04109888e 0x28044f381088253 0x15cc2b485528213) (w 0x163631387d486c7 0x135c26e80ff096d 0x15ec5e689588cf7 0x53441f81b706c6))) (q (q (w 0x2bc4c785ff04d6 0x4242fd85c70b8a 0xf141d241098c3a 0x1dae48a865286c7) (w 0x185424f880908fd 0x18c433047cb8c2e 0x183c17141a98352 0x1dc08d466181e2)) (q (w 0x81c0228a4c9013 0x182412c48758412 0x105a43cc2e105b6 0x21d246bc4850852) (w 0xa52476c579044e 0x15e45be48fd82d6 0x171c50c88349223 0x24662bc8206922b))))) (q (q (q (q (w 0x16842d383910add 0x247e074811c923b 0x1f2e1aa83c70f95 0x1c44b3c0770011) (w 0x26b6062811a932f 0x31421f49bb887e 0xf1c1aa89fe949b 0x45a4ffc6170c2a)) (q (w 0x81a58bc2950156 0x2942594c18d030e 0x127c56f4b69826a 0x1744ff889696fb) (w 0x264403e83709753 0x293408b4baf892e 0x8340d98700949b 0xa540578a4c977b))) (q (q (w 0x47457d807e949b 0x31409a8007000a 0x141588175022e 0x7fc48f4bc5949a) (w 0x127c4ff4bdb85c6 0x1ecc3af87a50f9e 0x17403e87330f7e 0x47408f812f026a)) (q (w 0x2f6c306860f022e 0xbdc3ca49ff9316 0xa2c5e289ff17b7 0x265c08e49ff949a) (w 0x12524ffc9ff149b 0xbec3b84bc58c1e 0x29ca4ffc9ff17bb 0x2ea43be8bdf8afe)))) (q (q (q (w 0x1fd417b8773093e 0xd444864ba985f2 0x183c02e8617074a 0x12642088492921b) (w 0x243435286bf0992 0x214c5d487770c1e 0x225c427874d0e3e 0x47c097813500ee)) (q (w 0x185c30a8117023a 0x27fc3b987f505f6 0x1de2427c2f705f2 0xbe44ff884f0d62) (w 0x6340c38204909f 0x27fe17c8782921b 0x1afc26483c70f49 0x2ea630b861510c6))) (q (q (w 0x2f861e383d30f3d 0x1ccc30b8ba91495 0x2ea624f875e9497 0x3c43df87b31496) (w 0x4dc062879501a2 0x894404811f025e 0x5ac10682050b0a 0x292e4ff884f05ee)) (q (w 0x1c843a787cb0f0d 0x3bc3e5c78d0f0a 0x1f2a5f1c0d101da 0x2406880e901d6) (w 0x22443c447cb97c6 0x4d409b87cb17c7 0x161408d811f025e 0x2b7c2c947cb8afe))))))))) (q (q (q (q (q (q (q (q (w 0x14541e9812d093e 0x1e2c390874f0f0e 0x36c07587930f1e 0xbdc30b861501d2) (w 0x1d3c5be878695bf 0x4b406e80ef0b26 0x1c84004851507a6 0x18543c9878f0f16)) (q (w 0xe3456f82f70c2e 0x5b452b8be315be 0x8341078227044a 0xbdc52587cb0412) (w 0xe364ff82b5109e 0x1f44ff816d172d 0x27fc05580ad052a 0x1c4004884f071a))) (q (q (w 0x5345ee838d00ee 0xe364ff82b1055a 0x7c3e5c9ad0885 0xb4c00482950046) (w 0x3da4d6c04b01d2 0x4bc4dd8a4b881e 0x23f4404807704b6 0x26ea56fc2ad000a)) (q (w 0x2ac056829503fe 0x26b44158adf0012 0x213c4ff838d0096 0x50c23082c0871b) (w 0x2e5c0b6807e909f 0x186c34c85c6935b 0x1d74229873495bf 0x1ec4229873e96fb)))) (q (q (q (w 0x276c5e685fa97c7 0xcbc5e6895097cb 0xb04427844317cf 0x2fae5e6853697d3) (w 0x185c30a83c71151 0x2fb62ba88ca9153 0x110c0128465006d 0x10fc2fb85c4806f)) (q (w 0x160c2c28b9897df 0x1e2424f874e97e3 0x111c18b88a897e7 0xe92454c43f088a) (w 0xd541d04bf58d4a 0x136c1c9810e97ef 0x104c5cc4bf9895e 0x2ff64cb811a97f7))) (q (q (w 0x2e225ffcbdb1002 0x532600c8070046 0x278420b4c03844a 0x213c01b843f064a) (w 0x160c2bc82c11806 0xb4c4868205041a 0x5ac4b9829504d6 0x3c406f89ff0012)) (q (w 0xe344cb811d01da 0x5324cbcbff17b6 0x104c1398be905e2 0x7fc4d682db0812) (w 0x93c14a818702da 0x10fa4f0c007000a 0x26441b840bb8176 0xbe438f4be9892e))))) (q (q (q (q (w 0x47403e806b13c2 0xe345ff899701d2 0x1dc08e4c0397b6 0x10445d78938980b) (w 0x3c43078c050012 0x18725d7c1bb0372 0x2ea603c11d0406 0x241c68c0705aa)) (q (w 0x2ee5ed81b9180a 0x27fa16ac2f90ef9 0x2bc08e81ff052a 0x6e460280090176) (w 0x1aac1d040bb97b6 0x1dfc24083c90d6e 0x15e41ff831706aa 0x187421f84430eea))) (q (q (w 0xb543bb84611726 0x300c1c68617057a 0xbe45ed8baf0376 0xe340a1889111fa) (w 0xb640688c030102 0x2ee5ed80bb05a6 0x7fc0048ad313fd 0x2ec06f8c05023a)) (q (w 0x214a05dcbdb0372 0x46c0f7807705f2 0x259c08d42d59002 0x2f6c0dc80bb1002) (w 0x15fc3068b668177 0x214e17c87768743 0x17444b88a91135 0x144d68ad2912f)))) (q (q (q (w 0xaf423088969153 0x300c040843f1152 0x1f45ff8895023e 0x265c5ed80e9023a) (w 0x278415d42bd871a 0xb6c30d82731652 0x1f415e80af05c6 0x2ffc4cb80e9023a)) (q (w 0xe3460180810176 0x17e457740bb97b6 0x102418a42bd95f6 0x2ee05d8bdc912f) (w 0x532454c06113f9 0xb5c30e49678566 0x27860788bd6932f 0x5324fec0210011))) (q (q (w 0x15ec2874b6791be 0x2f5e010811c975f 0x9525ffc07f0239 0x2ea43d942558c12) (w 0x174c28c87c69807 0x2efe3048bbe9813 0x302e2b9857509d1 0x303626c8975096d)) (q (w 0x832607c4e10ef5 0x2216cc61d05b2 0xb543fa4c119002 0xe860dd83a085ab) (w 0x304e1878311096d 0x25ea60acc030f7d 0xfbc18a497b9826 0x89c0a64c1787d2)))))) (q (q (q (q (q (w 0x15fc5ac4c198456 0x155430284ea9837 0xd244f94c1d8aae 0x180a60fc5fd0bfe) (w 0x177c218831113e6 0x340134c21983e 0x190c0a240278676 0x20c04281cf004e)) (q (w 0xfe418783fa804f 0xfe618983f4839f 0x7121fdc3c50991 0x2ca4321c20b008e) (w 0x2ca60c68187028e 0x532611c5150b1d 0x2a8a118c22f0462 0x1682551c31112da))) (q (q (w 0x14da612c5270aea 0x309e2d285a90aea 0x56431482f90d2d 0x25b426b4c298982) (w 0x30b62bc861c9857 0xcba617c35508fd 0x30c620b8443000a 0x17e40ca83490a71)) (q (w 0x30d60d185409867 0xd261a4833f0fe1 0x14a62b385290629 0x1efa2e6c4130b99) (w 0xa7451847f18c52 0x186261bc12b0c52 0x2cca402c4e1100a 0x13744ba84d9068e)))) (q (q (q (w 0x16f4057825a9667 0xc4c1fb4c3984e2 0x254426b8c3b8622 0xd543e74c3d957a) (w 0x310661c843e987f 0x22ca621c2710519 0x11c10348b38b06 0x2ec603a8bb0988b)) (q (w 0x217a622cc450415 0x422623c30f1356 0x224408e41098c0a 0xf7618783dc9893) (w 0x210a625c5331239 0x12944a04c4d894e 0x235e05688d6989f 0x226233ac5730ce9))) (q (q (w 0x18145ab48998afe 0x28362ba8a0c96af 0x2e7212bc60b04ad 0x182c4f84b9d8c0e) (w 0x2a2e3068a8a93e3 0x2c421f5c3eb1589 0x18241264ac58afa 0x2c460d98c1a849b)) (q (w 0xa8a579c58115e5 0x18941fd42a385ee 0x29a63148a6887f7 0x2ac24f6c60b13d9) (w 0x15cc27e4ab1800a 0x2d6e2c28b5a89fb 0x28525d8c0031761 0x16045dc4a1585f2))))) (q (q (q (q (w 0x306e0a38c4a9773 0x29923fbc61f0fed 0x181453c4a658c4a 0x198e17d866294f3) (w 0x213a61bc2f9186d 0x1744604484f818a 0x1bde17d86f69813 0x26b234bc6290d2d)) (q (w 0x26d45ec49ad803e 0x28de3118a3697b3 0x2e7a4d7c623135d 0x11944954b9f8c0e) (w 0xd8e25e83629897 0xfea5dfc60f177d 0x15f44f643fb897a 0x287e2c08a1e93db))) (q (q (w 0x2852409c5811025 0x12f45324a158c4e 0x1c4e25f871294cb 0x1bda53cc57b14f1) (w 0x2e0c1b746f78c4e 0x27e630f89f89707 0x171a628c2eb116d 0x2aba50cca190bc2)) (q (w 0x138427a4c5382d6 0x28ee0018a3a98ab 0x315e2b0855f1005 0x28d601185011469) (w 0x1cca62cc859098d 0x1d4262dc7a5078e 0x15ba62ec71b078e 0x2ec1474c5f861e)))) (q (q (q (w 0x318e1c3836e98c3 0x2e62136c26d051d 0x2ec1478009015e 0x319e197844298cb) (w 0xa5262fcc5f0a6d 0x12c43a4c6984a6 0x142c546853898d7 0x1f1c28a87da951b)) (q (w 0x31be54e811698db 0x1c4638c0dd0231 0x31d6303861c98e7 0xc4c21483f709ad) (w 0x196c0ae4c778622 0x148e541852282bb 0xc8232dc5270bf9 0x5ac004432180f2))) (q (q (w 0xf243cc4a838526 0x1ac4184c798e4e 0x17f4138828e98f7 0x2a0c54e889c98fb) (w 0x32061aa854498ff 0xd2641c1b31231 0x1bc049434d869a 0x321e2b98a72990b)) (q (w 0x245216ec60905b9 0x12bc4a0491584a2 0x322e226830c9913 0x53240ec81d0109) (w 0x10ac2ef4c8d848e 0x32462bf861c991f 0xdca649c35b1281 0x10d456c4c9595ae))))))) (q (q (q (q (q (q (w 0x32662238934992f 0x32325a9c57916a5 0x326e17182e105e2 0x2b362ab8acd0ab1) (w 0xa3a16ec25105b9 0x1a8264ec167191a 0x18344ea4c9f8d46 0x111419f886a9943)) (q (w 0x7c149486b887e 0xd1c1a286029947 0x317e62f891c868f 0xa3c14981691919) (w 0x17f459e8602994b 0x2ce630d8b38994f 0x259a654c2410509 0x10ac21f4967855e))) (q (q (w 0x2cf659e85df1957 0x9e630482790dd5 0x1dd2340c68103e9 0x1e9a656c79b02ae) (w 0x2ab2657c79906aa 0x1ff2556c5270aea 0x18843ff4cb18c42 0x1da617b87689967)) (q (w 0x21860fa88610749 0x194a65ac05d0239 0x15d428545b18b62 0x264443584928a17) (w 0xd143ee4cb7881e 0x181c65b4cb9867a 0x273e17b89ce9977 0x20d265ec1b705b9)))) (q (q (q (w 0x66c0f944318862 0x330610b8308997f 0x17fc599cb330c05 0x331609b8cc388e6) (w 0x20a43be81570f81 0x16341824cc783ee 0x189c31187d29993 0x333614f8a309997)) (q (w 0x212a667c2510b91 0x52c4a5484b826e 0x18f631e847e9297 0x270a534c2ab14d1) (w 0x440b049c3889e 0x57a008c1f303ea 0x4cc08b40138026 0x420b0c0df02bf))) (q (q (w 0x462008c6330cb2 0xe1436e4cd180d6 0x334e03a82088dbb 0x335603d816b0415) (w 0x274266bc0dd12dd 0x7c4b94cd986ca 0x337623985fe99b7 0x155a59acb350ca5)) (q (w 0x305a66fc56706ba 0x338626e84d9095a 0x13724d5ca2d1356 0x29c2671c3e1026e) (w 0xbdc3204a718d6a 0x339e24f8b4099cb 0x18ca20ec41d0bad 0x173c55245d78cb2))))) (q (q (q (q (w 0x2a7c23584d88cb3 0x43e219810e954b 0x136426d846d182d 0xbdc24f87fc8867) (w 0x13e4199852499d3 0xe5418a433389ea 0x3372292c5a51196 0x18141d84b339666)) (q (w 0x337622784c48763 0x1dae17b81a30ed5 0x136c26e84af128d 0x16bc20e85b299d7) (w 0x195437c84e3083b 0x7ca676c6330c5e 0xfc426d419d833a 0x10bc2924cef8272))) (q (q (w 0x2ebc276850c8a4b 0x241c0258ba299e3 0x79c2ab4cf38ab6 0x15ac55b4cf583b6) (w 0xb2a2b5c5a50b4e 0x28457f4ab78346 0x2bfe17b82cf0596 0x9c660f82711841)) (q (w 0x2462610c4e10b65 0xa4267bcc45038a 0x10842ea4cf9829e 0x15922eac5ef0be6) (w 0xdf42b245ef94ce 0x1596370856486fb 0x1362533c1630525 0x5042194947928e)))) (q (q (q (w 0x1a060d186808867 0x242217ac1e305e9 0x6e454c4cfb842a 0x33f60ef810c9533) (w 0x20ce16f883305c5 0xc2a67fc20b0ee1 0x340e14d8d01843a 0x422682c075136d)) (q (w 0x3092084c5bd0b86 0x1cb2683c1eb03c6 0x2f865f08723078a 0x1e5a684c20f116d) (w 0xa7438c4d0b878e 0x8941044d0d8e3e 0x1ce2688c1af1a1f 0x1cda1c1c8f70706))) (q (q (w 0x58c105473785f6 0x85c45b4d138452 0x85402f86629a2b 0x1cc414f871e9a2f) (w 0x346e1c783f49a33 0x208268ec99d057d 0x1d4268fc3fb10b6 0xa4a690c79701aa)) (q (w 0xc2c0a78d23852e 0x149c3014d2583ee 0x1ad41bc847e9a4f 0xde624e870f0ffa) (w 0x7b2335cc590cd5 0x23e43e641ed85ca 0x3166001832e91f3 0xa3a694c2eb0e35)))))) (q (q (q (q (q (w 0x34b61568d2b8496 0x34be31182171999 0x273a68ac6271a29 0x4b438d4d318482) (w 0x5c40044d33824a 0xf0c66e4d3589d2 0x11fc1a9847c99bb 0xadc2ed85fe86a7)) (q (w 0x10bc21b80c888ff 0xbc4177814c9a6f 0x1dd414f87a29a73 0x228617d88a09a77) (w 0xade15b82b90299 0x314215cc1250ea1 0x6a69ec629024a 0x364318401b8312))) (q (q (w 0x111c53040d781ae 0x29860ed814c81b3 0x34fe3c981a30f99 0x35063c288290f39) (w 0x350e3c781a30f91 0x1e3a053c0a7051d 0x53c0cc43d987b2 0x35161b580088333)) (q (w 0x351e39e84530f45 0x1e4a6a4c3c50ffd 0x114c3ed4d4b88a6 0x352c39d4d4d8e96) (w 0x353462d84ca9a97 0x1e5c02f87249a9f 0x354410c81f69aa3 0x2da6a9c7ad0e4a)))) (q (q (q (w 0x41e083810b086e 0x99a085c58118e9 0x8c5cc4267884a 0x27da6aac293088a) (w 0x119429a4a7b94f6 0x30e42fe4d578bfa 0x356e59184429ab3 0x12426aec31308e9)) (q (w 0xc9c6ad43ab8756 0x1e540d187ce9ab7 0x2abc0118ba09abf 0x10fc2218d619016) (w 0x237632088dc9ac7 0x10fc222833f08e9 0xdce1b989329acb 0x20526b3c51511b9))) (q (q (w 0x1e1a6b4c3270b02 0x14ac48e478797e6 0x309c1c58a2097e7 0x35ae19385770db2) (w 0x1bf41e583cf04cd 0x190465989990fee 0x205c48042678a2a 0x8c0ba48178432)) (q (w 0x2b9e28a8ae69203 0x3da564c4691591 0x316c3ff4d6d8006 0x35c665180089adf) (w 0xa4a5d9c0611765 0x46a6b9c00902e2 0x1cc4094d759152 0x181c0778cb69aef))))) (q (q (q (q (w 0x35e62e1850c996f 0x11403f8b210011 0x35ee2078a5e9643 0x46a6bec04900fd) (w 0x35d2590c1171642 0x17c3d14d7f91b6 0x65c1a64d818e62 0xd363038398832f)) (q (w 0x27021ccc609199d 0x15ec1d849c18aea 0xb3617b82cc8763 0xb2a167c2f7059d) (w 0xbdc41442cb85ee 0x1bae30486ea9053 0x2b92422c5831089 0x12fc5fb4ae58c12))) (q (q (w 0x2a9e3138aa697ef 0x339a667c57d19bd 0x4c466b44bb8976 0x31f61578c7c99af) (w 0x208213cc24704f1 0x12f44e148218c4e 0x308e30f8c229387 0xafa340c2f70d01)) (q (w 0xbe468142bf85f6 0x33763108cdc99bf 0x9b248ac6091229 0x109c63b426d84e6) (w 0x18f617b863c98ef 0x26aa664c2f71991 0xbec67d49ab8276 0x19a617e866899cf)))) (q (q (q (w 0x2b2267dc2fd1a5d 0xbdc1684ac9856a 0x331e17b8cc685a3 0x3332595c6251655) (w 0x18a468f4ccd85f2 0x2cd617b8b349a07 0x2412628c2f718a1 0x16145b149058afa)) (q (w 0x32a617b8ca896c7 0x270a410c2fb1041 0x12f466e49c38c42 0x30be25f8c2e897b) (w 0x2b3a55bc2f7156d 0x188c6734acf868a 0x33363118ccc99bb 0xd4a673c2fb1a05))) (q (q (w 0xf1c1d24353897e 0xfe618883f89a07 0x312268fc3d30e65 0x300608880f11802) (w 0x2e2652f80211711 0x70a595c5151655 0x31bc6b841db83b6 0x34be08b811b008a)) (q (w 0x68c6a182190e55 0x350e6378d728433 0xdba6b8ccd70011 0xdbe56685530afa) (w 0x23722a9c0d50ebd 0x43c26c4d8398da 0x11b454f410f895a 0x93c0044d8589b2)))))))) (q (q (q (q (q (q (q (w 0x5b42c18a8c9b0f 0x1c845958788951b 0x2cae17b878f0f16 0x1f52463cc5f118d) (w 0x15fc4e34c5f9b06 0x99e13387c69b07 0x2474463818b19ed 0x1c4624491d8af2)) (q (w 0xa4c541816b19ef 0x362663080bb049e 0xb3a5becb7d0ea9 0xee26c5c2090336) (w 0x7ee2bf8c1d03f6 0x218c1668a391681 0x250421f4a398cfe 0x36362078b4193e2))) (q (q (w 0x3da424c57f1091 0x356a6c7c1171422 0x292c52f4d5b8b02 0x172a525c045000a) (w 0x111428384318862 0x104c58b8b0b04a6 0x46c0228a4b0012 0x19b44144a4b822e)) (q (w 0x30cc6bc82949b23 0x129455183149af3 0x26d2551c60b0946 0xeb426b4d938826) (w 0x190e3218206875b 0xc5c2d987af09f1 0x13e621f844307fe 0x2182059c0b304d1)))) (q (q (q (w 0xfe46b2426986aa 0x347e68f87fe8f5f 0x311227cc4e109f1 0x353462f4c4582c6) (w 0x365e15586f69b2b 0x1d2a0bac18902e9 0x4ac39d41898556 0x2aa410089b09b33)) (q (w 0x1a6456f89151432 0x2862100c60904a2 0x18244bb84e904f2 0x25de076827984a2) (w 0x45a554c5850f49 0x258c58b4adf8262 0x36245ee496398de 0x36560c48d949b37))) (q (q (w 0x36526cec24f12c9 0x28440044d9f9b36 0xee40f388ce9b43 0xda403a8209183a) (w 0x36526d1c57f037a 0x226cacd9f17b6 0x2f741c688c919ee 0x47c5fe4bdd9b2a)) (q (w 0x3b40898d1e97fb 0x367400480ed139a 0x44e3ea8bdd1b2a 0xb6a67bc1351001) (w 0x83c64688b705ca 0x22fc4dc8d051a22 0xefc03187a50b0a 0x6e46598d1f1a92))))) (q (q (q (q (w 0x232414b8c5e917f 0x44c5ee88bf0012 0x47c4008bfc917f 0x44e3ea8113117e) (w 0xaa42c781d91005 0x208413183cb0bd6 0x85c2f5cd15105a 0x1a2c3b8844f0892)) (q (w 0x164a401c6410dca 0x200c261821718da 0x1f5432086e50ee2 0x1f3a401c11317ba) (w 0x13e63e387d909f2 0x1c3c478844717be 0x44c40187110c6e 0x80431c411397ba))) (q (q (w 0x1a6a089c1131366 0xba40a287f70ba2 0x1f1c3ec83cb079e 0x36822e8ccb31a2a) (w 0x1d7c2e8811f11b6 0xa943ea82171a7a 0x1dc43ca8c5f0552 0x17aa2e8c1131056)) (q (w 0x112432086e50d16 0x358a2f5c217089e 0x174608985d1088e 0x22da401c06b1379) (w 0x1a840a286a305d2 0x1f1c3fb84250d36 0xaa415283cb079e 0x1fde62f8cb31332)))) (q (q (q (w 0x22fe1b2860b11e9 0x4943af88db17f9 0x2f6c3ca87f7023e 0x17463ea81130ba2) (w 0x1fde14a80af155d 0x1c4431b88bb0f8d 0x1fdc0a78443062e 0x17445ed8447087e)) (q (w 0x2caa2e8c7d50226 0x200c5fe87210442 0x20ac1c6878f147a 0x99a1c6c4c105ee) (w 0x258c6b84b2b8b56 0x1cca5eec7570e52 0x164c1e287a5167e 0x2cfe28a86410dca))) (q (q (w 0x47c092812d17ba 0xe343b882171656 0x2cae6ca81130ba2 0x47c6b38301167d) (w 0x200c3944301825a 0x2cac133812d0602 0x44c2e8838d0b56 0x2f72133c7d51b2a)) (q (w 0x130c092812d15ce 0x1dc42f58217023e 0xc06089826717b6 0x16143d283c517ed) (w 0x53c14a85c10c3a 0x1c4435686371176 0x1f1c3e787b30e2a 0x110c18b83011b06)))))) (q (q (q (q (q (w 0x111c5ed843f081e 0x1f5408985d104ce 0x99e1288c608227 0x472180c06b0285) (w 0x361c16f438d80c2 0x17462d58ba08987 0x17ae1b2857d11f5 0xcba45dc5850779)) (q (w 0x38c00448fb9076 0x2cae31f8d8a95cf 0xa8c46e82e90a31 0x190434582ab14d2) (w 0x4ec0168090967f 0x119c4958314805b 0x24ae6ce80088277 0x327a089c1130fb5))) (q (q (w 0x273c1e7841b04ba 0x12ec183899906f2 0x127c69e80d519d2 0x1ae4320868b05d6) (w 0x2dca12ec2f70e2a 0xb021bcc253082a 0x2c40b182750186 0x104c51e8b0b052a)) (q (w 0xbec68e40b184a6 0xc442138c668187 0x18e45cb83cf882e 0x1c08e889300e6) (w 0x2bf60278afc8837 0x24aa031c06316a5 0x2dce6c48b538836 0x302418581d3060d)))) (q (q (q (w 0x1fec345849d0fb2 0x1fee320899911ba 0x2674185820f1181 0x10fc22184091183) (w 0x232414b87fb088e 0x24569816317d6 0x44c5a9857916e6 0x15e44d9499d8836)) (q (w 0x106c089899d1256 0x11e459a441b8f66 0x30d42a285ef03b2 0x1f1c15282a909c2) (w 0x357c3ec87fb0f9e 0x1274387890f0f2a 0x1c5d044799332 0x2e625a9c41b133b))) (q (q (w 0x1c343a243cf879e 0x2f761548d0096e7 0x15525a9c89316a5 0xda403a83b916aa) (w 0x2d561e781bd0af2 0x1d2a5f5c2151051 0x2cfe60a8b3f0e1a 0x1e5424e849b0982)) (q (w 0x106c4158bfd9332 0x22d43868d4c986b 0x2dcc3ac4c5f8ed6 0x1c5435c84bb18be) (w 0x25941ff823b0f2a 0x20ac3b8845313be 0x30d43e34b738836 0x2cfa5b9c89316e6))))) (q (q (q (q (w 0x13044cc849b093a 0x12ec386875e967f 0x2cfc6a689df07fe 0x20ac3e387150d72) (w 0x311259fc41b0f2a 0x360c59f4c358456 0x1c625a9cb5316e6 0x2c2a5b9c74517d6)) (q (w 0x28f4129880b0862 0x2ff43e34beb8012 0xc3c1c5893c97fb 0x2ff2510ca21076a) (w 0xaa42f94bfd97b6 0x30262e98c090c5e 0x2ff2622c89d18c9 0x15a42d14bfd8836))) (q (q (w 0xab43c6814d044e 0x352c622883d100a 0xc5c2bc878b0f22 0x168c17b88c08b47) (w 0x53c0b18689052e 0x102405787f7051e 0x2ff422389df0886 0x15e45a9841b0012)) (q (w 0x2220dc113167e 0x2d4c59f841b0162 0x8ac0b182068163 0x15a4488441b8af2) (w 0x2c605887b28b47 0x1f3a261c65d0985 0x8ec3e387d91842 0x12541ff804f05c6)))) (q (q (q (w 0x1c4424c86f30926 0x2c4307892b1332 0x3424104465d9b36 0x104400481b90092) (w 0x266424c8493092a 0x19742bc84c305ca 0x2c430781131b36 0x29a261c113190e)) (q (w 0x10fc149840502ea 0x111c39b80bb0e1a 0x18dc37984f8814f 0x2c405380bb8e22) (w 0x29e2618453088e 0x111c0538d890175 0x29e0898c870986 0x267205dc343065d))) (q (q (w 0x126424986bb014e 0x2c4053882b1332 0x110c2f28b0282eb 0x1f643e784e115a2) (w 0x111c24b83ff0f8e 0x1f3a1a1c7110c6e 0x1f1c3ec8d5f1226 0x243c1a184c386a2)) (q (w 0x351424b43438e1e 0x316a27cc447111a 0x1ff41df874b005a 0x126425c8ba3062a) (w 0x156c24a89070086 0x15cc22984c1179e 0x1014004836b0cea 0x111c446834309f2))))))) (q (q (q (q (q (q (w 0x20ac3b884eb02ea 0xb608980b1014e 0x1244021c80b1741 0x243c26189990932) (w 0x2c4016860b0e1e 0xb6053882b0ee2 0xb4223888d1741 0xa3a016c0a70162)) (q (w 0xaa42f74175815e 0x174c162819f060e 0x2b442d985450a7e 0x124c24a83ff06a2) (w 0x1bcc487849906fe 0x26643ff84e10d16 0x1f3c32087110e1e 0x2f6c3e387d90f2a))) (q (q (w 0xdac35d43438b12 0x266424c8493092a 0xee21a1c34317b6 0x1d435d44c391b2) (w 0x3022261c5790986 0x8b4350891d0392 0x130c3d28c5b0786 0x12441ff8ad1084a)) (q (w 0x1bf43e387cf09c2 0x7261bf84990c82 0x7442f68c090ac9 0x2c3429f85450a26) (w 0xefc1bf81c906a2 0x1ffc27086fd121e 0x1f3c320870f1332 0x182c5ed87c70fb2)))) (q (q (q (w 0xb42bc85890686 0x29e08980b1014e 0x22340e4c8930011 0x2c401680a7088e) (w 0x29e13c8008805b 0x2c401686071305 0x105444f839884f3 0x181c12880a705be)) (q (w 0xd0e2238984814f 0x1264058802d1332 0x9e4053882b04f2 0x20d2053c0b1005a) (w 0x94c51e85c9086a 0x2c420786070392 0xb60168279014e 0x29e01680ed1255))) (q (q (w 0x277a058c4790f65 0x20ac3b880b10086 0x29e0898589014e 0xb444780ed0059) (w 0x2c43088c2c8163 0x2cd2053c113014e 0x2c63ca88b51abe 0x1ffc6b783bf1371)) (q (w 0xb452c80a68393 0x240c5ef892a814f 0x29c08985730c1a 0x267413cc02d09d6) (w 0x29c089800716aa 0x20343fd441589d6 0x105400480ab17b6 0x9e63d9802d04f2))))) (q (q (q (q (w 0x105413c896b13bd 0x240c4524279805a 0x15cc13c84eb0c16 0x29e0168113014e) (w 0x286213ccd0b0e49 0x2b4004804b1362 0x94430489930dd6 0x105627480a7005a)) (q (w 0x34400480dd0161 0x2c601684150ee2 0x29c058800717d5 0x92c63040b189d2) (w 0x34b46a64415829a 0x23b420a81c9029a 0x240258c3500c6 0x29c0588579005a))) (q (q (w 0x10c414740638226 0x2ac0568b0b0163 0x13a4053802d00c6 0xb44fd8112805b) (w 0x4ac38c402d814e 0x27340164063825a 0x72608f8a0e814f 0x29c0e4886d0011)) (q (w 0x26242584415805a 0x46c0358d3288f3 0x47c0e4800901b6 0xb620a802d014e) (w 0xa5c67c40a78fb6 0x1056023811c8393 0x290416644c393c2 0x13e63498685060e)))) (q (q (q (w 0x1463a860f155d 0x118453b455b8c3a 0x184c420456582b2 0x4e452845ed8c2e) (w 0x30ac56c465d82b2 0x1014192868982b2 0x10fc4c28443090a 0x1aee2b2815908c2)) (q (w 0x3dc39bc1330235 0x1400181590f23 0x187436389da8ff7 0x105c16b89dd0856) (w 0x1fec4b9829511ae 0x110c0118021064a 0x159435d8461087e 0x263216bc159000a))) (q (q (w 0x110a192c36515c2 0xb5c2b2c46117ae 0x245457442d782b2 0xd3422c85e08d77) (w 0xb5c0ac8985173e 0x17862c28700869b 0x2a52363c16b00f6 0x250421f8443080a)) (q (w 0x12241db484182b2 0x23bc221811d09aa 0x564194894300f2 0x2abc078811c90db) (w 0x223e002816b00ee 0x201c452c48b0239 0x223c0028aaf17a6 0x21b444785870c6a)))))) (q (q (q (q (q (w 0x1a7a460c4e9069a 0x1a7e0ac89431702 0x156e0b585790ab5 0x23663ca88e30ebd) (w 0x1e94399805f073d 0xe7e3ec87950f9e 0x2abc0a787710f8e 0x1a7c274834d000a)) (q (w 0xd36460855b0cba 0x6541b8838b0b51 0x134426a82c1092a 0x110c4a588d311be) (w 0x4745eb81371946 0xd34078860f022e 0x230434f855b0cba 0x65616b800302b2))) (q (q (w 0x14342ba8c330525 0xcb420784ed0a22 0x6540b88a4714ee 0x103c4f88840832b) (w 0x21dc4e8434d82b2 0x17b21b8c1590afa 0xaac46c45ed916a 0x1a7e2f687930e76)) (q (w 0x7dc460c05f0e65 0x1a2c3f987710f4a 0x1db430b86130616 0x8ec147829711c7) (w 0x53c08d811f0d3e 0x35845578bd303aa 0x27c406880f101c2 0x223c3b6884104ae)))) (q (q (q (w 0x140ac865d10da 0x28040ca834d05ae 0x96a34fc1950c16 0x5240a38291194a) (w 0x70229cc5391866 0x156c6138acd19ea 0x14ac294896d190e 0x117c420835f0a72)) (q (w 0xcb45d7857b080a 0x1a7c0b88a4714ee 0x5640ca860b069a 0x65616b80050006) (w 0x1bfc2798c8b0be5 0xf44345868f0d96 0x88431d87ed079a 0xaac30b86130a2a))) (q (q (w 0x110c2038a94869b 0xd7e0ac8941087e 0x1e408e86bb0ff5 0x4721e6c19505ae) (w 0x1e921e8c1950ff6 0x1e6a294c7b3097e 0x14a229cc7a9097e 0xf3627483cd032a)) (q (w 0xf422adc0051715 0xa5234fc00517a6 0x47408d8c01132e 0x6542ad8587000a) (w 0x145c4469f8d3e 0xb4c486814c8f53 0x2a0c47e894b048e 0x47452b83d10d3e))))) (q (q (q (q (w 0xc0ac83cd0f52 0x1a7e0ca82d7000a 0xdc6189835d06e1 0x12fe3d684bf0f3d) (w 0x25cc1558c990ded 0x46c1e88971023e 0xb5c4b4815914ae 0x2fe438d47fb832a)) (q (w 0xbcc08f81270242 0x252c22380b70dee 0x754221824b12e2 0x8414b8973052a) (w 0x1dc43fd8ca3003e 0x25a4189800502b2 0xdc425f865d05ae 0xf420eac19506be))) (q (q (w 0x7540b5807712e6 0x6541af83710a72 0xc4c20b41d58d3e 0x111c2ae843f06de) (w 0x1bfc466890b1846 0xb4c185868f0d22 0xa4c14a876d052e 0x300408f860d0742)) (q (w 0x47408d865d07a2 0x1ea44b48539097e 0x1a7c0ea84eb0ab6 0x1400186170c26) (w 0x14a20eac19505ae 0xb5e0ca83cd0ab6 0xf42179c1d513f6 0xb5c64382f30f52)))) (q (q (q (w 0xa420eac19503aa 0x16042e1850f1866 0x35e46b9429195e6 0x105c19681710006) (w 0x6540ac8a7708b2 0xb5e0ea8a47000a 0x15d428885bf1439 0xcb422c841705ae)) (q (w 0x7540b88a4714ee 0x6560ac8005032a 0x272a0eac8b5156d 0x129445842d781de) (w 0x6540ac89290012 0x2e64207860706f2 0x13a2179c40f032a 0x103c0ac82f31682))) (q (q (w 0xd7e43b8a1685e7 0xdbe0ac83ad0c39 0x184c28a82ab0c75 0x17644ed43718c2e) (w 0xeb605b810c8743 0xf5443b84071251 0x118422c8834879b 0x104c5858a3d0b96)) (q (w 0x17321e8c15904a6 0x17b43ca450f84a6 0x24c44b2876d0476 0x37402680d11892) (w 0x46c09c811f023a 0x654287800900e6 0xdbc221451182b2 0x14440ac84d309aa)))))))))) (q (q (q (q (q (w 0x143c00480730236 0x2724274436f832a 0xf344dc436f86de 0xf440048073023a) (w 0xdbc30d860509d2 0x1c821b7c19502b2 0x143e18387ed1a52 0x31ec44a811f0266)) (q (w 0x185c30985871422 0x1c0c34a861d02b2 0x25a44b882ab1216 0x564223846108c6) (w 0x104c00484bf0a72 0xbcc1b781951732 0x13740998c128a23 0xcbc0ac85cd89ae))) (q (q (w 0x6541b785110886 0x365c3b8451185e6 0x111c23089690cbb 0x304c197469f82b2) (w 0x25c434f844309ae 0x284408f81370266 0x12fc29c81591b06 0x6545cc84130012)) (q (w 0xbce28882f306de 0xcbc22184d51421 0x240ac82f31076 0xdbc0ca8b990826) (w 0x252c4278be485e7 0x12c10482390296 0x2ca408d8a5701ba 0xa3c0388c7b1126)))) (q (q (q (w 0x18142e085b712ca 0x24179861b0c12 0x5641b78b990826 0x225c49442f3832a) (w 0x2554247436f925a 0x1a7e316880a8a23 0x1fee4ee88fb0885 0x1294251892d0629)) (q (w 0x21061b0848e906b 0x1db2436c2090ee1 0x195a447c20f0412 0x1044369465781de) (w 0x29645cc811d092a 0x22342688b188da7 0x47400481171016 0x56452c82d7113a))) (q (q (w 0x252c5804897832a 0x25942618b85028e 0x4cc00488931742 0x2e6408b8411026e) (w 0x6540ac889714b2 0x10145f348b185e6 0x225c2308b990886 0xbcc0ca81591162)) (q (w 0x23b6055811c9163 0x18b422289650766 0x1a7e0ca869f0c3a 0x17b247dc65d0e95) (w 0x1ec43c9875d01aa 0x1f1c47d87d48bdb 0x8ec21f84470bda 0x47c09b81330eda))))) (q (q (q (q (w 0x1b46ce89651016 0x56408e889d022e 0x7122f6c8b1032a 0x135410483b90a9e) (w 0x58c4a5811b0472 0xa54231807d18f6 0x2ac54e843f12ca 0x5642f680e9015a)) (q (w 0x654004869f0c36 0x25642158ad88bdb 0x24b42f68461087e 0x18422f6c15905e6) (w 0x21d411c81e7183a 0x4e44db85850c3a 0x46c026804b1742 0x1c039811d1892))) (q (q (w 0xbcc0ca81590bda 0x184c28745ed9162 0x29fc485450f8c2e 0x1a2c365851509ee) (w 0x2b6234fc68f0dfe 0x5642308c3d179a 0x9cc16d850e91f7 0x23ec4b482c10d3e)) (q (w 0x7fc08f81370266 0x47408b814f02c6 0x2b414a8c7b052e 0x1024057880b02ea) (w 0x14e425f8b99079e 0x56417988b10bda 0xe5437d4273832a 0x15dc510831d127a)))) (q (q (q (w 0x36741e8861085e7 0x24c41dc80730012 0x24f42b3838b09d2 0x100c0ca84611282) (w 0x24b41f08577112e 0x2eea1e8c27302b2 0x253c49883b91016 0x24b41e88923087e)) (q (w 0x9cc0ca83e10aee 0xd0419743d182b2 0x110c0f585a90683 0x1b4c2688b85170e) (w 0x4cc4f089650c1e 0x24023807117a6 0x2e6c207811d022e 0x2e640ac827314b2))) (q (q (w 0xf4429483d1032a 0xf9c197894c897f 0x9cc1e884bf07da 0x21ca139c19502b2) (w 0x2c221e8c821042e 0x291400443ed80e6 0x252c0ba44bf89da 0x21c00484450466)) (q (w 0x2bcc4e0816d1ad6 0x2b1425f880f14b6 0x117c4a08b0706b6 0x12457d846108c6) (w 0x160436c83270776 0x12fe139819502b2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,224851335921670),(7,255044362663814097009195032593),(8,50180425800181033961131493015947657256),(9,10847144907794660253719),(13,126455515504777),(19,3033022500816123363345640462213086264139325454),(22,614087779472288341232139903070),(25,900821639964467334),(27,75262938014921055301386375),(33,73148498539320759702372486),(49,83572548182049),(51,8781442908838572466311),(81,34457448261756137867935784),(82,544757697290793403921059741836),(83,74961887142613322904117342),(88,74962366951659658565574834),(89,1032477053826637493076628840473),(93,1035941177348661382),(97,4722789852024097996817),(107,1824007880823758854),(108,13288284243),(125,386576056749472643801173466243810168381466),(128,121508115734677),(131,465519862336850895076083253388),(132,9187573052623585460403),(133,133606166716623),(135,8301994203254759858316),(137,614090803521052000414520320094),(148,837769048171569290),(157,116562125750425),(162,222104838832168),(168,31131758528153741401669642),(172,1835103),(174,14462490573459618586630),(175,15100780698),(176,15101026461),(186,116010826260627),(196,10201538617),(200,616566683894919307473913512075),(201,936862535503716487),(202,12282028127),(203,128103306305670),(204,8560118009301033877543),(206,91276187042908412123127846),(208,9224471048770222342322),(212,17531121683048928624328710),(213,32038452888361113923944458),(214,32038674276311596202786826),(228,100617259786279),(231,1080987069898670224),(234,11585257898659300130863),(237,1053939631262097546),(246,8707655931444491026493),(253,584378731421040985658298343599),(256,9150679566673579008175),(268,594281947880267333963476230187),(273,33851841631294956146851856),(280,132503232192657),(282,131953275027600),(283,8080610766820489085070),(289,1013431426891849928),(290,34456525915544702910005266),(292,101167352160403),(294,1121529913046163637),(298,1094478076094660755),(299,1058469622188712090),(302,316946805790553202344725839901),(306,8486511180284925698087),(307,133603213631551),(308,17780331215455261638304586302444879886),(310,12685074613),(311,1094504467595583658),(312,75264561576132708304052391),(313,15436537951),(316,8043708236831950323793),(328,4929219814729685815597292544516262),(336,13872496542762679066649),(337,11806492700365566509081),(347,136901614207129),(348,927827291655487521),(350,1121523315976560825),(351,11806492698715896414225),(357,1414163272303001642),(358,1414163272303001626),(359,1414163272302936090),(360,4722789853673566847002),(362,102816552321087),(363,14698537099),(364,8781492448434473623694),(366,1094478076094898346),(377,614091105900292573678773338319),(378,103915929870492),(384,8264929563477825224847),(390,3099404326940413845510),(397,1878064824006098994),(400,132505044328583),(402,75566534682031098179403930),(409,891425031574052344718489354278),(416,1049465170840576134),(417,16309248089),(419,136903225057464),(420,1094503917571219657),(422,20106865603577335497029555239749033990),(425,856689267197407851383156326406),(427,16711950546),(431,619043470225173478365309059279),(433,12322934001327489499150),(439,123708951330963),(440,299615645461923304932227940377),(441,579421832517504857890245132423),(444,1094498968963309715),(446,1639371844329496620),(449,136351656902713),(454,10335953035),(460,1099011913835569335),(463,4908922542288632348087687617830950),(464,75264598469620858474897608),(469,66499000698579723998519450),(470,4462655056206179551408873255616652),(472,1094503917571096746),(486,133605763981519),(487,8929260079450311245958),(488,34154442052605834376249358),(492,8855274904080005603375),(494,1085496166949920910),(495,116562259992721),(501,1085495067303846033),(502,1071985917890781323),(508,1008923428546789520),(509,12987016787981905813536),(510,594283158208368342341235376270),(512,9187528014429362528439),(513,16779190479),(522,11476877451),(525,1085468127255675049),(526,112443752355270242096021554),(529,15772278971),(536,74962366951659658565591218),(537,123709823328401),(555,4427619444241717592088),(563,14564294809),(572,75566829861470822182109388),(573,104580052813494214753599559),(575,1121529912375025817),(581,130856582275227),(582,130856582209691),(592,3431499767861029175324),(596,9187564047074940698790),(601,123160135155868),(602,106389641527148872540094481),(605,12765583798204147130397),(606,12987052816778924777545),(607,114363102322783),(609,986391685037768843),(614,1085498363892015185),(636,1059731986707178623634243846170),(638,9187564045425740357849),(645,1085495069049110694),(647,792337845949288187664567566368),(648,75565981279713835366359247),(652,36573880323514957748928556),(656,33853797224871843798024232),(657,36271648864101102147436584),(658,8892402621749917253808),(660,14631419999),(681,85768014356507),(685,133055538389127),(690,136904298414215),(693,75264524673627467636146349),(696,131957301944492),(710,1966209),(714,75264524678133266622603473),(715,9187577559523492823249),(721,9150670557278186627245),(728,38689094494803559316799526),(742,1013429777423007945),(744,69520097640890996618215539),(746,931043344366741608341088698420),(747,162181455118376),(750,1121515068766748853),(752,70729798237268071574257802),(757,619041052373507220360624717962),(759,4132561606655254822952),(780,233105055793214),(789,3099395317538511470598),(790,16778911919),(791,224853617901608),(792,222652312666118),(793,213308745809960),(794,15973703867),(795,3449191),(796,8966153550553756844166),(797,316946806048744553038756577312),(798,232760536037143348928926007322),(799,3547451),(800,227057741840446),(801,71939720181063231424790694),(802,3514641),(804,3416349),(805,3514653),(806,216057524879400),(807,16175161563),(808,220455571390504),(809,237503102304318),(810,3187043),(811,1126020867820216459),(812,1666466566462398514),(813,1121530463808970936),(814,52592737774265595458748441),(815,10738679823),(816,120409074057386),(817,38687840053155602192662542),(819,9150593983438795636888),(820,38689426680315922522431502),(821,91580853639191876705386528),(822,3547439),(823,14497210503),(824,1396182408629731366),(825,96218006110347),(826,1085496717980950733),(827,3383607),(828,3449143),(829,68010121106633110146613403),(830,3547447),(831,3383611),(832,32340979549718945017839630),(835,13208332681418425950255),(836,616567288062699246550733357151),(842,3547457),(843,3579091739248066805785),(844,16040878255),(845,222656742391880),(846,129204361674891),(847,97020761645103218099159078),(848,224306009833544),(849,224857711607857),(850,3383631),(853,3481935),(854,3514703),(856,15100756121),(857,2842945),(858,3416411),(860,3514715),(861,1117026313418793143),(862,1058466323519676623),(864,13023977838920633810992),(865,34155733486843123370377230),(867,70729798237272470224715911),(869,3383655),(870,127007486197902),(871,3481959),(872,14832804050),(875,3383659),(876,127007553347786),(877,3481963),(878,4021867640762111950892),(881,614091106047884545614090428616),(883,284754923200821343185275166746),(884,1071952929991499918),(885,1099011914909311159),(887,3383667),(888,11142617080943813640206),(889,3449203),(891,36574175471422334782791712),(895,3449209),(896,71939720181062681064751242),(898,100617260490887),(899,96718788214908819870056477),(900,190773858123838),(901,38689205319407381657550910),(902,10537353369),(903,228707009282110),(904,230906032537662),(905,38689574245281106435366974),(906,235304079048766),(907,8892402621749313249456),(910,95667176218673),(919,14832803987),(923,15100780686),(947,8302030247448095752349),(948,11437499272096421175334),(949,38689574254271261716135983),(950,131953073455153),(963,8265123232005697019962),(968,68010120971493781082849418),(976,8966135553747634798738),(980,133055537864839),(983,74961665903322865249484944),(997,108864067543182),(1006,133605361385670),(1007,12322934001327489499206),(1008,134706483626163),(1009,14832836817),(1010,1445712661903589414),(1011,9150621011627119288416),(1012,74962293209729256948105416),(1013,3088705),(1014,11806425166162566578193),(1015,9150593986187708997784),(1016,1835137),(1017,3383599),(1018,12215238719),(1019,1089987120784138406),(1020,8966176068551625236614),(1021,75264118786715449453822086),(1022,38689205319407381120532512),(1023,38689205319405182097276960),(1024,12550668435),(1025,11745304721),(1026,316947410622438425180156444710),(1027,14094229639),(1028,11745362055),(1029,1035943925054292115),(1030,12282380345),(1031,74962256325246109491986630),(1032,133605428519114),(1033,15503843470),(1034,8781627576767011668110),(1035,316946806048807612779791245329),(1036,1126033512673271955),(1037,4021867631414115401768),(1038,111526358554691710335696904),(1039,91277699689437103546294314),(1040,1441214006924009504),(1041,8855419025868775497821),(1042,1080949679992578107),(1043,12483739711),(1044,11142315338119512449038),(1045,12483674175),(1046,8356652372349728772538716555444256),(1047,1094477525801844870),(1048,15100682382),(1049,9224214308953087246490),(1050,123709890977999),(1051,1130536013192077488),(1052,109962371203209),(1053,1712329),(1054,8892366588004559020166),(1055,837771247731761298),(1056,9224362949183415099531),(1057,9224385467731911377050),(1058,1044962122311065775),(1059,136904768422041),(1060,15772377263),(1061,123709018415257),(1062,1085491219751624864),(1063,65591051820141207971135632),(1064,80273946492974),(1065,119858981978175),(1066,11806492700915725107232),(1067,123709018415264),(1068,3514721),(1069,2892097),(1070,2596388618048186500213985834827808),(1071,1085491219751575712),(1072,1906744597028558015456429025345550),(1073,3383643),(1074,130307229155533),(1075,102814874558598),(1076,10537361542),(1077,14832779468),(1078,1071953479747092526),(1079,1071985368806056137),(1080,3481903),(1081,11843088944889862602766),(1082,8781442908838840983698),(1083,123709286916303),(1084,56826413423925238221193362),(1085,2596433174217013530787240349007894),(1086,127005875388591),(1087,16779108527),(1088,136905573728409),(1089,1117015865104793657),(1090,1071970522580246698),(1091,9224214307851964899467),(1092,240188780772721977534689181728),(1093,842269349062525062),(1094,14698610835),(1095,8855509105560052154417),(1096,12550627462),(1097,11745312907),(1098,12550791307),(1100,1062978718233223343),(1101,123157516910655),(1102,13892968602),(1103,136355885326525),(1104,38687840053155601924227086),(1105,14698152083),(1106,130856582275214),(1107,2892111),(1108,9799082127),(1109,123709085573232),(1110,16644833409),(1111,136905573990457),(1113,1040432130981970062),(1114,10469482555),(1115,4722789855323505426464),(1116,1035930179346415677),(1117,932356186829086862),(1118,8634085096041432768608),(1119,1058466873409659027),(1120,79170139185167),(1121,14497259667),(1122,14295441555),(1123,614091106047884545611942690984),(1124,102816686727315),(1125,1085498366644265136),(1126,3481969),(1127,131957301846188),(1128,255044362147287244147764895758),(1129,833263249520951440),(1130,113809252540554),(1131,133055739748507),(1132,56220806424104008285421594),(1133,10738704531),(1134,38690090808160015501213752),(1135,1126002723596443802),(1136,15200693611577861406752),(1137,594273484956808193581903036448),(1138,11806492700365230940177),(1139,1918659564040838266886),(1140,113643749955256794804297784),(1141,837748151007264784),(1142,12013691022),(1143,13892845703),(1144,3416435),(1145,990912328639144083),(1146,1126020867820175507),(1147,136349642858551),(1148,9150639005139001606187),(1150,100617260753031),(1151,132505379938511),(1152,1035937327380496551),(1153,9224444022773874122891),(1154,1058466322848465038),(1156,96718788480622847085379616),(1157,113643491664804369251631160),(1158,833262149740863630),(1159,3416427),(1162,9150679559526753444023),(1163,13892731023),(1164,1085464278964977830),(1165,1008925625757204537),(1167,12550561934),(1168,13873054995715153657912),(1170,131951059410991),(1171,13892796551),(1172,123709152682188),(1174,15101190345),(1175,123708951331019),(1176,114363102478511),(1177,936862535503896711),(1178,14496882823),(1179,1720521),(1180,14698045582),(1181,1080963428250878096),(1182,74962293218737005958660296),(1183,123709622485196),(1184,15101272268),(1185,14094557319),(1186,8043730777923791315082),(1187,1121520017038999712),(1188,12282282035),(1189,136351858401432),(1190,15101165766),(1191,121510196502728),(1192,1121529363693240532),(1193,123709890977992),(1195,833265998635532440),(1196,9187577558973267247304),(1197,75566497644411818020651146),(1198,113813011087535),(1199,1085491219147604166),(1200,8781713157805590528187),(1201,8486326528306452783238),(1202,1035928531555958918),(1203,136901614297260),(1206,132506252378321),(1207,87971266175115),(1209,133603213631654),(1210,123709555318944),(1211,9150679561725776683147),(1212,1094477526070542490),(1213,1013429776415981724),(1214,1076455978117480497),(1215,123705394077835),(1216,13892845707),(1217,1126033512271143066),(1218,16309248216),(1219,13691830425),(1220,1126033512673812693),(1221,123707608735891),(1222,1058466322915647686),(1223,136905573990569),(1224,1126020317460406426),(1226,133056142303399),(1228,38689205319407381657403424),(1229,38689094629935189986885658),(1231,75566497793053148128592076),(1232,8855450584058294812829),(1233,8892402628897749573840),(1234,7505387856700126030729720984199195),(1235,316941969902793790644325449754),(1236,9187564047074940551344),(1237,123705595469969),(1238,63476206412576950701908106),(1239,62480206769723252257225476491618549785),(1241,16309403835),(1242,15503868111),(1244,1071971074416271499),(1245,115461137309838),(1246,10268844174),(1247,13892788369),(1248,1085494518957400233),(1249,12987052816778052313120),(1250,871548477747684348347361263641),(1251,16309403883),(1252,16309379279),(1253,13892796555),(1254,1261601),(1255,4722789854223926706202),(1256,1071971074416656519),(1257,6490962861100899339467757061636128),(1258,16779141351),(1259,109413756493959),(1260,1121523315305275561),(1261,9187577558973267321032),(1262,136904298954960),(1263,1720409),(1265,13208413754460270772294),(1266,100617193595046),(1267,16309379303),(1268,8781690634858376126599),(1269,1121530463808970968),(1270,8855495625552529318092),(1271,75567051298961999604932786),(1272,1058469622188753101),(1273,1080992019110232231),(1274,9224430503728185491661),(1275,9224489063168194805970),(1276,7464226349789387355817909219360840),(1277,16309428459),(1278,109411206029450),(1279,1491007),(1280,16779190507),(1281,15101239506),(1282,619041959436878880848242917580),(1283,316941063208429076372567580701),(1284,123709354016928),(1285,127008090243279),(1286,1121528814205984976),(1287,10738688139),(1289,12323397903426196734031),(1290,11806425144171730042905),(1292,9224489063168194543794),(1293,10737639439),(1294,16779190503),(1295,8634116677870720508108),(1296,5030634340744270197676126684963014),(1297,1126026915671113938),(1298,8892402628897749467340),(1299,13577380161132188794897),(1300,9187573055923462799573),(1301,14295883911),(1302,123708816728209),(1303,1053937981860438159),(1304,4722789855323236991008),(1305,16779108559),(1306,128106460790951),(1307,4888650045273050160963861608857632),(1308,562188013477768230825774745418548696555546),(1309,981886983818403975),(1310,133603012305043),(1311,9187564044875917402320),(1312,12281389107),(1313,9224362949183415132365),(1315,15503868039),(1316,75566719235055623102767306),(1317,614091710252323738373940576412),(1318,11745312914),(1319,96718788214907170065686545),(1320,10738606215),(1321,14698610901),(1322,1071970524325265423),(1323,15100747918),(1324,14698111110),(1325,132506252443808),(1326,73148498570860252624249006),(1327,14094033031),(1328,98967926169768),(1329,1071983720074649639),(1330,4169401060405654708286),(1331,101167352111273),(1332,11806461196059500052505),(1333,8377169990560844665221493656510538),(1334,15503917257),(1335,132506655146185),(1336,15385534868678362488858),(1337,15973834939),(1338,1121527164602958025),(1339,15503917191),(1340,73450951463264434129682638),(1341,9224489063168194846930),(1342,12322848430735546228806),(1344,1630361895557636173),(1345,828762948495360138),(1346,97021019827457707991564320),(1347,127005875388551),(1348,14698373280),(1349,1058466873409495179),(1350,74962256293718160435437736),(1351,1117027411990864050),(1352,619043166554678859631886024850),(1353,75566792792319196128297106),(1355,75566829685800745403760774),(1356,9224218816400803995787),(1357,15200693611577592905760),(1358,101167351947411),(1359,1085491220020101280),(1360,9224425995178608017555),(1361,9261351019521085513947),(1362,1121528813467697312),(1363,1657386792259280913),(1364,16040452174),(1365,15772475611),(1366,75264524642109965081100456),(1367,1089973376687325330),(1368,1089998115900416135),(1369,16711999689),(1370,9224457533572756660429),(1372,16711885004),(1373,1121523315976560841),(1374,1121529363693281496),(1375,9187568552323835470040),(1376,1121529364297220297),(1377,121510532055240),(1378,1058460275534569670),(1379,101716906614956),(1380,136904701304985),(1381,75566792796825545340256426),(1382,9224462037722743783594),(1383,136905439715529),(1385,102816619479187),(1386,797232803033186448),(1387,136904298832075),(1388,75264561576132710451806408),(1389,1085496168560664777),(1390,9224453029423641903278),(1391,10537353361),(1393,9224466514930870706330),(1394,1121529911972421813),(1395,842259452384067718),(1396,133603213639863),(1397,1121529913650503881),(1398,113809990828177),(1399,127558852821199),(1400,113810192154769),(1401,127008761307302),(1402,2596448044912654372142095236792352),(1403,134704336044232),(1404,1121530462131069129),(1405,15503917263),(1406,1071971074416402571),(1407,6368958884011645846577117779017768),(1410,819750800968704143),(1411,121510599155912),(1413,16309223571),(1415,1121528813870244045),(1416,1085496714558021774),(1417,9187564044874642219212),(1418,8892402627796627038377),(1419,100616455323795),(1420,8117553796213210562703),(1421,13355924648406880313355),(1422,8781695141206782566535),(1423,1089990971155439762),(1424,1040427182172799110),(1425,74962256325246109492125894),(1426,1121523315305160857),(1427,100067437764751),(1428,8781704123665549222057),(1429,1072128011601448510448441188378),(1430,75566829690313690879967366),(1431,123709018439840),(1432,1094495120471482569),(1433,9187491977383120208025),(1434,4722789854223926640666),(1435,72846562326917117336223944),(1436,9261387053816065310918),(1437,1121520016837714127),(1438,16443654324),(1441,130855776403591),(1442,9224430485583491711115),(1443,213308745850927),(1444,123709890822301),(1445,1013428677374443677),(1446,133606837903547),(1447,1126002723327918234),(1448,85221950218374),(1451,1094503917571219669),(1452,8892402596458196713614),(1453,69520872399639044158505094),(1454,1085497818096607449),(1455,123705595478158),(1456,123707608768654),(1457,114363102445743),(1458,589330188904001239532652576906),(1459,9224214311701463761050),(1460,10268844167),(1461,14496686215),(1462,14496825479),(1463,1126003273486385299),(1464,11806425166162566520849),(1465,747786511497275891038583717902),(1466,1896072624640639014),(1467,8892402614052329169094),(1468,1121523865061097589),(1469,1103514961828012178),(1470,9150593952648576835612),(1471,15975159617400802197518),(1473,537329453256362211644064088202),(1474,103915862720668),(1478,75566829861463123251609746),(1479,136901480038553),(1480,71939720181062681064857742),(1481,13892968583),(1482,120406926311558),(1483,126457931743375),(1484,126457931743366),(1485,1035948324644085894),(1486,133605831172274),(1490,619036216338146835571691176074),(1491,127005942538415),(1492,85768417288283),(1493,12483526717),(1494,120406053830790),(1496,936862534161784971),(1497,120407261847691),(1498,71939609680754869359984774),(1499,127007821758663),(1500,8523413689381267292294),(1501,113809252540550),(1502,71937949244090909535092874),(1503,138001998373010),(1504,11142342361366476963878),(1505,1071976022487457934),(1506,990912328102273178),(1507,11437260579115939078166),(1508,1071984270166843558),(1509,95664424280103),(1510,1908937),(1512,131407344853191),(1513,73148498426729119146459279),(1514,1071983720074961031),(1515,13355925639),(1516,9224412488779315757194),(1517,1523775),(1518,96718788480622846145724433),(1519,15772115119),(1520,1080977169931051089),(1521,9150566928848098377817),(1524,75566497788544600430035082),(1526,1085494518353567920),(1527,9224493566767822160057),(1528,131405733814406),(1529,72846562335929811732889769),(1530,15237433987234829778958),(1531,12322906976431257542726),(1532,8301958174457740894356),(1533,1094501167113855110),(1535,7600842269375557877894),(1536,8929066396625767981202),(1537,119857237205085),(1538,11745312903),(1539,137450698924186),(1541,16175194339),(1542,8302016736649549185180),(1543,8486321992267675230262),(1544,102815075745926),(1545,121510666248348),(1546,123159933321309),(1547,123709286916241),(1548,132503232192687),(1549,9187564047075141615785),(1550,8781713157805858963626),(1551,9187577558973266985127),(1553,13577348635934797389872),(1554,1121528814205984944),(1555,74962293209714411527602344),(1556,436899747295846425),(1557,1085491220020134100),(1558,16779190447),(1559,12765628834750780792858),(1560,599232500292505204447992463560),(1562,8892402600856377434251),(1563,436900844592824345),(1564,134704335896755),(1565,1080981022584717456),(1567,128648968003659),(1568,134704671441075),(1569,1103483076057931942),(1571,1085491218744606873),(1572,12550520966),(1573,16711803081),(1574,9224385467178196115610),(1575,123709890978009),(1576,4722789853673432547357),(1577,8929061901823173083271),(1578,13208386729564038815782),(1579,34156176276252687316975656),(1580,1035941177416278155),(1581,113259362132049),(1582,7600761199081552486428),(1584,12282380351),(1585,981899631557959818),(1588,133602945056915),(1589,8781442908837834277003),(1590,136354877808745),(1591,101167351988371),(1592,87971467477131),(1593,96218006134923),(1594,16309403867),(1595,8855450582408893153424),(1596,8265069165717538734161),(1597,15100928145),(1598,136904768413877),(1599,932346290217803914),(1600,13355924648408021327914),(1601,8892389086209204658342),(1602,62871780364736984255660168),(1603,16175161531),(1604,123709890961565),(1607,134706416476340),(1608,16779141295),(1609,1013430327245922507),(1610,9187532514729850921098),(1611,616568195199875894981376540872),(1612,11208286297),(1613,75564763632450092364177562),(1614,6899911046515666509959),(1616,15772475579),(1617,101167351849095),(1619,1121529363692978356),(1620,11437499272096421175318),(1621,16443441365),(1622,8486430115490425069607),(1623,8265123242997524987979),(1624,36573585135081780064796704),(1625,36573585135079581041541152),(1626,1261583),(1627,16309248139),(1628,133605361328329),(1629,16309248154),(1630,8966176069101918019757),(1631,11142603570144931602470),(1632,96718788444594050401951776),(1633,1121520014622720153),(1634,136904298659993),(1635,747786514375139103323181146126),(1636,11806997104073990668336),(1637,16644964481),(1638,544987235649716256),(1639,9224457533571481575594),(1640,96218006110353),(1641,8781582520977380950155),(1642,8781582524825738797191),(1643,10537279627),(1644,8781708645408662216839),(1645,1094477526070321287),(1646,11806461172968749006865),(1647,11806492698165737947153),(1648,1013428674152865937),(1649,1085491219751624857),(1650,227057741840443),(1651,34155733486838174024327200),(1652,316941969976580762539573641245),(1653,1121520016233332893),(1654,7504788693721075031186426613301288),(1655,132506252443793),(1656,1089998668676251814),(1657,619041959399944856455148552331),(1658,9224444022772263690413),(1659,102814606057617),(1661,4464621024276342235168),(1662,66497856833793073716871316),(1663,1071953479478657070),(1665,100948885029553636389298190),(1667,1121528813870096557),(1670,819738704729284624),(1671,8781438404139701903502),(1673,8781474434036165386382),(1674,4169387533112218869792),(1675,38688541083473598684069905),(1676,1116992772810154000),(1677,8265136755452319170704),(1680,8043708243427744768027),(1681,12282282041),(1682,6491118844265341798450882200993806),(1683,1121528813870317752),(1685,133603012305077),(1686,133602945179801),(1687,12349530272),(1688,38689869402176441069002778),(1689,85771571437601),(1690,8634098644228005576842),(1691,995412626375909512),(1692,103916399558813),(1693,1117005969499996217),(1694,3579091722753446117405),(1695,9150639005135377129515),(1696,6125867118507732276264404146053134),(1697,1040432681274572938),(1699,9150512885652569923662),(1700,316946805790553200696800821280),(1701,9150422813660022513722),(1702,136349643186265),(1703,7140022261010161706786314215211040),(1704,8043708236831480209423),(1705,6125881977415719326687508350492710),(1706,1035943376842064055),(1707,75264635363109005356892328),(1708,9187523499831867146419),(1709,1117024664487215311),(1710,9150593986187239162008),(1711,128655343083563),(1712,73148498539327906729353390),(1714,1117015867118993560),(1715,316949224232528776009641082936),(1716,1040450825162973326),(1717,41210956509472634007948182316614287528),(1718,8043618171440365453447),(1720,86321461862534),(1721,1040432681274458250),(1722,10738614417),(1723,15503843467),(1725,133605360787591),(1726,7600972884759867940998),(1727,10738704529),(1728,9150512881256066572303),(1729,16309379247),(1730,1085491220019675289),(1731,842273747645841542),(1732,102816619552831),(1734,133606435201243),(1735,981886984086847634),(1736,15975362285431414972430),(1737,133606166618259),(1739,36574175471422334178689049),(1740,837753100084658209),(1742,8486344547653704114310),(1745,8855495627750747005067)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x203a29cc41111e5 0x17b6207843909da 0x1252369c841133d 0x1bee30d85831afa) (w 0x1fc5d38b291519 0x2c8c21c84910092 0x31d4307860b09da 0x4e437d84d70c3a)) (q (w 0x296408e8159022e 0x21060ca8273097e 0x128c2688bb70885 0x296408b8841094a) (w 0x2106139819502b2 0xc8c29687dd1579 0x277425284a3062a 0x9cc0ac884108c2))) (q (q (w 0x221a191c4bf0a52 0x14b6624825101da 0x22823eec4bf0a51 0x1ccc3b888b5042a) (w 0x2abc0a786130f2a 0x33bc00380711083 0x183c52d8133023e 0x9cc50e857518ea)) (q (w 0x47402e832302b2 0x221e0ca87dd14b2 0x2e9c14a826b109d 0x2704443807f02da) (w 0x296430584ed023a 0x135c09987dd18ea 0x12fc0ca8a5b19de 0x5641398a1d0aea)))) (q (q (q (w 0x2a8c3ee44bf8646 0xc8c0ac84bf143a 0x140414a432384e6 0x12fe21f84430b82) (w 0x12424a860f1081 0x4cc44680091126 0x22408f84d509a6 0x296408e811700ba)) (q (w 0x14a4191819502b2 0xf54193894c8a03 0xc8c13981590a02 0x181c52c89828a03) (w 0x2c823eec501032a 0x228c43f88419aea 0x6540ac87dd09a6 0x9cc28086070646))) (q (q (w 0xc8c0ac83cd0a52 0x184c43d41958a02 0x290c4cf42738c2e 0x116443b81588647) (w 0x2c9c2d2450182b2 0x2bcc6b48a1f0716 0x25023eec5770db2 0x1f746ad487b86ba)) (q (w 0x144419147dd89da 0x564207846113ba 0x36340ac45118c0e 0x288421c835e910f) (w 0x27742bb8a1d09d2 0x1e0a1afc15908b2 0x2cc418a4897832a 0xe2450f48b19282))))) (q (q (q (q (w 0x24f2179c2f30db2 0x23ce1c483950db2 0x70247dcc9712b1 0xe544b0855515fa) (w 0x177c18a814b0712 0x1242483c57d086a 0x1fc5d6491194b2 0x2ed421c891106c2)) (q (w 0x13b426d8139032a 0x28da489c1591282 0x185c3c087390556 0x2294222491d832a) (w 0x13b4489832d17aa 0x4e40ab839e914b 0x225c3e3877102b2 0x244e24a860f073f))) (q (q (w 0x1b8c48980f1073d 0x22960ac84db114a 0x122c00488070e01 0x122e08e893901de) (w 0x1dc488841110a1 0x1f6a245c1ef0916 0xe2c48e88f7146e 0x229430e860f0916)) (q (w 0x47c23184470c2e 0x1c060ac894109b6 0x47c3e388d10e65 0x1dc4452c1590272) (w 0x47402e889711ee 0x15e42ba839f01e2 0x56426d84630e02 0x1fc246811c873f)))) (q (q (q (w 0x17b4196891106c2 0x25042768139101e 0xd8400445ed82b2 0x47c5e588e286c3) (w 0x23dc3e381590272 0x56423185ed112e 0x1ccc1e483a28bdb 0x143c34586a50f4a)) (q (w 0x4e4099811f0faa 0x1743c188f702b2 0x1234222811d062e 0x183c2458351090e) (w 0x118c0ca85ed0c3a 0x9043ca43a382b2 0x23dc46c88970fb2 0x47c06880f1112e))) (q (q (w 0x1f6a243c1590266 0xc2c34786ff0be6 0x143444b851311ee 0x47421c86fb003e) (w 0x161c3b684871322 0x118c22386170c26 0x13b40ac8139023e 0x1fac28744878c36)) (q (w 0x4cc08f87d51216 0x1e4a245c1590272 0x1f5c3ae850d8dce 0x1e0c47b87c70916) (w 0x47c0ca80d101e2 0xd82287c1590266 0x47424a841100ee 0x121c2c1850f1322)))))) (q (q (q (q (q (w 0x186c0ac8463088e 0x17c175868086c3 0x1df438f87610ee6 0xdc2243c7750e9a) (w 0x1e3a1b8c2210792 0x47c3e8875b0dce 0xe8a287c1590266 0xe7c0ac894106c2)) (q (w 0x2e321b0c15909b6 0x3ac246844517a2 0x1b4c2478ba501e2 0x6541b08607081e) (w 0x48c38c43618a52 0x15cc5ae8a36873f 0xe8e22381590c2e 0x3c4245c48b0f8d))) (q (q (w 0x15ec4a0815904ae 0x182c22381590c3a 0x56426d811f0746 0x3c428687d6891b) (w 0x27c412b840f01a2 0x123449f87810eba 0x116426d811f0266 0x56423183610706)) (q (w 0x122a1b0c529032a 0xe8e08f84470746 0xd842948c4f02b1 0x16442e98c5686c3) (w 0x147c28e85f111d2 0x1a4431d86ff119a 0x8845b883c90d1e 0x1f643e787330f4a)))) (q (q (q (w 0x47c30b86130faa 0x562245c1590272 0x5644a9836109ae 0x123608f84dc86c3) (w 0x1c6a1b0c3610a51 0x2d6a286c121024e 0x66c6af877100fa 0x2bec45a80d5059e)) (q (w 0x654304866f0f2a 0x1a7a28ec75f0f66 0x24c43e3877102ae 0xa7c08f87ed0db2) (w 0x4e439981950f06 0x13a44c445d382b2 0x253c1c48a0b096e 0x1a2c33f851d0ba6))) (q (q (w 0x4e426887330fda 0xa7c0ac8b49023e 0x1f1a28ec1950f06 0x1b6449881210cba) (w 0x111c2318b070e96 0x1f543af851d09ba 0xd840ac82f31692 0x16fc4da451d8fb6)) (q (w 0x16fe30d83271646 0x1f1c3b88317001d 0x1b64498895f0f2a 0x28dc1af838b0c12) (w 0x47c22386170aee 0x1d2c0ca87831282 0x4e439984d708c6 0x28ca007c15909b6))))) (q (q (q (q (w 0x1bfc2f98c6d0b7e 0x3c3ea87ed0d1e 0x111c1b086130e66 0x136c1c18139023e) (w 0x56428e84d708c6 0x13d2007c7db032a 0x1a2c1a686cb02b6 0x1f1c3f68c6d09c2)) (q (w 0x1e0c3e787330faa 0xbcc3a58d5b0fb2 0x4e408f84ed073a 0x6540ac81370706) (w 0x1744528896869b 0x1b8c49883b90ee2 0x4dc1c183610aee 0x1cca1afc19502b2))) (q (q (w 0x242c38186950fda 0x1f743e3835f0faa 0xd3426b844708b2 0x47c09b81390706) (w 0x3c1b0819502b2 0x1dc409086f6869b 0xe0c3af87d50f8e 0x2d24498874b032a)) (q (w 0x118c3ee82f3160e 0x137450484db088e 0xd840ca8159069a 0x1cd2007c7db001e) (w 0x49c3a342f3873e 0x49c468434d8e5a 0x1d2439887c50ede 0xe7e4e4836086bf)))) (q (q (q (w 0x24c4194854b16b5 0x14760ca807d16c6 0x17408e80e90f29 0x240ab88d10ed2) (w 0x1a2c33b87d90f8e 0xca421e45bf99ba 0x174c2df87828ba7 0xc54214851d0ee2)) (q (w 0x15f41f688f30fd2 0xe0c1b0873315f6 0x47c09c8195026e 0xe7c0ac84d709ba) (w 0x153c5ad451d801e 0x65403e89310c5a 0x66c0fa87708a9f 0x21941dc855500ba))) (q (q (w 0x56426b86170712 0x15f4337854f09d6 0x10fc21484b715f6 0x1db4185868b0fe6) (w 0x185c309866f0a9e 0x4e4099811f09ae 0x147457d815909ba 0x137409b81950706)) (q (w 0xd84007839f02b2 0x365c3ea439f8fb6 0x23cc28687c70ee2 0x5642be874b1692) (w 0x108c1d1451d86c2 0x2504223851d09b6 0xee403689310db2 0xe0c1b0857d10f6))))))) (q (q (q (q (q (q (w 0xe8e0ca815908c6 0xe0c1d1835f0f01 0x24c436c8463032a 0x21ec1dc806d00ba) (w 0xe7c1b0857d02b2 0x2c2c004400f801e 0xe7e1b7815886bf 0x3c0ac895309ad)) (q (w 0x274421c89108747 0x4441db43b5876a 0xede24784950872 0x136c1db861b0769) (w 0xd840ac8c930486 0x1732007c3a3001e 0x90e0ac800f08be 0x1f5428a8aa70f49))) (q (q (w 0xc3c241886a86c3 0x90c0ac845f09ae 0xd843994243801e 0x184c1858691119a) (w 0x90c30e43618c2e 0xe8e02f88d08487 0xdc63d283710fa9 0x169c1a7818f005d)) (q (w 0x1dc41d187c6805f 0x6543c185790aea 0xd8453687c6869f 0x1e941a787d50442) (w 0x47c0ca83830e66 0x564425845f0272 0x215c3ed800f0486 0x562121c00f02b2)))) (q (q (q (w 0x3e0078243125a 0x14a40ac840f06ad 0x20fc2e54243801e 0xd3e2ec84070bfe) (w 0x12dc56b8bbb0771 0x2c2c0998195069e 0x90c3378afb09d2 0x27240ac84d1001e)) (q (w 0x357a1a7c2431366 0x240f9811d01da 0x1a2c337805d0fe6 0xa7415f815711a2) (w 0x1dc43c187330f8e 0x16042be858512fa 0x185c3098b0b069e 0xe7409c811f032a))) (q (q (w 0x134409b874b0486 0x3c0ac89dd02b2 0x128c25288b0869f 0x255c2e3436182b2) (w 0xd3a1d1c5ff131e 0x5644ee824306c2 0x2f344a94243801e 0x5642688529157a)) (q (w 0x1c7c553877e869f 0xa743c143618eea 0x90c1a7800e876b 0xd3e0ac800f13ba) (w 0x5644988bb11929 0xafa1dbc00f032a 0x1dc427081570fca 0x1ccc3ec87cf0f8e))))) (q (q (q (q (w 0x144c09c811f0c26 0x90c0078abd157e 0x6543c1815909a2 0xd3c3a583b7076a) (w 0xede0ac8195026e 0xaec21181290aa9 0x241c25b85ff10ca 0x10fc2a7894f0852)) (q (w 0x14cc27583b707da 0x19bc0998577157e 0x4dc1a78c4b157a 0x1344121800f032a) (w 0x2bec47d412982b2 0xd3c1218c4b0252 0x4a6007815909a2 0x5640948835069d))) (q (q (w 0x142c0c28c1a8253 0x2772121caad0a4e 0x4a60ac800f0252 0x4a41a7c46109b9) (w 0x17ca007c159001e 0x19dc37f876914c6 0x4a6309868b0d1e 0x118c1dbc13709b1)) (q (w 0x101c1ab448382b2 0x5644558528891f 0x31b431d4495801e 0x10a443b44a38442) (w 0x564285c4cf087e 0x128a28ec529001e 0x3c1df86170c26 0x128e0ca80c10706)))) (q (q (q (w 0x153e0ac83cd001d 0x49c25145bf8a52 0x356c1f187330947 0x14a41f085bf09da) (w 0x125624a800f02b2 0x1d2a280c501001d 0x125426c8159026e 0x14740ac85290a02)) (q (w 0x118457d8528892b 0x2562280c49502b2 0xf841ed85011956 0x12540ac846110ee) (w 0xc8a24ac00f0a52 0x181c65c840f12a6 0xc8e24a800f02b2 0x25b4280c94114a5))) (q (q (w 0x3c0ac87d507ce 0x210c0ac451d892a 0x20ec4a945bf892a 0x12542e6c00f02b2) (w 0x8f417680b28ba7 0x15842af86a10c5e 0x233428f85e50b22 0x113434686910c76)) (q (w 0x122c5b884550442 0x4e43af874b0e66 0x184c08f8133026e 0x3c1df81590c2e) (w 0xa7c3ec87cf0b12 0x752059c1950f06 0x160c08b877101c2 0x128c34581290cfe)))))) (q (q (q (q (q (w 0x116460b873316e2 0x120c26c874b088e 0x1f3c24a800f02b2 0x9042e987db053e) (w 0x1f643ca81950f06 0xc8c3ed80b309da 0x183c2df41298a3a 0x174c059812901e2)) (q (w 0x1f6c191851d092a 0xf5428083148167 0x1254007815907b6 0x32e456740b38166) (w 0x4a60ac800f12a6 0x18ea11ec35702b1 0x1ccc3a58221053a 0x2544289851d0f06))) (q (q (w 0x185c309823d080a 0x120c00783bf032a 0x136409c811f0a22 0x2cc23084950252) (w 0x10a421f40b382b2 0x8f665c89528253 0x25b2176c5cd0a51 0x221c0594323891e)) (q (w 0x2aac059444d8a52 0x25b41b884e288ab 0xffc20286c90b66 0x1a2c24980010dde) (w 0x2f405f80d101a6 0x90413986e7060e 0x1d7c3ca87d905d6 0x4e43ed87830e66)))) (q (q (q (w 0x185c309811f0266 0x182c29d800f02b2 0x113417685290166 0x1f62000c1950706) (w 0x1e0c3af87950dce 0x38422c8c170a1a 0x442184d901a2 0x2cc305800f02b2)) (q (w 0xe0c22682ed0a52 0x2a405b4001832a 0x6000874a8153 0x10fc22a84050d11) (w 0x5640078461159e 0xbb42948001089a 0x2de076897e8003 0x3c0ac84d31511))) (q (q (w 0xc5441d800e817f 0x2cc0ac80f104ae 0x2cc3068493080a 0x429480bf01e2) (w 0x205fc54f0003 0x34e00781590a16 0x23342c8850f0efd 0x1db42ae830b0d22)) (q (w 0xda43668b5b183a 0x34407b81110096 0x15f41df86170c26 0x3c1f183e10166) (w 0x564099811f032a 0x244e5800084e7 0xe0c05f800104e6 0x1354337839f032a))))) (q (q (q (q (w 0x564007800107aa 0x6544a084d8832b 0x56400083d501a6 0xebc22140d3801e) (w 0x9ce14e874a832b 0x1b344ed842b1251 0x21dc004807306d2 0x34c230866f073e)) (q (w 0xf6c1f083d50166 0x34e00781590002 0x2403c832b1209 0x13ac4a9865711ea) (w 0x34c305836513da 0xf841ea80b3017e 0x3c0ac800107b6 0x2cc2118000817f))) (q (q (w 0x2ce2418001817e 0x11424289fd0879 0x4dc4518a57022e 0x4059815908c6) (w 0x33c13a80b88167 0x2cc29440bf8192 0x118c0ca8a568167 0x2cc0ac8001001e)) (q (w 0x3e1c885508003 0x1f6a059c0af05c5 0x169410780d3999a 0x186c44741598002) (w 0x5646658a31032b 0x430d88f705f2 0x83c106848682b3 0x268c2d284bf146a)))) (q (q (q (w 0x110c30486050c36 0x218c23e8d5285db 0x53c185868b0fe6 0xa546308771052e) (w 0x1e0c0ca88b3051e 0x12640ac82ed1996 0x421f85c107fe 0x1eac6a8882882b3)) (q (w 0x1fcc431847d0f2a 0x1f520cac0010d16 0x6560ca82ed9042 0x28d40c88771124a) (w 0x17fc2fd8297097e 0x2194197815913d6 0x3dc25b80030096 0xffc20984290b6e))) (q (q (w 0x444609843f0886 0x47c09981370272 0x181430d849909ba 0x3da088c0d10c12) (w 0xc520accc0d0e5e 0x134c0ac84ad1076 0x8543994159871e 0xbce28682f28323)) (q (w 0x1f521b8cccd0ef9 0x283c0ac439f842e 0x44608884d30c12 0x9a20acc0010c81) (w 0x1e943d98d5f00be 0x9a600087cf0e66 0x1eca1edc61f0fa9 0x10f63e787a5185e)))))))) (q (q (q (q (q (q (q (w 0x110c08e841313f9 0x1eca226c111087e 0xe241b644558aa6 0x120e22a879486db) (w 0x1fcc41483710fb5 0x445a83030d16 0x1dcc666879286e3 0x24921b8c00106e2)) (q (w 0xe0c1b8820f0b4a 0xf6c3f98a9a86e3 0x53c3ed892503ee 0xa3c14a89a3052e) (w 0x12dc4328371097e 0xcbc02e87711056 0x47444984290b82 0x181430d843f0886))) (q (q (w 0x304c4bf80030c12 0xdc609b84d3023e 0x1a2c33f8455059d 0x66c3ca88b50606) (w 0x16940288297041e 0x16dc43283970bfe 0x186c247843f096e 0x134c08f860506da)) (q (w 0x209c088844d06e2 0x79411c43038c12 0x79602882090dd2 0xb3c34286b90879) (w 0x7940cd84550473 0x14c07e41e5916a 0x66c0d180510eb2 0x192422a88b50472)))) (q (q (q (w 0x1dc43b68cc90d1a 0x1e544bf88b503ca 0x1264181878304e6 0x18141b686090c36) (w 0x4442268137023e 0x2494241819480a7 0xcbc2ff89eb052e 0x110c3b883ff0b6e)) (q (w 0x12640298071087e 0x25fc00186090c0a 0x11341b8811f1826 0x12fc2fd40538222) (w 0x10fc22185b7065e 0xc088837100a6 0x44408b8c13089a 0x1c4a029c11102be))) (q (q (w 0x2dac19740fd87fe 0x57e08e84430223 0x1a94431847b17ed 0x13220cac00106aa) (w 0x796000811f0fe2 0x1efc3f8812d0991 0x65435f82398002 0x1efc24c873318b6)) (q (w 0x6563d987a50f9e 0x4c466b8b6d06bd 0x14c2598605032a 0xe9450d8c2e80a7) (w 0x41aa86a510c6 0xc0e5258d2e832b 0x24f418180d30f05 0x14945a4820f0b32))))) (q (q (q (q (w 0x118422f84d11346 0x1824302861b099e 0x34e3df800100a6 0x30ba181c0d1185d) (w 0xaac22a83070d66 0x1d2c5a48627116a 0xbdc24c87d50fb6 0x1ecc22f846308c2)) (q (w 0x1efc30280530f9e 0x1d7a069c0d30f4a 0x1d2c5a483718242 0x34c3df845f08c6) (w 0x4ac3a240d380a6 0x1f6c234874a87b7 0x150c2f782a9054e 0x1b5c185843d058e))) (q (q (w 0xba4173869510c6 0x131c44486c50d7e 0x43e782f7088e 0x11ee46d8008889b) (w 0x1d2c241ccd716d2 0x47c096812b0e66 0x1f3c3d98355089a 0x1624292820f0f4a)) (q (w 0x12cc302861b0932 0x1304258838f06ee 0x34c3148053085e 0x65407f811c889b) (w 0x1b0c262805d0d7e 0x1ecc3ea8355078a 0x126422687a50f9e 0x130425984470c0a)))) (q (q (q (w 0x4069862900a6 0x34e02f886080a7 0x366409684830e41 0x14c3ca4195823e) (w 0xffc50340538c12 0x4cc42f444d887e 0x262425b44839692 0x121653c84e7072a)) (q (w 0x1874243c5790ee1 0xd5445a863c8917 0x1f3c3d984551abe 0x30b43b887a50932) (w 0x120c00082c300a6 0x1872241c0531402 0x2dac004449380a6 0xe5c4be8cd7012a))) (q (q (w 0x302c4c484b1071e 0x83c58584b300a6 0xc3c18884b0892b 0x12fe389872a8947) (w 0x18c3a081270e4d 0x124e2b9849280c7 0x316c399821504d1 0x10fa134c2c305ee)) (q (w 0x13163e787a501fa 0x1fc43d982f70932 0x120e0298a010906 0x1efc62d82390e65) (w 0x134e0298c2c8473 0x29e4273839508f1 0x8be117814c88f3 0x1fa2280c38f0e2d)))))) (q (q (q (q (q (w 0x10f2285c38f072a 0x35b4197450f8e12 0x14462218c1302be 0x3fe19780ff16d9) (w 0x45228ec3ef09b9 0x110a088c4430222 0x339207fc15f01fe 0x13ec2e241158002)) (q (w 0x10a421a843b0bf6 0x121422a850e89f7 0x189c17b80530932 0x143e00084830faa) (w 0x143c28fca6d1691 0x14a644987708a1f 0x1efc06e813104d2 0x153e0008a6a8a87))) (q (q (w 0x153c35f896f0471 0x29dc00480dd0a86 0x11e43e783551616 0x126428784b30f7e) (w 0x1f543d987a500a6 0x11343af42398906 0x189c3d982f70932 0x113600084830faa)) (q (w 0x2a9c399813f0a39 0xbdc63686410dca 0x43ea86270f4a 0x1d2c34a8a4e8a1f) (w 0x261c14b86530442 0x305c19e83470e66 0x189c17b813309ba 0x143c25784ad0faa)))) (q (q (q (w 0x120c11c844d1692 0x344088444d8002 0x1ff435a811f08fa 0xffc00084990e1e) (w 0x128c3df843f078a 0x1e943d982f7089a 0x8e424187d50c4e 0x8e600087fc8223)) (q (w 0x297a226c0531439 0x4004870f14e2 0x1e5c1e287ac8907 0x28e437f89208a1f) (w 0x484183868b0d1e 0x126445a86230556 0x11543af87b305ee 0x32243ed874b0002))) (q (q (w 0x111c029846108c6 0x3f44fb451d8222 0x1f5207ec7cf09d2 0x1e9417b8a1d14ca) (w 0x1e9417b80fd0f7e 0x1f5207ec7f10f66 0x3f423c8a650fd2 0x111c17b80530932)) (q (w 0x128c3df87e30f4a 0x44421784b1072a 0x1a5c3a540fd8a3a 0xbdc24c80fd08d2) (w 0x44428e87bf088e 0x145455340fd8002 0xfbc0a084dc8223 0x3dc62c84428283))))) (q (q (q (q (w 0x27143a2451d82be 0x1c4c42c87b70f9a 0x12642a1c0010e2a 0x1cfc5f186968a9f) (w 0x1eda2a9c0010f4e 0x154c2a7871307b6 0x1d421edc8ad0932 0x82a2a7c7970976)) (q (w 0x4943a94553845a 0x1dd4614873c8abf 0x16de1c1830a8ac3 0x1df22dfc001116d) (w 0x1c4c3e6872b19ba 0x4e43fa877113a6 0x1fd408f86530d2a 0x188c3ed45c18002))) (q (q (w 0x174e41587128b9b 0x24f42f2c3ff0af2 0x1e143c68a1d087e 0xe541c785cd0932) (w 0x1bac1288a8e8bdb 0xffc2bc85c10bdf 0x287421f84e9127a 0xe541c785cd0932)) (q (w 0x12cc25b8c0d0bda 0x170602980fd1826 0x32b40ab87130f81 0x12641c187830506) (w 0x11f406882df0476 0x1c3c32986b50cfa 0x417284990fea 0xffc2bc87710bde)))) (q (q (q (w 0x287421f84e9127a 0x3f402985ed0b82 0xe541c785cd1826 0x12cc6068137096e) (w 0x17944fb45c18252 0x1e3450e84e9127a 0xe542e684990f0a 0x11f406881168bcb)) (q (w 0x17bc3fa870f0d6a 0x24f44fb857907fe 0xe542f28a1d09d2 0x10bc26784d1096e) (w 0x3f402984990b82 0x42e684b31826 0x1e0c67d87da899f 0x47c2e0c0010faa))) (q (q (w 0x14b629680088bcb 0x30342f28b0b14ee 0x3f43ca887f0ee2 0x21022f2c4b300a6) (w 0x17041288801150e 0x3f43ca887f0ee2 0x133c2f284d100a6 0x2dc38c45ed8966)) (q (w 0x2de09081230012 0x24076897f0a19 0xbca05bc0b70e6a 0x200405b811b00ca) (w 0x179426885ed016f 0x3f426787950966 0x179611087328a1b 0xbe432986950616))))))) (q (q (q (q (q (q (w 0x17341c187830faa 0x161c10085ed8002 0x120a100c1390c3a 0x225408b811b01a2) (w 0xb564fb841305aa 0x161c16a811f0401 0x143427485ef0c3a 0x133c3ca85cd0966)) (q (w 0x80624c805301fa 0x295c08b8b6b1121 0x1e541008463026e 0x280a100c4b301fa) (w 0x12cc10082d58852 0x142c4a08ac28403 0x133e07e87948907 0x1fd432986950b6d))) (q (q (w 0x24d431c450d8002 0x249428685f192e6 0x173408f81370272 0xe541c488990ee2) (w 0x120c25984d1096e 0x14c24282d5099e 0x143660984b30402 0x25dc08d8cdb0011)) (q (w 0x22643b888010b82 0x120c25b83950712 0x14c24282d5099e 0x143460984b30402) (w 0x303423180b68403 0xb54267850d0402 0xbec66042018966 0x80610087b28907)))) (q (q (q (w 0x1ccc1aa805f0751 0xc5c35587a50f9e 0x34423e84430d6e 0x4e41d185bd1066) (w 0x9341ff8461026e 0x1dc43d985f10002 0x14c24c8795185a 0xd5c2748c0d01fa)) (q (w 0x1184247896d147e 0x1a2a286c2010966 0x28541e4805f17ea 0x1e0c3a5873306aa) (w 0x47c3d287cf0faa 0x29dc3ca852d0002 0x118409b81391616 0x143407e887f0ee2))) (q (q (w 0x1ecc02984b30402 0x1f5431384c48a5b 0x110c19788fd13fe 0x25642de8add08c2) (w 0x14b43d9835708c2 0x80460980530932 0xe82262c50d0966 0x303227dc46109f6)) (q (w 0x14c28684fb098a 0x12cc10084611826 0x13ee0298a01098b 0x143639481570e3d) (w 0x21ca288c5f10a21 0x1ccc0ab8a1500be 0x1f1c3ea87830e96 0x249428887f50f4a))))) (q (q (q (q (w 0x1dc408f81370272 0x16e42a8857f0966 0x30341ca84fb12b2 0xb54209894f096e) (w 0x1184262848506ae 0x14c60984b30402 0x14603880508403 0xb562ba814717e5)) (q (w 0x1582242ca991659 0x19a262c7991a8e 0x20bc4ad406782de 0x13ee0b8897282df) (w 0xb74571804b15cd 0x6560ca87888a23 0x14b63c285d30f19 0x16dc06184bf12f9))) (q (q (w 0x1dc45e68a250706 0x17343fa86410d16 0x4f409f811f0002 0x2d24644896d10be) (w 0x14b410084af0bde 0x26244fb83ff09a6 0x11342e684e900a6 0x131225fc49901fa)) (q (w 0xffc24c870d07b6 0x1c3c35a847d01a2 0x14b425f85ef0fea 0x17344fb83ff09a6) (w 0x262410080fd0932 0x4029844d09d2 0x4143f082de87b7 0x14c442f867b0bf6)))) (q (q (q (w 0x12bc2308b4912da 0x25f4098849488fb 0x1cf42b08c37088e 0x424c87990eea) (w 0x1fc438987ce892b 0x246c0618726895f 0x16a411889990002 0x10fc2e284470bea)) (q (w 0x13a412684af07fe 0x1dc424a80010fe2 0xe3c26984990fea 0x262423e84b1072a) (w 0x37c386844d09d2 0xf6c267861d0402 0x9444f7423180a6 0x8c207fc0ff071f))) (q (q (w 0x128c06f80ff139a 0x26241ed84cf08fa 0x14c100844d09d2 0x8c606f870c81ff) (w 0x147a07fc0ff0f65 0x227c28843db9912 0x110a226c4fb0dd6 0x11f6029861d0a06)) (q (w 0x10bc24ac23108e9 0x1e541ed84a308fa 0x18a23ec0fd0402 0x29dc26285431ae2) (w 0x1f22257c5cd0462 0x1fd425744bf878a 0xffc209844d092a 0x21fc23e898913ee)))))) (q (q (q (q (q (w 0x12643ca83db0946 0xf6e10080fd00a6 0x142226c4610a3d 0x2b9c242405181be) (w 0x14c43f447d9532 0x12560298a22890b 0x1cf40958a851429 0x43cc879f0eea)) (q (w 0x1f2450a8744895f 0x1a5436b8c810efa 0x1efc26386c50d7e 0xb84083819b023e) (w 0x137c3f8800901ca 0x952072c001088e 0x12fa071c0e501c6 0x41d483a706aa))) (q (q (w 0x1dc407184ae81cb 0x11343f884990a22 0xe5c234844715ca 0x1e5424a8a471572) (w 0x14c10083db090a 0xb7a071c0fd01fe 0x1e5407185c301be 0x38e07e80530402)) (q (w 0x39435786950609 0x10ec3008317052e 0xb8c49285c30b76 0x2402e8a2f19ae) (w 0x1efc3f88b0b0232 0x14bc02987f50ee2 0x95607e87950f4a 0x9444b381690519)))) (q (q (q (w 0x3f43ca8255051b 0x335c5f0870a84ab 0x1efc00088010012 0xb943f88255088e) (w 0xa343fa81050206 0x38c17882ef029a 0x3fc100844d0f2a 0x12141ed849901fa)) (q (w 0x256c2e1844484ab 0x40c12a8003065a 0x80407e879501c6 0x1442071c48500a6) (w 0x31e4069425589f6 0x1edc3dc872706aa 0xa5c0cc40d38002 0x1a54336830b03e6))) (q (q (w 0x34c5f081e50d8a 0x66c0da814d0a5e 0x8d44928031105e 0x4c416f82e1023e) (w 0x1fc406f8231022e 0x16f41d140318ee2 0x6d40a68b25087e 0x219c16f82e1105e)) (q (w 0x95453b8795049a 0x442e41998f2a 0x24943df8be100c6 0x28bc171882f19ae) (w 0x1dc43f882310232 0x6d617882e50fea 0x9340da89d90299 0x40c0828a7705e2))))) (q (q (q (q (w 0x126422687950332 0x1dc401884ae8333 0x9343f885110fea 0x7d2018c469088e) (w 0x66c02e80d30cd6 0x4c41708925023a 0x37c0838001023e 0x13ec3fa8771095e)) (q (w 0x1fc424c8031000a 0x111c1268397089a 0x41408b403188d2 0x664018810301a7) (w 0x38c4c484b10f2a 0xf6c22684a3090a 0x3fc10080fd00a6 0x5843ca40318f66))) (q (q (w 0x472071c0fd0402 0x37c602410781be 0x1dc1018a968333 0x4cc06f8b610ce6) (w 0x3f43ca8add0c3a 0x14c10080ff0062 0x1460dc8050836b 0x11f402881051821)) (q (w 0x12c41cb836d0332 0x1e540da84e91312 0x804018805301fa 0x3fc029803115ba) (w 0x14621486d08063 0x3fe1ca83891131 0xb8c177854d1431 0x2dac08341b585be)))) (q (q (q (w 0x6d42e185590ff2 0x8c430e8475087e 0xe541c4805101be 0x133c10080510962) (w 0x38c02980310946 0x10a421a8398836b 0x155c1078cbe8373 0xe241ca85730a02)) (q (w 0x1e3c0ca83fa83cb 0x32443b8815703ca 0x1e2c3c487850932 0x194c320866d0d7e) (w 0x80407e8773104e 0xc423c80510962 0x407187f100a6 0x37c06982e081fb))) (q (q (w 0x1f0c0ab877e81a7 0x1740fc81f5042e 0x1dc4069819b020e 0x1fd400086530cda) (w 0x3fc10084930fe2 0x11e402884b101fa 0x34e01880e300a6 0x153416e810312f1)) (q (w 0x80453985f1071e 0x34c0dc84b101fe 0xc40da80e308f2 0x1c42018c4cf00a6) (w 0x4e426e40538002 0x466640d387de 0x3f65cb811a81c7 0x1e6207fc1250eb1))))))))) (q (q (q (q (q (q (q (q (w 0x44cd41038572 0x45c180811c820f 0x15cc299859e832b 0x10fc0288c30836b) (w 0x426541b98062 0x80600084c683cb 0x120211ac0010991 0x441642558002)) (q (w 0xae600083a4851b 0xea2180c001074d 0x44cc436d8002 0xe3e00088888713) (w 0x194a1ccc0010969 0x438743a38002 0xe9e0008714874b 0xb421d4c0010c31))) (q (q (w 0x453e42d18002 0x10d60008a1287b7 0x2012226c0010ffd 0x434b44798002) (w 0x12060008c3688fb 0x2182242c00118a1 0x44e744938002 0x128e000863c892b)) (q (w 0x32c2257c0011965 0x43b544b58002 0x13160008ce8897f 0x19a2263c0010b61) (w 0x459a44c98002 0x133e0008d3c8997 0x3452269c00119f5 0x469844fb8002)))) (q (q (q (w 0x14460008d668a07 0x340a28fc001102d 0x46a7452d8002 0x153600088dc8a87) (w 0x30a016c0010059 0x408940c38002 0x15460008d488227 0x9722b0c00115e9)) (q (w 0x4053425d8002 0x29e4a981b88003 0x167e02e805f10d9 0x27722d8c8c10f49) (w 0x33d42d245b792da 0x123c2db45698ad2 0x354251448f8fb2 0x123c20180308b6f))) (q (q (w 0x4e439945bb8fb2 0x21c402e81f5042a 0xb3c1a886830772 0x357c45a80d50946) (w 0x16ec30286090f2a 0x15dc24c861501f2 0x1ecc24787d90062 0xba07cc46109ba)) (q (w 0x4fc09e8531063a 0xbe2bb84611692 0x1f640188ad7125d 0x1d41af413d891e) (w 0x3e43b8813d0772 0x15dc337802f0ebe 0x1f64018846109ba 0xbe3ec8323091e))))) (q (q (q (q (w 0x187460587e11739 0x11bc29885fb0c0e 0x123c3ec802f12a6 0x1d600f8176805f) (w 0x140207cc6110c39 0x30ac25b81b90aee 0x6e655c8afa827b 0x27ac6938277191d)) (q (w 0x112c22886a0859f 0xd7e13b82ba86a3 0x112e1aa81a30925 0x253c214893114b9) (w 0x2e9c3b84451887e 0xc1c249c297091f 0x149426e44a38906 0xe142c8450194b6))) (q (q (w 0xf2c35f86e5046a 0x17fc2988af6870b 0x127411a43cb8c06 0x2f3429a45bb8782) (w 0x17162bc8b588a6b 0x196a073c0e71935 0x7ca2e9c2af1886 0x10444da417d82fa)) (q (w 0x17be2ba89a883e7 0x2e622f8ca0d03ce 0x158a2fac0051016 0x60c29146138346) (w 0x5f60be80108307 0x148e34a866d1a49 0x3222e2c0710b89 0x40623184d90202)))) (q (q (q (w 0x1856076860d1689 0x309a30bc3911599 0x1c635402b8056 0x18ee0cd82da8c33) (w 0xb4227dc2fb09f5 0x229c180463d8346 0x2632320c3c503ca 0x2f121a2c345067e)) (q (w 0x1c144b2464981e2 0x195e5748c008ca7 0xa3a32ecb651175 0xb6408e46698566) (w 0x3a432b829285b3 0x1fc423085cc8caf 0x19de588814c8cd7 0x29c615859509ad))) (q (q (w 0x16562bb8575087e 0x167c49a888b0c21 0x16c43b8820b185a 0x16ac560859500ba) (w 0x1e941f88733005e 0x1674204840507c2 0x1fc44b6842b0bf6 0x16c62c6866b0b9a)) (q (w 0x98418c81510351 0x269401e81d10142 0x16b42d984f309ea 0x18dc12a8c810a7e) (w 0x1aa435a890f11e2 0x2861aa84e10d4e 0xd5405085b10571 0x1f1c3d283bf0a76)))))) (q (q (q (q (q (w 0x144c20287b307fe 0xbc1ab842b0bf6 0x1fc42c6896d07c2 0x1472050c66b0b9a) (w 0x281430684090266 0xd5c2158597080a 0xf8427583e712da 0xbc2d58ac10b2a)) (q (w 0x1fc42c685cd0cd6 0x10fa050c0a10f9e 0xbc2d580a1059e 0x1fc42c685cd0cd6) (w 0x2840288a5a8143 0x1462c687f112da 0x1fc4028812909ad 0x1f446940a18cd6))) (q (q (w 0xaea094c0870296 0x8ca094c12919c6 0x17fc2ef814b00fa 0x114409441a9810e) (w 0xc5456b83b90352 0x2d2c4a980a1027a 0x165455f80a709ba 0x14426b8abd0a66)) (q (w 0x1fc401785ab1582 0xbe2c685cd0cd6 0x1cc2028c31706d9 0x305c26d40a1842a) (w 0x126461741298272 0x1fc4768964827b 0x2a6a0d4c007000a 0x13243b9426182b2)))) (q (q (q (w 0x98215dccc70f16 0x1c1c3aa4319805e 0x2382215c02f0f12 0x135e017845182b2) (w 0xbc18344f585ca 0x14fe0028aae8a3b 0xea22c6c2ab0e79 0x6cc6874595919a)) (q (w 0xc6e18d83a48b2f 0x125a2d6c60915c5 0x15d42d345b186ca 0xd7c30145cd8a56) (w 0x1b6c1d4435f8bf6 0x82403a82068bbf 0x19ae057825880eb 0x50233dc3d30469))) (q (q (w 0x274122414188e2 0xc1c141828704be 0x87c10d86950cfa 0x91204ec2610746) (w 0xf140f2424584be 0x11c60c0852084bf 0x16fa199c27f0665 0x254c26c4521823e)) (q (w 0x7e410c83d88d03 0x1bf44d7421983ee 0x1ba40bb43d98d16 0xbc2df4177841a) (w 0x1a1609182eb0d07 0x2c1a344c52509b5 0xcfe1dc83bb067e 0x1a364ee8461014d))))) (q (q (q (q (w 0x982347c5830225 0x177c2a24697841e 0x177e14f87928a8b 0x1a7e30a81bf1521) (w 0x952168c24105a1 0xd9467946a787fe 0x3cc5508be88d53 0x26841f940f3800e)) (q (w 0x1efc1b187a487e7 0x85404b873286c7 0x8ec24a46b3841e 0x1f8c29246b7851e) (w 0x1b0e5ba80528a4b 0x251a365c8bd0f69 0x1b465a48a2d027e 0x12a230bc3870c2d))) (q (q (w 0xbec1d344a98aea 0x127c11c46d3805e 0x2f8463c87b88daf 0x1b9e10b82608db7) (w 0xc02374c1391ae9 0x61c5b346ef8792 0x1bee1578d2a8def 0x47237fc07d0235)) (q (w 0xbdc3b1824f122e 0x99c2ad470198c2 0x3c407480ed0012 0x99e17b87630ec2) (w 0x1d9413387010ec1 0x1e52133c2fb05f2 0x99c4ff82f71b12 0x186404689b884cf)))) (q (q (q (w 0x58c321408d8b0a 0xe1c1dd4643829a 0x8c4b943bd877a 0x25e40ee86f68e03) (w 0xa3c14a85ad0c12 0x108c3d241dd84a2 0xa544d9850509d2 0x17dc22145ad84a2)) (q (w 0x171c38086bb0def 0x171e128828f0c12 0x171c31c85810f49 0x26cc55485ad1366) (w 0xc544658c2a8b5b 0x14cc2bc85a68b8f 0x1aee15982928c73 0x15e461a470382ce))) (q (q (w 0x1c262c288848e0b 0x9222d8c60b0b61 0x146ce470b855a 0x1c462bb8b768e1f) (w 0x2b7a1f6c57d07d9 0x145cd471381b6 0x120e31384828e2b 0x1712033c58300cd)) (q (w 0xbf440f45c58362 0x19ee312867a85fb 0xb212fc62504bd 0x15cc2b4402d8c42) (w 0xe1631283848ad3 0x1c1a073c60f01cd 0xbec5e0462185ee 0x188e3118bdc8e0f))))))) (q (q (q (q (q (q (w 0x133a347c5790d1d 0x99c6a044cf85ee 0xe8618883a08e2f 0xc92396c00512c5) (w 0x47c05b43258c16 0x142e187850a816f 0x1972225c2f70895 0xbdc342465d8b0a)) (q (w 0x3ce30780f28d0b 0xf42354c57d0d51 0x3b426143d185f6 0x5be304816e8987) (w 0xfca251c6270945 0x1c34f43f38622 0x158631485608c4f 0x184a148c2911369))) (q (q (w 0xbdc27c41d183a2 0x148e17d852289f3 0x20c212ec12504b9 0xbc184461380da) (w 0x1a7e0b486ba8613 0x6ee0dd857f0411 0x1442016c5e30059 0x182c2f545118c3e)) (q (w 0x187e31286408bd7 0x1542320c6571a5d 0x15d412145518c4a 0xfce18983f28487) (w 0xa42312c60d0c4d 0x17346b54291864e 0x976314825c8b9b 0x1dc2313c0e10e19)))) (q (q (q (w 0xcb400446298e12 0x32dc65d844501d6 0x16e421d4657881e 0x1aee06a87548877) (w 0x199426d86b50279 0x4f62258829077e 0x307a225c60710fd 0x85439346659872)) (q (w 0x1eec36586c28ea7 0x316c22646c38f6a 0x1d8e2c28cd28ec3 0x1f6c3a582a10f05) (w 0xaac3c942a18f7e 0x61416a473b8e76 0x6cc03a417382e6 0x6160c289e48367))) (q (q (w 0xd8c16acc3f0f65 0x1dca1b1c7a50faa 0xa7c3e945df8bbe 0x15443e947658efe) (w 0x16fa3b5c7a30f7a 0x351c6cb476f8442 0x1e6c3cf873d0f46 0x1d2c1ec87d48e7b)) (q (w 0x1e660988a508f2f 0x2cda3ddc3c50f49 0x1c9a3e8c42f0fc6 0x48e69987550246) (w 0x18e23ebc3c50f1d 0x159c0da422b8456 0x18e63b685be836b 0xb2c01e81cb0355))))) (q (q (q (q (w 0xcd407d403d859a 0x894114814c81f7 0x33ac1f786d08357 0x305c1f883f28397) (w 0x28b4597894107c6 0x28f42fb85ca844b 0x13a40588b0b04a6 0x2c2c12984131b26)) (q (w 0x15d43e88abe8163 0xc32e42298a4e 0x1df448487cc87c7 0xfce1aa82b887df) (w 0x33e06782750191 0x1e7213ac2eb0ea1 0x68c26546d18346 0x1f461e48a268f3b))) (q (q (w 0x77e0f481df05b9 0x7a606a82eb0995 0x9e23eec00517f5 0xe242268c5d093e) (w 0x1f86155873484f3 0x18ca3f1c5ab1581 0xa6414d8b47033a 0x30941c885ee833b)) (q (w 0xcec40e85928c67 0x181440c433b8672 0x117421f47e589ce 0x4943a0445d880e) (w 0x4843aa47418e6a 0x1e2a095c7410256 0x1df23a0c78d09c2 0x8c1f147e9981e)))) (q (q (q (w 0xf8e03e820d16b6 0xc523f5c1a305f9 0x272a1a2c6bd068a 0x5044a946bd9372) (w 0x2d5c1a483148283 0x1fb606e870c8693 0x2c723f8c0e1022d 0x47c47747f58b02)) (q (w 0x16562ca85928ff3 0x3223fec58113d1 0x24cc14940c9884e 0x1db63b682608fff) (w 0x24123fac5270fe9 0xcac08584ed00f2 0xa442ad410b8ffa 0x1fd4085817114ee))) (q (q (w 0x5c60028c528217 0x2d0a148c4610cdd 0x1fd62bb832b80f2 0x3562402c39d0b59) (w 0x42c149828f13e6 0x15f40d0480b8fea 0xff42fb828b0c36 0x42c03c880b006e)) (q (w 0xca440287f50522 0xde33784651286 0xdc2ad835b0629 0x119451583bf0ffe) (w 0xe74133844d0cde 0xde3378447005e 0x99c01b82970ed9 0x1fd40f7802f073a)))))) (q (q (q (q (q (w 0xefc11b8314806f 0x11941ce8267089a 0xca4515855b088e 0xdc034802f0cde) (w 0xc1c10781ec8343 0x1e6460a41ed8616 0x7b434988590402 0xf7c02a81930716)) (q (w 0x27240e3814d1572 0x28ac2d68447081e 0xacc0d0866f1286 0xe741338297055e) (w 0x7bc148802f0006 0x19941474037806e 0x1fd408589430526 0xa4c138828e8327))) (q (q (w 0x64c3fa810b15d2 0x22c1dd4037806e 0x19bc19483fd004a 0x161403d816b0416) (w 0x1efa03dc7f50522 0xa4403d8771006e 0x161466a40378ff2 0x22e21680c880f7)) (q (w 0x3362064c0030d8d 0x2bf42ab410b8afa 0x24ea0c9c57d06d2 0x29ec21f41a18292) (w 0x208442d825e838f 0x8de036881283db 0x99e1df89dd0db5 0xc5419e843b14dd)))) (q (q (q (w 0xc545758575144a 0x18cc55c8a2913d6 0x2c145a142718a4e 0xc52148caf31772) (w 0x11a421f4307877a 0xcf63028cce8653 0x7021adc407087d 0x159c2b485a503f6)) (q (w 0x15dc302833d06ba 0x2c5430141c187ae 0x116c1ad433d8a66 0x1cc6c98008877b) (w 0xc1a1fecd6900f2 0x4cc46d4307864e 0xb640118bbe880f 0x1f9448180f685b3))) (q (q (w 0x8d2216c4e70c0a 0x5ac347443b8d82 0x4e410482050f7a 0x14ce0178cd100d6) (w 0x114440680af1359 0x8240b580710012 0x8843e985791232 0xbdc01785330e62)) (q (w 0x1c243c982c701a2 0x155e47c819b041e 0xc041e386b10f79 0xa640a28631002a) (w 0x5fc04d87810706 0x167c0a782830512 0x1c243d180d1040e 0xe8c33e8781041e))))) (q (q (q (q (w 0x1e4c17b83a90d56 0x47c32f82b8802b 0x8843e885bf0a7a 0xea435588cd0792) (w 0x4d447b84508137 0x26c3988cd1023e 0x66c38487a31996 0x8243c085790fa6)) (q (w 0x26e0cd806b0a66 0x83c66882f70a41 0x1f3417b87310136 0x23e43c982c701a2) (w 0x27342df409b805e 0x27342ab420785ee 0x8843e98579002a 0x66c017809b040e))) (q (q (w 0x1f340cf88f9034e 0x1e4c16382c901a2 0x26e09f8224802b 0x69e62389531b09) (w 0x81e30586a90bd5 0x113424d83c30d41 0x21642dd83510712 0xa9c1304209874e)) (q (w 0xbc06142258426 0x986344884c8187 0x206a144c2150d09 0x15e42a942a78702) (w 0xb261b486cc858f 0xe9a17bc33f09b9 0xbc265433f805e 0xe9e135887c86d3)))) (q (q (q (w 0x19721e1c1250dad 0x11c2027c8bb009e 0x166c4674337866e 0x24c44ca855503ce) (w 0xebc28441e792ba 0x1c421d7c5ef0a4e 0xf54562431f863e 0xea601783a888a3)) (q (w 0x1494238c85f1691 0x14262c08bc88997 0x1c62290c9251051 0x271c3ec4525842a) (w 0x1fc57d870e8a67 0x5622a9cb6b0012 0x8f40184159805e 0x2ae41ad8314847b))) (q (q (w 0x155e4fd87d88aab 0x33aa2b4c6af0601 0x1f62256c4ad12da 0x2d343ec459b8c12) (w 0x16ee5cb811c8b3f 0x3e22b7c56f0b51 0xf8413040f98b56 0x15dc1f083b884c3)) (q (w 0xa460f782908b7f 0x1f622f5c9e70fb1 0xbc2ca45f78fba 0x90414c803c8b2b) (w 0x89c641403d82fe 0x143402f8cac8c13 0x9be13787d88c63 0x96a207c40f0fb1)))))))) (q (q (q (q (q (q (q (w 0x181c3ec425b8b56 0x92e12587d88c0f 0x1f622edc5db0fb1 0x172c3ec45c98b92) (w 0x181630287d88b97 0x13b2273c4e70fb1 0x170c3ec44ed8b56 0x16d62da87d88b87)) (q (w 0xc2a2dcc5b90fb1 0xbc182430b805e 0x9662d58258860b 0x79220bc5ab082d) (w 0xbc10041e5805e 0x17ce01785f28403 0x1f62206c40d0fb1 0x16f43ec44138826))) (q (q (w 0x164601785908b7b 0x8d22c7c02f0b1d 0x16ac3084235805e 0x94612887d88c23) (w 0x1f622ecc5d90fb1 0xbc2c9425384a6 0x197601788548b27 0x2542275c5ab09d5)) (q (w 0xbc1c4465f8b56 0x19964fb87d88713 0x1f62344c9b30fb1 0xbc4d3468f92e6) (w 0xe8e01783a28d53 0xe92029c02f00a5 0x28f43ec43a5805e 0x1b1e2d58ab08d83)))) (q (q (q (w 0x1f62366c5ab159d 0x2ba43ec46d79616 0x45601781148e23 0xa8a3eec9c90fb1) (w 0xbc33142a3805e 0x1e863d087d88cc7 0x11323fac5ab155d 0x16ac56c444d805e)) (q (w 0x93612687d88ff3 0x2f4a3ffc02f11c9 0x16ac55e48058b56 0x203e5f787d89017) (w 0x11e240bc5ab11ad 0x24543ec4479805e 0x121601784849037 0x1f6240ecc750fb1))) (q (q (w 0xbc11c481f930a 0x1bae37587d88473 0x2cf216ec2dd0fb1 0x2e343ec48278b56) (w 0x125601784949057 0x1f62416ccbd0fb1 0x16ac566482f9976 0x12fe01784be9063)) (q (w 0x13122eac02f0ba9 0xec43ec44c5805e 0x131e01784c68763 0xafa419cd2d0fb1) (w 0xbc26442bf805e 0x20d60178cde8993 0x228241fc02f1a2d 0xbc2814843805e))))) (q (q (q (q (w 0x147e017851e8a07 0x3582425cd830fb1 0x36343ec48558b56 0x150e017854290af) (w 0x1f622a6c02f0a99 0xe843ec485d996e 0x44e01781128743 0x1f621bcc3790fb1)) (q (w 0xbc27c44318862 0x10e2d5804289f3 0x1fda3d4c5ab0f51 0x16ac2ad47f78b56) (w 0xf361e687d88ab7 0x21e7c5ab079d 0x20643ec4001805e 0xc601887d89033))) (q (q (w 0x41a408c8110fb1 0x16ac47d4107805e 0x42608487d890bf 0xb3a0b7c16f0fb1) (w 0x16ac29f42cf8b56 0x21862d58cf08a7f 0x2b2a436c9790fb1 0xbc29148738b56)) (q (w 0xaee01782ba8a47 0x2dea43bc5ab1861 0x16ac647487b8b56 0xb4601782d090fb) (w 0x188204ec02f0139 0xbc2a24621805e 0x18962d586248a8b 0x1f622d6c5ad0fb1)))) (q (q (q (w 0x16ac653444b8896 0x1ade01786b6910b 0x185a0eec1dd0fb1 0x16ac54946178b56) (w 0x22262d58b1e910f 0x1b0e01785ab0d85 0xc6a3b0c02f0ec1 0x336c3ec431b805e)) (q (w 0x1bee37d87d89117 0x9e2380c7010fb1 0xbc31c4279805e 0x7a601781e88c73) (w 0x1f423b7c02f0edd 0xbc31e47d1805e 0xd0e1a187d88c7b 0x1f62058c0b10fb1))) (q (q (w 0xbc19d41df83be 0xfbe01783ee8677 0x89234bc02f0d2d 0x16ac1144225805e) (w 0x1e76017879c8453 0x1f6232bc6570fb1 0xd243ec47e58fca 0x10b621687d88693)) (q (w 0x1b9a1fec3fd0fb1 0xbc3b646e7805e 0x10ee017843a8edb 0x1f62104c02f0411) (w 0x16ac0b843238646 0xd6e1ad87d882e3 0x19aa22ec45d0fb1 0x9c43ec466b8b56)))))) (q (q (q (q (q (w 0x71e0e387d884e3 0x1f620e0c1c10fb1 0x31a43ec43bd877a 0x225e6bd87d8911f) (w 0x79a017c02f0785 0x8f43ec41e78b56 0xf0e2aa87d8847b 0x1bc223fc47f0fb1)) (q (w 0x50421945558e3a 0x10ce412878e8283 0x22045c784691881 0xbac26b45ab856a) (w 0x1416c861c8de3 0x1ad444d83a485b3 0x1e9c3db8caf04aa 0xe2235ac0f101a2))) (q (q (w 0x1ad460a86a910a6 0x46c08f80d10332 0x5ac2bf858500ee 0x3c440383ff088e) (w 0x1aa60118443180a 0x2763bb809d0f59 0x9543e783550f49 0x27fc19f86b9013a)) (q (w 0x1aa452b84610706 0x110c40383ff1112 0xb0c0a7816b0046 0x46c08f80d1000a) (w 0x15fc2c2857900ee 0xb0204ecc0501e2 0x243429a884f0bf6 0x23f413582d3104e)))) (q (q (q (w 0x66460282930d1e 0x295c04e85830af2 0x1aa603b811b0272 0x8140d082f510e5) (w 0x1ad663b841685eb 0x134426a839b1281 0x15c2b686b5087e 0x66400282f5035e)) (q (w 0x16141ba85790c36 0x4e404e857f0006 0x3c403b811b0d52 0x8843924057980a) (w 0x1f3c3d287d517ee 0x6be19f86ad0632 0x180c14e851306c1 0x5640d786e5052e))) (q (q (w 0x11841338443062e 0x27fc02b80310bda 0x295c09c874b0d52 0x15e403b811b023e) (w 0x3014078857f0b0a 0x10e41a5802480af 0x41a0d7cd6508ea 0x111c287843f07fe)) (q (w 0x27fc3df83890472 0x3442c28579182a 0x47c60280f10332 0x15e03b811b00ae) (w 0xa5c16986970409 0x15c1498d8911fa 0x46c08f8c05013a 0x1dc16c405780ee))))) (q (q (q (q (w 0x35343df405780ae 0x41e02b8008813b 0x1d120ccc0e901da 0xa7c14e87cd0652) (w 0xb943358c9109ae 0x9f45b78b4f05c6 0x200408f819905f2 0x6646034205820e)) (q (w 0x21fc2fb4205840a 0x664083889d040a 0x81430687ce840b 0xb4e29d8362840b) (w 0xdb216cc29d09ad 0x110c18b87a505aa 0x47402e82d308c2 0xcfc356860f0a76))) (q (q (w 0x14b43df42d385f2 0xbd63d282d50e66 0x149c1a0844308c2 0xbe419f86ad05a6) (w 0x183c29d811d00ba 0xb54028844285a7 0xcfc356854d088e 0xa7c3d280518a76)) (q (w 0x15c28982d30fb6 0x1ac02e889d05f2 0xb4e0cc860f023a 0xca60cc889d0f49) (w 0xdb42d383550f59 0x10d418b83bf0b16 0x83c08e805d0886 0x4dc26a87968697)))) (q (q (q (w 0x111c39982f50442 0xcfc07186ad0696 0xbe4194805102b2 0x174400811f113a) (w 0x186c29d811d00d6 0x14616981990c1e 0x1b6c1f9844d0f4d 0x111c2308ab9106e)) (q (w 0xca617c833f0d5a 0x10fc1a5c4090cbd 0x1c8c110879e86c3 0xc641078329106e) (w 0x1443ed83611572 0x200408f889d05f2 0x183c08e806b00ba 0x14616981990b36))) (q (q (w 0x1f6c17cc8470e95 0x14414b829f053a 0x2cc5f8405185a6 0x814028861d0406) (w 0x15c0cc8107023a 0x7fc27a82da80a3 0x36241278ad3052e 0x47408f87831192)) (q (w 0x15c02880091002 0x2f62028c8950332 0x15e075860b0822 0xc03881bd02ed) (w 0x37444940b38afe 0x83c59586c4820f 0x10520bbc38f0402 0x21dc21f41998096))))))) (q (q (q (q (q (w 0x2d605a810c83ff 0x6640e280510385 0x1d5a086c1e10a92 0x1e2a0ccc75908f2) (w 0x1d720f0c78d08f2 0x3152101c7bd0976 0x1fdc21f42058a2a 0x1e243c3838885a7)) (q (w 0xd86120863c8653 0x1ae442c84bd06a5 0xc3c6ae4353867e 0xfce06e811686eb) (w 0x11fa21cc11f09b5 0x181c626447988e6 0x4fc670447f81c2 0x11fe099847e8977))) (q (q (w 0xd7a25ec76709b1 0xb2a1afc33d0a62 0x4943c44015802a 0x80c3d844d18e9e) (w 0x1d4437887848407 0x6c60d8876289ab 0x1bd436a83330839 0xa6414d86510c5e)) (q (w 0x13d635d87a68667 0x10dc06580331a6d 0xa1400982828067 0x32e231843e8027) (w 0x181c3d08819105d 0x10de1168632850b 0x148a296c2e919d9 0xa7c28e453180be)))) (q (q (q (w 0xe8c34a83048a93 0x1e0c5e3874a8af3 0x17b614b86b68b17 0x44a328ca510011) (w 0x156c089466b82e2 0xf4c11085908d2f 0x1ade08987be8d53 0x83235dc6e70f1d)) (q (w 0x8d2027c585009e 0x80c3c946d5982a 0x181427485ca8407 0xe8c3188b7e8b97) (w 0x2d2454f44c7898e 0xa4a187c313061e 0x1bc60a582af193a 0x119a2e5c5cb0b91))) (q (q (w 0x2bec36c85a50716 0x111c57d438b8aea 0x1bd658781b88db3 0x2bea0d6c1cd0359) (w 0x11444a0471d88c2 0x1d3e07881dc88a3 0x20523abc03113b9 0x16041938afb08b2)) (q (w 0x1bc4381814c8ecf 0x166c30684ec8de3 0x1e5e60b89dc8f0f 0x14be29782b31109) (w 0x219c0a681670d1d 0x59e16e82ef05e2 0x27b41b2800f0215 0x19408e400f8afa))))) (q (w 0xb762be832a8217 0x21aa177c1311afd 0x3592178c4b10852 0x6ca214c43f085e) (w 0x1c4c5ff4147828e 0x6ce06d8007000a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1117019163707097185),(7,75566719221539875948454023),(8,50180425800181033961131493015947657256),(9,6288274916705013683695291581448232),(10,6369290704535133238451958136061979),(13,126455515504777),(19,3033022500816123363345640462213086264139325454),(21,5030634340138847922045896944132233),(22,1035928528602734689),(23,436899197003218973),(24,121510666289266),(25,547234787217611054777789186182),(27,136903090692231),(30,6368961373794408245402899765927982),(33,69521019991610430659281011),(39,70730204160225930347069582),(40,1532079),(41,3440702),(43,1058472920723120266),(49,123155504037921),(51,1040428282691068039),(58,71939572589096243238879400),(61,932345739992227975),(69,959382729845317768),(70,7637740264971633303691),(77,15100780689),(78,136354475475033),(80,1116971880478548015),(81,34457448261756137867935784),(82,544757697290793403921059741836),(83,8486515705333084176584),(84,954879131560116373),(88,1053956124540297330),(89,1058472368484507787),(90,66497856869814173953056908),(91,1013412730965786657),(93,1035941177348661382),(95,65289816399338940839116936),(97,30789479956497),(100,8634008573885799587975),(101,15101214873),(103,972877036053012616),(105,123709555286161),(107,1824007880823758854),(108,13288284243),(113,66524144861216),(114,827016490425324027076103684110),(115,8080516178031825715357),(121,8634062628076712738963),(124,1071985368805884019),(125,47189460052425859396275059923991371802),(126,126457931743392),(127,1053928081825996833),(128,8301845569073558265992),(129,1008919576698273825),(131,11745337483),(132,9187537010630480781426),(133,10335953031),(134,16846266539),(135,8301994203254759858316),(136,13577348635934461648913),(137,9150666050926625734753),(138,3383355),(145,123155772473377),(148,123709823811729),(149,123155772538913),(157,116562125750425),(158,37387782831934017577006319188285014030),(160,123709756219537),(162,222104838832168),(163,71939757272713061050212525),(168,31131758528153741401669642),(172,3383358),(174,14462490573459618586630),(175,1035946675377078426),(176,15101026461),(179,6899906535768206827634),(183,70729060313450380912541810),(184,837770147750010995),(185,72846414748439485005226118),(186,116010826260627),(187,323977893051483564146551718377937187373082),(190,50180425800181940729301195231133532202),(193,36271648864101102483046444),(194,12282372265),(196,10201538617),(200,9664077871),(201,9224435015573411848331),(202,1008902534268666008),(203,128103306305670),(204,579425457376087913271931486236),(206,960732746672498006682182737958),(208,131953543487632),(211,1085491219952566425),(212,8486430116046624153744),(213,98967926202513),(214,32038784983802034270830602),(215,614085967338288817964363923591),(216,932341891634405515),(217,113261375889555),(218,9187564045424129581225),(220,136904701501644),(221,1058448728581857422),(224,596758131813890283707076526194),(227,1126036261452791922),(228,100617259786279),(229,1121520013012082833),(231,1080987069898670224),(232,13429720619805338624043),(234,11585257898659300130863),(237,1053939631262097546),(238,102816619380850),(239,842273747243212914),(240,579425458482892557694504747046),(242,1585320401054597152),(243,4827795380056926136524839566237811),(244,50031738830877),(246,34155733468823775514845216),(249,127008291545235),(253,584378731421040985658298343599),(255,69521278381151396480745587),(256,1585320401323098144),(257,856729468851422489244722987090),(258,108203325485551235583762470),(259,8670987648569691291822),(260,123314012678913476434067481),(268,6125881982250684735367682497757198),(273,33851841631294956146851856),(274,279249018171949081),(276,9187564043225978699891),(277,1121528812326477993),(279,1085466478122434705),(280,12550643865),(282,1585320401323032608),(283,15503843473),(284,436899746759032864),(286,1013431426220671090),(289,75264524655623515695136942),(290,34456636623030742931537938),(292,101167352160403),(293,100617462112370),(294,1121520564580032626),(296,102816619585650),(297,100617327632498),(298,1558295504352788506),(299,1058469622188712090),(300,819754100241612915),(301,837768498751094899),(302,508960090314203165),(303,12987016787981637378080),(304,8892402623948269158560),(306,8486511180284925698087),(307,9187559533578030284881),(308,70730204155692638670381103),(310,12685074613),(311,1062978720179241074),(312,1121528813869990002),(313,10201014327),(314,927827290380279867),(316,539804122564168675934457020448),(322,1017933924792713330),(324,32438747373585),(326,1020099166546597742856253079584),(328,71939609680759817162260527),(336,13873068559294688067700),(337,1441184319908610073),(339,4021867634162894471208),(347,136901614207129),(348,1504246261309063182),(349,747786514375157185341655736334),(350,1121523315976560825),(351,1441182670238515217),(355,1085463728604979342),(356,1058472919917772939),(357,1414163272303001642),(358,1414163272303001626),(359,9187564043225643245683),(360,517946396431958042),(361,972879786375692403),(362,128657490829387),(363,14698537099),(364,279256165937053721),(366,15772278919),(374,1441283825912373280),(375,1286289),(376,123160135155916),(377,85772108693537),(378,100953940022974209282146318),(379,71939388297313485944258702),(380,136904768421912),(382,11142297321521979711530),(384,1504246261309030414),(385,12765845015779298992207),(386,1441185969646010416),(387,8781690627161794871438),(388,1441185969645944864),(389,1441185969377509408),(390,3099404326940413845510),(391,1085491219013042333),(396,34088618950688),(397,522480784197009458),(399,1085494517682487497),(400,132505044328583),(401,1121528813467607154),(402,8670956116774760267930),(404,554663030919910765789324984352),(405,15973605511),(409,61484056204830836598152633370943086636),(411,33853797224876791600390188),(413,279801350429790208583092281358),(414,9187564047073933918377),(415,3506238),(416,1049465170840576134),(417,14697775193),(418,1058466323519627468),(419,136903225057464),(420,1058472920589369458),(421,9187523502582323634291),(422,1080947483117223969),(423,136904298856608),(424,1837521980254421017),(425,2454456317570733495196165209276422),(427,16711950546),(429,14497259634),(431,616566986126374229275498168472),(432,4243233054552609906714),(433,100954161428942389411168270),(436,32989308600346),(438,1504245711217672206),(439,123708951330963),(440,10469253145),(441,579421832517504857890245132423),(442,1117015867454496920),(444,1017933924591100018),(446,1639371844329496620),(449,136351656902713),(450,15200626076826045120544),(452,436899747295903776),(453,8892371089405028728985),(454,10335953035),(455,29319845722915176140111904),(460,12987016787981636993041),(463,16106528815),(464,9187559539076864057458),(465,3539006),(466,3407934),(467,1040433231030558895),(468,3473470),(469,66499000698579723998519450),(470,4462655056206179551408873255616652),(471,616566986126441793165915979919),(472,1058472919582457970),(474,12214280217),(475,123709823844505),(478,16711852146),(481,136902889504882),(485,9187564034978970435768),(486,123709085573234),(487,8486484171884657164403),(488,4169216388078565064718),(492,8356949515742184425547805560668185),(493,1504253408134668358),(494,1085496166949920910),(495,116562259992721),(497,589330189346772639095532675242),(501,1085495067303846033),(502,129206576603275),(503,792356587177355422850800287776),(505,10738704523),(508,1008923428546789520),(509,12987016787981905813536),(510,1040450825162973298),(512,9187528014429362528439),(513,16779190479),(515,15100780691),(518,117112149532786),(519,14698569842),(521,14161174642),(522,11476877451),(523,981901281160478835),(525,1085468127255675049),(526,112443752355270242096021554),(529,15772278971),(532,1117015867722973336),(533,792349331851433204911765389344),(534,589330491615121019353628369010),(536,74961739721824905826025586),(537,1080966175620202557),(538,1504321033132965967),(539,9187564043224904753297),(540,123709823778849),(541,34155991763780352531103776),(542,12766200861180407021594),(549,127008291283058),(550,436897547735777312),(552,1058469622054510790),(554,119857236893723),(555,4427619444241717592088),(558,14295441522),(563,14564294809),(568,8892344074954693935261),(572,1121520014421336178),(573,87971467444358),(574,436899747295903769),(575,123709756252274),(576,53330005327897),(577,1441214007192444960),(578,32438814507037),(579,16175194158),(581,16779190318),(582,123709555343393),(583,127005942538286),(585,127005874397230),(586,32989308665882),(592,3431499767861029175324),(593,96722588789153246166351904),(596,1121528813870399654),(598,9187564039927443488925),(599,4464548963385447268384),(601,123160135155868),(602,4464548965584470523936),(605,123709554925713),(606,1013428677307007133),(607,481918149437308975),(609,120409141239947),(610,3579078221850168524829),(611,569514684466248475120794722346),(612,463901001410535438),(613,72846562295391917528318109),(614,1085498363892015185),(615,53330273763357),(616,1008908581581832225),(617,544997681010171936),(618,62266542601553249435058208),(619,34088887451680),(627,129208120270962),(629,15436898419),(630,15705333875),(634,8265123215508995792923),(636,15791237118816493502490),(637,62126433886240),(638,9187564045425740357849),(640,8892402623948336267424),(641,517946946456313882),(644,127558852665510),(645,9150670557278187004109),(646,8486322008206566809616),(647,8855419053355559501905),(648,4464621029226359275576),(652,36573880323514957748928556),(654,1441185969646010400),(655,4169432578454475628561),(656,91282754466637057448337422),(657,15975704552955713945614),(658,684626311486234648),(660,10335903790),(662,61479228978963046655519744161149763624),(663,9187518980838674210931),(664,130872971837425347853549585),(665,15973834866),(666,131957033582760),(668,120960977428627),(671,837770147146031219),(673,106394622638973023098249248),(674,481939041164967978),(676,11806461176817912307744),(678,544992735422562360),(679,856720401243413320762238025787),(680,4169401058206027333664),(681,65288894165727941791703178),(682,91280319496422626523660302),(683,16175161458),(685,119860660068467),(687,981870487184031777),(688,36574175444400737421295648),(690,136904298414215),(692,1945599024791339022),(693,75264524673627467636146349),(695,72846414752957380297097388),(696,131957301944492),(700,34088887451696),(709,11437801064399148204054),(710,927825094242844729),(711,1657386792527921200),(712,1657386792527724592),(713,1657386792259289136),(714,508963937866727472),(715,8781708621217057087630),(717,16845856882),(719,132506654826610),(721,9150670557278186627245),(725,136901681406105),(726,102816619053134),(728,1058466323049865370),(730,138005152817266),(731,27808651491857247890653213),(732,134705409843314),(733,126457931743386),(734,134704335839346),(735,1085491219147604110),(736,1117024661197414432),(737,124808731189362),(738,132502896615563),(739,72846562295391370188783792),(740,1126034061355532402),(741,1099004767009914994),(742,5030634339535233643548362099196080),(744,69520097640890996618215539),(745,9187564043223428407462),(746,113652751966364216383176756),(747,162181455118376),(748,136905641074802),(749,136905640812658),(750,1121515068766748853),(751,1116994974383554617),(752,70729798237268071574257802),(754,9664602161),(757,15772475506),(758,824191721117523994),(759,1121528813870252208),(760,1121528813870252205),(761,1693419987324829752),(762,1035941176275222675),(763,126457662824562),(770,16846250098),(771,16846119026),(772,1085496714558021798),(776,1130532163961700467),(777,15101190289),(778,129205167079563),(779,9224430497679931687027),(780,1071953480082743435),(783,34155733468823776454246414),(784,1441184320109936669),(785,11806461176816637050897),(786,8670811987839701573747),(787,14698127513),(788,113811266027566),(789,3099395317538511470598),(790,16778911919),(791,224853617901608),(792,69520835506133846053937167),(793,1121528813870227632),(794,15973703867),(795,3449191),(796,8855220860884745682976),(797,846779546229489707),(798,481917599077490714),(799,3547451),(800,102816686727323),(801,589330187723301519778324537516),(802,3514641),(804,120960977551547),(805,3514653),(806,216057524879400),(807,16175161563),(808,87970729304202),(809,1035928531555958927),(810,3187043),(811,15503941746),(812,1666466566462398514),(813,1121530463808970936),(814,1441184870067208224),(815,1121523865061326963),(816,120409074057386),(817,2213825487468602064910),(818,9224489053821406429298),(819,9150593983438795636888),(820,136901480038569),(821,614090803521065538154591576161),(822,3547439),(823,14497210503),(824,1396182408629731366),(825,96218006110347),(826,1085496717980950733),(827,8892389088408227872910),(828,3449143),(829,12987016787981905428497),(830,3547447),(831,3383611),(832,1013430327178756256),(833,34088887386144),(834,32438814482449),(835,13208332681418425950255),(836,15973441650),(838,9187514500330670375112),(839,102816619479154),(842,3547457),(843,614090803521209666537343836257),(844,16040878255),(845,222656742391880),(846,129204361674891),(847,136904701305001),(848,224306009833544),(849,224857711607857),(850,3383631),(851,1558361475654434842),(852,1657386792527863825),(853,3481935),(854,3514703),(856,15100756121),(857,7674566187578493902895),(858,594279228978066643760893263987),(859,9150666050929377599622),(860,3514715),(861,72542411644928236928229408),(862,130855844044939),(864,101167351881842),(865,579425459884845125990410076198),(867,1040433780785995891),(869,8634112177563386011744),(870,136903225057395),(871,3481959),(872,8634004010904221769771),(873,3506223),(874,106393737249302876437217312),(875,14496718962),(876,15503843417),(877,1080987069696835665),(878,4021867640762111950892),(881,614091106047884545614090428616),(883,508940846511808544),(884,15100690577),(885,1099002566443196530),(887,12322933991431280402446),(888,1121499123834781831),(889,3449203),(890,136905372786895),(891,136905640951993),(893,136901480063090),(895,13892968608),(896,896319142465953906),(897,136901479964807),(898,1085468127255666827),(899,1360149213027319846),(900,113811266068650),(901,100617461899411),(902,10537353369),(903,1035930730914758803),(904,102816686727282),(905,10537296017),(906,126458535723155),(907,747786513489713412628992614414),(910,136904701649103),(918,1035928531287408787),(919,14832803987),(923,15100780686),(925,1116994972370288697),(926,5030631862445306618670890688569376),(928,8634112156672665083962),(935,120409074098290),(937,1008885487811043375),(939,9187491978484242825330),(944,7600707130046896652320),(945,932341891634380939),(946,1117024661197946937),(947,127008694198414),(948,11437499272096421175334),(949,614090803299794646622169186336),(950,8855220860884745650208),(951,508940846780121105),(963,16846184635),(968,68010120971493781082849418),(971,1121520017039065233),(972,10537279623),(974,481918149437284378),(980,119856365101171),(983,74961665903322865249484944),(989,113257281757265),(997,108864067543182),(1000,1657386792527716369),(1003,8855274878243026100282),(1006,15772278898),(1007,12322934001327489499206),(1008,702645112874147868),(1009,1121528812863561843),(1010,1058472916428152946),(1011,9150621011627119288416),(1012,8634112154473641828406),(1013,91277847448039477437923375),(1014,10537345163),(1015,9150593986187708997784),(1016,14698152093),(1017,3383599),(1018,837770147146121331),(1019,950361788238839923),(1020,75264487744112722489966707),(1021,75264118786715449453822086),(1022,1040455772629557383),(1023,1441184319573041169),(1024,12550668435),(1025,11745304721),(1026,69520097640890996618289267),(1027,14094229639),(1028,11745362055),(1029,1121523865396904051),(1030,12282380345),(1031,9224493557420899377266),(1032,120960977551474),(1033,15503843470),(1035,121510196109427),(1037,9150602976892477169778),(1038,15973703794),(1039,14698610802),(1040,1441214006924009504),(1041,8855419025868775497821),(1044,11142315338119512449038),(1045,75566202600093828680663154),(1046,8670816494190054449266),(1047,14698102898),(1048,9224435015573008892019),(1049,100617461899378),(1050,1441182120080048145),(1051,1130536013192077488),(1052,109962371203209),(1053,1712329),(1054,8892366588004559020166),(1055,2914855805465093472273),(1056,1040427182172815494),(1057,2213825487468333629454),(1058,1044962122311065775),(1059,136904768422041),(1060,15772377263),(1061,15772016754),(1062,1085491219751624864),(1064,80273946492974),(1066,69521020050158875686846579),(1067,129207717552242),(1068,3514721),(1069,2892097),(1070,14697980018),(1071,75264487744115471537471603),(1072,1044962120431878259),(1073,3383643),(1074,130307229155533),(1076,10537361542),(1077,14832779468),(1078,842273747041992818),(1079,1071985368806056137),(1080,3481903),(1082,8781442908838840983698),(1084,56826413423925238221193362),(1085,1103481976277581939),(1086,134704335847539),(1089,1117015865104793657),(1090,1121523862913581171),(1091,75564763627946491797192819),(1092,981904029939548275),(1093,842273745229897842),(1094,14698610835),(1095,100616455217266),(1096,12550627462),(1099,120406120915058),(1102,13892968602),(1105,14698152083),(1108,9799082127),(1111,136905573990457),(1113,1040432130981970062),(1114,10469482555),(1116,1035930179346415677),(1119,1058466873409659027),(1120,79170139185167),(1121,14497259667),(1122,14295441555),(1123,614091106047884545611942690984),(1124,102816686727315),(1126,3481969),(1129,833263249520951440),(1130,113809252540554),(1133,10738704531),(1135,1126002723596443802),(1139,1918659564040838266886),(1141,837748151007264784),(1143,13892845703),(1147,136349642858551),(1150,100617260753031),(1151,132505379938511),(1152,1035937327380496551),(1158,833262149740863630),(1159,3416427),(1165,1008925625757204537),(1167,12550561934),(1170,131951059410991),(1171,13892796551),(1174,15101190345),(1175,123708951331019),(1177,936862535503896711),(1179,1720521),(1184,15101272268),(1185,14094557319),(1186,8043730777923791315082),(1188,12282282035),(1189,136351858401432),(1190,15101165766),(1193,123709890977992),(1197,75566497644411818020651146),(1198,113813011087535),(1202,1035928531555958918),(1206,132506252378321),(1207,87971266175115),(1210,123709555318944),(1213,1013429776415981724),(1215,123705394077835),(1216,13892845707),(1219,13691830425),(1221,123707608735891),(1231,75566497793053148128592076),(1237,123705595469969),(1242,15503868111),(1245,115461137309838),(1246,10268844174),(1247,13892788369),(1248,1085494518957400233),(1249,12987052816778052313120),(1253,13892796555),(1254,1261601),(1258,16779141351),(1259,109413756493959),(1261,9187577558973267321032),(1262,136904298954960),(1263,1720409),(1265,13208413754460270772294),(1269,1121530463808970968),(1273,1080992019110232231),(1274,9224430503728185491661),(1276,7464226349789387355817909219360840),(1280,16779190507),(1284,123709354016928),(1290,11806425144171730042905),(1294,16779190503),(1301,14295883911),(1307,4888650045273050160963861608857632),(1309,981886983818403975),(1312,12281389107),(1315,15503868039),(1316,75566719235055623102767306),(1318,11745312914),(1320,10738606215),(1322,1071970524325265423),(1323,15100747918),(1324,14698111110),(1325,132506252443808),(1327,14094033031),(1328,98967926169768),(1331,101167352111273),(1332,11806461196059500052505),(1335,132506655146185),(1338,1121527164602958025),(1339,15503917191),(1344,1630361895557636173),(1345,828762948495360138),(1348,14698373280),(1349,1058466873409495179),(1358,101167351947411),(1360,9224425995178608017555),(1362,1121528813467697312),(1363,1657386792259280913),(1365,15772475611),(1369,16711999689),(1370,9224457533572756660429),(1372,16711885004),(1373,1121523315976560841),(1378,1058460275534569670),(1379,101716906614956),(1380,136904701304985),(1386,797232803033186448),(1389,1085496168560664777),(1398,113809990828177),(1399,127558852821199),(1400,113810192154769),(1401,127008761307302),(1404,1121530462131069129),(1405,15503917263),(1407,6368958884011645846577117779017768),(1417,9187564044874642219212),(1419,100616455323795),(1420,8117553796213210562703),(1421,13355924648406880313355),(1433,9187491977383120208025),(1436,9261387053816065310918),(1437,1121520016837714127),(1441,130855776403591),(1444,123709890822301),(1448,85221950218374),(1455,123705595478158),(1457,114363102445743),(1460,10268844167),(1461,14496686215),(1465,747786511497275891038583717902),(1468,1121523865061097589),(1470,9150593952648576835612),(1473,537329453256362211644064088202),(1474,103915862720668),(1479,136901480038553),(1480,71939720181062681064857742),(1481,13892968583),(1482,120406926311558),(1483,126457931743375),(1484,126457931743366),(1491,127005942538415),(1492,85768417288283),(1493,12483526717),(1497,120407261847691),(1498,71939609680754869359984774),(1500,8523413689381267292294),(1502,71937949244090909535092874),(1503,138001998373010),(1505,1071976022487457934),(1510,1908937),(1515,13355925639),(1517,1523775),(1519,15772115119),(1521,9150566928848098377817),(1524,75566497788544600430035082),(1526,1085494518353567920),(1528,131405733814406),(1532,8301958174457740894356),(1537,119857237205085),(1538,11745312903),(1541,16175194339),(1544,102815075745926),(1546,123159933321309),(1547,123709286916241),(1548,132503232192687),(1550,8781713157805858963626),(1553,13577348635934797389872),(1564,134704335896755),(1565,1080981022584717456),(1571,1085491218744606873),(1573,16711803081),(1575,123709890978009),(1578,13208386729564038815782),(1581,113259362132049),(1585,981899631557959818),(1590,136354877808745),(1591,101167351988371),(1592,87971467477131),(1593,96218006134923),(1597,15100928145),(1598,136904768413877),(1599,932346290217803914),(1602,62871780364736984255660168),(1603,16175161531),(1604,123709890961565),(1608,16779141295),(1612,11208286297),(1616,15772475579),(1617,101167351849095),(1620,11437499272096421175318),(1623,8265123242997524987979),(1626,1261583),(1633,1121520014622720153),(1634,136904298659993),(1640,96218006110353),(1643,10537279627),(1646,11806461172968749006865),(1649,1085491219751624857),(1651,34155733486838174024327200),(1653,1121520016233332893),(1654,7504788693721075031186426613301288),(1655,132506252443793),(1659,102814606057617),(1662,66497856833793073716871316),(1663,1071953479478657070),(1667,1121528813870096557),(1670,819738704729284624),(1673,8781474434036165386382),(1676,1116992772810154000),(1677,8265136755452319170704),(1680,8043708243427744768027),(1681,12282282041),(1683,1121528813870317752),(1687,12349530272),(1690,8634098644228005576842),(1692,103916399558813),(1693,1117005969499996217),(1695,9150639005135377129515),(1697,1040432681274572938),(1701,9150422813660022513722),(1702,136349643186265),(1706,1035943376842064055),(1707,75264635363109005356892328),(1709,1117024664487215311),(1711,128655343083563),(1721,1040432681274458250),(1722,10738614417),(1723,15503843467),(1728,9150512881256066572303),(1731,842273747645841542),(1735,981886984086847634),(1736,15975362285431414972430),(1745,8855495627750747005067)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xafa217c1210c41 0x1d9426b44b1824e 0xbec0ac868b0906 0x1e7c69d86e68ecb) (w 0x1e9e07187828f43 0x18ba3ecc4d30fb5 0x205617d8209044a 0x1dc240cc4e90509)) (q (w 0x2f6c17d805180a2 0x356a19fc33f05f7 0x135a412cafb08d2 0x2592413c2fb0866) (w 0x21243b8484f83de 0xefc10780969093 0xb6617d82d8812f 0x56202bc00700ad))) (q (q (w 0xbec1c4415985f6 0x214e0b6888e8713 0x12c2433c13119a1 0x9b405a44b1853a) (w 0x21ce3ee80b0816b 0x7e240ac2a31029 0x135c33682e50c76 0x7da0fcc2fb0746)) (q (w 0xbec0fa41f785f6 0xc2e17d830a83eb 0xc12184c2fb0611 0xbec143430585f6) (w 0x147617d851c850f 0xa0a146c2fb0519 0xbec1c7428385f6 0xe8e17d83a2871f)))) (q (q (q (w 0xe92029c2fb00a5 0xbec1d443a585f6 0x18ee17d8a368753 0x11f2226c2fb0899) (w 0xbec11c447d85f6 0x21de17d8a688473 0x12d2257c2fb095d 0xbec34144b585f6)) (q (w 0x144617d85108d07 0x147a008c2fb0021 0xbec2a6451f85f6 0x154617d85508a9b) (w 0x5f22b0c2fb0ac1 0xbec251417d85f6 0xc6617d83188947 0x862215c2fb0855))) (q (q (w 0xbec1ec421985f6 0x188e17d862287b3 0x1b0a2a2c2fb0a89 0xbec3b046c385f6) (w 0xc6e17d831a8ec3 0x1daa13cc2fb04f1 0xbec31c476b85f6 0x1dbe17d876e8c73)) (q (w 0xfba26bc2fb09ad 0xbec0ce43ef85f6 0x89617d8224833b 0x1db2373c2fb0dcd) (w 0xbec104476d85f6 0x165617d85948413 0x1552017c2fb005d 0xbec0cc455585f6))))) (q (q (q (q (w 0x131e17d84c68333 0x152226ac2fb09a9 0xbec194454985f6 0xd4e17d83528653) (w 0x5da0f0c2fb03c1 0xbec2bc417785f6 0x4e17d80128af3 0x1aea2c5c2fb0b15)) (q (w 0xbec3d046bb85f6 0x59e0b3886c85f7 0x10b22cbc57f0b2d 0x12b4552442d8af6) (w 0xebe2c083ae895b 0x5e20a3c57f028d 0x1604183417382e6 0x2bec44489b482f3))) (q (q (w 0x15ee3f0875c860f 0x1b0a3d0cbab0d05 0x22fc00446c384ca 0x1ab419f487f85ae) (w 0x170c523488186c6 0x17c0fa488f89d2 0x5b42e94893842a 0x315436783a88ba7)) (q (w 0x159c0c981c08d9f 0x1414344419387ae 0x135a0e0c7950d1e 0x141614b882d05ca) (w 0xab43a58d4d08f9 0x37c60a8505029a 0x77434781870e9e 0x13a20c3c4c10f2a)))) (q (q (q (w 0x7063ca881b0382 0x1f5409c88c107a1 0x16b464387710236 0x1efc004816b1116) (w 0x7740c3814f01d2 0x9440e086150d1e 0x1efa0c3c2970f2a 0x23c1df81390daa)) (q (w 0x17c421408f8126 0x53c0478733042a 0x6ec34787710036 0x2401b888b0f4a) (w 0x94430a866101d2 0x1a4c42c816710da 0x7ac0f1851d04de 0x77c0db882d05ca))) (q (q (w 0x1c0437b86ea8037 0x3b407480091a6a 0x53400d868f03ba 0xb0c0c382b3055e) (w 0x1efa00dc711052e 0x494445874b14ae 0x3a43af80090242 0x6c0ee80df01da)) (q (w 0x23e08f811a8037 0x2142049c2f709b5 0x2eaa090c77100ee 0x19cc092c0ed01ba) (w 0x2418c8579023e 0x20ac35c86a682cf 0x1e543c18503067e 0x6ee038811a830f)))))) (q (q (q (q (q (w 0x2fc20e0c67b0e65 0x13e435c825507fe 0x6ec3d2811f05aa 0xc648861d0b0a) (w 0x3bc3d9879501a2 0x12120ddc12501da 0x3743af8795011e 0x3b430d8619041e)) (q (w 0x1252038c0710376 0x1e5412080d1024a 0x1c4059842d0f06 0x6ee06e80ef01da) (w 0x9fc2c584790fb5 0x19e43df829f0502 0x14c2678167092a 0x140c34287330356))) (q (q (w 0x3440038003024a 0x3743af80ed0f2a 0x61a0b3c0710f06 0x1a643d282d5024a) (w 0x1c43a87090c36 0x3bc3d9804b01a2 0x12e0dd807101da 0x12e025820f02cd)) (q (w 0x4b40f2885b0615 0x69a038c08118b6 0x212c3b84167826e 0x69e43985f6830f) (w 0x15fc2998bdf02e1 0x82c56382928357 0x77e1ac8b1a8377 0x1dc20f2c0730591)))) (q (q (q (w 0x1814316426f9006 0xa0614b831884ff 0x60a156c4470899 0xc2c12f82630672) (w 0x60e34586bf0612 0xb263198ab913d5 0x2e9a17bc33508ad 0xdec11c4335874e)) (q (w 0xcfc35683c10572 0x16440ec81828673 0x143c18043598b26 0x5ec11140e581ca) (w 0x38c33882e705d2 0x9ac2e4437b8a92 0x36441d1426b84ee 0x105a13bc7b70f12))) (q (q (w 0x4b43df408b8116 0x404096c0650e66 0x40608f81170032 0x40406784630259) (w 0x1112067c019023e 0x46a080c4431112 0x1cc2067c11f019e 0x144c1c1854d024e)) (q (w 0x18c430874b08c2 0x33c0478065003e 0x23e1968a77088e 0x4040478a890d8d) (w 0x23e1968005023e 0x45c03180df016d 0x2de067811f14a2 0x1c8c392813d0e55))))) (q (q (q (q (w 0x1dc449281270e42 0x17403b874b14b6 0x23bc08d80630062 0x2dc067811f14a2) (w 0x17ac09ec0d1025b 0x23c1968445081e 0x45a047c11f022e 0xe9e22084d9102e)) (q (w 0xf064a084a50f51 0x1ea4305861709b5 0x296c49281f50336 0x47c1d1866d0782) (w 0xf06031894100ba 0x17415d87f714bd 0x2a2403b8771003e 0x117c4a98a5b124a))) (q (q (w 0x1dc41e083a30cda 0x47c01083a700ee 0x23c067806500c6 0xaee08f811b0f52) (w 0x1c821d3c11f14a1 0xa741828283058a 0x14320f8c1f1024e 0x131c0f881f7024e)) (q (w 0x19b40ac868b0f06 0x15620f8c3a30cfa 0x7d42e1812d0336 0x45c02e8a5f01a2) (w 0x19b40f8811b0ca6 0x2dc1c8808f0746 0x20ec1fb83871022 0x296c3b889250e96)))) (q (q (q (w 0x18c15d83cd047a 0x2de1d3811f019e 0x47c302813d022d 0x4b615d86070576) (w 0x1ca439882ab0a21 0x27742238127069a 0x46c0188b6b14b6 0xaec3a5808f11de)) (q (w 0x18c404812d016e 0x2de08f80cf074e 0x118422c84e90cc9 0x2dc40f840f10ae) (w 0xaec1d38063025a 0x2982031c0cf011e 0x23e105820d031a 0x228c0318b951399))) (q (q (w 0x2eac28140b7823e 0x7da093c0d1019f 0x1ab43368301012e 0x53402a833f0746) (w 0x53c0b480c7062e 0x2c5c637872d088a 0x47c09387830e16 0x174401877109a2)) (q (w 0x1b421f84670206 0x48c05b80f7015a 0x141c21840558256 0x3fa04bcb1718de) (w 0xcfc356836d06aa 0x17dc3f28445062e 0x174036810300aa 0x157c07b80ad0246))))))) (q (q (q (q (q (q (w 0x1efc08f811b016e 0x46a02ac11f022e 0x48c02a80c780c2 0x10240044055823e) (w 0x63c01a40ff887e 0x11ea01ac091012a 0xc5204ac063023e 0xfcc04a4103926e)) (q (w 0x15602a8095823e 0x295c08b80451289 0x25408f82f30196 0x305a04ac055016e) (w 0x118c05bc06301fe 0x3fe08f846309ba 0x123421c8c8906e1 0x2da07fc0ff0e96))) (q (q (w 0x15407f83e91282 0x47c0634055812a 0xfda02ac09500aa 0x17642e5409592ea) (w 0x1be0378770816f 0x15b2063c22d0ee1 0xc41db40ff83d6 0x47c07681168247)) (q (w 0x304402a412780aa 0x1560938063023e 0x18e0ac868b1029 0x47e2218bc30889) (w 0x49e22684cd0a99 0x5f2095c2270ee1 0xba432e412d85d2 0x5f61158770827b)))) (q (q (q (w 0xc2201ec2ff0079 0x15443e1418d8a5a 0x23c5d3418f8f36 0x4e2eb801283e3) (w 0x7c60b6833503e1 0x135a105c2ab085d 0x2e9c14b820d9756 0x8ae22382d2844f)) (q (w 0x2bea116c24106f5 0x139c3028ab50692 0x8841e9828c8577 0x2bec1938450851b) (w 0xf140c1859285a7 0x7c62c181f08307 0x60a180c4e71ab5 0x348c2b043058dca))) (q (q (w 0x1e8c3cf816d0456 0xb9c10f80128457 0x4f4182434985d2 0xfec3df413d8d16) (w 0x56435f87a50faa 0x8b61168782869b 0x1dc21a4c3490a91 0x7cc00443718b06)) (q (w 0x7ce16b84ed0ffa 0x1dc21bdc19f0595 0xa7c3ed43878896 0x5c60b887708723) (w 0xe9e24f82eb0b6d 0x27e21e0cb430059 0x15441fd89c30892 0x13c3b843d1878a))))) (q (q (q (q (w 0xfa63358770809f 0x38c14f84d30691 0x1a2c3e1877b0482 0xd26029867902b2) (w 0x10642278a810619 0xefc1ef844d096a 0x111c221430d873a 0x1a4014802487e7)) (q (w 0x154415587a50e96 0x1f6c01683f30be6 0x3642b0402598da 0x1e0c120829f0b66) (w 0x1ccc0a78317004a 0x1384146820513c6 0x1f1c3ed87cf0faa 0x1bcc31b81590dfa))) (q (q (w 0xdf42a2402580a6 0x1be420e82c50a82 0xb9c174862f0dc2 0x1502014c0530de6) (w 0x1b3a034c19f03ae 0xc64014818102f6 0x12ea06cc4e109ae 0x8742a68733088e)) (q (w 0xd7449741818a36 0x164c0ec82a683af 0xa9415482ff1846 0x5c0ae41d98a2a) (w 0x1a410b864d13c6 0x1d1c3a184e1040a 0x1a6c36f40698e8a 0x8762f0877082bb)))) (q (q (q (w 0xa9e27d81d90dcd 0xdf631786f90ba9 0x23f4149824b011d 0xf02047c57f02d6) (w 0x250c004424b8afa 0xde61bc82d7081e 0x97a064c0c90ee1 0x75c1dc43438686)) (q (w 0x1ee03d87708773 0xf742bb86e30b7d 0x9fc3b843c187c2 0xf76316877084ff) (w 0xee62be83cd0771 0xc2a1f9c2cf087d 0x1f5c3c2430b843e 0xc2e14d830a87ef))) (q (q (w 0x532124c2af0491 0x169220bc5971a26 0x21f421f4419821a 0xb2631982c91572) (w 0x1076202845b087d 0x299a216c4650fc5 0xfec3ea42b38566 0x105e2bf84168863)) (q (w 0x56437283590d05 0x10e630589f486b3 0x5e657d845b02f1 0x109c47f838b08e9) (w 0xe2e57d8bed136a 0x1dc2220c4ed1ab5 0xc8c3ab44499922 0x3f620780fc8647)))))) (q (q (q (q (q (w 0xcfc42c8c030861 0x112e6a583288863 0x197a227cc4b02f1 0x35343b043118622) (w 0x115e1e3823888a3 0x116652d8c8908e1 0x1dc20b1c1630ee1 0x6f43b8445b8afe)) (q (w 0x5ae0b58770837b 0x1dc20b2c1650ee1 0x7bc03f407780ee 0x70e0f781c280ff) (w 0x1dc2119c1ef0465 0x1ac3b8416d82da 0x7f60fe877080d7 0x161a03ec07d0ee1))) (q (q (w 0x16143b8445f83de 0x119e0f788d288cb 0x1dc2238c95d0ee1 0x7bc55044798d3a) (w 0x12360f785d088fb 0x2ed2252cb930ee1 0x7bc40244bb83de 0x13360f78bb88983)) (q (w 0x1dc2268c8090ee1 0x2ef43b844e79832 0x143e48687708a0b 0x1dc228dc8fd0ee1) (w 0x2a0c3b84541913a 0x157e63f87708a8b 0x1dc22b6cb630ee1 0x22cc3b84579990a)))) (q (q (q (w 0x160e63d87708aff 0x1dc22c2c8450ee1 0x7bc42a41fb83f6 0x162e0f7870e8b0f) (w 0x1cb2021c1ef0085 0x7bc103459383de 0x106e20d8770840f 0x21022cbcda30ee1)) (q (w 0x1c143b845b783de 0x168e2d187708b87 0x1dc2121c1ef0485 0x7bc4ad4195832a) (w 0x5be0f7816e8b93 0x2b52033c0670ee1 0x19dc3b845cb83de 0x17560f789008ba3))) (q (q (w 0x6a22ebc1ef0be9 0x17143b841a983de 0x1d603a87708b8b 0x76a079c1ef01e5) (w 0x2343b841db83de 0x17863b18770811b 0x1dc22f9c6430ee1 0x7bc31c45f5980a)) (q (w 0x5ce0f781728c33 0x1dc2316c1ef0ed9 0xb1c3b843e387c6 0x18e66398770858f) (w 0x1dc20f3c1e70ee1 0x7bc2a946098c12 0x15560f785548aa7 0x1dc2321ca4d0ee1))))) (q (q (q (q (w 0x10dc3b8417782ee 0x6c60d88770886f 0x1dc2059c0b30ee1 0x2e443b84107820e) (w 0x51e0a387708c9b 0x1dc20d9c1ef0365 0x219c3b841ef90a6 0x12e02587708ca7)) (q (w 0x1dc22e9c5d30ee1 0xcd43b841bb8376 0x6ae0d58770866b 0x1dc2332c6ff0ee1) (w 0x105c3b84227844e 0xace1598770882f 0x1dc20f8c1f10ee1 0x23c3b8422b8456))) (q (q (w 0x19ae0188a5a811f 0x53c0ab807d19fd 0xd2433e820f0ce2 0x90413e83a301c6) (w 0x53c1078cfe8ce3 0xe8c33e87690632 0x19de09786648ce7 0x19e603e867311ee)) (q (w 0x164417485170db9 0x1a2601e86830b2a 0x352c269826f0e41 0x5642888055051a) (w 0x1e4c3c7878b0f12 0xdf2288c27d0bbe 0x1bf410f821b05ce 0xa7c0ac80e309ae)))) (q (q (q (w 0x14442be8670843f 0x134c3ea427f84fe 0xf443e3427f84fe 0x1b943ea87bf0f4a) (w 0x14ec13f81590d7e 0x4ea13fc7db00aa 0x16821bec35d08ba 0x59423885370a96)) (q (w 0x150443483210046 0x83c5d5862919fe 0x9fc2b980e309ae 0x5da0b2c07d053e) (w 0x1b5c45a8c15088e 0x2406880db01d6 0xc8603e84a50a82 0xc5c36484e50d0d))) (q (q (w 0xb9c1dd862f0ed2 0x844109867d0c6e 0x14c26b83e500da 0x55c39980e30746) (w 0xa7c3ca87c70186 0x9fc2b9853b02ca 0x12bc097809c82cb 0x8b409083c711b6)) (q (w 0x1a2c14f827d0ce6 0x84e1d1867d02b2 0x242578c9919fd 0xbbc2fb8c5b0242) (w 0x83c5d582130ae6 0x16243d280e309ae 0x1e5414f827f0ae6 0x59613e80b302ca)))))))) (q (q (q (q (q (q (q (w 0x1cca116c6050915 0xeee5d5827f85de 0xa7c0b280c309ae 0x8d20b2c0550f7e) (w 0x5943ed43d181f6 0x1296099845882cb 0x19ca288c5830e41 0x31b4399821f00d6)) (q (w 0xa7c07182210a22 0x87e22d81650faa 0x171c0408059021d 0xc3c28880818996) (w 0x204111410f8266 0x43c17387c70302 0x2eac0e98133061e 0x38c26b820f05ca))) (q (q (w 0x87c2c485a3053e 0x59413e845b0166 0x33ba059c4d30103 0x2eac09987330996) (w 0x30c07184d7041e 0x2cc3ea8573053e 0x24a040c1650102 0x12da049c3e100fa)) (q (w 0x136c504850b068a 0x202059c3e1109a 0x10fa040c7db00aa 0x6b2087c5ff0cb2) (w 0x1e2c26482fd0076 0x43e234810e8077 0x13ec18582990075 0x1a2c3c786bb042e)))) (q (q (q (w 0xee1d1866d02b2 0x13dc18d851316f1 0x110c21f831707fe 0x21fa0b2c0530c6e) (w 0x182c1b2800f1492 0x1a0c33b8baa801f 0x19cc01e829d0e96 0x116c29d818180fa)) (q (w 0x6b63ca83a30c7e 0x19cc110806b0e65 0xfec20f86890632 0x1f543d283c50aa2) (w 0x18fc0d687bf0f8e 0x5641d186bf0dca 0x6b63ca845b0a76 0x55c0b2c46902c9))) (q (q (w 0x285414b87c70e96 0x9040ac868b0dce 0x14ec0d6803b0faa 0x72a0d6c0550102) (w 0x1b3442f413f827e 0x74e230834f09b2 0x243fc831306dd 0x87e230866f1896)) (q (w 0x88e5d582d90e95 0x74c17ec133026e 0xc3e662874a83a7 0x4cc25e8b3b19d5) (w 0x2040e981ac868b 0xd0c3d241ad80aa 0x56435f87bf0faa 0xd3e0d681868687))))) (q (q (q (q (w 0x1a1c264831714a9 0x14c31b87c7073e 0x81c1b284df078b 0x6b41a1834f0afa) (w 0x13941be83c48687 0x28540ce874b0caa 0x1f1c3ea81570dce 0x19b40ac868b0a76)) (q (w 0x9fa0cec57d0746 0x974264875f00be 0x1f541cf87a50f66 0xec1a1819d0f8e) (w 0x6b429d834f0f7e 0xb640a087468077 0x11fc5d584fb0c32 0x6b4302803b0892))) (q (q (w 0x2eac30986188283 0x1184091419d868a 0x1a2c3ea8a150e96 0x674302844902b2) (w 0x20401d84490282 0xee02a81ad0c0a 0x48e1d1863f0301 0xa5c14e81650e95)) (q (w 0x19f43e381570ed2 0x48c0a0c2410746 0xec2b9853b0f2a 0x4ec1af41238102) (w 0xef455c83c311fe 0x9f409186050326 0x48e040803b0ae6 0xf5c1ae81fb0b49)))) (q (q (q (w 0x51a09dc5730ace 0x15409141478256 0x5060a087948247 0x2ae43f1841d0629) (w 0x606327803a82cb 0x18ba087c2b7021d 0xa8c3b482e902a6 0x1a2c104829d05b2)) (q (w 0x54e1d1867d02b2 0x1ecc0a9810f0e95 0x1e9437987bf0f8e 0x6043ca824100a6) (w 0xec0a381230102 0xec116805504fa 0x51e240874a821f 0x155c08781410101))) (q (q (w 0x4cc5d5410f8076 0xf9c1e582970a3a 0x29c3468357154a 0xb62053c461085a) (w 0x29c01d41419756 0x564345810f0246 0x30c39940818102 0x15cc0408532814f)) (q (w 0x11ea01dc0550076 0xc62040c12f0fda 0x1344040410f8442 0x18e423d4081825e) (w 0x4a091c13309a2 0x1da417482e702f6 0xe8c33e84d70632 0xf40c640138482)))))) (q (q (q (q (q (w 0x4c14f829b0532 0x14c345863f0de6 0x5ee12081150746 0x6f423c81e70bc1) (w 0x5ec3ca404d809a 0x15401d84ef0a76 0x152466e83ba82f7 0x454345817b0303)) (q (w 0x5ee02a87db0f2a 0x5ee0bd85eb0075 0xea0c6c2170b1d 0x85c1ac41939556) (w 0x6763c7878507ee 0x113a0d6c0eb0a81 0x6f601d817b00fa 0xf43df813d0fa9))) (q (q (w 0xe8c3d280130c7e 0x14ec3ca84ef02b2 0x1540bd85e30076 0xa64296403d837a) (w 0x1f5437384fb0616 0x14c34586f30482 0x13bc29d81bd82b2 0x5ec01d87950bc6)) (q (w 0x5ea01ec03d00aa 0x79e01d803d0dea 0xa7410780710e65 0x2ae43a58633086e) (w 0x1efc1f9844708d2 0xec0bd803d03ce 0x7ee23483f280e3 0x1d2c0a3821100c5)))) (q (q (q (w 0x1efc3d287b303f6 0x64c0bd803b0f2a 0x1540f38071007a 0xa5c14e830e807b) (w 0x1e540de801300c7 0xec2f184ef0a76 0x832038c17b007a 0x349c55282970266)) (q (w 0x1c429384fd1016 0x1540bd803d0076 0x1f1201dc03b0bd6 0xb9c473403d8692) (w 0x135c0ad809f0436 0x19f43b48ca90632 0x564345830b0746 0x33a04fc1df00e3))) (q (q (w 0x92067c0d101c2 0x22bc03840258076 0x1afc12f81df088e 0x16cc1d2890f02b2) (w 0x1bcc27085af0b9e 0x1f1c3d2824100a6 0x150401287d50f9e 0x1efc3ca803b019e)) (q (w 0xb440688540804b 0x9f423283e30336 0x1c601287950076 0x10c40a980810e95) (w 0x1c43e387a50f66 0x1543df8795004a 0x1e941c8809e804b 0x13842d983a5121e))))) (q (q (q (q (w 0x1c612080530de6 0x199204fc8a30011 0x140a067c02505fa 0x5643458549002a) (w 0x90401d83a30c7e 0x9f4038803c802b 0x33c3e7802503a6 0x1543ea87950076)) (q (w 0x1fac17f8768804b 0xf612084bf02ae 0x1f1a038c03b0f9d 0x1e54038803d807a) (w 0xe8c336867d004a 0xbac040875c804b 0x4c14f801511ee 0xe6438c407189de))) (q (q (w 0x111c48d874700de 0x29d457d882502f2 0x9bc2f2406f86e2 0x1efc3d2874b027a) (w 0xa7414f8159019f 0x9f403787d50026 0x4c14e81590d7e 0x9403884ed09de)) (q (w 0x1c2037c7950076 0x1e54037801300c6 0x18e02a802509de 0x1be3e4821707dd) (w 0x60c0a78af305f5 0x208426987071106 0x1b9434584ef042e 0xba41d1866d02b2)))) (q (q (q (w 0x54e0d1827d0eca 0x1f4c07182ef1249 0xbac03781530eb6 0x1a2c276827d0eca) (w 0x20943d2406f82b2 0x1bc2f18183028e 0x9427784ed0f7e 0xba40ac87d50dca)) (q (w 0x1f3c120839f097e 0x96031803b0f2a 0x1d2c2538473076d 0x35c3d980250722) (w 0x2854383814502aa 0xba43ea830b1042 0xd8425f81d505ce 0x1e5412087cf0346))) (q (q (w 0x18fc33681590d16 0x15401d80630746 0x2bec18983fc804b 0x14f415c40638372) (w 0x224c3e8805f0792 0xdfc212851880df 0x1c64229856081af 0x38e04082ef0e4e)) (q (w 0x2eaa0a2c46915f5 0xc6426b822101c6 0x38e3ea83910fb6 0x38c0a9c7d90fa9) (w 0x12c29440e380aa 0x11943ca80250642 0xbbc2f281468097 0x9f414284310102))))))) (q (q (q (q (q (q (w 0x1f5401d84e9004a 0x502012c04b0f4a 0x1ccc0ac80cf05de 0x12c3d2813d0442) (w 0x178c3ca87d502b2 0x1efc01284ef01c6 0x1f3c3f587c6804b 0xe8c33687d5042e)) (q (w 0x12e01d80250f2a 0x51c09e81450f49 0x38c2f1879502b2 0x9410b804b09de) (w 0x9602a87bf0faa 0x4dc07e85f71b1d 0x135c0918baa8097 0x1992067c391004a))) (q (q (w 0x1f43b340e38266 0x135c14b8b3281fb 0x11cc09b80811756 0xa740878732827b) (w 0x5043ea874b0396 0x9409e82fd0e96 0x5060a980cf819e 0x33ac23983470129)) (q (w 0x1d2c14b89ab068a 0x28543738bab05fa 0x564345802509f6 0x963ea80cf0282) (w 0x1f3c037c06f0e65 0x9602a8024812b 0xcca067c27d1031 0x18fc270802906f6)))) (q (q (q (w 0xe9448786370746 0xa6c02986f30482 0xc6410782708053 0x84c33c87a48283) (w 0x545d587bf0fb6 0x942c484870f2a 0x51401e8794828b 0xe8c33e866d0f9e)) (q (w 0xa43e341458076 0x243c06c80128053 0x1f3c014c029074a 0xec01285890f2a) (w 0x1f3a06cc1450bc6 0x36401ec795007a 0xec1d1866d0cfa 0x4cc25640d980aa))) (q (q (w 0xa62f18028828b 0x545d582fd08b1 0x1e543e78029004a 0x9406c803b0b12) (w 0x19b401e401580aa 0x5401d83a30cfa 0x121c095856a802b 0x121c20c80748053)) (q (w 0x54067403d82fa 0x35c1c440758076 0x3534150854d095e 0xba45d582e70102) (w 0x1f1c3ed829f0a92 0x1bf4345827d0f7e 0x1cca067c79502b2 0xd44177862f106a))))) (q (q (q (q (w 0xefc11c844d093a 0x83c040803d0e96 0xc641748bab05ce 0x564345827d0a3a) (w 0x1ecc3df848b0f2a 0x121c00a80cf103a 0x3ec1c4403d804a 0x2ea422a8683098a)) (q (w 0x1d2c0408bab0ebe 0x1efc3d9803d053a 0x20743ca81590c8e 0x560128487002a) (w 0x1f6c2a484591755 0x5417e81590d16 0x4f4111403d804a 0x54012803d028a))) (q (q (w 0x7a4177875e802b 0x85439980750f66 0x1f3c6af87c70fd6 0x1e5401d83a30cda) (w 0x140200ac055002a 0xf624383f1018e 0x353425783370a99 0xba45d582e70102)) (q (w 0x1f6c14f85490f4e 0x13bc2c4827d0f7e 0x940ac868b002a 0x24c33540758f2a) (w 0x1d41c3857505fa 0x543ca8071004a 0x564345818080e3 0x1c602a80710fb6)))) (q (q (q (w 0x4c14b829d05f1 0x9429384ef0f2a 0x4e02a8071002a 0x1c400a81410049) (w 0x18ca049c01300eb 0x17642ed831509ce 0xa5c693865b15b6 0x94038803b0126)) (q (w 0x4e02a8013002a 0xa5c32d85b51439 0x4c12184ed00ea 0x1c413e8015004a) (w 0xeaa009c0550076 0x1e0a00ac8ff0816 0x6840dd40258026 0x240b5807b0a0a))) (q (q (w 0x46c232813101b6 0x1ada01dc54100fa 0x942a0803b1476 0x13ac232800f0b2e) (w 0xc5c186856c801f 0x1454279871f002e 0x1df43f4828d040a 0x1dfc3bc87810ef6)) (q (w 0x14c31b81590026 0x5e00783a5121e 0x8742388367009d 0x814279814f062e) (w 0x1ef436587b70fce 0x32408987b90f6a 0x14c31b807d002e 0x41c01d400f801e)))))) (q (q (q (q (q (w 0x3e0078186802f 0x3c01280c90d6d 0x1f40f88024801f 0x50a007c00f0077) (w 0x157c15a82af082e 0x9408d80170b2e 0x22027c00f00fa 0x3e4038c2d7035a)) (q (w 0x13c012803700eb 0x17ca027c00f08ca 0x180203dc4650362 0xa4c21f89f31872) (w 0x24e5c782b508d2 0x22067c0b10011 0x35e01b859710e6 0x21bc04680930285))) (q (q (w 0x474004811b002e 0x1c403e846510e6 0x13c01280d7006e 0xabc2474017801e) (w 0xacc2bf8cff14c2 0x1004284404f82da 0x940b68afb15e6 0x3e02a800f002e)) (q (w 0x1e3c390873b021d 0x1d7c10587da802f 0x1cdc1d186950e96 0x3c52b8583002e) (w 0x165c10f409380fa 0x1f41dc800f0126 0xd5a049c055001e 0x184416b80090822)))) (q (q (q (w 0x3c1ee80930192 0xaac52b806881af 0x1f6c341817f054a 0x243c5d5879509ae) (w 0x35c02983a50c6e 0x3c009807d01c6 0x1af2034c093004a 0x11944398009079a)) (q (w 0x3c01280c900d2 0x3a034c0550126 0xc52007c06901fa 0xabc2168ab90bba) (w 0xc52034c13b0ba2 0x24e2168ab91186 0x16c06383e50af1 0xa5441c894b0286))) (q (q (w 0x2405588c501b6 0xc542a086650abe 0x1f4232811f063a 0x136232804c80b7) (w 0x1504026855b00b5 0xc4c4dd866680b7 0x16c2af831d015a 0x11942ad811f0012)) (q (w 0x134424807d001e 0x16fa026c0250a82 0x1f4007804d03ae 0x1340648074809b) (w 0x1842026c02508ca 0x122c159807100d2 0x3c03e804d006e 0x4ac03d404d804a))))) (q (q (q (q (w 0x16e00785c3029a 0x532034c40d016d 0x1a447f802902fa 0x50a034c6fb04a6) (w 0x20cc08d8107011a 0x33c02d807d023a 0x3c3ee80c90782 0x1bec02d407180fa)) (q (w 0xdc03481870012 0x94007804d00e2 0x1e6451d400f8076 0xa9c3da403b8216) (w 0x1360ac86e50f72 0x94007853b0496 0x14ec026811300f2 0x1ef202dc00f004a))) (q (q (w 0x13ac103805b0d2e 0x123202dc025001e 0x1a608e884f0156 0x249a038c00f004a) (w 0x1c400180050f22 0x16c00784eb040e 0x1d604c815080b7 0x1b403dc9250a45)) (q (w 0xe8c02d807d80ba 0x1ef202dc00f004a 0x94c427404d809a 0x13205bc009011b) (w 0x3c29d81130772 0x13616e805b004a 0x13403c8073016d 0x154012800f00b6)))) (q (q (q (w 0x1f2415387c0809b 0x1f8202dc1590dca 0x5c492862d090a 0x46c39b8a570272) (w 0x1e2c03a8008816f 0x98c0e68829034a 0x34fc316861900b6 0x1cc10c892503ea)) (q (w 0x134038805d00da 0x1c600783a30cda 0x24943c484850ea9 0x24cc1df83df089a) (w 0x14fc07084470912 0x156c33789431456 0x1c1a03ac927001e 0x1d2064c6e70392))) (q (q (w 0x9403c800f016e 0x8ec064407580e2 0x1f4c69f87cd0c7a 0x249c06880750f26) (w 0x3c1d1866d00e2 0x18f2038c025009a 0x47442780d10476 0x174036852080eb)) (q (w 0x16e02d87cc8193 0x1d43c980b70f11 0x3c026805b0226 0x941d1807d004a) (w 0xdcc0d7405b801e 0x4bc09983750fde 0x19bc515837901ee 0x1403c892711de))))))))) (q (q (q (q (q (q (q (q (w 0x13a4038805b0006 0x13602a8025009a 0x35401780fb0401 0xbac2678621093e) (w 0x1a2c19f88590c96 0x16e3ae802f82b2 0x15dc00780690a65 0x92038c025009a)) (q (w 0x85429140798002 0x62205bc72700fb 0x2eac05984d7026e 0x1b403c80b7094a) (w 0x1341d1807100ba 0x1c63ed800f004a 0x1e8203cc3c10099 0x1e447584a5042a))) (q (q (w 0xe743c9802d0f12 0x940078071009a 0xf0403a87b680f3 0x1c403c8001009a) (w 0x9da059c00f004a 0x30c38d40b78ea6 0x56434582ab0416 0x1cc410a81f4819f)) (q (w 0x118c67140d79a7e 0x35c25280cf16e6 0x2cc02e806d016e 0xe8c33680790002) (w 0x3c0388025009a 0x15402685770656 0x16541c081d0809b 0x138c2d785e7031a)))) (q (q (q (w 0x18bc16286c90dc2 0x1b9433686f30022 0x14c17382e90552 0x13ec37381590746) (w 0xb9c0964011842e 0xe8c27d86e70cda 0x26fc3904071842e 0x1b9c226873b07a6)) (q (w 0x3c3c786d90f12 0x443ea4079809a 0x13bc00780130a76 0x132059c079009a) (w 0x8943a440b78602 0x21a4676870d01b3 0xba43ae86f3058a 0x133c029807105ce))) (q (q (w 0x1f4c3de821709f6 0x3c00980790166 0x2dc363853b09de 0x1fda03cc025009a) (w 0x3ac19285b10a0e 0xb5c1b28009063e 0x134363800f040e 0xb0402c80b48167)) (q (w 0x31417881431296 0x23fc0b48117158a 0xc1c3fb8175015a 0x26d42138d77046e) (w 0x2cc026832715f6 0x16415d804c80b3 0x7cc02cc079004a 0x110203cc025009a))))) (q (q (q (q (w 0x18ea059c04d00b2 0x16640ba859d052e 0x2bbc22283070716 0x1b642768581064e) (w 0x16402680250166 0x32d406b40b380f2 0x1d74336886915da 0x1e4c3d8802f0746)) (q (w 0x16400780790166 0x1efc012804d0d8e 0x35dc46a881280f3 0x9403c80b18162) (w 0x134169804d00b2 0x1640f9804c80b3 0x160430e8611004a 0x1640588059009a))) (q (q (w 0x13602a804d004a 0x198a02cc043087d 0x2ae41ad407985ca 0x1c4c00440b39626) (w 0x145c0ae40b599ae 0x19ec2ca85630936 0x2d439983d30d52 0x120c1c282e91756)) (q (w 0x1f541cf87b30f8e 0x1a2c19f8859006e 0x13400781590dca 0x81c29d87950f7e) (w 0x2de01284eb001e 0x19b43e780c900e9 0x9401b800f0746 0x1d60268795016e)))) (q (q (q (w 0x1efc3ad83d10401 0x1a2c17684830612 0xb3432588590cfe 0x49411d84f9182a) (w 0x47442780d101ba 0x1e5400482d700e6 0x3c0268025006e 0x1d40128037011a)) (q (w 0x2203ac04d001e 0x134012803703ca 0x2a7408e408d80ea 0x1b9c291829700ba) (w 0x2343ea83a3042e 0x113a046c025001e 0xdc03a800900e6 0x5d2039c04d004a))) (q (q (w 0x2c44da84ed057a 0x23401280730163 0x3072039c04d00ea 0xf5c0da85a50b96) (w 0x1b4049835d0ace 0x3c37a8069091a 0x1342bb8533006e 0x50a03ac02500e6)) (q (w 0x45c0498b190956 0x2964004804300da 0xdc00785ab00d2 0x187430882d7009a) (w 0x1d40398577004a 0xebc2f882328087 0x8a408e801500da 0x2ce455d8a590012)))))) (q (q (q (q (q (w 0x184416b80430d3e 0x187401b800f09da 0x1340398577004a 0xf5c35e401580ea) (w 0x15dc43980090166 0x1d400a8043806e 0x560268073004a 0x9401b846100b1)) (q (w 0x16600a804d001e 0xd5c42785bd13b5 0x1640128037125a 0x1a600a804d001e) (w 0x85413081390e3d 0xbac3418577041e 0x3c00987730e9a 0x1a400a804d028a))) (q (q (w 0x3c3ee8042801f 0x1c74026806900b2 0x3e02a804d002a 0x8aa00ac41f0941) (w 0x1f5422383170c3e 0x1fdc02e843f088a 0x3c1f4816d03e2 0xc441974043804a)) (q (w 0x3c22684470886 0x5c402182b30a6a 0x187c3d2404d804a 0x10fc2228447062e) (w 0x5b402787f700ba 0x10c22d800f009a 0x13600787bb004a 0x1c8a027c00f0f75)))) (q (q (q (w 0x66435082ef07b6 0x8fc17582210d46 0x135c18c81e10662 0xa5c18b832f0636) (w 0x17ec30184430b9e 0x8e43568447083e 0x2e641ff833f089a 0x29643214059801e)) (q (w 0x1b6c02c40698e2a 0xf3c056811d00d6 0x14d43fb814f00d2 0x13402182b31732) (w 0x1660128171001e 0x16143fb85f9087d 0x9402c816d091e 0x10e02684ed0086))) (q (q (w 0x1fd40b68069079d 0x1f52026c00f02e2 0x762021c7bf0086 0x111c3b5818f040a) (w 0x18dc27d85d50886 0x53c0ac86e500a6 0x16637382970526 0x52402c81251ae5)) (q (w 0x17408e8a9d04b6 0xe8c14b880d0a46 0x9400786e709f6 0x2eaa02cc043042e) (w 0x5242ea810101c2 0xc1406e827480d3 0x1a42778d73033a 0x2ac383825b039a))))) (q (q (q (q (w 0xa4c147811d029e 0x13ec291829700ba 0xe8c33682170dce 0x94007804302b2) (w 0x1e12021c0590bc6 0x15a202cc00f0da2 0x153c3c240698a46 0x216421f83fb07fe)) (q (w 0x1a2c349844710c6 0x30545d58483071e 0x1f52039c217001e 0x22a403d40438086) (w 0x10c3df407580ba 0xb040e2850e8087 0x13c156407b9296 0xb52046c043103e))) (q (q (w 0x243ef8077011e 0x30542218107062e 0x113411c84470f4a 0xcfc356808d009e) (w 0x10c01281a7001e 0x23c447851a809f 0x35545cc8b97101e 0x7c2046c607081e)) (q (w 0x13c047c1ef0242 0x1632027c043004a 0x2ae18c876b0aa2 0x111c14b81ed0e79) (w 0x207c44b8d551376 0x2aa059c113081e 0x28ec221812f088e 0xa5c08e811b13ae)))) (q (q (q (w 0x3c1d186e700ea 0x44c059804f042e 0x13c02180250bae 0x12641c740ab801e) (w 0x38427484391756 0x35544078103088e 0x181c207881f105e 0x1e92059c00f077a)) (q (w 0xbbc39983a30a62 0x2ac059800f00e6 0x13c10b8043004a 0x2ce00787a48157) (w 0x17c29186af06c5 0x2cc03982ef0e66 0x85c01286570bd6 0x10c055800f009e))) (q (q (w 0x3bc1c640438faa 0x10e02187be809f 0x1ce00787150099 0x88438d40ab804a) (w 0x1d2c00b8319085e 0x2b420382970d62 0x2e642c183cf02ea 0x1a54012804302e2)) (q (w 0x5e00780ab0746 0x1e143c581110e41 0x1f52055c00f0f26 0x101432f4017802e) (w 0xacc23083570a6a 0x2de0218017004a 0xd5c29a834b079d 0x940b884610566))))))) (q (q (q (q (q (q (w 0x2dc021800f002e 0x2de2c18042802f 0x3c39182750edd 0x3542f686208193) (w 0x38e392871b05d6 0x3ae1d080310f2d 0x215c42e826b00f5 0x103c0658d55172e)) (q (w 0x181c00780130f06 0x9203dc0170086 0x5c007807b011a 0x2362c180aa80f7) (w 0xc6434282ab0eb9 0x12c071874b0442 0x233404683a30d2a 0x3c03d80430752))) (q (q (w 0x48c05b8025002e 0x67c051404b8086 0x7a41528255092a 0x19740bf835501aa) (w 0x1e7c3d687d30f92 0x10cc3ad88270f1e 0x1a5400981230096 0x61c19f86b90746)) (q (w 0x10c00b807b001e 0x2362fa80088097 0x10c03d812301ee 0x118401887fa8147) (w 0x1ec025800f0006 0x28a025c043002e 0x5c007804b0bee 0x12e230881e802f)))) (q (q (q (w 0x4e44518bb30ca1 0x1c8429886ec80f7 0x3c3c787850156 0x28e00b8925004a) (w 0x2ae09c85931ae9 0x13ec37382eb0af5 0x5c0558024816f 0x8c3fa40ab8086)) (q (w 0x3c2eb8101079e 0x295c39b80b68047 0x6a402183a300ea 0x940518017001e) (w 0x13ea03ac0ab0faa 0x147a051c13f1756 0x13c40fb40cb89e2 0x1c84553805f0dde))) (q (q (w 0x3be00787850f16 0xe4c052827b0bf9 0xc545a4851317f2 0xefc61d83470b2a) (w 0x2960998ceb1986 0x1bbc0fb80cb1171 0x29438d80c900be 0x233402180ef05d6)) (q (w 0xb943168297124a 0xea443886ab0c32 0x3c00b80750156 0x101c02640178faa) (w 0x56434584a31756 0x4843268b5e80eb 0x1d429981ef1756 0xdc40ac868b0946))))) (q (q (q (q (w 0x5c012816d0086 0x1146a140758faa 0x11609b86b10236 0x98c00880d919d9) (w 0xba402986f30dce 0x13ec03882c50346 0xec404a87168023 0x31c40248cd700ba)) (q (w 0x6cc09980111ae6 0x1cec03880b70336 0xa5c4668871008a 0x1b4c37383a90d5a) (w 0x3c27780430026 0x1d410b8025002e 0x2945d540118faa 0x1b9c17282970146))) (q (q (w 0x44021821709f6 0x463ea800f00ea 0x1b5c20980970889 0x5e09c86e904a6) (w 0x19fc0a789490599 0x35402f868b1086 0x1cac3d582eb0ffe 0x34c34040438eb2)) (q (w 0x254c09440718272 0x1c6038846b08de 0x45c08d8c6f16a1 0x305c0484075856a) (w 0x17f42ff819708d6 0x305c4bd80348123 0x25bc02080910bb2 0x1c4637800900c2)))) (q (q (q (w 0xd652880750396 0x135a008c0550021 0x18240a640418926 0x174c0b682b309da) (w 0x4429380250b0a 0x1184167835680e3 0x25e43486528123 0x28e3df81710001)) (q (w 0x3c35f85430f7d 0x28e0518024814b 0x2da404fc04f013d 0x21dc3a540ab826a) (w 0x1a2c01687991756 0x2de3ed80ab02b2 0x111c4c38587087d 0x1efc05b86750ec2))) (q (q (w 0x9400784eb0022 0x130408e40c98146 0x2dc06484508197 0x2de012800f0f7e) (w 0x1e343ac820b0e89 0x1e54068879d0193 0xb43cc810b1756 0x2ac3ed81590d16)) (q (w 0x12bc15280268157 0x30c311889303ee 0x1c8402f8215078e 0x1b4c322800f0f0a) (w 0xe8c33681590d16 0x1cac1448758804f 0x1c8c14487508187 0x188452082ca81a7)))))) (q (q (q (q (q (w 0x34c449871b05d6 0x56434580c30346 0x3c1d1863f0cda 0x3c6c080d681b3) (w 0x36407080ca81af 0x35c01680050f2a 0xe8c33687bf0156 0x8c0518025016e)) (q (w 0x22051c0a3004a 0x5b4363847900ae 0x2de06282c08157 0x123c19a8b17111a) (w 0x2ac27689c1009a 0x44051802502da 0x127c06a81768157 0x1ce43a6845305d6))) (q (q (w 0x1dcc3bc87810eee 0x19c04b82c702da 0x4c035826f018e 0x16a2033c0110aea) (w 0xac44e085470f5e 0x534273841b0a56 0x182424783350fee 0x1ae0b68011001e)) (q (w 0x10fc19a80b7162d 0x2704026848f0fee 0x940b6806b09da 0x4405180ab00ce) (w 0x1ae09a809e80cf 0x1b1c02b804f0011 0x124204bc0250146 0x10441ba886b1706)))) (q (q (q (w 0x29bc0278009111a 0x1ac008800f14b2 0x94363809709da 0x270c00a406b8146) (w 0xce43ff84af096a 0x8541e3868b0d7e 0x1e0438f811500be 0x4c3b987790eea)) (q (w 0x316c21a4015801e 0x1d84069844714b2 0x1aac3ca800f0c4e 0x85439540978752) (w 0x3c04b8450813f 0x1ac23b80150d8e 0x563df80a300ce 0x10fc08b80ad1ae9))) (q (q (w 0x112c1948135088e 0x348413a836880d7 0x49a02cc00f00b2 0x83c056829713be) (w 0x18429180f71a86 0x4d408d811700ba 0x25e1d180110aea 0x2ae5f1802f16f9)) (q (w 0xf6439f802f0e69 0x25c055844d077e 0x1ac0ac80110aea 0x28c36380b500ce) (w 0x1ec2017c015004a 0x2d4035802f00b6 0x28c00a80250d8e 0x1c34052402f8f7e))))) (q (q (q (q (w 0x3c0d9800901ba 0x28c01286c700ce 0x9a02dc159005e 0x1a2013c79308a6) (w 0xc5c02f8215078e 0x564345844301c6 0x9e401380d3088e 0x19c02d8027801e)) (q (w 0x1efc0178025002a 0x13746278cee802b 0xbe09c801107e2 0xaac107802b0e95) (w 0xe5c26b86830d66 0x12dc4bd8bab072a 0xbc04d8a09007a 0x4409c83f119de))) (q (q (w 0x1ca015c7db002a 0x940918bab0082 0x4cc3f8402f802a 0x1a0c1558524807b) (w 0xf40158bab09ae 0x540088167005e 0x16e342875c8083 0x1cc4017803d042a)) (q (w 0x5401580410f26 0x542528010805f 0x11b401983b6807b 0x4dc623850112da) (w 0x135c10782ab0e96 0xac0d58bab0d06 0x54012803d090e 0x163426a40338022)))) (q (q (q (w 0x18442454041801e 0x1f6c01780110066 0x1c8439d82be8067 0x1a6449871880cf) (w 0xbc01280230065 0x1c8402f807c805f 0x1c6a02fc00f0f0a 0x19b4449872503d2)) (q (w 0x1143a540738746 0xbc05382970556 0x5401280330056 0x85401e805a802b) (w 0xcc00a87930e62 0x1d200ac0550056 0x236c026402b825e 0x17e441b402f804a))) (q (q (w 0x20f441d83f50886 0x53408e81fd0052 0x36c0ba84090fee 0x3c0268b990492) (w 0x5c4159848b00e2 0x540088145004a 0xeb2017c02f0262 0x17c468383f91a36)) (q (w 0x47463e803f029a 0x3742938ab302d2 0xbbc004848d0fea 0xac00781b30022) (w 0x9400a8011028a 0x384011402b805e 0xac36384c1023a 0x3c01780250366)))))))) (q (q (q (q (q (q (w 0x542d580248057 0x2e640568194805f 0x940b8800f009a 0xa2017c02f0056) (w 0x924461814d12da 0xacc008804d08c2 0x1c40178015004a 0x193c0114029802a)) (q (w 0x1d042d940238022 0xa5c147823b092a 0x3441ff8bab09ae 0x12343fa811d100e) (w 0x9401585d70982 0x3c01480530de6 0x8e01480250046 0xbe00780590f09))) (q (q (w 0x1fa011c0550045 0x50c2db811b000e 0x14bc1174033801e 0x442938c7d0592) (w 0xf600a8023004a 0x16ac01e80910065 0x4400a80250d8e 0x5601180290056)) (q (w 0x10a41ba8557133d 0x103c6aa8b971376 0x3c0128011103e 0x29a011c0150c0e) (w 0x4bc6978029852e 0xbbc0ac80a50102 0xec000402b804a 0xb451d8bd68003)))) (q (q (q (w 0x10fc22183ff0406 0x3c0008279088e 0x17b2000c33f0d72 0x1d5421584f505d6) (w 0x8c01580010f12 0x601281590d16 0x32406781a300d1 0x19b406b80670082)) (q (w 0x11fc0ac83a30d16 0x181c245816700f6 0x400a881d0ae6 0x4cc33540238022) (w 0x3c0088001005b 0x231a019c0150046 0x1b042a281630b8a 0x135c10782970526))) (q (q (w 0x155c2438bab0d06 0x5401280330022 0x30c0d180728077 0xbe01783a300be) (w 0xec017803119dd 0x155c00780230066 0x4400a80250002 0x400a86568003)) (q (w 0x9411380008047 0x26f4055402f8056 0x9c1c4806b00c2 0xa5c3608d730f7e) (w 0xac60a8bab09ae 0x8c0128001002a 0x540474023805e 0xb546af83a6804f))))) (q (q (q (q (w 0x2015c75f0f66 0xb2013c025004e 0x542ba881d001e 0xb600080230022) (w 0x1cca017c09f0085 0x2cc01781a3107e 0x207429980170f2a 0x540168bab0046)) (q (w 0x9400880010aea 0x3552000c055004e 0x302c303840f101e 0x3c303881d143a) (w 0x9400a80010022 0x1dc0b5864c802f 0x942ab8009011a 0x8e0088487002a))) (q (q (w 0x41c01181ef0bed 0x9e0128015001e 0x1e5400a855704d1 0x9c1778017001e) (w 0x532013c7bf0022 0x8a016c5c50b86 0xb40128015034e 0x9400080150df6)) (q (w 0x7bc011402f8022 0x5437d802d005e 0x8e01280110002 0x1efc3ca802b0f49) (w 0x9c00b800f0046 0x3e00880150aae 0x84431f81a315fd 0x1a0c1d180c302fe)))) (q (q (q (w 0x4e401a401789ae 0xa5c10a8721004f 0x9402a84d70d06 0x5145d580150046) (w 0xae0088001001e 0x135c00b8297004d 0x155c009802b00aa 0x2eac00a8023004a)) (q (w 0x44000800f028a 0x2007c2c30003 0x18340004011848e 0x560db80008027) (w 0x200bc1bf0001 0x3c4000402381ea 0x9e0768000804b 0x2015c0df0001))) (q (q (w 0xb84000402d81d2 0xce16f8000805f 0x201ac2e30001 0x183c000403b85b6) (w 0x1062cd8000807b 0x2021c2510001 0x22440004045849e 0x14e4c58000809b)) (q (w 0x202cca8b0001 0x167c000405b88fa 0x186211800080bf 0x2033c24d0001) (w 0x247c0004069977e 0x1c643c800080d7 0x2039c8010001 0x2324000407591be)))))) (q (q (q (q (q (w 0x1ee69c800080ef 0x203ecc870001 0x162c00040819942 0x23e67b8000811b) (w 0x2048c2310001 0x5bc00040978b92 0x27e30a80008137 0x2051c6350001)) (q (w 0x192400040a581ce 0x2b632080008157 0x2059c0f30001 0x14e400040b58c4a) (w 0x30e2d68000816f 0x2063c1dd0001 0x222c00040c9910e 0x33e38080008197))) (q (q (w 0x2069c6610001 0x154c00040d58986 0x146028800081af 0x206cc1610001) (w 0x1bc400040db9b0e 0x37e3c3800081bb 0x2070c1f90001 0x3c12240018036)) (q (w 0xf420781c6801f 0x276a071c4e90037 0x17444040e795f2 0x1ae460a843c81d3) (w 0x95c4a040ed867e 0x3c62e0805081df 0x3ce02880550b81 0x3d61d4887103e9)))) (q (q (q (w 0x5c41840f780ba 0x62c14840f986d6 0x3ee2c08af315de 0x3e401781eb0ae1) (w 0x4c02c8023002e 0x5a400a814c802f 0xa3c14a803500ea 0xe7c29140158026)) (q (w 0x166145803a8047 0xf416b80db012d 0x13ec3ea407580a2 0x16ec057803305ca) (w 0x3e4085800881f3 0x1fc08e40f9816a 0x1e2081c05101fb 0x66c07b40798336))) (q (q (w 0xc5c072891a81ef 0x111421f805d0f4a 0x2cc02d811d0dce 0x1ab402880090faa) (w 0xfec65740e5867e 0x1743d287cf06da 0x12ec18b87d5023a 0x39401e861b182a)) (q (w 0x216435684ed00a2 0x42c177838d067e 0x52c0e140e58102 0x41e04b80c904b2) (w 0x43e00384150191 0x43c01e80e90239 0x3a604080e50206 0x322087c19b01e9))))) (q (q (q (q (w 0xcb4034811d01ee 0x39449280e9000a 0x4c07c406980a2 0x1872072c06900a2) (w 0x394074c05108be 0x9940fb40e580d2 0x4743d2805d07f6 0xcfc42c87d5042e)) (q (w 0xbbc60a83a30cda 0x14403480e5007a 0x5246ab85fe81cb 0x1c038c07110f6) (w 0xb9414b803b0206 0x131c30c862d0336 0x144072892500d2 0xa5c038803a81ef))) (q (q (w 0x1864316819b05ca 0x249407b8005098e 0x1a6028806901ca 0x1c60158c150699) (w 0x1a603480e5804a 0xe8c08e805d0045 0x39402880690047 0x2494087861680d3)) (q (w 0x13b402e806d158a 0xc9c22781b901be 0x249c0348051099a 0x9cc17640df80d2) (w 0x3de4e5800881cb 0xe431540f980d2 0x20c19d841f001a 0xf4c33d8399010a)))) (q (q (w 0x1554132850d070a 0x3d432288590cda 0x249419f83a302b2 0x26408e805d00da) (w 0x37c03480510faa 0x36034892701f2 0x134012855b00d1 0x54058400d801a)) (q (w 0x272c00480db011a 0x1a400ac03700a2 0x3401b804d001a 0x1704006c05500d2) (w 0x3780a2 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1499250),(6,136905305620595),(7,4206132396423546994706),(8,12282405043),(9,2056427),(10,136903090692250),(11,1080993117883162739),(13,136354610241650),(17,1080964526218010656),(18,1794203),(19,1269899),(20,101714489630752),(21,1286299),(22,1269907),(23,137451571331226),(24,121510666289266),(25,137451571396762),(26,137450900242586),(27,1080987068085985312),(29,103366039781530),(30,2056411),(32,2056306),(33,12282388594),(34,12282388627),(37,136904298946674),(38,1269894),(39,14698029195),(40,46),(41,15100747923),(42,33),(43,129208120205459),(44,6936809038262578765978),(45,1126028563864248367),(47,16175128690),(48,1925327),(49,136904701501554),(51,136904365744242),(53,1204366),(55,911224825362459704858342187055),(56,8855446081557708890144),(57,1310867),(58,8634062628626199953542),(59,12349530259),(60,6973639401789924311054),(61,12684951709),(62,1974507),(63,7600707155339020124207),(64,1925351),(69,65894242415656458270081139),(70,126456119320623),(71,10268860561),(72,1286297),(73,1121528812057813107),(74,911224825362865045867638415407),(75,9224425977034451271727),(77,8633769856713981050927),(78,136354475475033),(79,15772041355),(80,1116971880478548015),(81,1949915),(82,986388935117963421),(83,79168595681312),(84,954879131560116373),(85,14765744330),(86,12349530267),(89,1053962723153567791),(90,1058445978326098035),(91,14765744275),(93,1035941177348661382),(95,65289816399338940839116936),(97,12281856078),(99,12282183794),(100,9224191785455781560435),(101,100614911615090),(103,109413688991858),(105,14698299562),(106,14698381451),(107,7969817677748769996847),(108,1843357),(109,100617327558790),(110,136901479989383),(112,53802880822253121022722062),(113,1117021365885165682),(114,11806997154651257036832),(115,75264635363109005894025425),(116,1126031863943315662),(117,616566683599811958333391380594),(118,8634085152673194278938),(119,1058469622188810394),(120,136355549462560),(121,16644964534),(123,113809789436038),(125,1040455772629549103),(126,7600752191885049643055),(127,131957302051005),(128,119860056178803),(131,619040748518446070702785060911),(132,9187537010630480781426),(133,10335953031),(134,16846266539),(172,413),(175,1035946675377078426),(178,1121528813064913011),(179,132506252435609),(185,8892384585907574980655),(194,12282372265),(200,9664077871),(224,12987156408366782971936),(225,1053936882281431087),(231,1080987069898670224),(237,1053939631060500527),(250,1360113478899417102),(255,69521278381151396480745587),(274,25841274978329),(281,797231703320035375),(282,1585320401323032608),(284,53332488618016),(286,1013431426220671090),(289,75264524655623515695136815),(292,136901480063123),(299,1058469622188712090),(307,9187559533578030284881),(310,12685074613),(320,12415533088),(321,1396146674501828646),(323,1396146674501730326),(359,9187564043225643245683),(363,14698537099),(364,32989040082969),(374,1441283825912373280),(375,1286289),(377,85772108693537),(378,100953940022974209282146318),(379,4427619444242053169176),(385,12765845015779298992207),(397,63779392602162),(401,9187564039927242539122),(405,15973605511),(414,9187564047073933918377),(415,428),(416,1049465170840576134),(425,299616249703458678612812840966),(427,16711950546),(439,123708951330963),(442,1117015867454496920),(449,136351656902713),(452,53332488683552),(454,10335953035),(465,432),(474,12214280217),(475,123709823844505),(478,16711852146),(485,9187564034978970435768),(487,8486484171884657164403),(501,1085495067303846033),(502,129206576603275),(513,16779190479),(522,11476877451),(534,136905372541043),(541,34155991763780352531103776),(555,436899746691678225),(558,14295441522),(563,833263249386504239),(576,53330005327897),(596,1121528813870399654),(600,1441182120482643985),(601,123160135155868),(612,463901001410535438),(614,8523413689381266964527),(619,4026990624),(629,15436898419),(630,15705333875),(657,15975704552955713945614),(673,106394622638973023098249248),(683,16175161458),(685,119860660068467),(690,136904298414215),(695,72846414752957380297097388),(712,1657386792527724592),(732,134705409843314),(733,126457931743386),(742,5030634339535233643548362099196080),(759,1121528813870252208),(763,126457662824562),(792,69520835506133846053937167),(811,15503941746),(815,1121523865061326963),(820,136901480038569),(821,8892344073304755404914),(826,1085496717980950733),(830,3547447),(838,9187514500330670375112),(842,3547457),(847,136904701305001),(850,3383631),(854,3514703),(856,15100756121),(858,594279228978066643760893263987),(860,3514715),(865,579425459885146873213295001647),(875,14496718962),(877,1080987069696835665),(883,62126165450784),(897,136901479964807),(899,1360149213027319846),(919,14832803987),(944,927820694585802784),(997,108864067543182),(1009,1121528812863561843),(1015,9150593986187708997784),(1017,3383599),(1020,75264487744112722489966707),(1029,1121523865396904051),(1040,1441214006924009504),(1041,8855419025868775497821),(1047,14698102898),(1059,136904768422041),(1068,3514721),(1074,130307229155533),(1089,1117015865104793657),(1090,1121523862913581171),(1094,14698610835),(1108,9799082127),(1126,3481969),(1143,13892845703),(1170,131951059410991),(1171,13892796551),(1174,15101190345),(1184,15101272268),(1189,136351858401432),(1190,15101165766),(1215,123705394077835),(1216,13892845707),(1248,1085494518957400233),(1253,13892796555),(1258,16779141351),(1262,136904298954960),(1280,16779190507),(1290,11806425144171730042905),(1320,10738606215),(1323,15100747918),(1327,14094033031),(1339,15503917191),(1369,16711999689),(1380,136904701304985),(1400,113810192154769),(1460,10268844167),(1474,103915862720668),(1510,1908937),(1515,13355925639),(1524,75566497788544600430035082),(1537,119857237205085),(1546,123159933321309),(1565,1080981022584717456),(1573,16711803081),(1585,981899631557959818),(1598,136904768413877),(1617,101167351849095),(1646,11806461172968749006865),(1651,34155733486838174024327200),(1655,132506252443793),(1662,66497856833793073716871316),(1670,819738704729284624),(1676,1116992772810154000),(1693,1117005969499996217),(1709,1117024664487215311)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x1c047807f00d5 0xdc01180508073 0x85c14080ac8047 0xde011803700a2) (w 0x1f4c3d6882306a5 0x34401b879f0f72 0x24005802b004a 0x340118027005a)) (q (w 0x9401680090ab6 0x2e02a8023004e 0x22006c4ab02c9 0x8e01e80c9082a) (w 0x13b41e7824300a1 0x8c0058009016a 0x111c1c486c2806f 0x30542d381ff0a26))) (q (q (w 0x1f402d861b085a 0x17bc2dd84110812 0x1fc04382ef0112 0xdc0038073023a) (w 0x2201bc00b00a2 0x2741c44069816a 0x21642a182ef182a 0x4d417a406b867e)) (q (w 0x1ac08e811700ba 0xdc011833f0d5a 0xe34393402380d2 0x1ef43bc800919ba) (w 0xe8c34a80510046 0x15c0354023806e 0x1a6059806a80af 0x12e202bc7bf00ae)))) (q (q (q (w 0x1ac05b86750e5e 0xbbc02b84eb00d2 0x1efc01c800700fe 0x14401b8023023a) (w 0x280400540238016 0x2f5c08040378026 0x1a601e8057800a 0xc0288037020e)) (q (w 0xbda011c023000a 0x1d8411c84210bd2 0x3043df831b09ae 0x8ec25c814306ee) (w 0xffc2028499020a 0x125c05580d305ca 0x13c024804701aa 0xf408e8009022e))) (q (q (w 0x33f4052404f8166 0x1c0c06e800d00f6 0x2f340c2856e801b 0x1fbc23a82c11296) (w 0x50c054800d06ea 0x10140088ca3018a 0x25c08e811701ae 0x13c001810b17d2)) (q (w 0x8c0058051007a 0x164442400d806e 0x11c0a18c7d00f6 0x1a7c56484a90a4e) (w 0x4741e780091152 0xfac0a64011822e 0x24c03f86690a4e 0x1c022808d0492))))) (q (q (q (q (w 0x47400580510022 0xcfc35682f48023 0xea01ec05d1152 0x27040e1814d04da) (w 0xe404680771296 0x4401e8007008a 0x342768051023a 0x15c0058023006e)) (q (w 0x1b408e400d801a 0x8e1c180a68023 0x6443c184c90f8d 0x47402e84ed099a) (w 0xdc00680510022 0xe60e1802e8023 0xee11981e30075 0xf608681db0b49))) (q (q (w 0x4600689270021 0x14408e805d01c1 0xa3c14b8295029e 0x3400889cb01b6) (w 0x3b2006c00d124e 0xdc06880250056 0x1340064011801a 0x2c00885770656)) (q (w 0x19408c400b80aa 0x1f400b8008801b 0x2c12b8941111a 0x1c4ea83ce8023) (w 0x47408b813900fe 0x44009800b00a2 0x4e09c8af08023 0x22008c0610021)))) (q (q (q (w 0x277200bc00b12fe 0x1184405865f1876 0x1e0c34a80e4806f 0xf2a022c0510746) (w 0x1a3421f83e70052 0x1140b984a90fc6 0x44276800b08c2 0x5c011801700a2)) (q (w 0x4e407e401780a2 0x5c022c00700e6 0x28a00bc0510016 0xdc35a834109fe) (w 0xb3c216815e806f 0x11841ab8443006e 0x28201bc11d1152 0xe8c05385230556))) (q (q (w 0x11402e88a9006e 0x1f5201bc74b023a 0x5a022c7a5012a 0x5e028800b006e) (w 0xec2d2403781ee 0xecc3fc833d007a 0x2bc02d83d510ca 0x312c1b784430812)) (q (w 0x8c003846106ae 0x13b402880fb023a 0x2c00b80130022 0x119c2e64007806e) (w 0x1dc1ea8d5b1296 0x241b7808d125a 0x13b402880151396 0x1c03a800b0026)))))) (q (q (q (q (q (w 0x2532003c011002e 0x41c5eb805704ae 0x1403480510006 0x32008c0070016) (w 0x3bc080400d8272 0x474005805101ae 0x8400680050006 0x2c0038011023a)) (q (w 0x252c5c28038800b 0xc0348293052a 0x1408e801f01b2 0x14400380110aca) (w 0x15400586b10016 0x2944002c04d0007 0x1d2a003c00b0272 0x29c68687830962))) (q (q (w 0xbcc02883a30d2a 0x36001802b000e 0x3405382970159 0xc015800705e6) (w 0x22c52f400780a2 0xb40028a570032 0x1c09b8003004a 0x600080038016)) (q (w 0x1e2002c025105d 0x474019803500ba 0x424001804100a2 0x1f5410b80550b76) (w 0x1c4001808100a2 0x3cc001800500aa 0x2e0018004800f 0x1a9446682ef00dd)))) (q (q (q (w 0x1a443e78c030fe6 0x1544108ce70d16 0x341da874a801b 0x1efc3ea80510016) (w 0x3a003c7a5000e 0x55c1438283017a 0x89416c82110f8e 0xc028829d0902)) (q (w 0x1d2c1d1867d00aa 0x1efc001805f0f06 0x18c40fa4007800e 0x318c2ac819b0e0e) (w 0x16e42c8809f0aba 0x10fc3f988cd0212 0x99c345869101ce 0xc450a821713ba))) (q (q (w 0x1d2c23087d501d6 0x1c2ab80810082 0x154005800300a2 0x2804078400b8f06) (w 0x15400580030082 0x1c001804a8017 0x3e37387d4801b 0x341c1805100aa)) (q (w 0x4402f80e28023 0x360058003001a 0x1fcc35288cd0089 0x285409c868b0d22) (w 0x118401887d509b2 0x1c00180510e96 0x45a008c00d0016 0x4e3d287cf0606))))) (q (q (q (q (w 0x463c180550021 0x1c00880030645 0x3c0284011801a 0x3e02a80110706) (w 0x4e467784990025 0xcfc35c87b3014e 0xe0c00680510016 0x1540088007001e)) (q (w 0x10420140018002 0xb5c493809a800f 0x2e0018051004a 0xc020840301c9) (w 0x14400081590d16 0xc1ce80c30f06 0x22000c0550002 0x361df86d707da))) (q (q (w 0x1efa007c0030cad 0x460ac86bf0382 0x29dc009c04d022d 0xba00ac00108d2) (w 0xfc023839b01fe 0xc5404d811d0092 0x29dc559845d009a 0xc020805108d2)) (q (w 0x12cc09a81cf0002 0x2040008015025e 0x3c40018063001e 0x4d45b48012801f) (w 0xc02f800e8027 0x2ec05f400f80aa 0x24423483bd0886 0x23c5b481350006)))) (q (q (q (w 0x260400440158002 0x2da40478015002f 0x660008015826a 0x1a541768297108d) (w 0x8d421d86c50a26 0x30543df800100a2 0xc0008091000a 0x1440078019124a)) (q (w 0x3c00c86db000b 0xcac00640198faa 0xc0008469000a 0x3c43ea80190afa) (w 0x400a80f0800b 0x104074400d801e 0x56002800f0006 0x2008cc150021))) (q (q (w 0x443ea40198122 0x52006c00d0032 0x154002800d0016 0x2e0098000800b) (w 0x12006cd19014d 0x741a0401180fa 0x2e40148603019a 0x11a41de85f70886)) (q (w 0x14400580010122 0x3c274800300ce 0x115c69d40138022 0x29c60a800d1106) (w 0x14400080910036 0x2c008801309d2 0x140038003001e 0x1372002c0550006))))))) (q (q (w 0xc23983b7047a 0x3c40028001026e 0x1c0b3866a800f 0x400281370006) (w 0x1c4778016800f 0x4002813700a6 0x33c3e5400580aa 0x9c01680090196)) (w 0x1402180c7051e 0x10006 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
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
  intro h32 h55 h59 h61 h62 h75 h79 h95 h96 h97 h107 h111 h123 h126 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1168,Z2070,(R Z3121 u123 123)⟩,⟨Z353,Z1344,(R Z2302 u61 61),Z3591⟩,⟨Z704,(R u32 Z1623 32),Z2630,Z3861⟩,⟨(R u18 Z983 18),(R u34 Z1917 34),(R u127 Z2849 127),Z4048⟩⟩,⟨⟨(R u65 Z127 65),(R u32 Z1202 32),(R u34 Z2131 34),(R u63 Z3270 63)⟩,⟨(R u1 Z423 1),Z1404,(R Z2354 u62 62),Z3641⟩,⟨(R u32 Z789 32),Z1779,(R Z2670 u50 50),Z3902⟩,⟨Z1037,(R Z1979 u55 55),(R Z2907 u128 128),Z4111⟩⟩,⟨⟨(R u65 Z225 65),Z1248,(R (R u107 (R Z2220 u75 75) 107) u123 123),Z3341⟩,⟨Z565,(R Z1446 u96 96),Z2435,Z3762⟩,⟨Z821,(R u98 Z1828 98),(R (R Z2722 u55 55) u61 61),Z3931⟩,⟨(R Z1070 u81 81),Z2013,Z2957,Z4153⟩⟩,⟨⟨(R u79 Z328 79),(R u18 Z1297 18),(R u107 Z2255 107),Z3524⟩,⟨(R u79 Z648 79),(R Z1497 u95 95),Z2499,Z3817⟩,⟨(R Z941 u17 17),Z1887,Z2757,Z4017⟩,⟨(R u82 Z1109 82),Z2045,(R (R Z3017 u114 114) u126 126),(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1179 u95 95),(R u107 Z2094 107),(R u127 Z3163 127)⟩,⟨Z388,(R Z1367 u59 59),Z2320,Z3613⟩,⟨Z719,(R u32 Z1630 32),(R Z2641 u123 123),Z3875⟩,⟨(R u82 Z999 82),(R u98 Z1936 98),Z2859,Z4056⟩⟩,⟨⟨Z172,Z1214,(R u98 Z2148 98),(R u63 (R u32 Z3274 32) 63)⟩,⟨(R u65 Z441 65),(R u32 Z1412 32),Z2362,Z3683⟩,⟨Z795,(R u107 Z1790 107),Z2679,Z3912⟩,⟨(R Z1044 u17 17),(R Z1984 u55 55),(R Z2911 u128 128),Z4127⟩⟩,⟨⟨(R u65 Z233 65),Z1264,Z2235,Z3452⟩,⟨(R Z613 u75 75),Z1464,Z2459,Z3774⟩,⟨(R u82 Z907 82),(R u98 Z1839 98),Z2735,Z3938⟩,⟨Z1076,Z2021,(R Z2961 u123 123),Z4158⟩⟩,⟨⟨Z333,Z1311,(R u107 Z2259 107),Z3540⟩,⟨(R u79 Z656 79),(R u32 Z1502 32),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3830⟩,⟨Z952,Z1894,Z2783,Z4025⟩,⟨(R u82 Z1119 82),Z2052,Z3087,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u32 Z1184 32),(R u107 Z2103 107),(R Z3175 u126 126)⟩,⟨Z401,(R (R Z1391 u75 75) u123 123),(R Z2324 u111 111),Z3617⟩,⟨(R u79 Z752 79),(R u98 Z1736 98),(R Z2646 u123 123),Z3883⟩,⟨(R u82 Z1009 82),(R u98 Z1943 98),(R Z2883 u55 55),Z4062⟩⟩,⟨⟨(R Z189 u66 66),Z1227,(R u98 Z2157 98),Z3325⟩,⟨(R Z455 u75 75),Z1428,(R Z2376 u126 126),Z3726⟩,⟨(R u79 Z805 79),Z1799,Z2690,Z3916⟩,⟨Z1052,Z1997,(R (R Z2935 u59 59) u61 61),Z4131⟩⟩,⟨⟨Z244,Z1274,Z2241,Z3491⟩,⟨Z618,(R Z1473 u61 61),Z2474,Z3792⟩,⟨Z924,Z1852,Z2747,Z3949⟩,⟨(R u18 Z1083 18),Z2030,Z2968,Z4162⟩⟩,⟨⟨(R u79 Z340 79),(R u82 Z1323 82),Z2267,Z3553⟩,⟨(R u79 Z660 79),Z1534,Z2604,Z3835⟩,⟨Z963,(R Z1901 u97 97),(R (R Z2805 u114 114) u126 126),(R (R Z4033 u62 62) u126 126)⟩,⟨Z1141,Z2057,(R Z3094 u59 59),Z1141⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1192,Z2117,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨Z406,(R u32 Z1395 32),Z2329,Z3632⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),Z1765,Z2655,Z3895⟩,⟨Z1021,(R u98 Z1950 98),Z2898,Z4105⟩⟩,⟨⟨(R u1 Z200 1),(R Z1234 u96 96),(R u107 Z2198 107),Z3333⟩,⟨(R Z510 u66 66),Z1440,(R Z2381 u126 126),Z3739⟩,⟨(R u79 Z812 79),(R u34 Z1813 34),(R Z2699 u114 114),Z3923⟩,⟨Z1063,(R Z2008 u111 111),Z2946,Z4137⟩⟩,⟨⟨(R Z296 u66 66),(R Z1285 u81 81),(R u107 Z2250 107),Z3498⟩,⟨Z638,Z1493,(R (R Z2484 u111 111) u128 128),Z3803⟩,⟨Z936,Z1868,Z2751,Z3956⟩,⟨(R u18 Z1094 18),Z2041,Z2994,(R (R Z4166 u62 62) u126 126)⟩⟩,⟨⟨(R u79 Z344 79),(R u82 Z1332 82),Z2285,Z3575⟩,⟨Z671,(R u63 (R u32 Z1560 32) 63),(R (R Z2620 u55 55) u59 59),Z3849⟩,⟨(R Z969 u81 81),(R u34 Z1906 34),(R u127 Z2841 127),Z4041⟩,⟨(R Z1155 u55 55),Z2061,Z3117,(R Z1155 u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1171,Z2083,(R (R Z3122 u123 123) u128 128)⟩,⟨Z377,(R Z1363 u59 59),Z2308,Z3594⟩,⟨Z707,(R u32 Z1627 32),Z2632,Z3864⟩,⟨(R u18 Z985 18),(R u34 Z1918 34),(R u127 Z2850 127),(R (R Z4049 u62 62) u126 126)⟩⟩,⟨⟨(R u65 Z130 65),Z1205,(R u34 Z2132 34),(R u63 (R u32 Z3271 32) 63)⟩,⟨(R u1 Z426 1),(R u32 Z1406 32),Z2356,Z3644⟩,⟨(R u32 Z791 32),(R u107 Z1780 107),(R Z2671 u50 50),Z3906⟩,⟨Z1038,(R Z1981 u55 55),Z2908,Z4112⟩⟩,⟨⟨(R u65 Z226 65),(R Z1259 u17 17),(R (R (R u107 (R Z2221 u75 75) 107) u111 111) u123 123),Z3357⟩,⟨Z607,Z1447,Z2453,Z3763⟩,⟨(R Z829 u96 96),(R u98 Z1829 98),(R (R Z2724 u55 55) u61 61),Z3934⟩,⟨(R Z1072 u81 81),Z2016,Z2958,Z4154⟩⟩,⟨⟨Z329,(R u18 Z1299 18),(R u107 Z2256 107),Z3536⟩,⟨Z650,(R Z1499 u95 95),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3823⟩,⟨Z948,Z1888,(R (R Z2778 u50 50) u62 62),Z4018⟩,⟨(R u82 Z1113 82),Z2046,Z3071,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨Z88,(R Z1180 u95 95),Z2097,(R u127 Z3164 127)⟩,⟨Z398,Z1369,Z2321,Z3614⟩,⟨Z721,(R u32 Z1631 32),(R Z2642 u123 123),Z3880⟩,⟨(R u82 Z1000 82),(R u98 Z1937 98),Z2878,Z4059⟩⟩,⟨⟨Z184,Z1215,(R u98 Z2151 98),Z3317⟩,⟨(R u65 Z449 65),(R u32 Z1413 32),Z2364,Z3684⟩,⟨(R u32 Z796 32),Z1791,Z2680,Z3913⟩,⟨(R Z1046 u17 17),Z1985,Z2912,Z4128⟩⟩,⟨⟨(R u65 Z237 65),Z1265,Z2236,Z3456⟩,⟨(R Z614 u75 75),(R Z1469 u61 61),Z2460,Z3784⟩,⟨(R u82 Z910 82),(R u98 Z1840 98),Z2736,(R (R Z3939 u62 62) u126 126)⟩,⟨(R u18 Z1077 18),Z2025,(R Z2962 u123 123),Z4159⟩⟩,⟨⟨(R u79 Z334 79),(R u82 Z1316 82),Z2261,Z3542⟩,⟨(R u79 Z657 79),(R u32 Z1503 32),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3831⟩,⟨Z960,Z1898,Z2795,Z4028⟩,⟨(R u82 Z1120 82),Z2053,Z3091,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u32 Z1187 32),(R u107 Z2106 107),(R u63 Z3235 63)⟩,⟨Z402,(R (R (R Z1392 u75 75) u95 95) u123 123),(R Z2325 u111 111),Z3618⟩,⟨(R (R u79 (R Z771 u75 75) 79) u95 95),(R u98 Z1739 98),Z2647,Z3884⟩,⟨(R u82 Z1010 82),(R u98 Z1944 98),(R Z2884 u55 55),Z4063⟩⟩,⟨⟨(R Z190 u66 66),(R Z1229 u96 96),(R u98 Z2158 98),Z3327⟩,⟨Z471,Z1429,(R Z2378 u126 126),Z3733⟩,⟨(R u79 Z807 79),(R u34 Z1802 34),Z2691,(R (R Z3917 u62 62) u126 126)⟩,⟨Z1053,Z2003,(R (R Z2938 u59 59) u61 61),(R (R Z4132 u62 62) u126 126)⟩⟩,⟨⟨Z247,Z1277,Z2242,Z3493⟩,⟨Z626,Z1490,Z2476,Z3794⟩,⟨Z926,Z1854,Z2748,Z3951⟩,⟨(R u18 Z1087 18),Z2031,Z2969,Z4163⟩⟩,⟨⟨(R u79 Z341 79),(R u82 Z1325 82),Z2268,Z3559⟩,⟨Z663,(R (R Z1548 u96 96) u126 126),(R (R Z2615 u55 55) u59 59),Z3837⟩,⟨(R Z964 u81 81),(R Z1903 u97 97),(R u127 Z2834 127),Z4034⟩,⟨(R Z1151 u55 55),Z2058,(R Z3096 u59 59),(R Z1151 u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u32 Z1197 32),(R u34 Z2119 34),(R u127 Z3254 127)⟩,⟨(R u1 Z417 1),(R u32 Z1399 32),Z2330,Z3633⟩,⟨(R (R (R u79 (R Z775 u75 75) 79) u95 95) u111 111),(R (R Z1768 u33 33) u43 43),Z2656,Z3896⟩,⟨Z1023,Z1955,Z2901,Z4108⟩⟩,⟨⟨(R u1 Z206 1),Z1235,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3335⟩,⟨(R Z511 u66 66),(R Z1441 u96 96),(R u63 Z2385 63),Z3745⟩,⟨Z814,(R u34 Z1814 34),Z2700,Z3924⟩,⟨Z1064,(R Z2009 u111 111),Z2947,Z4138⟩⟩,⟨⟨(R Z298 u66 66),(R Z1286 u81 81),(R u107 Z2252 107),Z3500⟩,⟨(R u79 Z645 79),(R Z1494 u95 95),(R (R Z2485 u111 111) u128 128),Z3806⟩,⟨Z937,Z1880,Z2752,Z3957⟩,⟨(R u82 Z1103 82),Z2042,Z2995,(R (R Z4167 u62 62) u126 126)⟩⟩,⟨⟨Z345,(R u82 Z1334 82),(R Z2297 u61 61),Z3578⟩,⟨Z694,(R u63 (R u32 Z1562 32) 63),Z2623,Z3854⟩,⟨(R u18 Z971 18),(R u34 Z1910 34),(R u127 Z2843 127),Z4044⟩,⟨Z1158,Z2062,(R (R Z3118 u123 123) u128 128),Z1158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1176 u95 95),(R u107 Z2091 107),(R u127 Z3161 127)⟩,⟨Z378,(R Z1364 u59 59),Z2309,Z3595⟩,⟨Z713,(R u32 Z1628 32),Z2633,Z3866⟩,⟨(R u82 Z997 82),(R u34 Z1922 34),(R u127 Z2852 127),Z4053⟩⟩,⟨⟨(R Z139 u75 75),Z1211,(R u34 Z2134 34),(R u63 Z3272 63)⟩,⟨(R u65 Z437 65),(R u32 Z1407 32),Z2357,Z3680⟩,⟨(R u32 Z793 32),(R u107 Z1781 107),(R Z2673 u50 50),Z3908⟩,⟨Z1039,(R Z1982 u55 55),(R Z2909 u128 128),(R (R Z4113 u62 62) u126 126)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1260 u17 17),(R (R (R u107 (R Z2222 u75 75) 107) u111 111) u123 123),Z3397⟩,⟨Z610,Z1452,Z2456,Z3764⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1836 98),(R (R Z2726 u55 55) u61 61),Z3935⟩,⟨(R Z1074 u81 81),Z2019,(R Z2959 u123 123),Z4156⟩⟩,⟨⟨(R u79 Z331 79),(R u18 Z1302 18),(R u107 Z2257 107),Z3538⟩,⟨Z652,Z1500,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3826⟩,⟨Z949,Z1892,(R (R Z2779 u50 50) u62 62),Z4022⟩,⟨(R u82 Z1114 82),Z2047,Z3085,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z1181 u95 95),Z2100,(R u127 Z3165 127)⟩,⟨Z399,(R (R Z1389 u95 95) u123 123),Z2322,Z3615⟩,⟨Z722,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2644 u123 123),Z3881⟩,⟨(R u82 Z1007 82),(R u98 Z1938 98),(R Z2880 u55 55),Z4060⟩⟩,⟨⟨Z185,Z1218,(R u98 Z2152 98),Z3320⟩,⟨(R u65 Z450 65),Z1423,Z2368,Z3686⟩,⟨(R u32 Z797 32),(R u107 Z1792 107),Z2681,Z3914⟩,⟨(R Z1048 u17 17),Z1990,(R (R Z2933 u59 59) u61 61),Z4129⟩⟩,⟨⟨(R u65 Z238 65),Z1268,Z2239,Z3488⟩,⟨(R Z615 u75 75),(R Z1470 u61 61),Z2461,Z3787⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1841 98),Z2739,Z3944⟩,⟨(R u18 Z1081 18),Z2027,(R Z2964 u123 123),Z4160⟩⟩,⟨⟨(R u79 Z335 79),(R u82 Z1319 82),Z2262,Z3543⟩,⟨(R u79 Z658 79),(R u32 Z1512 32),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3832⟩,⟨Z961,(R Z1899 u97 97),(R (R Z2801 u114 114) u126 126),Z4030⟩,⟨Z1126,Z2054,(R Z3092 u59 59),Z1126⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u32 Z1190 32),Z2109,(R u63 Z3236 63)⟩,⟨Z403,(R (R (R Z1393 u75 75) u95 95) u123 123),(R Z2326 u111 111),Z3619⟩,⟨(R (R u79 (R Z772 u75 75) 79) u111 111),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2652,Z3885⟩,⟨(R u82 Z1011 82),(R u98 Z1948 98),Z2891,(R (R Z4064 u62 62) u126 126)⟩⟩,⟨⟨(R Z191 u66 66),(R Z1232 u96 96),(R u98 Z2160 98),Z3328⟩,⟨Z491,Z1430,(R Z2379 u126 126),Z3735⟩,⟨(R u79 Z808 79),(R u34 Z1810 34),(R Z2696 u114 114),Z3918⟩,⟨Z1057,(R Z2005 u111 111),Z2943,Z4135⟩⟩,⟨⟨Z289,Z1280,Z2243,Z3495⟩,⟨Z628,Z1491,Z2479,Z3800⟩,⟨Z934,Z1866,Z2749,Z3952⟩,⟨(R u18 Z1088 18),Z2039,(R (R Z2990 u50 50) u62 62),(R (R Z4164 u62 62) u126 126)⟩⟩,⟨⟨Z342,(R u82 Z1328 82),Z2275,Z3564⟩,⟨Z664,(R (R Z1552 u96 96) u126 126),(R (R Z2616 u55 55) u59 59),Z3847⟩,⟨(R Z966 u81 81),(R Z1904 u97 97),(R u127 Z2837 127),Z4038⟩,⟨(R Z1153 u55 55),Z2059,Z3111,(R Z1153 u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u32 Z1199 32),(R u34 Z2125 34),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128)⟩,⟨(R u1 Z420 1),(R u32 Z1400 32),Z2331,Z3635⟩,⟨(R (R (R u79 (R Z776 u75 75) 79) u95 95) u111 111),(R u107 Z1777 107),Z2664,Z3900⟩,⟨Z1025,Z1958,Z2904,Z4109⟩⟩,⟨⟨(R u1 Z211 1),Z1239,(R (R u107 (R Z2218 u75 75) 107) u111 111),Z3337⟩,⟨Z515,(R Z1443 u96 96),(R u63 Z2390 63),Z3756⟩,⟨Z816,(R u98 Z1826 98),Z2710,Z3928⟩,⟨Z1065,(R Z2010 u111 111),Z2948,Z4139⟩⟩,⟨⟨Z300,(R u18 Z1290 18),(R u107 Z2253 107),Z3517⟩,⟨(R u79 Z646 79),(R Z1495 u95 95),(R (R Z2486 u111 111) u128 128),Z3813⟩,⟨(R Z938 u17 17),Z1881,Z2753,Z3959⟩,⟨(R u82 Z1107 82),Z2043,Z3007,(R u82 Z1107 82)⟩⟩,⟨⟨(R u79 Z346 79),Z1341,(R Z2299 u61 61),Z3579⟩,⟨Z695,(R u63 Z1571 63),Z2624,Z3858⟩,⟨(R u18 Z972 18),(R u34 Z1911 34),(R u127 Z2846 127),Z4045⟩,⟨Z1161,Z2063,(R (R Z3119 u123 123) u128 128),Z1161⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z1177 u95 95),(R u107 Z2093 107),(R u127 Z3162 127)⟩,⟨Z387,(R Z1366 u59 59),Z2319,Z3596⟩,⟨Z718,(R u32 Z1629 32),Z2636,Z3868⟩,⟨(R u82 Z998 82),(R u98 Z1932 98),Z2855,Z4055⟩⟩,⟨⟨(R Z165 u2 2),Z1212,(R u98 Z2145 98),(R u63 (R u32 Z3273 32) 63)⟩,⟨(R u65 Z440 65),(R u32 Z1411 32),Z2359,Z3682⟩,⟨(R u32 Z794 32),(R u107 Z1789 107),Z2678,Z3909⟩,⟨Z1043,(R Z1983 u55 55),(R Z2910 u128 128),Z4124⟩⟩,⟨⟨(R u65 Z232 65),Z1262,Z2223,Z3451⟩,⟨Z611,Z1455,Z2458,Z3765⟩,⟨(R u82 Z906 82),(R u98 Z1837 98),Z2733,Z3936⟩,⟨(R Z1075 u81 81),Z2020,(R Z2960 u123 123),(R (R Z4157 u62 62) u126 126)⟩⟩,⟨⟨Z332,(R u18 Z1303 18),(R u107 Z2258 107),Z3539⟩,⟨Z654,(R u32 Z1501 32),Z2525,Z3829⟩,⟨Z951,Z1893,Z2782,Z4024⟩,⟨(R u82 Z1115 82),Z2051,Z3086,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1182,(R u107 Z2102 107),(R u127 Z3166 127)⟩,⟨Z400,(R (R (R Z1390 u75 75) u95 95) u123 123),(R Z2323 u111 111),Z3616⟩,⟨Z723,(R u98 Z1735 98),(R Z2645 u123 123),Z3882⟩,⟨(R u82 Z1008 82),(R u98 Z1942 98),(R Z2881 u55 55),Z4061⟩⟩,⟨⟨(R Z188 u66 66),Z1224,(R u98 Z2154 98),Z3324⟩,⟨(R u65 Z452 65),Z1424,Z2370,Z3688⟩,⟨(R u79 Z804 79),(R Z1795 u97 97),Z2682,Z3915⟩,⟨Z1051,Z1991,(R (R Z2934 u59 59) u61 61),Z4130⟩⟩,⟨⟨(R u65 Z239 65),Z1273,Z2240,Z3489⟩,⟨(R Z616 u75 75),(R Z1471 u61 61),Z2472,Z3789⟩,⟨Z917,Z1850,Z2746,Z3945⟩,⟨(R u18 Z1082 18),Z2028,Z2965,(R (R Z4161 u62 62) u126 126)⟩⟩,⟨⟨Z336,(R u82 Z1322 82),Z2266,Z3546⟩,⟨(R u79 Z659 79),Z1532,Z2594,Z3833⟩,⟨Z962,(R Z1900 u97 97),(R (R Z2804 u114 114) u126 126),Z4032⟩,⟨Z1129,Z2055,(R Z3093 u59 59),Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u32 Z1191 32),(R Z2115 u97 97),(R u63 Z3246 63)⟩,⟨Z405,Z1394,(R Z2328 u111 111),Z3620⟩,⟨(R (R (R u79 (R Z773 u75 75) 79) u95 95) u111 111),Z1746,Z2653,Z3886⟩,⟨(R u82 Z1012 82),(R u98 Z1949 98),Z2897,Z4104⟩⟩,⟨⟨(R Z193 u66 66),(R Z1233 u96 96),(R u98 Z2161 98),Z3331⟩,⟨(R Z509 u66 66),Z1436,(R Z2380 u126 126),Z3738⟩,⟨(R u79 Z810 79),(R u34 Z1811 34),(R Z2697 u114 114),Z3922⟩,⟨Z1058,(R Z2006 u111 111),Z2944,Z4136⟩⟩,⟨⟨(R Z294 u66 66),(R Z1282 u81 81),(R Z2247 u43 43),Z3496⟩,⟨Z637,Z1492,(R (R Z2482 u111 111) u128 128),Z3801⟩,⟨Z935,Z1867,Z2750,Z3955⟩,⟨(R u18 Z1089 18),Z2040,(R (R Z2991 u50 50) u62 62),Z4165⟩⟩,⟨⟨(R u79 Z343 79),(R u82 Z1329 82),Z2276,Z3572⟩,⟨Z669,(R u63 (R u32 Z1557 32) 63),(R (R Z2619 u55 55) u59 59),Z3848⟩,⟨(R Z967 u81 81),Z1905,(R u127 Z2840 127),Z4040⟩,⟨(R Z1154 u55 55),Z2060,Z3113,(R Z1154 u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u32 Z1200 32),(R u34 Z2128 34),(R u63 Z3269 63)⟩,⟨(R u1 Z421 1),(R u32 Z1401 32),Z2333,Z3639⟩,⟨Z777,Z1778,Z2665,Z3901⟩,⟨Z1032,Z1969,(R Z2906 u128 128),Z4110⟩⟩,⟨⟨(R u65 Z221 65),Z1242,(R (R (R u107 (R Z2219 u75 75) 107) u111 111) u123 123),Z3339⟩,⟨Z520,(R Z1445 u96 96),(R u63 Z2396 63),Z3758⟩,⟨Z818,(R u98 Z1827 98),(R (R Z2721 u55 55) u61 61),Z3930⟩,⟨Z1069,Z2011,Z2955,(R (R Z4140 u62 62) u126 126)⟩⟩,⟨⟨Z310,(R u18 Z1293 18),(R u107 Z2254 107),Z3521⟩,⟨(R u79 Z647 79),(R Z1496 u95 95),Z2488,Z3816⟩,⟨(R Z940 u17 17),Z1886,Z2756,(R (R Z3960 u62 62) u126 126)⟩,⟨(R u82 Z1108 82),Z2044,(R (R Z3016 u114 114) u126 126),(R u82 Z1108 82)⟩⟩,⟨⟨Z349,Z1343,(R Z2300 u61 61),Z3589⟩,⟨Z701,(R u32 Z1617 32),Z2626,Z3860⟩,⟨(R u18 Z981 18),(R u34 Z1916 34),(R u127 Z2847 127),Z4046⟩,⟨Z1167,Z2064,(R (R Z3120 u123 123) u128 128),Z1167⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
