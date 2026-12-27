import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2526951 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 792729753094504590) (lf 14631461010) (lf 3342667)) (node (lf 113811198713999) (lf 30239992635415) (lf 123709890863261) (lf 3416479)) (node (lf 12550627467) (lf 12953551024) (lf 110016824868412175078228012) (lf 14630469667)) (node (lf 1384489) (lf 5436448781) (lf 3293443) (lf 13825253454))) (node (node (lf 9597689991) (lf 62126769446953) (lf 6376022087) (lf 3490139)) (node (lf 792713258540826760) (lf 1531963) (lf 123709823844560) (lf 113259361976336)) (node (lf 990895282651873420) (lf 6912811079) (lf 132507057660081) (lf 105564793733166)) (node (lf 32438747504683) (lf 12322848423038629232654) (lf 3162395) (lf 131956428636256))) (node (node (lf 5033287691) (lf 132503030800529) (lf 12691792317210304249880) (lf 3211625)) (node (lf 14161436819) (lf 102816283967642) (lf 1612345848116297798) (lf 13825064984)) (node (lf 53330676293657) (lf 15638077641) (lf 68727329415221) (lf 827446)) (node (lf 129205167055019) (lf 62127843434513) (lf 3359023) (lf 1015922))) (node (node (lf 918828891648401546) (lf 102266662445218) (lf 120410617757850) (lf 3457393)) (node (lf 84628054252200188107210760) (lf 106115557138589) (lf 1630362445917470794) (lf 123155772080156)) (node (lf 1482915) (lf 120410416455883) (lf 14020102025498824900700) (lf 12483264570)) (node (lf 11611234445) (lf 123709085524113) (lf 3391803) (lf 11611234445)))) (node (node (node (lf 1204363) (lf 96218677297294) (lf 7852466261) (lf 3490127)) (node (lf 11745222791) (lf 1396146124410372118) (lf 794719) (lf 3408255)) (node (lf 120409073868939) (lf 680003) (lf 130307833036972) (lf 835619)) (node (lf 3825606697) (lf 15906480331) (lf 3449251) (lf 13825359950))) (node (node (lf 11208351879) (lf 106114751783085) (lf 1540282755513466950) (lf 3490145)) (node (lf 1204243) (lf 1414163272303001642) (lf 63229100089443) (lf 128652524994576)) (node (lf 1261718) (lf 6912794631) (lf 132506990543024) (lf 11677769774)) (node (lf 58827831894059) (lf 114363102478534) (lf 3244321) (lf 16107044965))) (node (node (lf 9597722763) (lf 1466419) (lf 1794139) (lf 3391851)) (node (lf 99516339626131) (lf 35738222026781) (lf 1908841) (lf 835608)) (node (lf 10625756967207516176400) (lf 15638012041) (lf 16443408564) (lf 933942)) (node (lf 8633913991695816810658) (lf 53331750363153) (lf 3506479) (lf 8633913991695816810658))) (node (node (lf 25839664226311) (lf 4094107701) (lf 68725987057755) (lf 3424627)) (node (lf 50031738707987) (lf 1581121) (lf 130307900137643) (lf 10469916700)) (node (lf 98967590600866) (lf 120410416439435) (lf 1056863) (lf 12885729344)) (node (lf 15906250925) (lf 8855378520966094717072) (lf 3522875) (lf 15906250925)))) (node (node (node (lf 1105927) (lf 62125695688749) (lf 14832804051) (lf 3408215)) (node (lf 7600842263877932630150) (lf 35737953558569) (lf 778319) (lf 3539327)) (node (lf 85837127663781805736280084) (lf 11953940565911115726914) (lf 70926084186161) (lf 16107044899)) (node (lf 12416524455) (lf 15906611405) (lf 3383707) (lf 14630568026))) (node (node (lf 13356032135) (lf 132503030849705) (lf 1777753) (lf 3309923)) (node (lf 5570256915) (lf 103916399648923) (lf 1859746) (lf 10469212184)) (node (lf 18143888220177) (lf 7047028807) (lf 64329148424243) (lf 11677876270)) (node (lf 90068884478223274941366282) (lf 113813011087502) (lf 3227941) (lf 16107044966))) (node (node (lf 11476885643) (lf 63225475784723) (lf 12765570287405265141786) (lf 3539307)) (node (lf 3691192343) (lf 68723839311925) (lf 13282160193960214593576) (lf 1015832)) (node (lf 811043) (lf 58829979623499) (lf 1777849) (lf 113262180548666)) (node (lf 3288703019) (lf 123709085573321) (lf 3359031) (lf 3288703019))) (node (node (lf 43433863536647) (lf 12416622771) (lf 68725987057741) (lf 3309941)) (node (lf 10537361547) (lf 35737953509409) (lf 1062978719843958954) (lf 442403)) (node (lf 56628540153895) (lf 1053955576194228362) (lf 8658067521) (lf 12885835840)) (node (lf 1433647) (lf 63227623530515) (lf 3522881) (lf 1433647)))) (node (node (node (lf 2617434119) (lf 62126769446959) (lf 16443482325) (lf 3539287)) (node (lf 82209907429036952849072136) (lf 35737953443865) (lf 106390194929471084095537184) (lf 95667175669776)) (node (lf 121508719730829) (lf 14228750536) (lf 13577380161132188794928) (lf 1015843)) (node (lf 12416524425) (lf 44535523106831) (lf 3375377) (lf 14630748250))) (node (node (lf 110512261177481) (lf 106114751766673) (lf 6510288921) (lf 3424615)) (node (lf 12013723795) (lf 103366643826858) (lf 958565) (lf 442392)) (node (lf 53328528777233) (lf 14027399367) (lf 1666395641519685682) (lf 548918)) (node (lf 129204361732267) (lf 53331750412361) (lf 3162407) (lf 15704408170))) (node (node (lf 24740957921293) (lf 63225878437907) (lf 990912328639266970) (lf 3342701)) (node (lf 31338296188951) (lf 106115557187765) (lf 131957033337000) (lf 102265050841116)) (node (lf 1859747) (lf 58829979607051) (lf 68727329366109) (lf 12483084346)) (node (lf 7315267629) (lf 132505178595473) (lf 3506487) (lf 7315267629))) (node (node (lf 9731956871) (lf 16443220149) (lf 123709890977949) (lf 3187075)) (node (lf 120407060603019) (lf 11806492703664302850080) (lf 62129722712141) (lf 12885426211)) (node (lf 56628540137479) (lf 6241755211) (lf 3162371) (lf 933955)) (node (lf 1360113478899417102) (lf 102158438020455122562727954) (lf 3293509) (lf 1360113478899417102))))) (node (node (node (node (lf 1138823) (lf 96768768688294) (lf 1744981) (lf 3408207)) (node (lf 11745222795) (lf 1396146674501828646) (lf 995415378645057692) (lf 3473789)) (node (lf 14698111115) (lf 12953518256) (lf 110016824881924623227781164) (lf 14631067738)) (node (lf 3288670247) (lf 7315628109) (lf 3326211) (lf 13825261646))) (node (node (lf 10134560903) (lf 62125695639569) (lf 6376022039) (lf 3539291)) (node (lf 936845489248256140) (lf 33539064487979) (lf 15101296856) (lf 119856431841296)) (node (lf 990895282651824268) (lf 6912860231) (lf 132506789224625) (lf 113261375242286)) (node (lf 58827026571307) (lf 114912858300559) (lf 3490077) (lf 15033319520))) (node (node (lf 2885902347) (lf 132504104607889) (lf 15101272277) (lf 3309929)) (node (lf 15944596496403) (lf 1548349) (lf 1612345848116297766) (lf 14630469656)) (node (lf 53330676293649) (lf 14027399305) (lf 13724904574675183108148) (lf 835638)) (node (lf 129204361715851) (lf 62128917192781) (lf 3408175) (lf 129204361715851))) (node (node (lf 918828892453707914) (lf 98968060313746) (lf 1810525) (lf 3482023)) (node (lf 1269787) (lf 106115557073053) (lf 1630362445917470762) (lf 10469818396)) (node (lf 1417385) (lf 129206509478091) (lf 14020102025498824900668) (lf 113262583201856)) (node (lf 15906218155) (lf 132505178546321) (lf 3440955) (lf 15906218155)))) (node (node (node (lf 1335435) (lf 1450033) (lf 5973385237) (lf 3539279)) (node (lf 13892706439) (lf 1515577) (lf 6510338127) (lf 3441023)) (node (lf 8043618171440365453450) (lf 811075) (lf 131957301805228) (lf 1335398)) (node (lf 7046832169) (lf 14832771277) (lf 3482023) (lf 13825441870))) (node (node (lf 13355835527) (lf 97318524526737) (lf 1540282755513466902) (lf 3514795)) (node (lf 1812127763) (lf 1414163272303001626) (lf 106993846205060452603936802) (lf 131951059927056)) (node (lf 1261710) (lf 113812943986823) (lf 132506722107568) (lf 11677777966)) (node (lf 58827026554891) (lf 936862535504150670) (lf 3277089) (lf 933989))) (node (node (lf 10403045515) (lf 32439284441139) (lf 12765570287955625001034) (lf 3441003)) (node (lf 116560313360530) (lf 68723839311931) (lf 62129454243913) (lf 15704342552)) (node (lf 319523) (lf 1663051) (lf 2007273) (lf 1015862)) (node (lf 8633859947400709554314) (lf 62128917192721) (lf 3522863) (lf 8633859947400709554314))) (node (node (lf 43431850270727) (lf 3825639445) (lf 53332555816989) (lf 3506547)) (node (lf 50031738707979) (lf 35738222010417) (lf 129758144512202) (lf 10469998620)) (node (lf 1368103) (lf 129206509461643) (lf 25636634718) (lf 12885737536)) (node (lf 12684992653) (lf 1728595) (lf 3350935) (lf 12684992653)))) (node (node (node (lf 1543626759) (lf 35737416622121) (lf 16443416787) (lf 3424599)) (node (lf 1187857) (lf 35737953558553) (lf 1843297) (lf 9663873040)) (node (lf 85837127663781805736280076) (lf 1679561) (lf 62129722499121) (lf 16107462768)) (node (lf 15637749927) (lf 14832738445) (lf 3522823) (lf 128657491050586))) (node (node (lf 13745036271623) (lf 106114751783057) (lf 6510288981) (lf 3342691)) (node (lf 10134659219) (lf 103916399583387) (lf 827491) (lf 286744)) (node (lf 35736342732825) (lf 5973352521) (lf 63228563054643) (lf 11677958190)) (node (lf 90068884532266470469812234) (lf 1712209) (lf 3260709) (lf 933990))) (node (node (lf 13624369291) (lf 32439284424723) (lf 121510733373595) (lf 3178861)) (node (lf 3691175955) (lf 68723839311901) (lf 16175145161) (lf 10940022812)) (node (lf 1368227) (lf 58829979639883) (lf 134155989614776) (lf 119859250413626)) (node (lf 4094009387) (lf 132505178595529) (lf 3408183) (lf 4094009387))) (node (node (lf 9961593089371192508422) (lf 12685058227) (lf 68725987057693) (lf 3342709)) (node (lf 12550643867) (lf 11806492703664571351088) (lf 129207784521898) (lf 1335350)) (node (lf 30239724199943) (lf 1053962173263995018) (lf 8657969249) (lf 12885917760)) (node (lf 26941189349415) (lf 7718264915) (lf 3547567) (lf 26941189349415)))) (node (node (node (lf 4764917767) (lf 62125695688721) (lf 9003002018649834406036) (lf 3178841)) (node (lf 97316511015053) (lf 11511056563710483300376) (lf 106390194929471084095471648) (lf 9664118800)) (node (lf 846763051944411276) (lf 1630279) (lf 13577380161131920359472) (lf 1335420)) (node (lf 15637881001) (lf 12322848423588720623686) (lf 3490065) (lf 15033213024))) (node (node (lf 109962438189190) (lf 132504104607917) (lf 5973286937) (lf 3457383)) (node (lf 14161207443) (lf 103366643826842) (lf 57731273482311) (lf 12482723864)) (node (lf 53330676293661) (lf 14564270279) (lf 1666395090623021106) (lf 13825065014)) (node (lf 102815948431499) (lf 62127843434569) (lf 3162411) (lf 15704490090))) (node (node (lf 42333143965709) (lf 92487031319405306755432466) (lf 120960977617050) (lf 3285391)) (node (lf 48932092846103) (lf 106115557187757) (lf 1925227) (lf 105563585773596)) (node (lf 10773348927599370633250) (lf 99739700883462732043010058) (lf 68727329366077) (lf 128655343566906)) (node (lf 7315365933) (lf 132506252353741) (lf 3522871) (lf 7315365933))) (node (node (lf 96216999387271) (lf 9002857885867424759956) (lf 121510733455517) (lf 3219847)) (node (lf 120409073885339) (lf 106115557171377) (lf 68726792478797) (lf 12886237248)) (node (lf 88859811084653856798556166) (lf 7315497035) (lf 3187075) (lf 1015875)) (node (lf 1360113478899384334) (lf 120410819158163) (lf 3342661) (lf 1360113478899384334))))) (node (node (node (node (lf 1204359) (lf 96768768688270) (lf 7852433491) (lf 3440975)) (node (lf 13892706443) (lf 1396146674501828630) (lf 1008927826794610844) (lf 3359103)) (node (lf 14698373275) (lf 581699) (lf 132507057873101) (lf 15033172003)) (node (lf 3825541159) (lf 14027432139) (lf 3350935) (lf 128656685744206))) (node (node (lf 13355786375) (lf 62126769446929) (lf 5570617367) (lf 3318163)) (node (lf 936845489248256136) (lf 33539064422427) (lf 15101296848) (lf 123154966773776)) (node (lf 10403111055) (lf 5302181895) (lf 132506990739664) (lf 119858445107246)) (node (lf 58827831877675) (lf 114912858267791) (lf 3522845) (lf 15033401440))) (node (node (lf 5033385995) (lf 7084346957107568115856) (lf 15101272265) (lf 3342697)) (node (lf 29139004497941) (lf 35738222026805) (lf 1612345848116068390) (lf 15033171992)) (node (lf 10625612834976674545680) (lf 15638143177) (lf 13724936101521842143284) (lf 15704342582)) (node (lf 129205167022219) (lf 53331750395921) (lf 3440943) (lf 129205167022219))) (node (node (lf 1171471) (lf 1482805) (lf 53332555817045) (lf 3359091)) (node (lf 50029725442059) (lf 851282596235411612) (lf 1630362445917274154) (lf 128653330300956)) (node (lf 1482921) (lf 129207314784459) (lf 14020102025498824769596) (lf 119859653066816)) (node (lf 12685025453) (lf 132506252353681) (lf 3473723) (lf 12685025453)))) (node (node (node (lf 1335443) (lf 35737416622125) (lf 7852499029) (lf 3342675)) (node (lf 113811198697607) (lf 35737953558581) (lf 778331) (lf 3473791)) (node (lf 1286173) (lf 630857) (lf 1974385) (lf 15704342563)) (node (lf 7046897705) (lf 15906513101) (lf 3514795) (lf 123159932829786))) (node (node (lf 11208417415) (lf 132503030849709) (lf 1540282755513368598) (lf 3162467)) (node (lf 3422740499) (lf 1414163272302936090) (lf 106994141352965631956762658) (lf 9664610320)) (node (lf 1228942) (lf 13423403142) (lf 1085497268139327664) (lf 128654538260526)) (node (lf 58827831861259) (lf 114363102478478) (lf 3178789) (lf 1015909))) (node (node (lf 11476787339) (lf 63225610018867) (lf 12765570287955625000986) (lf 3457387)) (node (lf 1237015) (lf 68723570860085) (lf 62129454243881) (lf 16107044888)) (node (lf 352291) (lf 50033081294923) (lf 1908953) (lf 105565599039546)) (node (lf 8633913990596238000266) (lf 123709085573325) (lf 3211569) (lf 8633913990596238000266))) (node (node (lf 43433863553039) (lf 7852204085) (lf 68725718605853) (lf 3178869)) (node (lf 10404368996933625331722) (lf 35738222010401) (lf 129758144512170) (lf 11677319203)) (node (lf 30239724216359) (lf 129207314768011) (lf 8658067569) (lf 128655746220096)) (node (lf 15906349229) (lf 6107603027) (lf 3375425) (lf 15906349229)))) (node (node (node (lf 2617368583) (lf 26941189333009) (lf 14832836821) (lf 3473751)) (node (lf 82209907356971112272592904) (lf 31339772715033) (lf 53332555800609) (lf 85771570872336)) (node (lf 103914386186381) (lf 1745097) (lf 13577380161132188991568) (lf 933923)) (node (lf 12416589993) (lf 1695823) (lf 3178765) (lf 131956025983066))) (node (node (lf 22541666230281) (lf 132504104607919) (lf 5973385241) (lf 3359079)) (node (lf 10403094675) (lf 102816351084699) (lf 860261) (lf 1335320)) (node (lf 53328528777241) (lf 7047094345) (lf 1666395641519816786) (lf 12482723894)) (node (lf 102816082665643) (lf 53331750412365) (lf 3309861) (lf 1015910))) (node (node (lf 13624500363) (lf 63225878470707) (lf 120410684874907) (lf 3244397)) (node (lf 3691175943) (lf 68723570810909) (lf 16175145129) (lf 95667980976156)) (node (lf 1400995) (lf 50033081278475) (lf 70926889558125) (lf 123157785346106)) (node (lf 7315234859) (lf 132506252353743) (lf 3424567) (lf 7315234859))) (node (node (lf 9731956875) (lf 12685090997) (lf 123709890978005) (lf 3252619)) (node (lf 14698127515) (lf 11806492703664571351072) (lf 1941613) (lf 12482723875)) (node (lf 56628540203047) (lf 1679437) (lf 8657969217) (lf 15033172035)) (node (lf 25841409253391) (lf 6107586579) (lf 3178821) (lf 25841409253391)))) (node (node (node (lf 4765048839) (lf 35737416605713) (lf 5973368903) (lf 3391835)) (node (lf 114908697059469) (lf 12953526453) (lf 106390194929471083827036192) (lf 102264245534736)) (node (lf 990878240020267148) (lf 5302198343) (lf 132507057856721) (lf 11677384750)) (node (lf 15637749897) (lf 12322848423588720623630) (lf 3522833) (lf 15033221216))) (node (node (lf 1812062219) (lf 106114751733905) (lf 53332287332377) (lf 3506535)) (node (lf 12013756563) (lf 103366643761306) (lf 57731273482279) (lf 12885426200)) (node (lf 35736342700049) (lf 13490512009) (lf 2007157) (lf 14630469686)) (node (lf 129205167038635) (lf 62128917192783) (lf 3244331) (lf 16107061360))) (node (node (lf 9887797121270329483274) (lf 102816485367955) (lf 120960977551514) (lf 3375473)) (node (lf 48932092846089) (lf 106115557187741) (lf 59930564976683) (lf 113260167282716)) (node (lf 1384611) (lf 99740291179273090748661770) (lf 68727329235005) (lf 131953878499386)) (node (lf 11879686315) (lf 123709085556881) (lf 3211577) (lf 11879686315))) (node (node (lf 11745239183) (lf 31339772796967) (lf 121510733389981) (lf 3375485)) (node (lf 12550627475) (lf 106115490054320) (lf 68726792478765) (lf 13825064995)) (node (lf 92370185240710) (lf 6241787981) (lf 3195139) (lf 119860592590926)) (node (lf 1360112928808026126) (lf 119860996235410) (lf 3162443) (lf 1360112928808026126))))) (node (node (node (node (lf 1335431) (lf 96768768655502) (lf 6241853525) (lf 3457359)) (node (lf 113811198697611) (lf 1396146674501730326) (lf 6510338139) (lf 3383707)) (node (lf 120409073868947) (lf 614467) (lf 132507057873069) (lf 15033720928)) (node (lf 7046766631) (lf 14832738507) (lf 3416479) (lf 131955220676686))) (node (node (lf 10134610055) (lf 91882494582086001678942224) (lf 6375923735) (lf 3375457)) (node (lf 936845489248239752) (lf 32439015923739) (lf 15101264080) (lf 9664512016)) (node (lf 10335993998) (lf 56630151012359) (lf 132506990739632) (lf 123156980039726)) (node (lf 32438747488267) (lf 113813078204559) (lf 3211553) (lf 15704342629))) (node (node (lf 5033517067) (lf 8855234388183685070992) (lf 123159866671304) (lf 3359083)) (node (lf 46731190542357) (lf 35738222026797) (lf 1612345298024710182) (lf 827416)) (node (lf 10625756967207516209168) (lf 14564270217) (lf 16443416757) (lf 16107044918)) (node (lf 6862972516324592599178) (lf 62128917192777) (lf 3457327) (lf 6862972516324592599178))) (node (node (lf 25839664226315) (lf 7852171315) (lf 53332555817037) (lf 3391859)) (node (lf 50031738724379) (lf 864795044384964764) (lf 1630361895557480490) (lf 131951865233436)) (node (lf 1482925) (lf 129207314800843) (lf 14020102025498287898684) (lf 123158187999296)) (node (lf 11879686285) (lf 8265082710607389065360) (lf 3506491) (lf 11879686285)))) (node (node (node (lf 89070240874630) (lf 26941189365777) (lf 14564368595) (lf 3359063)) (node (lf 13892968591) (lf 31339772813337) (lf 6376087631) (lf 3506559)) (node (lf 51131384569883) (lf 696393) (lf 62129722695729) (lf 15704809578)) (node (lf 11879653543) (lf 14027432077) (lf 3547567) (lf 14630559834))) (node (node (lf 13355901063) (lf 106114751783081) (lf 1540282755110715414) (lf 3260771)) (node (lf 5570224147) (lf 1414162721943142426) (lf 106994141370980030466244642) (lf 9664692240)) (node (lf 10335993998) (lf 1646665) (lf 64329148555315) (lf 131953073193006)) (node (lf 90067113590792198824411146) (lf 114363102445710) (lf 3195173) (lf 15704342630))) (node (node (lf 13624270987) (lf 63225878454323) (lf 12765570287955624935450) (lf 3506539)) (node (lf 1677910035) (lf 68723570860061) (lf 13282128667113555558440) (lf 933912)) (node (lf 417827) (lf 58829174317131) (lf 1908921) (lf 12482797626)) (node (lf 1417261) (lf 132505178595533) (lf 3309875) (lf 1417261))) (node (node (lf 43433863536651) (lf 7852236853) (lf 68725987057749) (lf 3277173)) (node (lf 10537361555) (lf 35738221944865) (lf 129758144315562) (lf 11678277678)) (node (lf 56628003282983) (lf 981897982156300426) (lf 8658067553) (lf 131954281152576)) (node (lf 8707709976289488486540) (lf 7718215763) (lf 3473729) (lf 8707709976289488486540)))) (node (node (node (lf 4764852231) (lf 35737416622097) (lf 14564368533) (lf 3490135)) (node (lf 82209907429036952849072140) (lf 35737953542169) (lf 53332287299617) (lf 10939924496)) (node (lf 121508719730843) (lf 1745101) (lf 13577380161132188991536) (lf 1335410)) (node (lf 15637815465) (lf 44535523139599) (lf 3211535) (lf 14630666330))) (node (node (lf 40133852274697) (lf 132503030849681) (lf 6510288969) (lf 3408231)) (node (lf 10403111059) (lf 846779546229620890) (lf 893029) (lf 11677319192)) (node (lf 35736342732817) (lf 7047159881) (lf 1666395641519816754) (lf 12885426230)) (node (lf 96218878664843) (lf 62127843434573) (lf 3326245) (lf 131957099724906))) (node (node (lf 15944059559947) (lf 63225610002451) (lf 120960977617098) (lf 3309933)) (node (lf 10134634630) (lf 68723570745373) (lf 132506789159081) (lf 10469425180)) (node (lf 1466531) (lf 58829174300683) (lf 70926889558077) (lf 12483076154)) (node (lf 3288702989) (lf 123709085573265) (lf 3473719) (lf 3288702989))) (node (node (lf 113809185431691) (lf 12685058197) (lf 123709890977997) (lf 3449251)) (node (lf 102814874558611) (lf 11806492703664571285536) (lf 68727060930667) (lf 12483584058)) (node (lf 56628003266567) (lf 5436448843) (lf 8657838145) (lf 16107044931)) (node (lf 1360113478899417126) (lf 7718199315) (lf 3227973) (lf 1360113478899417126)))) (node (node (node (lf 79187223900077411688054791) (lf 62126769446957) (lf 5973270551) (lf 3440987)) (node (lf 114910844559503) (lf 12953526441) (lf 123709890961617) (lf 105562780467216)) (node (lf 990895282651873428) (lf 56630151028807) (lf 132507057856689) (lf 102266258800686)) (node (lf 1400875) (lf 12322848423588720590862) (lf 3490073) (lf 128657893703776))) (node (node (lf 2885804043) (lf 132504104607913) (lf 53332287234073) (lf 3539303)) (node (lf 14161240211) (lf 846779546229620890) (lf 57731273252903) (lf 548888)) (node (lf 53328528744465) (lf 14564335817) (lf 68727329415253) (lf 15033172022)) (node (lf 102816082649227) (lf 53331750412305) (lf 3309867) (lf 16107143280))) (node (node (lf 95117487743115) (lf 837768498751226002) (lf 990912328639266970) (lf 3408241)) (node (lf 84628054252200188107210772) (lf 103916399665309) (lf 58830516477995) (lf 119857237147676)) (node (lf 1417379) (lf 99740291233316286277107722) (lf 68726792364093) (lf 12483182650)) (node (lf 12684992683) (lf 132506252353737) (lf 3359035) (lf 12684992683))) (node (node (lf 13892722831) (lf 31339772698647) (lf 123709890928797) (lf 3391869)) (node (lf 14698111123) (lf 12953551032) (lf 110016382146554406048989228) (lf 13825761358)) (node (lf 95668720124038) (lf 7315529805) (lf 3260675) (lf 123159127523406)) (node (lf 97318524510351) (lf 14228807826) (lf 3244363) (lf 97318524510351))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f0e352821b0e4d 0x1f1610d82250e41 0x1f1434c82190d3d 0xef4245839a8f8b) (w 0x1f2619f83188f8f 0x1f2e1d883390759 0x18e43e6c6770b89 0x1f4634385ec8f9f)) (q (w 0x17022f8c58f0be1 0x1a142b547d38d0e 0x1a1c34247d58b22 0x12743ebc56b0c4e) (w 0x1f6e34385de8fb3 0x131c3eec58b0c75 0x17063e885c08fbf 0x3a3f0c36708ad))) (q (q (w 0x1f223f1c027009e 0x1a1c32e47e5870a 0x19d432a47e78d0a 0x140618885010bee) (w 0x8222cdc62b0b35 0x5d40fb47e98382 0x1f4e3e9865c8fd7 0x1b9a3f6c21905f1)) (q (w 0x15aa3f7c79508d6 0xc6c1d847f18d1e 0x4b405b812a8fe7 0x1224246878c8feb) (w 0x1fe60d481f88fef 0x97a3fdc2cb05e5 0x1f6c2f6425f84e2 0x129420787e48fb7)))) (q (q (q (w 0x1ff622e845b0946 0x4aa3ffc3d5094d 0x18ac3144801811e 0x181e33186068c53) (w 0x1822401c3df094d 0x17262e486098c56 0x179a2c4c5890ba9 0x1a042f048058b1a)) (q (w 0x20164028620900f 0x3a404c5710f49 0x1c6c00747038e06 0x203637d800e9017) (w 0x3a407c707001d 0x79417246f78dee 0x17ea408c2ff0606 0x204e2db83110b0a))) (q (q (w 0x205623b83d10631 0xc02345c68b0ad5 0x23c3be481783d2 0x2143be48198e4a) (w 0x162c2e3481b8e06 0x17be2f781fb103b 0x122440780850efd 0x23c393481f8922)) (q (w 0x12243b348218efe 0x208624488209047 0x1d8c412c3cd0631 0x20a6246873c904f) (w 0x20ae07f8103001d 0x20b62f686870ba1 0x16342ec482f850e 0x184e33b86128b1b))))) (q (q (q (q (w 0x3a307c6870c1d 0x198c34646878de6 0x7ec2e3c56b0b8e 0x172e2c785ca8de7) (w 0x1812418c61903f6 0x6dc10248338c26 0x20d61148300836f 0x19fa307c60f0c4d)) (q (w 0x19ec2d748378d02 0x4ba2eec15b0bba 0x2140954839811e 0x20f62fa83109077) (w 0x16da38dc71b02d1 0x17ec2c2c15b0b0a 0x116a135c31104d6 0x20c09545b78176))) (q (q (w 0x2106082812e907f 0x1c8a421c0851019 0x1c0a422c0850106 0x211e082810101fa) (w 0x3a421c8430ec5 0x13ba424c10101fa 0x8d417e484b8382 0xaac40385d2909b)) (q (w 0x3fc094484f8512 0x214e340861c90a3 0x1f7430a48558c22 0x17563e685d490af) (w 0xf341d683870949 0x8ec18047cd811e 0x1b442b686cc90b3 0xea41c3831890b7)))) (q (q (q (w 0x181242ec3cd094a 0xfcc3c8485f8cee 0xb2437548618f66 0x1f4434248638596) (w 0x1dc2342c56b05ee 0x1cca3e8c76507e6 0x3a432c6d505a6 0x12343b248678dde)) (q (w 0x124442180ff10d3 0x1bfe37f800e90d7 0x1a3a436c4a90f3d 0xd14295468f8c56) (w 0x162c330486f867e 0x1e94236878c8cc3 0xe3428548718dc2 0xb3c0d482ac90e7))) (q (q (w 0x3d43aa86e110eb 0xbe243bc0e3020a 0x2f41314879842e 0x19a243dc2b9057a) (w 0xe141b946698cee 0x21fe1d7887d8762 0x13d427b85270f41 0x220e27a85269103)) (q (w 0x14ac293838d0a11 0xdc2443c19b110b 0x222622d8461070e 0x222e39e81750f21) (w 0x4a2446c6810ba5 0x9d4172488f81fa 0x224e082812a9123 0xaea44ac3b3075d)))))) (q (q (q (q (q (w 0x1c9a44bc27104ea 0x22660b58175040e 0x1384263834b0fe5 0x161c2c586490c76) (w 0x226414385d30bae 0x954427489b9102 0x1d540ba86e1059e 0x21ec39380e301ea)) (q (w 0xbec0ee82290256 0x5a425480d11136 0x1e743d1877f0d8a 0x1c1c3d2879f0e7e) (w 0xa2c14e829f0912 0x21ee3fb84910a9e 0x1fec44ec8930ea9 0x7740b4489f8ad2))) (q (q (w 0x1c9c08288970412 0x9540b581750eaa 0x1c1c1458285050e 0xa042634897832a) (w 0x225c21184270a76 0x16442e886350cca 0xa2c105889f0bda 0x33409646358912)) (q (w 0x12a431a889b0ccb 0x1cfc3ce87a30efe 0xa2c24487a50f3e 0x208c3fb84910a9e) (w 0x1754141463590f6 0x21ee12a81a903fa 0x18ec29d8421098d 0x175c2c3858b0cce)))) (q (q (q (w 0x225e14184218ba6 0xaec16081df0395 0x1d5444b82491137 0x22c40780ff10f6) (w 0x1dfc2548175010a 0x1e7c39f879d0f46 0x20840f884890e0e 0x12443fb863500ca)) (q (w 0x21444d46358516 0x12443fb877f020a 0x212444d487b8e0e 0x15e2424c0850116) (w 0x42d688978cf2 0x68c0d5889f82b6 0x1d4403f869c9143 0x229605c81289147))) (q (q (w 0x1d52453c6810ccd 0x21ee124825510f6 0x7f2454c0cd0251 0x7c443d48ab8352) (w 0x1e8c39f84911042 0x199c340863690f7 0x108c213853b098e 0x108c21082888847)) (q (w 0x12a443d873f02ea 0x1e8c24888210f3e 0x170417b44218f3a 0x1224210442383f2) (w 0x15ec2bc80008843 0x15e619c832c884f 0x15ee001800901ad 0x13922e0c0f50255))))) (q (q (q (q (w 0x11842c8834b0c8e 0x20862b380bb0cfa 0x4ba43dc8370cbd 0x22be02888ad8af6) (w 0x64c40788811041 0xb640978169005a 0x77c45781cd020a 0x81c10282fd033e)) (q (w 0x1e7c38387f70ad2 0x824018817c9043 0xebc1a584e5033e 0x197c28c83b3075a) (w 0x19fc2c885870c8e 0x1e8427b85670cfa 0x2084105822f046a 0x1dfc3cf87070ad2))) (q (q (w 0xb0c17f46478922 0x220601783ae9043 0x16de07f85b7025d 0x732456c1031159) (w 0xbfc181820903ca 0x4ac082812d005a 0x191c23185b7101e 0x122438387f7115a)) (q (w 0x12243d286351042 0x20740fb45b78842 0xaa40ba86478bca 0xb3c0d482550f3a) (w 0x1cfc24487a30912 0x1b8410588930eaa 0xc0c3fb84890b82 0x1e943cf85b70e4e)))) (q (q (q (w 0x16de21086350912 0xeb231ac8930fed 0x1b822bcc3b10af2 0xbd4099812b01ea) (w 0xa1c2e885910bda 0xb2c362829301a2 0x15a444c86350eaa 0x174639f88230fee)) (q (w 0x4b231ac1dd0399 0x3fc4078821805a 0x1a042e148938206 0x21da457c5e11133) (w 0x1c9c0ba81a90c8e 0x40c31a88930412 0x82c39f879f0e0e 0x22743fb812b0542))) (q (q (w 0x16dc3fb84210ba2 0x81a210c79d0f4a 0x10822dbc2090c6a 0x104424244218912) (w 0x54c0aa82088ba3 0xbf22dbc5b70c8f 0x58c0b2823f05ca 0x21de082845a8e0f)) (q (w 0x17a2449c3d30631 0x2ec1ff458f8b1e 0x227605d81288bd3 0x131a458c02f0259) (w 0x56425848b382ea 0x22d6045812c8963 0x13ca45bc58b0bad 0x13b245cc05100a6))))))) (q (q (q (q (q (q (w 0x12443bf48bb89ea 0x148410348bd86ce 0x22fe0f181c710e6 0x1dfc460c3670761) (w 0x1084092802f0922 0x1fdc07f8103101e 0x22fc27548c38912 0x22d43bf48bf89e6)) (q (w 0x40c40788c30922 0x230e3fb848901fe 0x149c294834107cd 0x13402784f287cf) (w 0x207c44e8460918b 0x12443bf808b06ce 0x230c3fb84890842 0x207c2f4812e903f))) (q (q (w 0x230c230845d0822 0x12243fb88bd0fee 0x70410244218842 0x1fde03281f88bd3) (w 0x207e028804d0255 0x20b617a882d0509 0x1932333c8990ccd 0x139c2f286638cc6)) (q (w 0x77c0f28204917b 0x231e0c782049187 0x8240c7802d02f9 0x144104418f840a) (w 0x22dc31d48c98b6e 0x22de12a82aa8c77 0x1922465c1a909c9 0x233e2e988cd8d02)))) (q (q (q (w 0xeba468c23d0141 0x12a427348d387a6 0x235e2c782a891ab 0x19223e9c7d303f1) (w 0x41416046499132 0x17f633c85fc9133 0x129c40ac4751029 0xf5425048d98946)) (q (w 0x22c047886691b7 0x1c8c04486fe91bb 0x12c40c80ff11ba 0x118246ec12d0252) (w 0x55444d48df86ce 0xd1c053489b8582 0x23860478720868f 0x86439782170d55))) (q (q (w 0x13dc2b348e383e2 0x2fc081880c91cb 0xec2473c45708ba 0x14943b748e98116) (w 0x4aa475c4f509ee 0x1d9437d88211056 0x1bec0bf48ed891a 0x1d8c476808b011e)) (q (w 0x13dc28c417f8922 0x19de33b863891db 0x209e3b183d1104d 0x115a477c4770631) (w 0xb3c36d48f188ee 0x23d620a831891e7 0x210a47bc08f0759 0x116a421c7630116))))) (q (q (q (q (w 0x17540fb48f9870e 0x14a247dc2870bab 0x111418c48fd87aa 0x240619d831891ff) (w 0x4a230ec88d0c39 0xe8c252886908a6 0x1d8a446c421025a 0x210a446c88d0922)) (q (w 0xea41d8882707f6 0x124422b89038ec6 0xea2482c421111a 0x24144344907904e) (w 0x1d9423a890690d3 0x208c248848d0ec6 0x138a434c88d10d2 0x193428b81f7097a))) (q (q (w 0x161c2c5865d0b86 0x177c2f085e50b22 0x15a416784f7055a 0x11d447744bd8352) (w 0x12f63e284bc8b0f 0xb0c16782bb0e99 0xac43581288b17 0x22342488763075a)) (q (w 0x12f4390459190d2 0x1bec45f876d1192 0x1dcc3a680e302fe 0xf543b584b10ede) (w 0x1d8c42186db07ae 0x1244081810501ea 0x223422b845d017e 0xe94096417f8b22)))) (q (q (q (w 0xe963b2848f0ec6 0x5fe2c8886902fe 0xe2c18c84750749 0x21a42c8833902fe) (w 0x924160417f8842 0x1dac254876c874b 0x164631d8286897b 0x12343b2844311b1)) (q (w 0x208c2488763104e 0x4942488763075e 0x12343b2882b005e 0x13922efc17f0df6) (w 0x159c0d486830cc6 0x2e4424858b0e9a 0x23ac04788e10fc6 0x129c19d8345075e))) (q (q (w 0xd2c0bf86fb0ad2 0x1dcc23183670eda 0xd8423a8319104e 0x11e436d84910ec6) (w 0x1d942ef845b1046 0x177c0954345891a 0x12441a280bb1086 0xbc481434582fe)) (q (w 0xd143b288e708ae 0x5fc4118491091a 0x2ec42183ac8b17 0x162c23a882702fe) (w 0x1d8c411848d0eca 0xeaa2efc3450922 0x18ee4158125005e 0x209c31d85df08c1)))))) (q (q (q (q (q (w 0x5fc37d858b08ea 0x1d9424887631046 0x20920bfc345091a 0x7b440b434587a2) (w 0x23c1d8458b90e6 0x18ee1ea83a88bbf 0x3a326c48d0e05 0x9d418046838d6a)) (q (w 0x225c2fa46b58606 0xcc2fac3110002 0x38406380c3006e 0x227a063c13101be) (w 0x3a37dc24b04a6 0xf7c18c415d82ba 0x205e03a812a8fc7 0x208e253838b0945))) (q (q (w 0x2096248848d0ef9 0xaf2413c0b70259 0x204c0ad482b85b6 0xc0c0f282fe9027) (w 0x129419f84a29087 0x210c0cb82469093 0x21ae248878490d3 0x1c8a439c4910d41)) (q (w 0x12443c3488d8922 0x22fe2468752912f 0x1e42470c5d50511 0x123439248e7891a) (w 0x240e24686c291d7 0x241614981750d91 0xc62483c48d0f29 0x2ec06b40398072)))) (q (q (q (w 0x15bc2bb87729213 0x24361b383a89217 0x129247cc8f908c1 0x1f5c24c490f87ba) (w 0x244e42986889223 0x11a448ac56b0896 0xa1248bc4870ade 0xfcc12a844d0c3a)) (q (w 0xd341aa85f48c3b 0x115c02983709233 0xb4c17a491b88b6 0xe44284491d8ae2) (w 0x248608282ba923f 0x1382491c23f0a4d 0xcf401d492589ee 0xcf60cc8025804a))) (q (q (w 0x183e216860f0939 0x249e1fa83ed0be9 0x1f8a47fc44311fd 0x8401d47e387b6) (w 0x113a010c0a70146 0x231c104492988d2 0x14c02583ac918f 0x160c2f586009257)) (q (w 0x1452496c00106ba 0x185a497c4cb078e 0x14522c6c2850b1a 0x8f41814931877a) (w 0x15ac34786169267 0x24d6344856a8d1f 0x244249bc4731221 0x1a04344493988d2))))) (q (q (q (q (w 0x1a262b5867f8cfe 0x17ec188493b8ac2 0x24f61d984a08bf7 0xec249fc085025d) (w 0x21140074941810a 0x1ada377c6ef0172 0x18ac30b48458872 0x15ac33f85668c2f)) (q (w 0xabc2c786908cff 0x17cc2ed49438ad6 0x15ac14286910bb7 0xeb401583a8928b) (w 0x251e16782aa8057 0xc0a4a4c28b0605 0x252e11f852b0336 0xaa346c68d0ad5))) (q (q (w 0x176c144494d87aa 0xea4015832c929f 0x1f9e3f3856a92a3 0x24d22fbc5f70621) (w 0xab42f0c5e10d02 0x67c1a584ee8d03 0xd141b1895092a7 0xd9447849558632)) (q (w 0xc462fc831091e3 0x11822fcc62b0c41 0x9c37746218212 0x13ac02a836e8ddf) (w 0x1784155495789da 0x18e642f86388bc3 0x126a42fc34b09d5 0xb0c17e47d78fae)))) (q (q (q (w 0x15ac489844c92b3 0x129420a84a69227 0x257616e82ba92b7 0x1324293495f81e6) (w 0x258e191839a92c3 0x4a23e3c3230f8d 0xa4c17c496581c6 0x98e0ab826292cf)) (q (w 0x7220e3c155038d 0x5540e641c982aa 0x72e0aa81ca839b 0x9820bec15302f9) (w 0x55c12f426182ae 0x18d60aa863484bf 0xd7a0d8c14d0361 0xc1c1ae435f860e))) (q (q (w 0xd6e183835a86bb 0x133a0d9c14d0365 0x12d426844cf896a 0x151625c854489a3) (w 0x96a2a1c4b90a85 0x12dc281425b829e 0x13fe25b84fe8a07 0x6ba1fcc30907f1)) (q (w 0x52c0bd41af829a 0x12b60a884ac82f7 0x12ba255c1510955 0x121c49444af82a2) (w 0x63e323818e9253 0x2282323c3071259 0x122430748a1829a 0x246618389188c1f)))))))) (q (q (q (q (q (q (q (w 0x249a496c4871271 0xc4c42e49278612 0x16062c0800090bb 0x22c1c5830001) (w 0x15fc000457d8afa 0x7e2c9801e8003 0x56a2bfc5ad02b5 0x16c40ad45938b5e)) (q (w 0x16be2d9815a8b5b 0x15aa0adc5b502b5 0x18ac2cf456b8d22 0x168e31585a28b3f) (w 0x16922cec5f30b39 0x17cc00f45a58be6 0x16c633c862c803f 0x16e22d0c6790b41))) (q (q (w 0x19e42dd45b38cf2 0x15f633d857c8b6b 0x16b22c9c67b0b25 0x19d42fb45ad8cea) (w 0x16ee32d862e8b73 0x16ba000c65b0001 0x18942c045af8cb6 0xc4631283108b03)) (q (w 0x3a2c1c5eb0b05 0x584007415382a6 0x5660ac800e82c3 0x3a0aac155001d) (w 0x57c007415782ae 0x17ae385800e82bf 0x3a2f9c717001d 0x1b4c00745f78e26)))) (q (q (q (w 0x18ae387800e8c4b 0x5a2007c697001d 0x2c0b44007800e 0x3600681688017) (w 0x12aa0b4c30b0959 0xc2c25744ab8616 0x5a62598168895b 0x12b2255c4b30955)) (q (w 0x15c43fd44ad8966 0x18b62b7892c895f 0x130230ec48d0c39 0xd4c4b1462f90ae) (w 0x180a33ac7230cb7 0xf5433a467990a6 0x39c4a346758766 0x2c00381568cf7))) (q (q (w 0x1a5e23184a48d23 0x120422680e70da9 0x214c49a46d388c6 0x1c3e1a989148e17) (w 0x4ac094802701ad 0x1c5e02881ca8e27 0x1fee00480bf1135 0x146248ac7d50bd9)) (q (w 0xd844a8492d8fce 0x258e42a84509273 0x1944b4c0e30255 0xea4027837292d7) (w 0x7a4284496d875e 0x1a32284c5250a56 0x1cb439789250cc6 0xc9418e85f492df))))) (q (q (q (q (w 0x25ce171830092e3 0xbe23f3c7e70a29 0x9dc0654975922a 0x4a408e81210166) (w 0x243e240890e84ef 0xb6c4bbc04d0395 0x25e609582bb0582 0x2c006800710cd)) (q (w 0x25ee002810a90cf 0x19fa4bec1a51025 0x19fe396872f09ee 0x13824bfc70b089d) (w 0xa2c4ac4981919a 0x24b627b892c92b3 0x12924c1c04706b5 0xb0c180498587aa))) (q (q (w 0x113a4c4c20b130f 0x255c1a583a312d2 0xe7a4c5c72509d6 0x112a193c06b064e) (w 0xfcc33a898d8cf2 0xf543918353091e 0x263e066842e8ceb 0x180a4c8c28b05fd)) (q (w 0x13dc32d83531302 0x1c8c4ab872d0952 0x3f413149818e4a 0x7744c9c2bd0572) (w 0xa7c14e8247132b 0x1bbc4bc49978602 0x39c38f81290256 0x214c226898b01c6)))) (q (q (q (w 0x162c4c08395126a 0x1c941f9872f0e66 0x262a377c3b30e62 0x19fc49a84f510a6) (w 0x1bbc39088650ace 0x118c34486d50e66 0x11fc39584b112b6 0x11d4475831908ea)) (q (w 0xa7c43346898632 0x245417a46ef853a 0x1bbc3908865026e 0x147428385530516) (w 0x19d434c872d12ae 0x1c9436a83d507ca 0x13d429448658e56 0x118c432895a92f3))) (q (q (w 0x1a24258847508fe 0x1cc418c8419082a 0x1a2618c847511d6 0xeba432c20b1291) (w 0xdcc0278003065a 0x19ec298844c9303 0x14c42b2498b8aca 0x266627a84ea8a63)) (q (w 0x13cc4cdc1e30a15 0x1a24251499d89d6 0x267e14582fc8d13 0x54a4d0c0d10855) (w 0xc7448c49a38052 0x190a4d3c325134b 0xc4432b49a98622 0x198c30a465789fe)))))) (q (q (q (q (q (w 0xc8c254842909c2 0x11724d5c3f306a6 0x26be1a589ad820a 0x91a4d8c0650cc9) (w 0x26ce18182ff03ca 0xc024dac0e31151 0x14524dbc23b05b6 0x110c344451589ee)) (q (w 0x34421746898632 0x26e634586b70c26 0x26ee1f5834b08ad 0x149a4dec3671339) (w 0xb2c34249bf8a0e 0x11b4073898a9383 0x270e10583009317 0x48c09080b50195))) (q (q (w 0x4ac03283a0816b 0x271e2c28658938b 0xc0227fc65509fd 0x90c29549c98486) (w 0x10b400983a09397 0xde41cd49cd864a 0x4c2c149cf86fa 0x27461cf839b0082)) (q (w 0x10b405783f90c1a 0x3d422d43f98852 0x274e09a86b68c1b 0x13aa4eac6310955) (w 0xc0a4ebc50506ca 0x1041af49d98486 0x13824edc39f0736 0x19124eec38306f2)))) (q (q (q (w 0x9cc13149df8b0a 0xb044f1c2bd13c3 0x279e2f682f893cb 0x27a622e80bf07fd) (w 0xc5c23b836511e2 0x27ae3f184a491e3 0x1fea4f6c3230851 0x6f415e47fb8182)) (q (w 0x12c44ab49ef85b6 0x27ce1b8845c93e3 0x18324fac5850ce5 0xfac4c7460d87d6) (w 0x251a4c7c45b0252 0x3d438f86d504aa 0x1c744c780e3020a 0x1a2c49a8613100e))) (q (q (w 0x1ccc398872b0646 0x263e4228910928f 0x11ee23e847b0631 0x3341cf84970859) (w 0x3d4095812900ca 0x184c30389d30daa 0x1cac191868b0d1a 0x266a4c7c463131e)) (q (w 0x266e27584f30722 0x251e393898f128d 0x6c62d685bd0361 0x16f64ed85fd1079) (w 0x13824a3c9470e49 0xfac1a585350ab2 0x1b5407a845b08ba 0x194095498f88e6))))) (q (q (q (q (w 0x276e28284ea93a7 0x1f2620a838b0f91 0x115a4fbc5050a49 0xb2c17a49e993d2) (w 0x27ee16582f693f3 0x27124fec4a3128d 0x200c4cd834b08a6 0x182423b86890646)) (q (w 0x27f439584b10fe2 0x6ba4e2c9470e4a 0x138c0d7c57f0b6a 0xb5416782d706ae) (w 0x1cbc33f896f09ee 0x130426381871006 0x1ccc37687290646 0x19dc23c86d508c6))) (q (q (w 0x12a449a88cd0d16 0x1a2439587310e5a 0x251c39289fd08ee 0x19a429a467f938a) (w 0x1f9425246ed8d16 0x11dc394c44313d2 0x19fc39287e591fe 0x9e42a4467f928e)) (q (w 0xc5418b8688928f 0x1c7419189b88d13 0x1cc433f83f30e56 0x25be1a584f08cff) (w 0x27da4dcc3f313d9 0x1a3c4dc49c58fc6 0xe2e1c5831893db 0x14524fbc4630acd)))) (q (q (q (w 0xb6c17e4515877a 0x27fe2d8857e93fb 0x4aa4c5c2cf1315 0x280e0718a0180fe) (w 0x17e421589b50899 0x3d45004a058c2e 0x4fc36a8699140f 0x1a6648886b7026a)) (q (w 0x28261d4833b12a1 0x1fc23f0c40f0fc1 0x71a502c3f3140a 0x164c2e64a0b83c6) (w 0x17f41ae4227844e 0x211450245cd907a 0x268621c89a0940b 0x1a623f9c0650fe5))) (q (q (w 0x1a6633f8723108a 0x14da422c47b08b9 0x1c92506c541049a 0x1cc43938a050d32) (w 0x1f8620a87e08d33 0x16124edc36313b5 0x150a502c21f0442 0x23d2338c3110ce2)) (q (w 0x27d42a148f5870e 0x9bc204867093eb 0x283e1b583ac84df 0x9be2b3826f0ac1) (w 0x224a2b0c3890a49 0x134c2844893879e 0x4aa1e9c31907a6 0x1422508c3b100a6))))))) (q (q (q (q (q (q (w 0x13242844a138ac2 0xeb418d83610982 0x6b42734509875e 0x2334453898e942b) (w 0xd9c39684a9126a 0x11cc36a80f508ba 0x1a64234872508c6 0x1cac33f87230e4e)) (q (w 0x19aa34cc7330e62 0x1fc1d7466b8c2e 0x263e19583ae8dab 0x10a250bc3f30855) (w 0xd142524a1987e6 0x19fc39186990d12 0x287647f84a69437 0x1c8c3448a1f868a))) (q (q (w 0x1a6450d84810cfe 0x112c42a842e9437 0xc6c3478a189443 0x1294218848310ba) (w 0x1a643448345094e 0x286c392867f0e46 0x217640282ac8d1f 0x1a6450cc47711fd)) (q (w 0x1a241a284a50d1e 0x129c33f87230d32 0x1c8c34c8689068a 0x344143467f8cfe) (w 0x19fe33f87308d13 0x1c9c347c56f0e65 0x1b4c16c871e8d33 0x184442984a505fe)))) (q (q (q (w 0x10c447f83f31372 0x1c8437787310e56 0x1cbc26a88670ae2 0x1c8411d867f0ada) (w 0x19fc2b6872f0ae2 0x26ac39646d3894e 0x1cbc21888ff0a0a 0x129c38fc4f50ada)) (q (w 0x1cac39886d30a52 0x19fc2b6872f0e46 0x1cc438f872a8da7 0x1c943698525094e) (w 0x15b439786990e46 0x1cb2369c67f0e66 0x128c23189570cea 0x1c9428e872b0962))) (q (q (w 0xf6c39887e30886 0x15b439786990da6 0x255a38fc67f0e66 0x154c39686ef0a0e) (w 0x128c23184190cea 0x1cc438f84b10e56 0x1b4c3f183db0886 0x15b42b8872f0e42)) (q (w 0x19fc34c87250e66 0xd4c4c6865a8ceb 0x193e304864e8d33 0x1b4e18c83910a49) (w 0x2822377c68f0cfd 0x23fc252871f870e 0x15b439783d50e43 0x1bbc39386750cfe))))) (q (q (q (q (w 0x15b439783d5094e 0x1c9c33f87330cea 0x11dc4f546758dde 0x1cbc391c8ff0886) (w 0x1bbc39387330ada 0x23fa377c6750cfe 0x23fa392c4451272 0x129c393472b879a)) (q (w 0x1a3e377867f0d1e 0x1cbc3f184750945 0x1ccc2b7856d0e4e 0x1a3c37786750cfe) (w 0x19fe03f812c8ceb 0x113219ec33d0149 0x10e435c468f81ce 0x15fc2da81b28ddf))) (q (q (w 0xe04205826a8b6b 0x44c088818903ae 0x9ae077868683af 0xb021c0c13f0d71) (w 0x4d435c440b8382 0x1cce09986b88e5b 0x159a433c233040d 0x3c4135498d859e)) (q (w 0x26ae0e282c084d7 0xb4417a826d0ac9 0x834109857e9437 0x120423f83189447) (w 0xb1414b82f4944b 0x834109815a944f 0x28ae08284609453 0x28b615e82730581)))) (q (q (q (w 0x28be006800b0d0d 0x80a518c0fb0579 0x1c5174a33846a 0x28d607182ac945f) (w 0x70442585210409 0x231c0be82089097 0x28e60188208946f 0x115a477c41511dd)) (q (w 0x23fa05fc45d017e 0x4aa4e2c443138a 0x23c1d74a3b81e6 0x11840e08370947b) (w 0x28f21b8c2c111f2 0x258c4dc487d90fa 0x3f4343496387e6 0xe241b74a3f8202))) (q (q (w 0x1292520c4f309da 0x8e44b94a4387ae 0xebc1c3890092e7 0xb8417f4901875a) (w 0xb8c1708a2e948b 0x6741a48020948f 0xbc06b4349814e 0x64e0c9817c9493)) (q (w 0x292e16d82d9145d 0x293615e80bd0571 0x47408f81eb00c1 0x29460738874949f) (w 0x294e3a383c10d35 0x146252ac3230e85 0x9c0ab4a5789ea 0x172c0fc4a598172)))))) (q (q (q (q (q (w 0x23b40d487d294b7 0x297649287a48fa7 0x20b62b482931059 0x20b252fc27305cd) (w 0x20bc17c482d8592 0x298605c8156905f 0x118422e84110715 0x279219cc3390717)) (q (w 0x54c1044a63837e 0xa4c4174a6582aa 0x28460428a10905f 0x85c3ca83d90d45) (w 0x5043614a678432 0x29ae45782ac94d3 0x85c3d083d90d49 0x941d74a6d8432))) (q (q (w 0x98a012c0a5033a 0x67615e82c105b2 0x22be0fc88af0551 0x282e2798a0b09d5) (w 0xce61d883390759 0x5de0bb816f113d 0x14e2537c21b0d39 0x13d42774a7184aa)) (q (w 0x67c1d24a738696 0xeaa1d2c1f70512 0x229c29c43ab8696 0x29d62e581f68a73) (w 0x259a53bc2550505 0xf2c3de49678432 0x3fc05d812e94f3 0xffc208845c94f7)))) (q (q (q (w 0x10441ff46218c42 0x29fe0ba879c94fb 0xaa2195c32b11a5 0x20ba469c24b059a) (w 0x1b0c09e856901a2 0x2204381482f891a 0x19fc412812b016e 0x20bc351807f07ae)) (q (w 0x20be24688250842 0x241c03f80250a55 0x85c10c8a670d46 0x1234412882f0416) (w 0xbc05b864c905f 0x2094096812b075e 0x2a0647a84a494cf 0x2402063c59f018d))) (q (q (w 0x290c541c4a712b6 0x2a1603f8a4387ae 0x5d44734a878842 0xd8c285482f905e) (w 0x12c40e384ed1416 0x95445781a90f26 0x3411f879703e2 0x1244032808b1036)) (q (w 0x22fc105848d104a 0x206e39584a286c7 0xd8c0958a67022e 0x209421082dd148a) (w 0xbfc18181e50586 0x1234414882f0eca 0x256c38f8482822f 0x91c1ea84a7094a))))) (q (q (q (q (w 0x2a1c21082e502ca 0x19321b1c1e5104a 0x4aa326c007001a 0x1c0c085871f8116) (w 0xd8e0f88362915f 0x2094210872b0e41 0xd1420c85528e43 0x65c39084a70946)) (q (w 0x45c1b182d90c9a 0x1d9417f830303ca 0x20942108829105e 0x15442514117891a) (w 0x2652326c42106c7 0x265c45f472182ce 0xb0c16982cf0eca 0x1b7c32f88370ace))) (q (q (w 0x11fc10d84f711da 0xecc1ea8345120e 0x19342318551094e 0x10842b487930f32) (w 0x209454386a303e2 0x198452b84ec8c9b 0xa1c47d85d7033e 0xe8c0ba812d019a)) (q (w 0x86c258899b11ce 0x15a41d983d5120e 0x209454386a30842 0x15442534569891a) (w 0xd8c14584210ad2 0x123432688290842 0x1cac2524117822e 0x193621084a30ad3)))) (q (q (q (w 0x4b232fc2551059 0x20b604288298af6 0xcb208bc825022e 0x3c4095482f8676) (w 0x22bc23f864c917f 0xbc104887d0382 0x2dc4148703005a 0x2064475812d0256)) (q (w 0x12341a28491022e 0x1c0a457c8250842 0x22bc1d7892b005e 0x2064096812b016e) (w 0x209408b8491091a 0x15c02c889e822f 0x13b41c484f280af 0x2066191839e80b3))) (q (q (w 0x1bca2e3c5c703f9 0x18b43b246f382ea 0x239e53f873e915f 0x4a2475c2d30dc1) (w 0x11cc24c48fb81e6 0x24ae28384ec920f 0xe724cac5750f7d 0xc8c1d04997877a)) (q (w 0x24c252bc7870f62 0x235c2b549318ae6 0x1dc2533c2cb11af 0x17ca53fc6ad0466) (w 0x1a543c00b000e 0x1bda544c22f0452 0x4b2545c00b000e 0x54c1014a8d8112))))))))) (q (q (q (q (q (q (q (q (w 0x54e005800702aa 0x814101804b1345 0x2a2e0068a8a9347 0x268a547c46d0e95) (w 0x340a949a3949a 0x268e4d182bc82a7 0x582548c0891019 0x2a42549c0830112)) (q (w 0x4044064a918106 0xc8c3b54a9581fa 0x2a6613a82b8952f 0x2a6e0ca81910405) (w 0x2a7610481b90b6d 0x2a7e0da88c30579 0x1e1a54cc2711531 0x1baa550c3bf0796))) (q (q (w 0x203a551c46908d6 0x2a963aa810101fa 0x2a9e35d81350db1 0x15a554c7e30a55) (w 0x11ac36c4aab806a 0x6440be4aad8eaa 0x2abe10282030112 0xe72558c3530735)) (q (w 0xe3c0914ab386a6 0x3a55ac481094a 0x2ade044807d0106 0x2ae614e829f000d) (w 0x1e6255dca61025d 0x2a8e55186df08e6 0x404095804d0579 0x128c4118482957b)))) (q (q (q (w 0x4ac52c82ba957f 0x2b06254874294b3 0x1a6a52ccabd14b1 0x1b434d4abd8262) (w 0x2b1616c82fe9587 0xd561aa834d124d 0x182563ca610251 0x2b2608d811f0726)) (q (w 0x4a2565c1c11481 0x2a6417f4acd81ae 0x7042794acf85b2 0x2b4e01687e895a3) (w 0x129a56acab905fd 0x120418c8ad7888a 0x222256cc4a508fe 0x120a56dc009113a))) (q (q (w 0xc02241c313062a 0x2a8c4384add83fe 0x2a8e241884890e3 0x80256fc29f0605) (w 0xf8418c407b80f6 0xb4103420187ba 0x6e44954ae1804e 0x2b961de849a95c7)) (q (w 0x2a6c103804d0399 0x2a6e0ca819102c6 0x1862573c7e30941 0xd4c2274ae98b96) (w 0x2bb607d845a95d7 0x1f9a31cc6390981 0x138a3f3c56d09ee 0x17240fd4aef8352))))) (q (q (q (q (w 0xdc01a881295e3 0xde1b383ac806b 0x202648588090ecd 0x5042bb829312e9) (w 0x12a43ef868c9217 0x25d61f98a208fbf 0xfa24bfc0e712fd 0xfa2510c08f00fa)) (q (w 0x1eea579c315062e 0x10e43604af586a6 0x2be621c86ca95ef 0x10e43d14afb8f3e) (w 0x7b40a94afd8d9e 0x81c026820295ff 0x285c335853a9603 0xdcc3e5466b87e6))) (q (q (w 0x135444247cb8626 0x2c006862a9607 0x2c1614f829d1572 0x2982583c25d0575) (w 0x2c2615d82bd037e 0x2c2e231845b10e1 0x2c3611f823b145d 0x2c3e3a383bd0e75)) (q (w 0x2c4611c823d145d 0x251a589c4790ff9 0xc40be49478832 0x27ee2b889fa962b) (w 0x1a42476c56d11d9 0x15b44724691801a 0x285e2468a1691cb 0x26e232dc48f0cb5)))) (q (q (q (w 0x15cc57249b9891e 0x19c625c867095cb 0x173228ac5730a29 0x123c4f645cd860e) (w 0x240620a890093db 0x2b6a32fc1330cbd 0x58c5814adb81fe 0x273624889cc9607)) (q (w 0x258a49cc3131271 0x15c450d4963891e 0x5de0a581769437 0x2682497c573125d) (w 0x122c4cb49a18912 0x2b962458ae4932f 0x259a531c00914c5 0x123c38749678aea))) (q (q (w 0x1a6624886988e1f 0x270258bc08f10f9 0x15c453349c18ae2 0x25d6246897494cf) (w 0xe7a3e9c56d0fa5 0x122419183bf00da 0x14c22983728913 0x2c6614e82fe80a7)) (q (w 0xb8406480ef1591 0x2aac04b40c98012 0x118c22d4aab8132 0x2c6e25484c29593) (w 0xce24bdc00312f5 0x8d45294b1d86ce 0xc40c94a538466 0x14ac0cd8afe963f)))))) (q (q (q (q (q (w 0xc0c18086b50a52 0x1e2c1df86ae95ff 0x1a541df86dc9643 0x2c9619184c49647) (w 0x1ed2593c38506dd 0xcb2594c78b0646 0x2cb658b8b2b8f96 0x1b6a597c0550af1)) (q (w 0x11b44724b31826a 0x13ac02a81c69667 0x1ac04c4b3589da 0x2cde4ef84ce8133) (w 0x16da195c08b0655 0xf043bf4b3986ce 0x1f40964b3b8d4a 0x2cfe0468880967b))) (q (q (w 0x16627680590a15 0x2c285c00d14c9 0x2d06114822f1512 0xdae001836b0af1) (w 0x2d0e3d18a170f19 0x139a5a2c35308a1 0x7044d14b4786a6 0xb6c16c81529693)) (q (w 0x2d3605b82ba9697 0x14d238bc7170575 0xb5c0ad4b4f87e6 0x2c006815885af) (w 0xf043c44b51800e 0x11b43cb4b538d5a 0x74c0d74b558dd2 0x2d66529873a96af)))) (q (q (q (w 0x44406180c500ad 0x21ec47640c38226 0x3dc15b411191ca 0x7a427642b785ba) (w 0xd2c230487b80b2 0x2d761f58ac896b7 0xa121fcc32307f1 0x129c2104b5f84aa)) (q (w 0x240c210847711fe 0x2d8440a890296c3 0x124436049038842 0xbca481c90316c3) (w 0x3434145ef8bde 0x18aa5b1c0070016 0x2d96006800b000e 0x2d9e006800702a9))) (q (q (w 0x3400580070dfd 0x1e0c0ba873a96d3 0x14dc33381f696d7 0xa24212853a8ccf) (w 0x26a42684b6d898e 0x1dfc1a9878c96df 0x2dce11f8ade96e3 0x5d457788cf0505)) (q (w 0x26a2467c2550952 0x62c268837b080a 0x139c29d85370662 0x233c0fb84c3098e) (w 0x1f7440e84a90352 0x174c45385d70cc6 0x26a60ba82550506 0x2dd60af817d1601))))) (q (q (q (q (w 0x1d125bbc06d0f11 0x1c0a5bcc7350352 0x2dee312880f08d6 0x2c0068007101d) (w 0x1b8409886c496fb 0x4e40074b7f8d4a 0x2c00680070c4a 0x4e409a86929703)) (q (w 0x1d14559873a8273 0x2e0e005800e9567 0x2c00680070bd5 0x2a1e0068a86970b) (w 0x17260fc85c90739 0x14ea53aca750ad5 0xf642954b878162 0x2e2e2b6868c9713))) (q (q (w 0x4a22eac5d50505 0x86417b4b8d804e 0x17560ba85d4971f 0x56a5c8c2530511) (w 0x9b625c818504da 0x1eba538c3f314e1 0xe7c1ce832306a6 0x238c3e2876e9727)) (q (w 0x238e0ba87ae8f8b 0x2e560fd87f90e8a 0xc025cbc4f715dd 0x8e41804b998466) (w 0xd14045898e9737 0x15b41e0892c931f 0x217642e844e973b 0x4a25cfc46f0621)))) (q (q (q (w 0x2e860798a5994b2 0x2e8e238846f0bf5 0x28ea5cfc471173d 0x640bd4ba580fa) (w 0x5ee1f585348033 0x140229ac07d0255 0x198c27145018706 0x2ea6234849a974f)) (q (w 0x205a5d5c367017d 0xd9c0154bad81e2 0x2e8616e8ba0975f 0x2e2a27fc5ad09fd) (w 0x220a5d8c4f7174e 0xf5c25348838992 0x128c23f82009767 0xc458b4bb5894e))) (q (q (w 0x2ede1048a370006 0x113a02bc057012d 0x35a04bc56709ba 0xf3449c4bb9816e) (w 0x1fd4414810a879b 0xf2c5d448298256 0xa7452249398ada 0x2abe0ef8aae9753)) (q (w 0x64a05ec0bd0251 0x11ac34741938052 0x151620285449777 0x2aa22d9c5b30afd) (w 0x110c2514bbd89a6 0x105c09149eb93d6 0x2f0612a85e0977f 0xce25e1c2191381))))))) (q (q (q (q (q (q (w 0xd9c5058103118a 0x131c19884d0978b 0xe4418c4bc78986 0x2bba437c52910de) (w 0xd242964bc982d2 0x23fc1c883930693 0xe4e1f284a7094a 0x69c0b9816d0df5)) (q (w 0x99c2b24bcb8342 0x9c56d80d6979b 0x235e0d488d6979f 0x287a5e8c8ff1005) (w 0x23fa50fc47f0902 0xf942534bd38902 0x14dc2a2853a97ab 0x16c433984ab0a8b))) (q (q (w 0x7da2d8c57f0b0a 0xf942524bd78342 0x21be20a886e97b3 0xaa25edc1e909dd) (w 0xee41cd4bdd8352 0x18042fd835f063e 0xd7e254853a863f 0x140a300c9c70a05)) (q (w 0x233427349c786f6 0x2f1a5efc4a9126a 0xc625f0c5850c8a 0xd4c4654be389ae) (w 0x2f9647f84a29197 0xf7447f4be787ba 0x2f9e5f384a497d3 0x2fae23f87e315b1)))) (q (q (q (w 0x29ae0d48a6b0ff1 0x1732457c8af0ee5 0x77c1734bed808a 0x81a5f7c2bb0582) (w 0x25843d04bf1811a 0x2fd616986dc97e7 0x249a5fbc3231165 0x8225fcc31906ea)) (q (w 0xef43554bfb811a 0x1e82550caa10d42 0xa4c3494bfd8ada 0x8ac1024bff8d36) (w 0x300e14986d09803 0x1a12602c1bd1255 0x2c5b34c078432 0x5d419187de96cf))) (q (q (w 0x1c5e38b82b89813 0x108e10b806d0845 0x302e3b1806d0d3d 0x303635784690d45) (w 0x303e37382d30f7d 0x2062608c4270ca5 0x1ba2578c17515e2 0x1fb46074c1388d6)) (q (w 0x345c147ed85ea 0xddc5f64b83800e 0xd76022835c97db 0x301a607c3350ce1) (w 0x5d45924c078aea 0x305619184c6964b 0x305e3c284f70f0d 0x189260cc7c90239))))) (q (q (q (q (w 0x306e0058007001a 0x2c003800d0bed 0x9541f9853a983b 0x1ea43bb8812983f) (w 0x7b44424c218e22 0x11a43c94c238a4e 0x3ac2c04c258f76 0x177414d4c2781d2)) (q (w 0x117e1f5845e8537 0x1b6a2eec3ef0be9 0x7b429345f588d6 0x30ae0ee8b669853) (w 0x1a72616c1751635 0x15bc3df4c2f8912 0x6a43db4c318ae6 0x59c1234c338eba))) (q (q (w 0x29bc3ae4c3582ca 0x30de16d8b9a94df 0x30e636681410edd 0x3400580070e05) (w 0x30ee19187b08e07 0x1a5261ec3bd0fb1 0x4e609c86b1027e 0x2b7a61fc4390da1)) (q (w 0x10e43644c41847a 0x311660b878a9887 0x311e36081350db9 0x4fc36184690da1) (w 0x4d43734c49981a 0x305c2b34c4b8d9a 0xefc3564c4d8f16 0x6a43dd4c4f8f12)))) (q (q (q (w 0xf2c4764c518ec2 0x315627b893a98a7 0x118262bc15509e5 0x27a22e8c45d0ba2) (w 0x316618b83651336 0x2c8659084731645 0x20ea591c4390d99 0x10e435d4c5b81e2)) (q (w 0x317e21c86b098bb 0x22b20e3c81f038d 0x30a4180481f80ea 0xd0c01d48ad8476) (w 0x216201dc0a10146 0x2ddc35640a185c6 0x14e1c380528147 0x9b21a1c1f10f89))) (q (q (w 0x124440c426d8296 0x20662478ab08f8b 0x2d3242cc4871775 0x59c0644ab18172) (w 0x121e24389388193 0x6ba49cc4b5166d 0x5345ab41af829a 0x195e25b8656966f)) (q (w 0x2ef227fc4b709fd 0x12dc2804b4d862a 0x2d5e0a78bca8a03 0x2e4a300c4b70c01) (w 0x53c37d4b77891a 0x2e4e2488c088df7 0x2dd24c7c315131d 0xdc2844b7582c6)))))) (q (q (q (q (q (w 0x30e09880c28a13 0x19aa247c48f15d5 0x15b4496448d891a 0x24b64eb8c588cd7) (w 0xfe218fc48b063d 0xefc3e243f98922 0x2bae02786208917 0xffc208831713e5)) (q (w 0x21a418144119112 0x189409a868290d3 0x2eee04d830093e7 0x1aea5dec1e316cd) (w 0x1e7a5e5c69d027e 0x245754c0989ee 0x3ee07d895c95d7 0x1aa24aec6070f89))) (q (q (w 0x30a60d48c330436 0x1b6262cc0e70dd5 0x242630c75308da 0x13bc3dc4c638096) (w 0x11fc5df84a298cb 0xb6c16c8a86977f 0x28c616e8a3098cf 0x10b450b83230f21)) (q (w 0x4b4631812898d3 0x31ae1e087c498c7 0x823e9c3c10fa5 0x162010c4a7068e) (w 0x39c3c8434783da 0xb8c41a4c6d8dc6 0x1f0e3e187a0906b 0x31be3d8821b0d4d)))) (q (q (q (w 0x277420685411025 0x204e167898d0ac6 0x1f4a4eec9731515 0x8bc18147d38436) (w 0x31ce0aa805898e3 0x1a7a63ac3bd0f89 0x50c55b4c77827e 0x50435d4a919522)) (q (w 0x1dc1b54c798e9a 0x3e607c884480ef 0x189607e80f30c49 0x211608080fd0bed) (w 0x1d9263bcc770d79 0x2d143b145f58bea 0x1e225a2c76d0eca 0x245443c4c7b8646))) (q (q (w 0x53c0a8853a90f3 0xd7e1f9835e922b 0x10b463dcc7b0f65 0x2a5c3b14c7d942e) (w 0x50c0a0869298ff 0x320e2548b469903 0xfdc2ee4c858ec6 0xd9c1c5890c8bbb)) (q (w 0x1f6e3ed82ac8717 0x2992643c1031075 0x6dc0054a65811e 0x42431041b79682) (w 0x11d41ff46218012 0xffe210846108ba 0x14a2122c1c10489 0x2145074b41923e))))) (q (q (q (q (w 0x3341458b5e941f 0x1f4e03687d29913 0x1a4a645c10514b1 0x161c2524c8d826e) (w 0x3246248878a991f 0x324e099813d0d29 0x1ac2029c0530759 0x4f43664c8d991a)) (q (w 0x57c6394c958d56 0x124436e4c7382b2 0x32662488788992f 0xc0a64dc2d311c9) (w 0x31401a4c9d8322 0x1cea01ac0df01c2 0x21d439a40c58922 0x1d4206fc7450dae))) (q (q (w 0x31424880d10cbe 0x65c0ee8244818b 0x38629484ed0a4a 0x16dc0e681631629) (w 0x11843fd83fe848b 0x23d44a843ff820a 0x129c2528445104a 0x1114647465f8842)) (q (w 0x197c2108c9f894e 0x32860df8a368cbf 0x328e3fa80d70259 0x1082090c0f50241) (w 0x3d423c81170ffa 0x2d8464c80c50dba 0x2d8624881170842 0x193608b88150c99)))) (q (q (q (w 0x2d84652c65f0842 0x2da45708b7496c3 0x1ad456f888d11ba 0x44456d820b0436) (w 0x325c44b8873059e 0x11d423c87e30402 0x112432f83b308c6 0x4464358421022e)) (q (w 0x444394c7290945 0x124408b8c910ea2 0x32942108b6102fe 0x4ac5e781288223) (w 0xffa248c117020a 0x197c09583a3011e 0x4442488117020a 0x325c0628c988223))) (q (q (w 0x1ad456f8152818b 0x2440ff81b9022f 0x4a409584ed004e 0x5fc229836d0b16) (w 0x80425880c51336 0x209423a84790fc6 0x44432f84211206 0x4444788be4818b)) (q (w 0x31606288250842 0x22e40bfc8c50255 0xb040e2815487ff 0x242248c11113c2) (w 0x2e416082010382 0x4ac01384910012 0x108423a8c8b0252 0x1ff408881050cbe)))))))) (q (q (q (q (q (q (q (w 0x10840628825020a 0x446045812e818b 0x197c210864d0189 0x10866498c8c818b) (w 0x124635d81330db1 0x1e62326c0c50fa9 0x1c2c247465f98b2 0x20964c488e48fab)) (q (w 0x21ae354813f0d95 0x1c2a439c0c51381 0x4cc36f470b818a 0xb3c42e488d8d86) (w 0xd4c44bc0c501ce 0x240e5348764918b 0x23b24e0c66f0a85 0x200c5124825904a))) (q (q (w 0x1b1409e86a491db 0x5d42e349e19902 0x1f543cf45c7818a 0x1ad23eac0c50efe) (w 0xf842534a698486 0x2dd605c825e96c3 0x1dba5e7c1df038d 0x1f5a62cc56d0ae2)) (q (w 0x30243d047d7818a 0x32061178ade9813 0x232a646c97316d1 0xef43ca4c9189ee) (w 0x25cc5c24c978efa 0x1a9c64ccba91882 0x329e1a98924994b 0x1d9a654c21905e5)))) (q (q (q (w 0x1e2a63bc9e118ee 0x15c43b24bf597ea 0x5d434d4cab8f32 0x31e43aa4cad8d4e) (w 0x1dfc2b7878a98f3 0x1e1460b84e2995f 0x30243d24c178f16 0x31644ca87729813)) (q (w 0x6fe0df8154932b 0xbd410582c31345 0x259e4b386d09347 0x31663d881750e8d) (w 0x2ff66188bfd0f49 0xbe2345c0c50d15 0x31448949a39346 0x10a606284289227))) (q (q (w 0x126224ec0c50939 0x3142274499818a 0x1136062844c889f 0x126a225c0c50895) (w 0x314216449b818a 0x10be062842e885b 0x1142215c0c50855 0x3141ce4451818a)) (q (w 0xe7e062839e873b 0xe821cdc0c50735 0x31448843a1818a 0x251606289449223) (w 0x24d22b5c0c50ad5 0x3143f84935818a 0x1a36062868c8fe3 0x250a4e8c0c513a1))))) (q (q (q (q (w 0x3144c54943818a 0xc9e06283269317 0x16f24e7c0c5139d 0x31433a45bd818a) (w 0x295e0628a568ceb 0x299a3ecc0c50fb1 0x3144bf4a67818a 0x1a3e062868e92ff)) (q (w 0x1f7a3f3c0c50fcd 0x31437647df818a 0x242e062890a8ddb 0x1722559c0c51565) (w 0x31449d45c9818a 0x178606285e09277 0x2e7242ec0c510b9 0x3145c54b9d818a))) (q (q (w 0x2ec60628bb09717 0x235a04bc0c5012d 0x31433548d7818a 0x2f0e0628bc28cd7) (w 0x2f7a342c0c50d09 0x31453a4bdf818a 0x1bce06286f294eb 0x1a02578c0c515e1)) (q (w 0x3146034681818a 0x2f060628bc0980f 0x31a262ac0c518a9 0x3144834c69818a) (w 0x24de0628936920f 0x2d1243cc0c510f1 0x31463e4b45818a 0x3160628c3c98fb)))) (q (q (q (w 0x260261ec56f0f81 0xf5429489510712 0x2b5e1ea8ad69963 0x32ce1ea88f5094d) (w 0xf5447f854d0ac1 0x158465988da8ac3 0x2b5e1ea8ad712a2 0x23fc1c8854d0a49)) (q (w 0x2a1a659c4a7094a 0x2dcc0508cb59752 0x1b41028674996f 0x28cc33a4cb980ca) (w 0x13242628b2502d6 0x8ec0f681df0a4e 0x2bc43984a338646 0x2a1a65dc20b046a))) (q (q (w 0x28cc65d86b516e6 0x1ecc3e286050cee 0xecc56b87890e92 0x1f042b887711966) (w 0x1ecc65d83009467 0x2b5c3c48a330e92 0x15c43b88cb30766 0x230c5434a338f82)) (q (w 0x8d435a8b730602 0x28cc032806d0cea 0x1ab43e085710ee2 0x2b5c3c48cb307ca) (w 0x2b5e30b842c9467 0x2ca43da862f0851 0x1c961ea87248c5f 0x32ce3a585710e6d)))))) (q (q (q (q (q (w 0x1b422c6c58d0855 0x34465dc6bd0ae2 0x1ed42b8876a997b 0x225e2368896997f) (w 0x3440ba88310859 0x1e2c03686ae9063 0xe82660cc0b0ae2 0x1d8a31cc3230c72)) (q (w 0x1eea661c78b0ae2 0x247c2964cc58ae2 0x154a663c163032a 0x27ac25389470a46) (w 0x1c8e39182ff0606 0xa6102802902f9 0x15444f588030b0d 0x1b441847238e46))) (q (q (w 0x14744ab48038646 0x27142a9451d87b6 0xa7c14e81529993 0x80c0c982049997) (w 0x33363e287908327 0x153c4c98bbd0a4d 0x30742b6871a999f 0x334e14f829d19a3)) (q (w 0x17ea0f7c1b503dd 0x129a21ec43d087e 0xe0c28c443f90de 0xf0c313865d0936) (w 0xed4233849a8707 0x1f0416986e88787 0x33560a086ce88cf 0xbca49cc18d1271)))) (q (q (q (w 0x16040ad828d058a 0x5b40b981a1034e 0x17c42e581fb03f2 0x1e403a85f285e7) (w 0x1ab409f86ce99af 0x2e6c65a4cd9975a 0x23445434cb59882 0x32d417182e1022a)) (q (w 0x335c2f9812b0046 0x4fc3568cd50ee2 0x46a011ccd90d9e 0x310454341159776) (w 0x4ac08a82e305c2 0x1ab401180b3016e 0x33543b886cf027e 0x1ba409a86ce8047))) (q (q (w 0x8f454340238046 0x3bc66b812c822b 0x1ab437488d18252 0x8c367813f026a) (w 0x291408a83028047 0xbec08d411592e6 0x8440fc409b8136 0x92c14385ad16ae)) (q (w 0x15ac4a2881d0bb6 0x29a08dc56d1716 0x4661f28bd90232 0xb743de811b0ebd) (w 0x1f040c081990232 0x26c18086b5150e 0x335c39880b30e92 0x1eac032812500fa))))) (q (q (q (q (w 0x3344b987150ef2 0x17ca04dc1150516 0x45404d87f51572 0x2eb42d4897311a2) (w 0x8c3d182e9028e 0x1e8a04dc093021a 0x2a1a08ac02315b2 0x46641a8ba91902)) (q (w 0xb8c53581c718c9 0x32c3af8ab50586 0x9dc07180ef01e6 0xe141c6838f0146) (w 0x2ea447f84430e56 0x4543e480230f46 0x1ab408c87310436 0x8fc43741158136))) (q (q (w 0x45465b87bc8237 0xe744a981f8822b 0x1e24356821b0146 0x51c08c8674828f) (w 0x197433e88250f72 0x15ac32686090b96 0x1f042b684630fe2 0xecc2c583d10f7a)) (q (w 0x128c2538a2511da 0x8c3d1809b022a 0x20944f887b88137 0xecc326865d0cfa) (w 0x118c286858b07ba 0x1ab410084a308ea 0x1b3c04d86e90262 0x80422180230f46)))) (q (q (q (w 0x4c435680230f46 0x456367809b0dd2 0xd5449380e5089d 0x10b4215831d064a) (w 0x3443f886170bf2 0xdd423b87970e92 0x1294218846311fe 0x1c543d58115094e)) (q (w 0x1b3c37480230f46 0x4563e087890136 0x45208cc56d0f81 0x8c3d18119150a) (w 0x26c37481310d5a 0x7ac01041158d9e 0x1ad4253811b150e 0x90c1f28bd91392))) (q (q (w 0x4c435681150f7a 0x1e8c367809b0dd2 0x4044d5409b8046 0x19f44fb84a4822b) (w 0x19ac27b864d0766 0x51e41b89348237 0x2b620c0c5f10ad5 0x8c3d1847f0402)) (q (w 0x4cc374813d0d5a 0x2f9404d87710d9e 0x1ab401187a3121e 0x1b3c09986e9027a) (w 0x231a011c09b0ee2 0x5cc37d409b8382 0x8060d489428333 0x1b3a108c2d3171d))))))) (q (q (q (q (q (q (w 0xcec48643dd9216 0x34439b433b867e 0x234650b87648b53 0x114433cc6790739) (w 0x41c05d88889217 0x1844429844a921b 0x27c61f989129357 0x2b624fbc3f308a1)) (q (w 0x20244ca88ff07b6 0x20242b08994956b 0x23fc1ed844512a2 0x1eea2b0c9951012) (w 0x132431784a909d6 0x14941f987b50962 0x28cc47783911956 0x23fc1ed84450862))) (q (q (w 0x23be2b08809132a 0x265447f83db0949 0x140a477c8ef1012 0x139c0ea803f1822) (w 0x185c46689cd09c2 0xfdc31e86370c12 0x132431784c10c72 0x28cc3dd84a90a4a)) (q (w 0x1c641ba84310a1a 0x1ed41a58cc30ef6 0xf6c47783891652 0x1584404899511fe) (w 0x1d845ec80e08c5f 0x23c465589630cbe 0x23d43da84b10c5e 0x330c477834b0712)))) (q (q (q (w 0x10c45198ab50ac2 0x265447f83db088a 0x1a5c22540e19012 0x184442983f307b6) (w 0x110c4aa8cc31372 0x15c43b58431088a 0x28cc4788cab01c2 0x217c40488ff132a)) (q (w 0x265447f85050962 0x16a450b43899012 0x3842b88cbb0862 0x158640489951466) (w 0xd2c1a989510ec5 0x158430888530896 0x23fc1ed84450d2e 0xe2407085710eda))) (q (q (w 0x20244ca8a3307e6 0x3846478caa81c3 0x265447f83db088a 0x26543ff80e19012) (w 0x34465943899012 0xe1c1b745619976 0x1d342b8876086df 0x18e6662876c8c5f)) (q (w 0x1a5e07084a71011 0x184c22689b5085d 0xfcc301860510a6 0x32fc65583230f8a) (w 0x330c51984630b0e 0x20241ef83b30712 0x15842174603932a 0x128a2b0c6050c26))))) (q (q (q (q (w 0x1a5c07088090c06 0x2b84097485f80ca 0x7040c8817d12f6 0x330433a8205040e) (w 0x147429086030aa6 0x161c20c84b112ae 0xf941c480e1144a 0x1a5c3f183df07b6)) (q (w 0x180e42f8809132a 0x29c4145853d1991 0x18442ed88a716be 0x14741f9842f0c32) (w 0x12c434b83891956 0x32cc65e89951466 0x26ec217451d9012 0x176430386170736))) (q (q (w 0x151c664453d8bae 0x824118852316ce 0x5d433a820715c6 0x2d7c144828b02d6) (w 0x330c12a851d0a7a 0x1a5c3f183b30712 0x28cc2588cbf10be 0x180c6598cbd132a)) (q (w 0x33043e2451d9012 0x17a430a86750c0e 0x255c1f98521085e 0xecc1c48cc31956) (w 0x217c34b83db07ca 0x265451984b1197e 0x18bc4048cb3197a 0x212c33a45e98a3a)))) (q (q (q (w 0x1f141cd8cc10696 0xf941d983891986 0x21da425c809132a 0x1814309842f07d6) (w 0x147431785e91096 0x1a5c65f8cb3197a 0x32fa28ec60310be 0x330c28e85e98646)) (q (w 0x1c285451d8712 0x954659450b8016 0x26b41f5862f0a76 0x32ac1a585871236) (w 0x182445388190736 0x12a4260863d0c6e 0x28cc2648cbf0646 0xf6c1d983891986))) (q (q (w 0x20244ca869707be 0xe6a301c51d0c72 0x2d7c303862f135e 0x32f4217853d0c2a) (w 0x104c2a9828b1966 0x28cc2c3891b07d6 0xecc1c48cc301c2 0x1a5c3f183df07b6)) (q (w 0x180c28e8809132a 0xfcc2b0881881c3 0x265451980e11956 0xecc1c48cc31012) (w 0x17a428e86390d2e 0x1132070c3891986 0x2cba1c4c85301c6 0xf6e0e589770006)))))) (q (q (q (q (q (w 0x264a209c9a10d79 0xa4101451d9532 0x14f625884ec8053 0x123a2b0c2550eb9) (w 0x15431045e98bf2 0x95433346038396 0x16a435e460582ea 0x76c0ea82ac8b53)) (q (w 0x163612a858c83b7 0xa22310c3231061 0xd042a9462f84aa 0x4bc0c786748c6f) (w 0x199e01e84268c73 0x196c3e28cb90d45 0xc8c260863d0c12 0x134c295463d8952))) (q (q (w 0x72630181c88d2f 0x28f2301c64d13cd 0x1bcc39a48098636 0x1132418cb950eb2) (w 0xfcc217484b87e6 0x6060c082f490bf 0x23be275838512ad 0x246e29b86690d15)) (q (w 0x258e28d864d0cb9 0x14624bbc1c11345 0x15b43c54995844a 0x26b60dc8c009347) (w 0x158a4d7c617085d 0x86430149b9828e 0x14e629c89349377 0x1a324e6c0e10d09)))) (q (q (q (w 0xb6458c49e78c0e 0x243c47f8bb49533 0x2ad604e8c18921f 0x26e2571c6630d19) (w 0x2d224dcc4f70ada 0xe92597c1ed03d2 0x2b921d2c5cb0bb6 0x3041314b4988d2)) (q (w 0x2eee1e5849a971f 0x14724ddc5751375 0xef424e451d833e 0x30061128c5297cb) (w 0x2f1a608c07d040d 0x2b7c0144c1984fa 0x319623487d698a7 0x11423e8c7d11689))) (q (q (w 0x1cec3a283f306a6 0x21bc2524b458e7a 0x51e0a38566991f 0x26064a883871301) (w 0x29ba655c3870751 0x30a60fd81fd1852 0x32ce21984370bf5 0x30aa32dc9e70cb5)) (q (w 0x32d618082ff032a 0x4aa65bc56f0e95 0x1d2a51fc08f147e 0x67c07186810596) (w 0x70439a873701c2 0x2fec4008003162e 0x2ce265cc02f005a 0x42a59cc08f020a))))) (q (q (q (q (w 0x32e40e08a891752 0x2fec1d88b39162e 0x23c016802f15c2 0x4b440080050006) (w 0x11cc3eb4a89811e 0x23c51b4b398ade 0x144524893e97f7 0x23c5fd82450012)) (q (w 0x5f2122ca89147e 0x1540e685b702c6 0x28fc04782450762 0x2a240478a371512) (w 0x24fe4138800848b 0x209a51fca8917f5 0x28fc0e18687011e 0x23c0958a89048a))) (q (q (w 0x4b4028818e8387 0x9163fa86870256 0x1cd416487db05ed 0x17a23edc0e30dae) (w 0x1d1439e87f1151e 0x4cc3ed87e9020a 0x70c39d80e10e6e 0x82c35c812b01c6)) (q (w 0xb4104819f15c2 0x1d2a3edc6d7048a 0x1d1c3f487450cd6 0xb3c2b68680904f) (w 0x209c39a874b01c6 0x1f6c11a8b590e8e 0x2b84104820b033e 0x4ac12281c3005a)))) (q (q (q (w 0x89434242458dae 0x916122812c8fb7 0xba409b82c91399 0x209e2b6874a826f) (w 0x2acc1ce8a730a31 0x1fc432686090cba 0x8d45ac8747104e 0x82c0ff81370e6e)) (q (w 0x19436b81c30e76 0x1cf439a807d0d36 0x20c34380fd01fe 0x332a09bc2450112) (w 0x3841808303155e 0x1d244c5874a904f 0x15ac2fc867d0b1e 0x209c39e87f10c9a))) (q (q (w 0x3f407f8735026e 0x22404186870dae 0x2b5c3f84137848a 0x209a51fc323139b) (w 0x1fc43e280e114a6 0x1cec30a86170c0e 0x181c5c54a538386 0xf7c3a5839f0e8e)) (q (w 0x129c39e85870766 0x10bc21883f30946 0x1d0c1918a53085a 0x1cec09480cd0e92) (w 0x4dc12280650386 0x9161128872826f 0x4f447f88ed0e8e 0x28ba240c74b0902)))))))))) (q (q (q (q (q (w 0x1cdc41a80c91902 0x1ae429a869b0902 0x4ac044883f0d0e 0xe3c08e4481826e) (w 0x1204476ca4f094a 0x4a404486870166 0x4dc095883f0a6a 0x295421744818e6a)) (q (w 0x2b540704a5387e6 0x163c15682c30d16 0x1d2452986190c26 0xb41048a9d033e) (w 0x22439e812d019a 0x38c078826b01ea 0x70c39d87350902 0x184c5294481826e))) (q (q (w 0x33439e868b0e92 0x2e840948b1301c2 0x1cec09b848101e6 0x8d43a341378386) (w 0x1cfc0708573104e 0x294c30b87f1026e 0x1d1a240c1c30e76 0x2b8421c8237018a)) (q (w 0x1b5c34386b9026a 0x207c09685c1016e 0x70c39d807d0a6a 0x209e09b873f196e) (w 0x1a6c1df8cb70fb1 0x1cfc0e1873b104e 0xe0439f41c3826e 0x1bbc0e14381826e)))) (q (q (q (w 0x1cfc413869b0702 0x11ac4f841c3826e 0x224071826b0dae 0x1204066812d0252) (w 0x1cfc65b81c30e7a 0x51a09bc749026e 0xf2441e41478596 0x184c21641c3878a)) (q (w 0x161c3ca844f0c3e 0xe5c222843108c6 0x38c48087870732 0x4ac25284a7019a) (w 0xe0603283b3025a 0x1ec450486210f0d 0x82c3978747072f 0x10c40708adf045e))) (q (q (w 0x120642180e08733 0x12021cbc431072d 0x1b341cc8c1d0aa2 0x129425388ff070e) (w 0x39c30e87bc8733 0xc94216462181a2 0x187c2d286130186 0xfcc3de461f8c46)) (q (w 0x188414a861f089a 0x23dc11987870d56 0x3843d487110eee 0x23fc1c3843108c6) (w 0x34450c879501ce 0xe5c397461f8d9a 0x23fc1c386cd0c3e 0x1d7416186b50416))))) (q (q (q (q (w 0x38414e82ff05b2 0x1b9c25384a50732 0xe041d9874715b2 0x82c30143818f42) (w 0x1eec23686e4872f 0x187e57184e68733 0x278a310c463028d 0x247a08ac115038a)) (q (w 0x253c2b541c583da 0x30b44928bf28c47 0x1a2c34686770cc6 0x12a439f80290e4e) (w 0xb6c07087a50f3a 0x1e7c3d1834b02c6 0x1cbe0ef81ed03ca 0x1c9c0d488bd17b9))) (q (q (w 0x12a439f802904aa 0x77c39787550f3a 0x1e7c0b182c303ca 0x2ff2397c7a30696) (w 0x30b430f84c90a4e 0x139c32586770e4e 0x155c29b48278952 0x1d5412a861f0552)) (q (w 0x163c3d2882703de 0x139c32586690ca2 0x78c0f0873f0952 0x1e74397834b033e) (w 0x29da0f0c79f0f46 0x194417e85db0516 0x5d430f84e701c2 0x264c39387550352)))) (q (q (q (w 0x58c0b3873f0052 0x1cbc0f0879d0952 0x7863cf834b0f46 0x6a4604822d0ce9) (w 0x23343cf861f09c2 0xd2c11480e1126a 0x1d543cf879d0952 0x1cbc0ee81671326)) (q (w 0x1faa0f7c7a303c2 0x1c9c0d484e70c92 0x1e743aa84a903de 0x82c0ee873f1326) (w 0xd2c3d1872f03c2 0x264a0f0c79f02ce 0x19dc5b641ef82ce 0x170c2e288a70b12))) (q (q (w 0x1e7412a87eb02ea 0x7bc3aa81a90e7e 0x7740f2820b0f3e 0x12a43ce41ef8f46) (w 0x1c9c0f787a30aaf 0x79439041ef8f3e 0x1e9460486208c93 0x14ec3c683eb08ae)) (q (w 0x229c39f8255183e 0x19243aa89350aae 0x8a407087670f46 0x7843cf81ef045a) (w 0x3df 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(12,10847144907794660253719),(15,130868802688602808906743815),(16,8301971678660090011788),(17,933921),(18,8597119600882409939086),(20,96768768688296),(21,114363102478471),(26,209530010094338696736556621852831749666599765115322385),(27,1058466322915647630),(28,954875282531164297),(29,6494010598407284031622),(41,8634071636376821129358),(43,203543699298603833271004418297796624095009789440016390),(44,1080993118353195178),(59,129206508986507),(61,6494042137350181625991),(75,63145347830456800377835441619514777626),(76,673463562802440916150167601159),(77,1058448728514699406),(80,132504104575133),(81,927820695726317583),(90,8117522258919379148940),(94,12013715603),(95,120960977551507),(97,3166841946425577600608726120151796729356886022),(98,4722875442959758254112),(99,4783645972654636619433760449874160146444328970),(100,869294244422115472),(111,777497073694557694128294322202),(112,1572993),(124,986399382491603083),(125,986394433817034909),(136,113809789468807),(138,1058448727105224843),(139,106114684674220),(140,8657977457),(141,68006800282817843731857456),(144,990912327162503308),(155,1433654),(156,85771571437601),(163,4722929492202868973627),(169,810744701695393960),(170,94018043199622),(171,98416089710726),(172,124804368777350),(173,14905419600110310195234),(174,92918531571846),(175,95117554827398),(176,99515601338502),(180,194621209362531),(187,2089335797133173826439968242941962),(189,1666447868389384290),(190,11275657350),(191,129207784128651),(192,576496490458316832),(199,96218677174414),(201,128104917229738),(204,16616688732438838669019731254139215882),(206,869297543829471378),(215,247605539200129040543652315146),(216,2150183021712667094620374800023562),(217,10994736881380184383498),(219,7121253956603356496011),(223,842269349062525062),(225,117269494288329120636485649),(226,130307833176253),(227,102266259734699),(228,1053962721006289067),(229,1053937981860438154),(230,1053944578930204810),(235,212523165492200682788326650029407069528578917757329434),(237,1414190210337841178),(240,1053965471731523680),(247,1053965469986693216),(256,4722848400468722704410),(264,792320315381066004991593152541),(275,2271877479334687806636249575604240),(290,4612194960923368357905),(301,11289920815357093109778),(303,102266997989522),(304,12483723443),(305,12081062034),(309,86322065752118),(310,1819518574713471015),(311,517250467903342506548398626695164291776578),(315,990908476791406732),(333,247607352773352924822072737816),(347,7121285483450149871763),(363,1000293334364073782189368819741),(377,4828285576670432177931104467669742351640838158),(392,14942313105852063088706),(399,4549806655356813774617112663118893514687528970),(403,12322888955985366491143),(405,132505044328583),(412,986402131404865678),(413,1058466323519627465),(414,7674741852705658118286),(417,1080969473349263407),(418,123709286916303),(419,8855504637700055998634),(420,8892393607401084952716),(426,247615513981987629636415406086),(429,12175256455500821782538),(430,12175328513094859710491),(431,13651108587333000847410),(433,15101296825),(437,129206508961931),(439,995415378242396298),(440,542281213413427157804422217866),(448,1080934836585889873),(449,124524082295749764014538784),(452,1878086262939410514),(453,8670956116774760267930),(457,132506252083345),(459,797207507151290400),(460,1053928081825964123),(461,1504246261309063238),(462,1504246261309063182),(463,1504246261309030414),(464,1504245711217672206),(466,1072112596985051201050039861270),(469,936862535235256395),(481,106390194929469433955590176),(486,123709756661965),(489,1085496167285514444),(493,1053956123936522411),(494,513463688196710448),(499,72846488503903778604712080),(508,465561775529117575924051360210525262200866),(511,15772434571),(517,1058448728716075162),(520,8634062628074497917066),(521,12618437690877605838903),(528,85771571175457),(529,316936528740341710701602275345),(531,14351864145614343323654),(532,188022394601542),(533,188022394601494),(534,188022394503190),(535,188021991850006),(542,123314123386405014953541657),(543,1085491220087177392),(549,1558296054712647754),(550,1558296054712647706),(551,1558296054712582170),(552,1558295504352788506),(559,990912328102002771),(563,85769557909565),(573,121510733349021),(576,12349448321),(577,121510666248348),(579,106390084321065885076029457),(580,12322888965331215573009),(581,12322888965331215327246),(582,4243192539750364233750),(583,12765628834750780792858),(584,837755296960430113),(588,12987084341976316444704),(589,12987084341976316379168),(590,12987084341976047943712),(597,194620672491619),(598,194621209395299),(599,11806479192865622130736),(600,227),(606,1053947873639292992),(615,1621353597059530792),(616,1621357445551554600),(639,277331515939561726010775109666),(640,307042076882487431396084695084),(641,13429788193594314162220),(644,886437913989574825051809439842),(645,810744151738220686),(650,111225787599529900205940815),(654,103366643884075),(664,940873120095320660024565923891),(666,11745312913),(668,576524531696025650),(670,15839617194),(673,1675403390463148084),(674,112443752373284640605503538),(688,8855274888140710928435),(692,123709823852751),(693,3539072),(700,113813010628742),(701,1237131),(702,14499438098204019736582),(703,14315123789751604543522),(704,14942159955973048975366),(705,15089733908562725388294),(706,15089887040847405711394),(707,123709890977992),(708,3449143),(709,131957301846209),(710,34759864310205170449834006),(711,3547451),(712,1616823056242884630),(713,14499591230488700059682),(717,3514641),(718,3547409),(719,3514649),(720,3186971),(721,3514653),(722,3547421),(724,12885426199),(726,14647165183078376472610),(727,14794739135668052885538),(728,503638508409663170661393010583121042931746),(729,10884029392041627942946),(730,2150183023526277184971203076702218),(731,8633913992245169733770),(732,14647165200672710262850),(733,3285347),(734,454634856505781752285016908601761049657410),(736,14698127502),(739,4722830383870988599310),(740,24181431311148993462222862),(741,3547439),(742,262473514573395310948597170186),(744,8265127745504016564378),(746,31131906138138427236147242),(749,3547447),(750,2332724717515814161207132285911046),(751,113813011087535),(752,576493741612089370),(756,15827788350986566361114),(757,80273610948710),(759,316932297315487604913977212942),(760,3547457),(761,80273610948722),(762,8043645193034236928064),(763,1080944184179867760),(764,3514715),(765,15052993570294320398402),(766,3187019),(768,307042983687456028022492430370),(769,576496490189815840),(770,2353044271366085089298874074783786),(771,3481935),(772,3514703),(774,120960977182803),(775,38689205292379185615208470),(777,3449175),(779,3514711),(782,284754017687061764280986845206),(783,576519582752784426),(785,576490992228941846),(786,842258351731556380),(788,3514721),(789,1053922586415644778),(790,563003285842886688),(791,11437499272096353927190),(794,1053944579265749130),(795,1098997070361600184),(796,93468824289326),(797,1085491219147604166),(798,36225033010172339160391856519700414543),(803,262466865186225991416331452422),(806,3383424),(807,2974031),(811,277331515939597768003812868140),(813,4722848424660730249295),(815,981870488995717147),(816,3481969),(817,3481963),(818,1163287),(819,117570471080877648846643206),(820,3449203),(821,563012083009585200),(824,35365286459720864111280180),(826,1425454),(827,3449191),(828,1562793056464879630),(829,11585118278274758623261),(831,13892763793),(832,576493741612023834),(833,80273610948632),(834,576496490458251296),(835,80273610948662),(836,1396146674501730329),(837,3440768),(838,3473536),(839,12765561280206010277917),(840,98968060395688),(843,132505111437488),(844,32342566118351713591754831),(858,12953493680),(873,8892375600151817486536),(874,114363102445713),(886,576524531696156754),(887,6510288950),(889,4722830383871055749134),(891,837749804301860922),(893,2028404386284037923462673126735878),(895,927821796849270862),(897,981883686357368922),(899,8892199940523017183388),(901,2842752),(903,4722848418613416312911),(905,1261714),(907,8633923006042299809964),(909,98967590600828),(911,13892796551),(913,132506252435649),(914,1085491219953033423),(916,15101296859),(917,123709622460623),(918,53329938096157),(921,35737752051741),(993,8855446057364291846193),(994,1504258905759932430),(995,12322934004627232383050),(996,14832836817),(997,8634058125027780444298),(998,123708951339183),(999,2941231),(1000,104580717454789901032095770),(1001,37783101309046414865981457),(1002,579423645832091459789945266202),(1003,576514084792041504),(1004,576514084523606048),(1005,4722875425365692776465),(1006,3481959),(1007,4722884455657577693222),(1008,1058466323519676623),(1009,132506252378321),(1010,15101288665),(1011,563012083009781840),(1012,1058448728514674830),(1013,11142297321521979711530),(1014,792354166447780901173491785760),(1015,8855419025868775497821),(1016,3506304),(1017,113813010046991),(1018,1204366),(1019,1360165705768886314),(1020,11142315338119512449038),(1021,1053958323832209555),(1022,123709823869082),(1023,132506252411087),(1024,13892968602),(1025,255042247375653146488111046673),(1026,2842939),(1027,3416379),(1028,114363102257223),(1029,80273610948732),(1030,864771402066083904),(1031,1008886590141939808),(1032,869296995013394588),(1033,19084608424911073897227272737965378333444705984738815713230877),(1034,1013431426891784399),(1035,10335953035),(1036,12322906976431257542726),(1037,123709823787215),(1038,3481903),(1039,14698029195),(1040,11208343687),(1041,15101264077),(1042,940945658153299779342303985744),(1044,119859250954382),(1045,869297544030929050),(1046,1695883),(1047,14564253830),(1048,91282533294870901417173006),(1049,2810191),(1050,106114617548957),(1051,3416445),(1052,113811198787734),(1053,13892796555),(1054,14315123807345938333762),(1055,11745312907),(1056,120409073827982),(1058,1080966725309087856),(1059,102814740168794),(1060,15101296841),(1061,1558308699163549722),(1062,1085473625686343855),(1063,18136064257745605194104854),(1064,14698070163),(1065,3416411),(1066,2842967),(1067,2941271),(1068,12765583798204147130397),(1069,16107184152),(1070,27808651491857247890653210),(1071,1540294300586786838),(1072,14630568019),(1073,85766269542459),(1074,12952477745),(1075,869290946491195534),(1076,8855486600208983638160),(1077,1053921484756230177),(1078,8634085096041432768608),(1079,1085489020795486384),(1080,123159933321309),(1081,562985691509030944),(1082,94905289007684416478355482),(1083,120960977617083),(1084,4722659247634904252433),(1085,1080993118353236138),(1086,70730204160225930346872970),(1087,8634058125027579117706),(1088,936862532081139847),(1089,132502963200105),(1090,1085496168627437740),(1091,8892384587557446713513),(1092,8634062630277010899082),(1093,119852807610407),(1094,981870486714064929),(1095,12550586515),(1096,851282596570955932),(1097,132505379938511),(1098,113812742193233),(1099,4612095886679368613917),(1100,120409074057386),(1101,8633918497494601515146),(1102,14161232019),(1103,2028404384168011861222355525255174),(1104,2170465435547780508135207559380998),(1105,837748151007264784),(1106,12013748371),(1107,3416435),(1108,1261591),(1109,11142315338119445266446),(1110,132506721984685),(1111,8043645160598039691296),(1112,13355827335),(1113,13208332681418425950255),(1114,13892763783),(1115,11585073225236054728730),(1116,129207784136843),(1117,129207784259693),(1119,10537255051),(1120,1058466322848465038),(1121,103915594293390),(1122,309517351981630540618521722909),(1123,96218677321870),(1124,8633913992245169840270),(1125,109411771653779054783848495),(1126,3416427),(1127,284758853980834193189330411567),(1128,103371201222221288081719318),(1129,11585118260682304167978),(1130,13355960682153647882282),(1131,4722848401019082522671),(1132,123709756735695),(1133,1085491220020134095),(1134,82469412519982),(1135,1058466323049865370),(1136,16624574910307145563291670),(1137,1053900590612340775),(1138,14020088508102268911676),(1139,123151745146919),(1140,113813011087495),(1141,8264843975289668640829),(1142,68010194627865137105731722),(1143,8707921672962785812686),(1144,129207717552333),(1145,7084252354570109820987),(1146,121510599155912),(1147,114363102478511),(1148,120410617782426),(1149,12550643862),(1150,1085497267669557424),(1151,15101272268),(1152,995414828620832910),(1153,981890278393331745),(1154,292765315551846439),(1155,106390195055573522660458525),(1156,14161207430),(1157,27506088022592307956236302),(1158,70730241049204429214081162),(1159,15100780689),(1160,576514084792107040),(1161,576511335945879578),(1162,203417369329699),(1163,563003285842837578),(1164,2028466290842674116885172300431366),(1165,576524531696156722),(1166,11806479192865420607517),(1167,130307833176236),(1168,120409141239986),(1169,1085497268139204777),(1170,13356005721448725102666),(1171,247615513981974117185715519494),(1172,12765709902292852490266),(1173,1085496717980573866),(1174,129207784661197),(1175,13577312604388663763017),(1176,13577312604388730871887),(1177,106115221495953),(1178,3408000),(1179,4722929486155286315037),(1180,31738066224965565326655522),(1181,576529479565672540),(1182,123709823844433),(1183,113811198730382),(1184,113813011087499),(1185,576493191252230170),(1186,576491542320398358),(1187,16443482301),(1188,12953452601),(1189,132505111371945),(1190,1085491219147604103),(1192,114363102478536),(1193,129758143275051),(1194,1058469621718966472),(1195,8707921672962785788108),(1196,106114683740217),(1197,15101239504),(1198,1914086471850647566),(1199,106115422896285),(1200,132506990280809),(1201,576522881690370096),(1202,1228827),(1203,96718640870643109657436192),(1204,1163291),(1205,221199),(1206,8634058125577939419334),(1207,1062978719843696715),(1208,2028448958170856148560897942634506),(1209,106114483200145),(1210,4243165518151660650518),(1211,792352656434416219274722344992),(1212,132505111232621),(1213,981886983818403975),(1214,145657470096019569166547312004427082432546),(1215,4722780864068108902429),(1216,8634071641874446803144),(1217,12175256455500821782571),(1218,132506252443855),(1219,12953452605),(1220,12952510513),(1221,7708172398800220013494626989596701),(1222,114852675792881974466011165),(1223,123708951306375),(1224,12953550905),(1225,103366643843242),(1226,111225898279994890608189457),(1227,12322934001327489499150),(1228,129207784521837),(1229,1080993118353596618),(1230,1080993118353457354),(1231,106115489988665),(1232,1540284404378034201),(1233,113258355630158),(1234,2028466290842674116884622544617478),(1235,247615514018881117783767400466),(1236,19109924334234076596652248870003597359),(1237,1544785255830536266),(1238,1058442131310518414),(1239,235850747658262),(1240,188431),(1241,8855306451275415355536),(1242,221207),(1243,132504104689837),(1244,563013732679901244),(1245,508942495779250208),(1246,8855495625552529318092),(1247,1085496718383251629),(1248,1801504180029521972),(1249,12953550897),(1250,1085496718383653081),(1251,13429788193594314154028),(1252,132504104698001),(1253,1085495067505336465),(1254,70374650331158),(1255,1504253408134668358),(1256,8296332496021207130562548075782162),(1257,1261583),(1258,222108463186019),(1259,1085496717980950733),(1260,132504104665233),(1261,1085496717980852429),(1262,58337533795941580073476154),(1263,13318999609771288756258),(1264,123154966519841),(1266,102815746965650),(1267,2744448),(1268,120960977633482),(1269,16175079644),(1270,4722884453457749278799),(1271,1058452027854921882),(1272,576523980396781594),(1273,5756041752418271895585),(1274,289712427268365146958739079202),(1275,1558308699096301594),(1276,96718788498638895130804256),(1277,11806479192865622065184),(1278,869297544769175725),(1279,13097638680886774136866),(1280,13892796561),(1281,13892722715),(1282,123616834470152191827386402),(1283,120410416062609),(1284,119310971953354),(1285,8670987639222433071242),(1286,13651153627726985224245),(1287,129206576603275),(1288,13893157003),(1289,1085496168627699915),(1290,13355924648406880313355),(1291,1540294300586934294),(1292,123709890978009),(1293,114859759342597481028821024),(1294,15101198540),(1295,123709890879645),(1296,8855378519866314449039),(1297,117269494144196338226946082),(1298,123709890822301),(1299,96718788228419618550841369),(1300,122105197422654854925770786),(1301,120410617757883),(1302,102816485294234),(1303,98967590600758),(1304,986394433816969373),(1305,132506251698290),(1306,1414215499172503594),(1307,96218677100678),(1308,896312544523829383),(1309,12550643854),(1310,114363102445743),(1311,576517383058481174),(1312,8670987648019868237962),(1313,123708950847630),(1314,106115221594269),(1315,869298643206905910),(1316,13355901074),(1317,869298644482064438),(1318,103366643761299),(1319,66498447057536491931697290),(1320,94905289007702009469853725),(1323,12323506018405763858446),(1324,12617998490),(1325,1950085030084952078),(1326,109416051325434550532440138),(1327,864795044317855900),(1328,98416425255046),(1329,102816082509963),(1330,932341339932147846),(1331,562985691509047338),(1332,132504104640657),(1333,32340979549718945017839630),(1334,67707557569739948162424879),(1335,8855274904080005603375),(1336,13651113095329869160503),(1338,576487143736950822),(1339,11437499272096421175334),(1340,1080926589241925649),(1341,120410684416142),(1342,14832787602),(1343,797233348962942992),(1344,1013429227130282184),(1345,1013431426153570446),(1346,15101190289),(1347,98967590600818),(1349,837768498281513018),(1350,11745280135),(1352,7084337934513203847201),(1353,99517547561103),(1354,864793943195304000),(1355,105558418448448),(1356,12953542837),(1357,1053944579802652841),(1359,842269349196808334),(1360,1080977169931051089),(1361,123709689503900),(1362,1008891537675518010),(1363,837755299107913761),(1364,1085495068646342832),(1365,203543699298603833271004403441911579062160335296380934),(1366,8264979100320718872634),(1368,103366643605651),(1370,65591937160266257146192015),(1371,96217066496016),(1372,106115288629383),(1373,806229005225246854),(1374,648548035370131481),(1375,1013429777423040668),(1376,63229100056630),(1377,648561780674912271),(1378,106115422945461),(1379,98416626581638),(1380,120410617364573),(1381,71032730812578761746538634),(1382,10335961222),(1383,106115422920874),(1384,1058470170803527855),(1385,8670811983991209574535),(1388,15101198493),(1389,128657558978707),(1390,869298093920968847),(1391,12953452713),(1392,96768768532615),(1394,12987016787981905813536),(1395,1085491220020134100),(1396,2810159),(1397,986391133067272331),(1398,990912328639144093),(1399,13355929156955920621615),(1400,31132791689943105130586126),(1401,1080981022584717456),(1402,1053910488633172043),(1403,113256207949902),(1404,128649974784089),(1405,128657893703769),(1406,15033319513),(1407,1085481872359030959),(1408,96768768655499),(1409,132506856063145),(1410,1053948428093325418),(1411,846779546430816403),(1412,6936818041062713122950),(1413,1008921775722152029),(1414,1085473625149415478),(1415,1080977166776803382),(1416,869293696008462390),(1417,123709756252314),(1418,13356040359),(1419,8634058125027579388042),(1420,12953551029),(1421,13208386729564038815782),(1422,1058466322848104590),(1423,15637995687),(1424,7600761199081552584785),(1425,131948912320601),(1426,13208337187767436369967),(1427,981899631557959818),(1428,13825441863),(1429,70730204160226477888061574),(1430,70730204160213283748528262),(1431,1067482316853862573),(1432,7084252339176946802713),(1433,114852565058373786857340957),(1434,8707921672960638042284),(1435,247606446115881703097323814922),(1436,563003285104230429),(1437,8265069165717538734161),(1438,11745280145),(1439,936862533691826311),(1440,8892384607350803529900),(1441,12618581872587074895894),(1442,104580717454789895864631322),(1443,13355924648408021327914),(1444,106390084321065885076414496),(1445,7121294495597609738408),(1446,132506252288176),(1447,1666395641519816795),(1448,124806650757288),(1449,927820695726858321),(1450,981870489063276637),(1451,247607957310063223079140941863),(1453,120410617364555),(1454,120406858768467),(1455,11437499272096421175318),(1456,123709555286161),(1457,98967590600728),(1458,1053941280395296874),(1459,98967590625448),(1460,927840490828922958),(1461,113254932537383),(1463,277330306792417224490123542568),(1464,8265123242997524987979),(1465,16174817449),(1466,102266997989527),(1467,12323478933583933595662),(1468,1053944571010342955),(1469,67707889381477186628796509),(1470,1008905284121591904),(1471,1008892088102420513),(1472,54408008319310177917214753),(1473,810742502202146832),(1474,98967590600806),(1475,13651108582381641228307),(1476,1085495067438088337),(1477,28455182449),(1478,10335936647),(1479,14161445043),(1480,11437247068317056942099),(1481,38689869460746877066993711),(1482,11142887295272188502030),(1483,109412398870107956040917039),(1484,106115489980561),(1485,106115489964177),(1486,4612194984014454849553),(1487,122408351372412926619615298),(1488,12953542813),(1489,123315045737123898500644930),(1490,102816082534545),(1491,1914089222441812010),(1492,12953493661),(1493,1058466873409659027),(1494,10537279627),(1495,1058466322915647623),(1496,563012083009732650),(1497,123709555335313),(1498,123709554925713),(1499,8634058125026035843214),(1500,10403111046),(1501,106390195001530327400448017),(1502,130304208887976),(1503,1013427026764472460),(1504,4722884429816101527578),(1505,4612194960923368480800),(1506,8670987648569691291822),(1507,108816532138533191453835302),(1508,896375582583995310105178890287),(1509,837748702038147105),(1510,114852675792873176225456179),(1511,103916332499115),(1512,132506252312777),(1513,123709890961565),(1514,132506252411025),(1515,11142099159290017587238),(1516,132506252443793),(1517,1058456974986158250),(1518,11585037196439035723823),(1519,4722884455657577725994),(1520,59485224696296469153607600217912557602),(1521,1085495617529675945),(1522,106390195001530327132397600),(1523,15101296785),(1524,123709622460561),(1525,132506252451997),(1526,262473514573408822846990909467),(1527,7084391996402779259034),(1528,932341891634348167),(1530,927827290380312637),(1531,13208332681419029930031),(1532,4300366042216371453612275200507910),(1534,16107962497),(1535,79169199742992),(1536,111225787599529899735916561),(1537,68174083465271),(1538,1085496717980688557),(1539,508942496047685664),(1540,1080992568462647392),(1541,7600923328665922953231),(1542,981863890114289680),(1543,289712427452832603640900894772),(1544,96768768655505),(1545,702624220542902363),(1546,1612345298024783910),(1547,109416642166234889975349290),(1548,7302553856236453104770742550421544),(1549,810742502202245148),(1550,1080962878159519856),(1551,13651108582384392953911),(1552,594245071879327059109264850984),(1553,1085496168627544240),(1554,1053962166686457949),(1555,122407096840672632358789126),(1556,747788327911460538984306098190),(1557,98967926169768),(1558,108203104088588605979025455),(1559,827000166606372321210824867887),(1560,16107184225),(1561,8855491099955487432747),(1562,1080963428250927248),(1563,106115422855313),(1564,1080969471202172961),(1565,131948912173127),(1566,8657977441),(1567,8322293849),(1568,12953395345),(1569,6845898841),(1570,1080992567254687822),(1571,927827291655487521),(1572,981863890114289697),(1573,1080949679992872993),(1574,940906974040069925068044091452),(1575,927820695726727249),(1576,1053944575707963435),(1577,106114684674218),(1578,4722929496602325114972),(1579,8670987639219748421766),(1580,131948911910951),(1581,13892821131),(1582,102261091672122),(1583,85768417255452),(1584,8043618171438351753274),(1585,927837190817448070),(1586,4722929486155488034848),(1587,869298644482064498),(1588,12618554794363924897814),(1589,12322934004626023915534),(1590,981870487519322139),(1591,1080943082251624495),(1592,106115221545129),(1593,1080993112984207494),(1594,12322934004627232382990),(1595,123158188392481),(1596,1008911882129981473),(1597,13825359943),(1598,1540344328365998102),(1599,113262583144512),(1600,12953444521),(1601,109412029908202684592807978),(1602,7342742365850772844723108072390698),(1603,14698537099),(1604,11437814574651831443511),(1605,14698381499),(1606,62266800964106156824993870),(1607,1085491219818741936),(1608,896306371543924372040243961903),(1609,702640711069343769),(1610,1080943082922844193),(1611,8855419053355559501905),(1612,106113409359974),(1613,114852565058373786924490781),(1614,106114684625063),(1615,15101288656),(1616,842269347116310662),(1617,1163398),(1618,106113409007632),(1619,109412398870107956041179215),(1620,96718788444595699669467183),(1621,995409880751382726),(1622,79167991635984),(1623,123159127793742),(1624,72846414721437680665166000),(1625,15052993577442018426946),(1626,106115490021547),(1627,8657838134),(1635,72846414752964527391187113),(1637,869296444720668844),(1638,12323406875440139853838),(1639,72844717449827969792344232),(1640,1080962878159519873),(1641,1080970025857548417)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2526951,get4 s2526951 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2526951 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x299c4d4899f0ecd 0x9543cd87751762 0x24d222bc1a90952 0x153c17e455781c2) (w 0x1e843b385270c43 0xa40cf8bb114ce 0x9543d284570cea 0x115e3ce84a90e7e)) (q (w 0xa2c46682fd0aad 0xa439388cf15de 0x12a422b84f503c6 0x7bc0b1873f0f3a) (w 0x258461644578f3e 0x2f742f287dd17fa 0x1e7412a872711ae 0x7b40ef873f0052))) (q (q (w 0x1e7c0b184570586 0x333c5fe445783de 0x59c07082db13fa 0x1fcc3bf455782c6) (w 0x5d45c985c70fbe 0x19260cf81b50e4e 0xec453680650de5 0x1f7c3bf831b0752)) (q (w 0x1c9c3b381751726 0x19244c9802905b6 0x59c39f879d0aae 0x1e7c22b875502c6) (w 0x7863d181ef03c2 0x7da0f7c2551285 0x15b43f844578432 0x192614986ce8aaf)))) (q (q (q (w 0x192e3a480d10d9d 0x51c2b1840d0a85 0x158e326867d0596 0x1ef2328c6490c05) (w 0x18a390c56d1466 0x29605280a70092 0x2408387fb1111 0x1cbe3e4886e820f)) (q (w 0x246a3bac22d0d21 0x296c2b547f38952 0x1e141af8782904f 0x1e72421c77d0f12) (w 0x10e4349486d90da 0x24445ae842a90df 0x217a45ec68b0c26 0x3843f8485f8646))) (q (q (w 0x246e59187a0919f 0x1dca4a7cc690ef9 0x1d9a4b0c7bf0432 0x2cec3d048eb91d6) (w 0x17c01d49e39542 0xb4c34a403b8006 0x27f60e084ec80bf 0x294e39d834515b1)) (q (w 0x28da52ac2330605 0x3442164a6d80a2 0x23c49f4a738872 0x276e25889da927f) (w 0x1f024d1c9a30f0d 0x2041d747218e42 0x1dc41af87649513 0x1dc2547c76d0ed6))))) (q (q (q (q (w 0x3843b6876b0fe6 0x2a765f18aa88fe7 0x4ba550c4d50a55 0x4d43654aa99562) (w 0x207e40f862a955f 0x241a312c1010c49 0x15c44fc49078ade 0x2ace66980e093f3)) (q (w 0x2eea391c72301c1 0x15cc5f24ad58ae6 0x231623688c495af 0xe0a108c5750421) (w 0x2448643838ae6 0x243659789fc8aeb 0x331a01dc1630075 0x5340d849fd8336))) (q (q (w 0x2b8e0478b2c8363 0x3152591c9a31899 0x15bc49b4b2d8ada 0x177618485dc926f) (w 0xd208ac0090229 0x1fc1d640358262 0x38417b4b2f87ae 0xbc4174b5985d2)) (q (w 0x51e2b88146905f 0x312084c10915d5 0x33421540c58ae6 0x135e26b852c8ae3) (w 0x33322b9c1050ff9 0x230c18047fd96ee 0x7b41a448c38452 0x7b4294434983d6)))) (q (q (q (w 0x113a575c23b0602 0x31ac3c846798cf2 0x1b9a351c6a30f2a 0x10b25aec6eb0ada) (w 0x1b45948c6b1066 0xe542b686af0f6a 0x30fc59c8c5e9067 0x279c6354b6d8fb2)) (q (w 0x2eee4ae868c96ef 0x24425f1c7d90ea9 0x1b0a590c7d91642 0x126c21c8c3f08d2) (w 0x6e40144be5893a 0x2bd657a87988373 0x265e1ce89971675 0x1d82327c64f0739))) (q (q (w 0x218e43186d905a6 0x10a23bac2310ee9 0x29f42304b3b8646 0x9a416b445d88ba) (w 0x2cbc5408bb285af 0x3e253ecaa307ae 0x3fc40640f986d2 0x23042db43698206)) (q (w 0xda4081802d005e 0x23c095812d020a 0x114440282ae86d3 0x1f62402c3f304aa) (w 0x20143b84a81827e 0x8243f4819f0e9a 0x28441a5880d005a 0x24fc1b487650bbe)))))) (q (q (q (q (q (w 0x4b439b812b01c6 0x29b44064209811e 0x4ac49f8209005e 0x1b22104c08f025a) (w 0x2d543e047e981a2 0x203661d8786900b 0x1b4e20a87c90da5 0x1d0a3e4c857085d)) (q (w 0x1fa659d842b0fd2 0x215e3b783bd0ec5 0x2a82508c3bd0eb9 0xc1c2de4a6d8462) (w 0xde61cd830786f2 0x16f63c38af10f61 0x126424e83b91745 0x10c0e881b09543))) (q (q (w 0x75a0e8c2ab0552 0x86c57841d78666 0x148c26c4b5580da 0xe821a0c4a70682) (w 0xe72291c68d0c0e 0xe40524ba386a6 0x1c2c3e840a5847a 0x6a4340470b81c2)) (q (w 0x1b0c14987648fa3 0x26561e0899497e7 0x1e543db835f0f61 0x5e42634bfb8f7a) (w 0x21543474c3b8652 0x28fa42ac3f3142e 0x2f5c2bf4c4d81a2 0x288e14682911446)))) (q (q (q (w 0x2f5e0d3806f0b8d 0x25525c8c0d31721 0x138262ac443088a 0x130a1bfc37706fe) (w 0x1a5a0c2c18d030a 0x24ea261c3191126 0x4ec35e46978ade 0x1b8209dc6b10d8a)) (q (w 0x12a43ac48938266 0x2b043a2493b8eb6 0x2ede0478bb69583 0xc6262fc1a90fd5) (w 0x129219dc7e10676 0x18241d047e1944a 0x137c33b8bf698d3 0x279c1d085c70d16))) (q (q (w 0x2a5c29144df8646 0x1db41a9852381c2 0xf541a14a978eca 0x2d5c3404cb987ae) (w 0x4cc3644cbb8bc2 0x2a061df8a80997b 0x2e3607a8b8d0b81 0x1e843cf886d14b9)) (q (w 0x32fe50f84a294bb 0x12cc3c78b4f0f55 0xd7c354478f8972 0xbc43f4b4f8d4e) (w 0x1e845e187a490ff 0x9c4404cc18eaa 0x2ec05b88de9103 0x33162b787ba9987))))) (q (q (q (q (w 0x21e00180871941 0x21cc3eb8513028d 0xd1e1a384ec9943 0x1632486c90d00b1) (w 0x1d401d458d87e6 0xb84171800c8077 0x310e621879c80eb 0x5f2663c32312e9)) (q (w 0x8cc03e8207193a 0x6e46654c9d800a 0x33360ef80289993 0x54a04cc0330131) (w 0xc0c35a89b70336 0x31962b78c64999f 0x14bc2b1c6730ac5 0x234c2718a67140a))) (q (q (w 0x163c5c5866309ee 0x334e16589b90ad6 0x145a2b1ca050ac5 0x299c669852f181e) (w 0x198c33088d309c6 0x10342b5858f1716 0x51c1be82cb1372 0xcd44be452f89ee)) (q (w 0x145c148837d0a5e 0x2e2c33084af0cd6 0x26e4206856b0be2 0xcd627b81470596) (w 0x1eca297c0a3104d 0x240403288278de6 0x1c841ea87ff094a 0x2a1a469c7490416)))) (q (q (q (w 0xc0c18082e3053e 0xecc56c49018d6a 0x2404105851912fb 0x1c84346866109ee) (w 0x2432330c7c10f7a 0x243625889018382 0x223e13180b9111d 0x30f44dccafd1221)) (q (w 0x9c417f4a058f46 0x2962447c88f05b2 0x5d43d942b5856a 0x26e25c5c74914ea) (w 0x257c60949b98926 0x26841f588770f2e 0x1a2c30986cf0e92 0x1eca607c9b908c6))) (q (q (w 0x129c3c483b30f8a 0x29f463e4c139766 0x10c447f84770f2e 0x1fc430986091826) (w 0x304e5f3890f0d16 0x86c39888270e91 0x303c3d18c130d5a 0x34439887bd111e)) (q (w 0x32d2607c6cf0e92 0x4646074b199632 0x1ba2607c0230f7a 0x1f024afc13512be) (w 0x28ec3744c1388e6 0x30f44af89b91826 0x2f324dcc0650d9e 0x159212dc25b05aa))))))) (q (q (q (q (q (q (w 0xa3c14a82d70a86 0x19b42e7825b128a 0xfd402084270b02 0x20dc226844f07da) (w 0x1c543f889350bf2 0x1f0439087ab0ef2 0x1ba43cb8011100a 0x41408085f3019a)) (q (w 0x1fd40968a3b01c6 0x1d244dc87a30256 0x194367888f0542 0xcf4181425b981e) (w 0x90c1ec86d500fe 0x281423487c085af 0x1cba19ec7970f46 0xf5425284a711a6))) (q (q (w 0xcf2226c25b0e62 0x223c22687a312be 0x1474297444d8d9e 0x147618082ff0416) (w 0x1472297cb7318cd 0x1cc4226852f1392 0x319c490444d84b6 0x2bf460989108a3b)) (q (w 0x2a72297c0230f46 0x96c447851d047e 0x11342b9847508ee 0x3ec29786e884b7) (w 0x3ee12d844d111e 0x96e61e87210f45 0xa7454340fb81f6 0x76c3188bc8889b)))) (q (q (q (w 0x250c12986fb0b02 0x194033812b01c6 0x317c0fc817302da 0x1eac3bc871514ea) (w 0x163c2e581a90e92 0x147634686630ad6 0x1bec0b9806903f9 0xb0c46b87d101d6)) (q (w 0x82c10a820f0602 0x1d243d587790a3a 0x14be2b585cb0352 0x2a1c1f289fd17b1) (w 0x39c37489730cc2 0x1ad418182c30fa2 0x14bc35684db0602 0x82c62f87b28a5f))) (q (q (w 0x1d7c3cb87490a5e 0x2642297c56b0b96 0x32ec4a285438586 0x172c0fc81fb16ae) (w 0x32ec14345cf8ad6 0xc0418182c30516 0x15ac2ed85cf0416 0x1eac3bc864b0b9f)) (q (w 0x289440d464b8e92 0x22fc2f9898f1102 0x19405187f5025a 0x56a2f9c75f0c96) (w 0x5b44a28c27051e 0x7ec0d082a702e6 0x192e2b585cb03f2 0xa2c4a28199050d))))) (q (q (q (q (w 0x82c10a820f0606 0x19406686cf0c96 0x38c07589690252 0x1c542b585db0be6) (w 0x1e5c3a487ab0ef2 0x3ec3af825b0d5a 0x4c32341998e62 0x11c1bd828703f6)) (q (w 0xa2c3408cbb04a6 0xb3c33d897f131a 0x1c543e088051022 0x14bc3a487ab0ef2) (w 0x1e5c3af86e901ce 0x15ac2c785db0b96 0x234c61a8935106e 0x3ec0cc87310416))) (q (q (w 0xb92297c39504b6 0x86c3de83d515d6 0x334096806503f6 0xb0c1458cbb050e) (w 0x1de418086b50606 0x1ba407387490f56 0x176c2e587970ebe 0x96c356852f0ad6)) (q (w 0x14be0cc873101f6 0x334094897b18c5 0x39c29780a30b9e 0x1eac3bc81990dd2) (w 0x96c3cb875f0e92 0x227a0ccc73101f6 0x6840b9816d04ca 0x7e40fd8a87034e)))) (q (q (q (w 0x1c54105823d0472 0x14be3a487ab0ef2 0x1742ca80d5084d 0x20144bf8113069a) (w 0xb0c34081a70342 0x194054852f0602 0x4a4096804b0216 0x1d243bc8715019a)) (q (w 0x172c3f885a30126 0x1d7c37480e70ad6 0x20a202ec0230f2e 0x1742e7811380ca) (w 0x39c3a487ab0ef2 0x243c3cb875f0dd2 0x174542878880bb 0x96c07d87310332))) (q (q (w 0x1f6202ec023067a 0x30f4011849315fa 0xc0c0cd89ca8333 0xd24543419b8486) (w 0x90c4e486b50336 0xecc1de8c4f0f7a 0x2c4a0cdc3950332 0x2f442c3433d81ea)) (q (w 0x209a297c9eb08ee 0x2d8435680a30436 0x1c8423b858711fe 0x1ee2051c52f0f7a) (w 0x23fc35688f10fa6 0x1ef405184a317ce 0x1d7c3a487c10a5e 0x1740cd87a3072a)))))) (q (q (q (q (q (w 0x4a2051c73101f6 0x2f120cdc0ff1986 0x28c3c480fb0962 0x46428e459580ba) (w 0x17ce3dc875f0436 0x30f43af81a91715 0xaa2323c7b90f46 0x1bec37482af021e)) (q (w 0x19403480670b82 0x85410787b30b8e 0x30f449a88070c8e 0x1eac3bc87a3140a) (w 0x1d7c3dc81a90e92 0x1c84105851c80cf 0xf5425384a50e5e 0x1d7c2f987bd00ce))) (q (q (w 0x1cc42ca87b90046 0x28c3c4805d01f6 0x201c43a87c080cf 0x170449a80e30dd2) (w 0x1ee403f81190256 0x1cc42ca82d70f7a 0x1e2402e80fb0ebe 0x17603386ad0146)) (q (w 0x1ecc14981750d11 0x1cc42b585db0e92 0x1b3c02e877101c2 0x11941dc85fa80bb) (w 0xf0c21e89110fb2 0x180a033c7f10c52 0x1292051c2130532 0x168c0eb40fb887e)))) (q (q (q (w 0x1fc449b8b390302 0xcdc5b7410f88e6 0x12c445c4119831a 0x22456941d7907e) (w 0xa661d98808841f 0x17216bc2f70ee1 0x8d416b42f7811e 0x96c34042d78416)) (q (w 0x8a4117844c8787 0xf0c161830105fe 0xb2c34043c380ba 0xf0e12d83c30ee2) (w 0x1ad417281631999 0x17221fc05d0602 0x151c20d42d785ae 0x29fc11a8a788837))) (q (q (w 0x1dc2226c05d0ee2 0x15443e44658c92 0x1543e5451d8762 0x1d7a2a3c32d0af2) (w 0x8c02e897713f2 0xf761ee87488b2b 0xf2c3c48a890d59 0x168e1d9805d077a)) (q (w 0x56c5cf826f1221 0x1ab410e83c9078a 0x81c5de808104ca 0x1c540b581830406) (w 0x19f401187ab0ef2 0x29b43e08c3d0c9a 0x82c02e852909ea 0x8760cc83b307ba))))) (q (q (q (q (w 0x19dc10e88090989 0x13243d98c3d0d16 0x6641d9805d0a56 0x31ec10ec3dd0416) (w 0x13140b58c1084df 0x132410e8c4f04de 0x1a2c33b852b0f66 0x82c0cc83b3187a)) (q (w 0x1d7a10ec05d07ba 0x24043a4828d0ac6 0x67c27287b90b2a 0xeb4102834b0962) (w 0x144c3c486ad0102 0x8743de83bd0796 0x1c541ee820b0f82 0x19342f6805d0f56))) (q (q (w 0xecc61e868d0cc6 0x2bfc02e421d8332 0x81c6208b1484df 0xef42d187890102) (w 0x174356826f0f7a 0x1dc40cc844d0766 0x2bfc3de426f843a 0xecc02e826f0796)) (q (w 0x8743b88199089a 0x81c58f83ae8333 0xecc3f0421d8a56 0x113c01f8805073a) (w 0x246449380eb0786 0xc9418e83ed07ea 0x1c5406889cd0856 0x1e5c0cc87a30f56)))) (q (q (q (w 0x181c34586130f82 0x96c49a88530d1a 0x1e8c512846684df 0x384328431d8332) (w 0x1f021e1c02305d2 0x1dc411a87bd0cd6 0x1ee402e820b0786 0x31343c443c98766)) (q (w 0x10c439586cf07bb 0x96c0cc87a30f66 0x149c667843e87eb 0x28940e288e50f7a) (w 0x19f41fa84a308c6 0xb0c3e0825b0c9a 0x6643d1805d0602 0x27d20e2c3c90f72))) (q (q (w 0x60420184fd0522 0xc6450d85650ace 0x128c4118463063a 0x1e8c01187ab0e2a) (w 0x17b43b887b90332 0xf26070864d0cfa 0x19ac1128be90d59 0xfd61d981990f46)) (q (w 0xfe436780d118f9 0xf543f187890806 0xf2421883f50f7a 0x6643d187790e2a) (w 0x1dc41d987b90f66 0x3843f886170c12 0x25e20e2c7c1038a 0xc743e0856705ae)))))))) (q (q (q (q (q (q (q (w 0xba4070802308c6 0x1b3c4a883dc85af 0x13d40cf84e50696 0x82c29585290326) (w 0xb5c25084310786 0x1a342f6867d0cc6 0x1ecc17480e10c9a 0x1e8c02e81c50f72)) (q (w 0x323c3d142d78332 0xb5c3b882350332 0x128218ec1c500ba 0x64c0f1831d123e) (w 0x1dc411a852b0a52 0x6643d1805d05ae 0x129c3d141e3838a 0xc760e282d78332))) (q (q (w 0x20945a982f70759 0x326c16187711732 0x193432e867d11ca 0x23d43e0825b0dd2) (w 0x1e8c02e8463144a 0x1ef40e287b90332 0x1e8c252831d03c6 0x1d7a0e2c1c50332)) (q (w 0x24744fc86e9174a 0x17436782930f82 0x78e32685ed0046 0x78c35682250ca1) (w 0x82c5a641e38046 0x8c36782930c06 0x1e8c0e281e30f7a 0x8d45a640238332)))) (q (q (q (w 0xc4c47f82d683c7 0xb5e0cc87a3038a 0xd2c4f484631049 0xc8c32d839b0f2e) (w 0xb5c1d983d10f12 0x1743e081e30f7a 0x1ee43d981990f46 0x19f432e81c5062a)) (q (w 0x1dc43f886090c9a 0x6643d187210046 0xd5407189128047 0x194035839b0256) (w 0x1fc41918b770c12 0x1ecc3d587150f2e 0x274c5bb406b865e 0x1ecc035899b08a6))) (q (q (w 0xf7c3de83b30962 0xf8435683d10f12 0x1e8c424846304b6 0xc4c50e80230332) (w 0x1f02035c1990f46 0x19342f684650b2a 0x71601180e10ee2 0x23c4367826f0f11)) (q (w 0x10c447f8c5506ea 0xa7417f82790aa6 0x243426c8a870ebe 0x17411a822f0452) (w 0x6643d1806b0046 0x3324181406b838a 0x8c0358adf00ba 0x1b6a011c749038a))))) (q (q (q (q (w 0xfc429d405d81ce 0x195421385b904a2 0x143c28186010ca6 0x10400b81d90316) (w 0x2c6c0fe8a750662 0x1a343ee856b0b96 0x187c1bd8935114e 0x279c40c406b8952)) (q (w 0x71611286928333 0x5520f1c4a9194d 0xe7a128c0f101de 0x112c48c8071064a) (w 0x10dc24b8433092a 0x9be1f9802284b7 0x185c2fc825b0855 0x1a0c3f880a90c12))) (q (q (w 0x4a409580cd00f2 0x14d435b86c70d66 0x4b212dcbad0aee 0x244c30b84950ae2) (w 0x1a0c03c85770fe2 0x96c07180f101de 0x1b14174813b04de 0x27dc01140f193c2)) (q (w 0x1a0c01783b10696 0x280409680e301de 0x1fc3f885f9175a 0x4ec2bb80f10d82) (w 0x3c64f086c505d2 0x4ec0788a070d85 0xaa212dc9e105d2 0x9be12a8a7703e6)))) (q (q (q (w 0x1b0424b8bbb0d91 0xb5c51f86c885af 0x96c2bb80cd0d82 0x3d409485c100ca) (w 0x1b0c174813b0d8a 0x15bc36840f181e2 0xa7413d413b8d8a 0x9ee58c82b884b7)) (q (w 0x1a943d08b550efd 0x278c393879d0e7e 0x1b34068874685af 0x1b140688b4285d3) (w 0xb3c068884e85ef 0x27ac5f586e501ce 0x1e4c36587af02ea 0x28cc3dd82550a5e))) (q (q (w 0x1edc662879f0e8a 0x2b121aac75b063b 0x2dcc4db8b65160a 0xd5607087b706aa) (w 0xd561aa856d0f75 0x6a43aa856f18a1 0x9c04843c386aa 0xf26094812b0af6)) (q (w 0xf244bd8bb918c5 0xf7656780e087a3 0x186430883890749 0x1c8c38183f3142e) (w 0x2d8c5c280d102ea 0x3845198b73161a 0x268a1c4c20b08c6 0x118c1f986991302)))))) (q (q (q (q (q (w 0x1e541aa87b10046 0x15b41c085870ada 0xe96222849f0926 0x1efc41989511345) (w 0xe94368874b01a2 0xe24668823d11ea 0x38421883030902 0x2a642a88445093e)) (q (w 0x1c94381438981c2 0x185c5fb8a1716d2 0xa1c2eb85d90fba 0x3445c281750952) (w 0x28cc4db8b63145e 0x268a1d2c43101c2 0x1b42de43f18ad2 0xfd61ca87470d56))) (q (q (w 0x20cc3a580d10da1 0xe041fa43f98ada 0x31c5ae43f587f2 0x32c14281230bb2) (w 0xdd415c8a4d0492 0x1b3435582e9018f 0xc643d487770e8e 0x34406340cb8516)) (q (w 0x1d2c36886af11fe 0x32c2b687ad0ef6 0xb6c61b830103ce 0x110c14f83a519a2) (w 0x6ac0a6828b088a 0xe241ee843106aa 0xfc2063c19f01c2 0x124c668823d07ea)))) (q (q (q (w 0x32e10580e10862 0x2e14401898516d1 0x27645868b631706 0xf7421880cb16e6) (w 0x82c240819f0712 0x31e07080c70606 0x38411f88870605 0x3442c88bf68197)) (q (w 0x2e145b184a902ea 0x384145829d145e 0x251c1a085528247 0x6ae07082ff0606) (w 0x1b40d5893d15e1 0xb645258b83170a 0xc0c17f89d90416 0x28cc07089b70246))) (q (q (w 0xd0454c8b688683 0x3844db83550196 0x264a065c0c70ffe 0x154a1a0c16705b6) (w 0xbfc0d58947032e 0x3841a08ab30606 0x1abc2b686aa86eb 0x1d2c2b687468713)) (q (w 0x67c1ba84a2874b 0x1ffa063c0c70196 0x2fdc50b87510862 0x175c2ec87dd0c2e) (w 0xca400f863e8197 0x1a7403480331876 0xa5412b89d91142 0xa1c144828b051e))))) (q (q (q (q (w 0x1d5c07080d10196 0x1aec0ba81a90e9e 0x1d64519852f0ea6 0x1d74519893b0352) (w 0x31c5bc8c510ada 0x1c6a00fc3550352 0x2a64019cb7d0ade 0x2ff407089b716e6)) (q (w 0x1eb200fc01f0786 0x1ed2063c7a90ada 0x1a92065c79d0ade 0xca1aac6af0ade) (w 0xf0e07082db05b2 0xf763f587cf1859 0x131a1fcccb70e7d 0x229c254853b084a))) (q (q (w 0x162414486770b86 0x10fe0ba87eb0b8a 0x11361fc80d10275 0x9c458685d51709) (w 0x82c124801f0516 0xbfc070823b047e 0x15b4368427181c2 0x2dd405e825e88a7)) (q (w 0x2f41a080e0817b 0x38417f8ab303ba 0xc0407040bd84e2 0x229205ec0bd03bb) (w 0x97e13082630562 0x9863da856d0f61 0x2f605e827304bd 0x97e3aa856f0ec1)))) (q (q (q (w 0x9c6070823f1605 0x16243f5886514ed 0xaa42f285e3103a 0x9ce0ba80e104aa) (w 0xb0c1fc801f0046 0x32c13883c304be 0x97c068862e8563 0x59c05e80230e2e)) (q (w 0x17142c481750276 0x82c0f880cb0fd6 0x384158829d05fa 0x18821a0c3f9003e) (w 0x38426a80330476 0xca158c3410562 0xd041588271115a 0x15bc370427181c2))) (q (q (w 0x23f439d42b18dd6 0x7b436b873d118a 0x28bc3a58a470a5e 0x28cc14f831d04e6) (w 0xb0c138850d003e 0x1d42139c27501c2 0x132465883b30c7a 0x1d6c6118b4d0a52)) (q (w 0x2a2c0ef81ed1466 0x9d4139829f0a5e 0x384181827101c2 0x9ce39789ea83db) (w 0xd062e285890d11 0x40408287cb1961 0x194036812b16d2 0x2d8c0ba834103fa))))))) (q (q (q (q (q (q (w 0xb6c14f8a4b1706 0x7b4181828b05b2 0x7b6070801f04e2 0xb6c16c8b731709) (w 0x1ad4070434181c2 0x9ce13987fe88cb 0xb8c29684d51709 0x2e8c37184f50766)) (q (w 0x1e0c03688c51196 0x181c331846504e6 0x9543c882a90bca 0x1d643a187af0a5e) (w 0x38451987b50d4e 0x7b41a082c3003e 0x48c5b441ed84e2 0x2d9451982730606))) (q (q (w 0xf941a4827101c2 0x48e13881ed08ca 0x7740918b7301c1 0x7b61ea83ac8247) (w 0x225c03287830696 0x31b43718a6b118a 0x1d6417f82c305c2 0x2e1414e87b50f5e)) (q (w 0x82c297823b047e 0x384138801f0246 0x14bc4458ac504e7 0x8ec11f8b85053a) (w 0x1196070812304e2 0x1cec1a5806503d9 0x39c462889714d6 0xb6417087350dae)))) (q (q (q (w 0xa7444582ff0586 0x1d14586874b0a5e 0x48c105846502ea 0x7b60708271003e) (w 0xd4c18d863b0e75 0x139c263873d0696 0x1d143a18ac10a5e 0x2b143ad44659466)) (q (w 0x3845b28b05063a 0x2da45a38702863b 0x119e07087231532 0x154c22286d313d5) (w 0x38414e82ff04f2 0x2a2c2aa8604892b 0x18ec23384950e36 0x131c264834b0636))) (q (q (w 0x12a41ee84e709c6 0x19dc2e188cd1466 0xbfa1eec1f70b8a 0x14bc3c882730682) (w 0xc741ee8b85053a 0x1714466867708ca 0x14340f681f70b86 0x9c4105823b047e)) (q (w 0x48e00f80e10246 0x112a0f6c64f09c9 0x42c095427187e6 0x1eec2b687b684e7) (w 0x2acc4998cd0863b 0xd0607082db05b2 0x2bd41eec56d0f29 0x8a232c31d06a6))))) (q (q (q (q (w 0x34422944678a66 0x10fa229c3a505d2 0x2acc17f443f84aa 0xd0607082390682) (w 0x8e45598a4519a1 0x152224ac0e11882 0x65c251855308fe 0x125e0708303032f)) (q (w 0x1b42e480f508c9 0x127c39583f10792 0x82c56c83b3092e 0x7c0f889b30606) (w 0x48c5d4809317fa 0x11e409044a181c2 0x268c03685c908ca 0x82c0f38bbf068a))) (q (q (w 0xb8c56c83010766 0x7c07084a11566 0x2ff2090c12317fa 0x982171c12306c6) (w 0x31c1d280231352 0xd8e0918777063a 0xa2c049821b14de 0x2ba40fc44a18246)) (q (w 0x2a0c18d8065085a 0x161c22983d10752 0x10c4222849f11ea 0x48c5fe801f03e2) (w 0x179c2cf803487a3 0x1e64156885d06a2 0x1c643bd87610cbe 0x15b41b1875c806b)))) (q (q (q (w 0x1a3a1b1c1230516 0x179c03489270bf2 0x21741a883590876 0x1e6401a82ad14d6) (w 0xd8c38c87610cbe 0x7c55f840308a6 0xa2c5ae831d018e 0xb0c42d8463039e)) (q (w 0xb8c16d84a107a2 0x24c09080e11566 0x98201ac12317fa 0x20544d1806d15e2) (w 0x129c1d9803500d3 0xe9416d84a107a2 0x384090809317fa 0xd617181231566))) (q (q (w 0x82c17180690749 0xecc07080350602 0x1a60918bfd094e 0x1e64229861d0045) (w 0x1a41b187610cbe 0xa2c04983a507a2 0x48c09082e308c6 0x38401a83010416)) (q (w 0x38401a8b190572 0xfd44d14035817a 0xd4181820b1862 0x48c21880e10126) (w 0x127c47a895100d3 0xdd205ec12317fa 0x208c25383e907b6 0xbfc1728bfd017a)))))) (q (q (q (q (q (w 0x26cc0b284810242 0x24c0f88123006a 0x4141e440bd81c2 0xc542418a1d068a) (w 0xb945fe80bd0626 0x594240812105fe 0x7c409180351366 0x1a201ac0e10126)) (q (w 0xd425184a50e56 0x1d4a01ac12317fa 0x8c130843f198e 0x119418e83a5003e) (w 0x2cbc22989a30246 0x118c22288f50b0e 0xd041058bfd17ce 0x2acc01a83890606))) (q (q (w 0x2acc0d5812301c2 0x2ff401a838917ce 0x1fd413940698246 0x1d7444b8794817b) (w 0x17240f685110f7e 0x268c23280bd00ca 0xecc1f083d70b0e 0x30dc0f5803b0042)) (q (w 0x7c0348b9b0472 0x2d740708be7063a 0x2ff401a8389121e 0xd41c48c410246) (w 0x1d8200fc12301c2 0x1e62010c75d0ada 0x1604136403587ba 0x5cc07580e90342)))) (q (q (q (w 0xa2415582a914e2 0x176c2c788a70586 0x18440a8830b05fe 0x285c246828b0c32) (w 0xee12a80e10b1a 0x12541708497048d 0xc0c24080e716ba 0x982034c0e105fe)) (q (w 0xb0c034884f02ea 0x9540f880e105fe 0x1a61d2803b0862 0xd2c0cf8bdb0601) (w 0x22dc4fb82af0586 0xf22075c25501c2 0x39c5ae8973197e 0x17e440380eb01c6))) (q (q (w 0x2acc14285d90ba6 0xec21880690516 0x7c0f880e104aa 0xe0201dc453074a) (w 0xec01140698782 0x1f24592403b806a 0x153c43440eb8646 0x132407589a31766)) (q (w 0x3ae1d281f101c2 0x6f420c8ab30aa5 0x128c2538375068a 0x154c4a384a28243) (w 0x176c143828b05fe 0x268c191842f0c32 0x38400f80eb0242 0xfd2075c3a502ea))))) (q (q (q (q (w 0xa2c181820b0682 0x18644d185db050e 0x110c2228a1712aa 0x9840ba80eb0862) (w 0xfcc22983a50926 0xd4070801f0046 0x185201dc03b0042 0xe24216806d12ba)) (q (w 0x2f9c21883b30646 0x3ae25184a507e2 0x169400882cf0185 0x85407185f70042) (w 0x40c07f81050c16 0x1c443bb87bf0792 0x1b45aa87c515e2 0xe241d983451346))) (q (q (w 0x2d742228b61143a 0x11e42c3847708ea 0x98422980eb08c6 0x7c401d83a5018e) (w 0x2ef40058a408023 0x6ac4ab829d0a0e 0x1c8c5b987ff1046 0x2712005c4b101c2)) (q (w 0x2e4f5800b0a9a 0x7a008c01f0022 0x2e008885b0016 0x4607082d905f9) (w 0x1e3201dc2430725 0xbfa061c7990ade 0x3ae070829d04f2 0x486070823b137d)))) (q (q (q (w 0x2c13c8b730065 0xa74019412381c2 0xca0b2c0e1053e 0x59417e823f01d6) (w 0x38400f854b0242 0x152c09081230016 0x23bc29240eb803e 0x48e28289db125a)) (q (w 0x105c470824904b5 0x67c1e18319089a 0x2cd4019820b067e 0x248c29385250a7a) (w 0xfe4065817503e2 0x59425881230aa6 0x7c00580e101d6 0x6f42908302837b))) (q (q (w 0x6f600580e102ca 0x30c1f989ab142d 0x28245d488710696 0xcc4018caf0676) (w 0x272c105823f06aa 0x4ec06881bd0a56 0x10c425880230246 0x594065801f0aa6)) (q (w 0x2c07083f901d6 0xc6c1c580c281d7 0x131407180e7195e 0xb0c3ee884f164a) (w 0x147c14482fd0bae 0x38412f8b3504aa 0xfe40ba801f03e2 0x113a091c4c90016))))))))) (q (q (q (q (q (q (q (q (w 0x214c07180c310e2 0x9242e182bb1242 0x67c1a588e103ee 0x82c28f853d09d6) (w 0xac409183c30022 0x12c4011844d1752 0x3ac26984d50066 0x7c0b280cb02ea)) (q (w 0x4600580e107f2 0x7c17e81df1255 0x12c407080110476 0x7c2a781208067) (w 0x2ff2008c0330022 0x285a005c0110016 0xc0c07040118862 0xc046678c22803f))) (q (q (w 0x30e0d584a28067 0x8cc1c48c3100d1 0x3840058675046a 0x167404c8aaa80d3) (w 0x11b430583090e32 0x4c433c839d1216 0x12942c584ee8197 0xd2c0708bfd08c6)) (q (w 0x3ac42a802281d7 0x112407380cb08ca 0xe940688431018e 0xe1405d8458818f) (w 0x161c07f84a50252 0x2a403480c7006a 0x1940478a931346 0x99411983890416)))) (q (q (q (w 0xb640108a4516ba 0x30c22288ff05fe 0x8bc1148cd11566 0x2c33a823517fa) (w 0x63c096402181c2 0x19d411a885b0042 0x19d2010c0e10016 0x84070800b18a6)) (q (w 0xc0c11780c28043 0x2c33a81df1566 0x2c645fe802101c2 0x332a01ac02101c2) (w 0x84181830103be 0x2c33a80e1046a 0x20a201ac03500d3 0x30e07082e105b2))) (q (q (w 0x7c55981df03b9 0x20fa00fc02100d2 0x23c431a80698206 0x2d9c0ff82ff0186) (w 0x8a45598021045e 0x8d401a8bfd11fe 0x3840058675003e 0xd416c8b18806b)) (q (w 0x7c117822916ce 0x38400586750042 0x240408d8b648017 0xb6438d8b51183a) (w 0x8a4117820b0586 0x14c400401f8016 0xecc5b484a5011e 0x24045b2866b173a))))) (q (q (q (q (w 0x1c6c5a88c1d1706 0x8cc00f82ff053a 0x7e105822f0452 0x2b0a010c2fb04f5) (w 0x264a01ac73b1622 0x8415a8a9905f6 0x3406b402185f6 0x4a4095823d00f2)) (q (w 0x30e08280538792 0x2fe2029c2db00a5 0x1e0437e877d007e 0x28fc3f583290642) (w 0x10ac430800b0de6 0x1a3430b881d085a 0x31e005820b0fe2 0x31a065c3c116a9))) (q (q (w 0x27c401140c781a2 0x31c3a5873d08da 0x2a8c33a8abf0862 0xb6c061805301c6) (w 0x8400f8a9905fe 0x328a00fc00b021a 0x2bcc04f823d000e 0xbfc16d801f12b6)) (q (w 0x15aa00fca990042 0xa242ed80218016 0x30e03e812e80a7 0x1784489867d0a61) (w 0x1af2063c00b0c9a 0x2c65440e181e2 0x43600587f081d7 0x2d208dc00b12c5)))) (q (q (q (w 0xe7205ac1e703ca 0xa340e84121934e 0x4aa091c18904aa 0x4ee180820b0fee) (w 0x59600580cd1289 0x7bc12a81f50c45 0x1b45b541898016 0x3340c4418f995a)) (q (w 0x194095812d01c6 0x6ae5d48c468313 0x12720dec00b05f1 0x2c24c41cf8016) (w 0x776005851883a3 0x145a0f6c00b0acd 0x2c24d41f58016 0x856005856483ef))) (q (q (w 0x146a11dc00b05e9 0x2c307423f8016 0x97e005891084b7 0x1932130c00b1289) (w 0x2c34542658016 0x9ce005893484db 0x1c3a13dc00b0d19 0x2c4c5429d8016)) (q (w 0xac600589ec855f 0x1f6215ac00b144d 0x2c3ef42e18016 0xb9600586ec85c7) (w 0x17ba17ac00b0fad 0x2c04b42f98016 0xbee00588d6812f 0x2f7a17ec00b0d09)))))) (q (q (q (q (q (w 0x2c53a430b8016 0xc8600586f2863b 0x2e4a19fc00b0845 0x2c5e043418016) (w 0xd56005881286a3 0x21e21acc00b1319 0x2c2e343638016 0xe0600589f086eb)) (q (w 0xbca1c2c00b0c05 0x2c41842f38016 0x7be00581ee8713 0x187a1c5c00b147d) (w 0x2c45e43938016 0xf0e00589cc874b 0x2db21e8c00b17c9 0x2c59043d78016))) (q (q (w 0xfc60058be287bb 0x2dda1fac00b0a71 0x2c3f643f98016 0x10fe00587da8847) (w 0x26520c0c00b0301 0x2c100444d8016 0x113e0058aa08403 0xe5a229c00b17ad)) (q (w 0x2c05143978016 0x116600587d08147 0x3282232c00b0fa9 0x2c26f44818016) (w 0xcd600583348907 0x173a033c00b00cd 0x2c540448d8016 0x43e005810e892b)))) (q (q (q (w 0x662035c00b00d5 0x33043b3400b8016 0x1dac64287648333 0xce11a8032892f) (w 0x297224cc163110d 0x99433e449b96e2 0x11b42f4810c893b 0x12861498180893f)) (q (w 0x11b416780970559 0xecc0fb409781ce 0x131614986ba855b 0x2e9a263c25504c1) (w 0x1e14269c27b0952 0xb8c3ac44d98f06 0x30b439a44df8eb6 0x1fca277c75b0eb2))) (q (q (w 0x1cda281c73704aa 0x14163b5876d185a 0x1d743aa80c50ea1 0x1d1c14984c68a23) (w 0x802289c76f0d9a 0x39c1c0451784aa 0x4d449b874a8a33 0x1cfc21886d70d72)) (q (w 0x147e09a89368a37 0xbf2290c0c50e8d 0x2af435c45258586 0x14b639987368a4f) (w 0x185c50b87e50e79 0x1ae2298c431021a 0x10c4298873f0a3e 0x19d2298c74b0dae))))) (q (q (q (q (w 0x37c34385338112 0x15cc02580e301fe 0x11dc478812d0252 0xe02025c0210b1e) (w 0x1cf423680df92ca 0x33428d88ff0096 0x12e3a586d70a62 0x9de18c838f04ed)) (q (w 0x105c2bd8ab5149d 0x4ac0948277062e 0x3d423c8849094a 0x12404e806084ef) (w 0x47408f812703d6 0x269445a873a8093 0x124071826b13ee 0x10ac00d80cd019e))) (q (q (w 0xfcc30b85f90852 0xc5c2018417021a 0x1ae421886f10e82 0x12c25282770e7a) (w 0x126309826c8037 0xac43a14061942e 0x6c1a2873b013b 0x12c13b873d094a)) (q (w 0x6e0258bd30862 0x1cdc6208a470601 0x1cb439f40cf8282 0x4d45f3873e823b) (w 0x1b5c29386d70d72 0x47608e86d6823f 0x474411801b0045 0x1cf428c8022824f)))) (q (q (q (w 0xf8452585870e6a 0x47c2318a1d15be 0x1b5c1808127023a 0x11d41f080a483d7) (w 0xc05e40a58b0e 0xf8404f8ca30b0e 0x7ac5888a1d1532 0x149c08e811f024e)) (q (w 0x27e36b852d0dae 0x2b7c523411d921e 0x1a6c09e87370602 0x49e04f86b9023f) (w 0x1c7401a83f90e85 0x2d45298a2f045e 0x2b64221872b144a 0x49c5868747088a))) (q (q (w 0x47434d813d0e6e 0x65a01ac6b9013e 0x30ac29e40b5832a 0xd405a8a2f03d2) (w 0x2e74529411d813e 0x82c3a5811d0e8a 0x28bc0f381e5177e 0x27c5da869b016a)) (q (w 0x2fac3a340b5806a 0xd404f84a3016a 0x27c5da811e816b 0xd601a80b50d72) (w 0x1cdc34d8b11019d 0xd439f8141027e 0x27a01ac6b9013e 0x1cdc01ac0351752))))))) (q (q (q (q (q (q (w 0x2d639f86b90282 0x1cdc09e890f0d35 0x2d435c809f006a 0x27e09b871c806b) (w 0x1c7405ac06d07f1 0x4dc52987470e86 0x6c251847f17d6 0x33e487869b0046)) (q (w 0x47656c872b197d 0xe5a08fc06d0641 0x38c1a841278526 0x65662f879c827b) (w 0x19bc3228c190a89 0xa3414885af0b0a 0x7961098be0832f 0x79e0b181b50051))) (q (q (w 0x1b220f4c1810e99 0x1743b241eb8526 0x1d8c6058a9680bb 0xa1400c828284d7) (w 0x9de5e587548033 0x1d9a142c1411125 0xa1607082851662 0x217a1a2c13916fd)) (q (w 0x2fc343438f8b52 0xd841e7802b01f2 0xae025831308fa 0x2de42ac817b15d9) (w 0x28241a5830b09c2 0x9cc2318669119a 0x1d0c560825f04da 0x1cfc0258431006a)))) (q (q (q (w 0xac19d87450036 0x3e61d982e08057 0x10c401a87470056 0x3e2015c01b0e7e) (w 0x6c39f8431006a 0x13840d6835a81f3 0x1cd43a18ac109a6 0x12c18c840f15da)) (q (w 0xcec3a284f70892 0x17f413988cd08c6 0xdf423783c7107a 0x10c401a82e104be) (w 0x1d0400d873f072a 0x260c270417b8e72 0x1d143a18ac109a6 0x20f43a385fd09ee))) (q (q (w 0x1d0418a832f07a6 0xc2e3a2873b0e72 0x1d0c560808f0a11 0x5ec3a3802b0e3a) (w 0x3e439d833b0616 0x9b433b82e106fa 0x97c2378273119a 0x6c39f862d0e7a)) (q (w 0x1fa2015c0350862 0x18b439e802b0c1a 0xd412f84630096 0x184c00d873f0862) (w 0x1034172402b84da 0xac3a540f987de 0xc4c00d84468057 0x203a00dc02b062e))))) (q (q (q (q (w 0xae04180891522 0xd439d85210e7d 0x1d540688b5e82f7 0x404531430b8e7e) (w 0xcbe57b877e8627 0xbda1cbc86f0d49 0xf1e30b862903a2 0xa4c1f989a10ecd)) (q (w 0x26bc08643cf97e6 0x3fc08186f687a7 0x218c479877287c3 0x100e236884a87df) (w 0xd441c0855d07e9 0x23921fac25507e6 0x200433a440d893a 0x10a627b84d2881f))) (q (q (w 0x1d32215c47915d9 0x1d32221c75d1376 0xff21f7c3ef10c6 0x10021b0c31706c2) (w 0x4aa1fec0bb06ce 0x22c1fe837308aa 0x2ec06b857b06c2 0xdce017890886c3)) (q (w 0x18ac37b81a906e9 0x19409284f30582 0x5540ac8a610762 0x19d405d85eb0d0e) (w 0x4961b083730bbe 0xff61b083731281 0xd841fe88e90249 0x63c52d412586e6)))) (q (q (q (w 0x27a20c7c31d0042 0xc7218bc31706ca 0x8d433a81a911ce 0xd863aa879f0416) (w 0x11621b2c8e70ce9 0xbea1b9c2c301c6 0x8c12a8a7712b2 0x162433a879f06ca)) (q (w 0x54a1b2c73f04da 0x28435a83031536 0xd94581802882a7 0x5f21fec75506c2) (w 0x7340018b011606 0xd843aa836507fa 0x2b6c5b8417d83c2 0x1f44cb880f03c3))) (q (q (w 0x182403280830112 0xd863bf879f021a 0x73610288c30399 0x23240b58665050d) (w 0x81639f826d0b12 0x119445a802f162d 0x414552878d10e2 0x38c15080f30202)) (q (w 0x1e84047836086cb 0x8161b2817d040a 0x20040be83610f41 0x7844cb4361840a) (w 0xcc08687a10c12 0x22403e880f06c2 0x1dfc3cf80650106 0x81409582051002)))))) (q (q (q (q (q (w 0x7861a588f68107 0x4b2019c03302f9 0x9e451e8553105e 0x2df41d984c9011e) (w 0x8a433581f513c6 0xbfc105822f0466 0x3024132865d0606 0xa2c3d280330f42)) (q (w 0xe7a019c79f0106 0x9fc1c240838242 0x7d606886be8243 0xb2c4fc812313f5) (w 0xc2418283d2840b 0x74c2da41f583ea 0x7d60fa8738845f 0x1ea13cc2df160d))) (q (q (w 0x1e4097407b8456 0x2a7c516850a8457 0x2d9a04dc1c10136 0x58c0dc42df83be) (w 0xb842358c9682c7 0x1bc21341b984be 0xeaa182c1f500e2 0x199c30d43098766)) (q (w 0x246422083a108a2 0x3054384436183ea 0xe5a1b2c14b02a2 0xe7e1eb83dd077e) (w 0x25c20e7c439039d 0x8c429543a183ea 0x203453986cc8463 0xf5e07f88a48757)))) (q (q (q (w 0xff61718281085d 0x2142200c3d71135 0x4ec3b744418176 0x9ec40e87bf14ce) (w 0x237c3db82fb0586 0x95433a80ff0882 0x8c33a8c330e8e 0x1d7407f844111be)) (q (w 0x16dc0b580528277 0x2441c808f019a 0x4ec07f844111be 0x1d1c011875d04aa) (w 0x4ec00484008277 0x3fc22088df127e 0x3fc1eb82ba8277 0xecc10580a68803))) (q (q (w 0x4ac032839d03f2 0x7c43c383c90072 0x147a01cc899033e 0x11d43df87a11236) (w 0x43430480390d9a 0x18c373827b103a 0x1dbc16c82dd183a 0x77c3a386cd0942)) (q (w 0x21dc44c88f90696 0x100416180091456 0x29201cc0ff0276 0x21dc3d086ab11f2) (w 0x30743738c4b0262 0x1b3416c82db05ba 0x1e8421586e680c7 0x18c3b78c390266))))) (q (q (q (q (w 0x100407f80390d9a 0xe41b886748073 0xe607f813b0012 0x1b343d0891b0929) (w 0x3fc44e803880c7 0xb0c154403987ae 0xc5c1fd8318814b 0x1d2053c47b08b6)) (q (w 0x144c14582ff18e2 0x3fc09480cd04c2 0xe43ae874704aa 0xe7c3d043178046) (w 0x26402b43198f0e 0xecc64f405783ea 0xc0c105831900ae 0x144c1458295051e))) (q (q (w 0x33403286ab04c2 0x2a4094812b0a6a 0x1e1c07f87a90e22 0x1b3413285990276) (w 0xe43ae874704aa 0x15e18b86e70046 0x15c09885350d55 0x1b3407f83170dce)) (q (w 0x33462c828880af 0x9b42c480ff0252 0xe43ae874704aa 0xe602b86750046) (w 0xa1c1a684330231 0x316452b8b250716 0x18243c387a90f62 0x162413d87dd021a)))) (q (q (q (w 0x15e0fa874704da 0x26608686090105 0x316414482550045 0x24fc33a413b81a2) (w 0x842ed86cd0276 0x15c3d0413b8e8e 0x19433a890f05d2 0x3bc09d812b0a6a)) (q (w 0x10b202bc0390f2a 0xa3e0868617101a 0xa3c21a897d0131 0x1aac031812b00ca) (w 0x1c4405482e900ae 0xe43ca86cd0f52 0x15e077813b0f0e 0x10d425383b30131))) (q (q (w 0x2f4032828f0862 0x1c44054800905d2 0x1e1c15086cd0f52 0xe43ca80570276) (w 0x1e8448d81b880c7 0x1b9c03187a11896 0x15e01c813b00ae 0xba4031c0610045)) (q (w 0x26601c87951236 0xaec16184a10e8d 0x15c3ae80fd0d9a 0x137400e81fc8277) (w 0xdec2fd85cd0b06 0x2c6415e401d83ea 0x19d400e81ed0586 0x208c1d98a210106)))))))) (q (q (q (q (q (q (w 0x3941e9844b094e 0xfcc21884350876 0x17e40118a170806 0x19f42e586090c2e) (w 0x11b41328021021a 0x2a8c03280cd0f7e 0x4ec3b7812b0252 0x1e543d487110152)) (q (w 0x1d7407e86cd0072 0x2b1c373809900ae 0x1d7407e8009000a 0x2b7c60e401d80ae) (w 0x1fc61b801f0d6a 0x4c4095876f0d56 0x3f4366801d0266 0x1b9c04c80570eba))) (q (q (w 0x287c0418786803b 0x10d425384a30766 0x1c4405480610862 0x33436687950f52) (w 0x182447d8a3b00ca 0x1d7404c801d021a 0x76011803900ae 0x200fc1f51141)) (q (w 0x7d42c0400183ea 0x15e0fa85828073 0x17ea04cc1f50621 0x7d421340e583ea) (w 0x4ee0fa857c8267 0x19c20dcc1f513a1 0x7d40bb428f83ea 0xa560fa865682ef)))) (q (q (q (w 0xc7a150c1f5173d 0x7d428042e983ea 0xc5e0fa8c268623 0x10f218cc1f506a9) (w 0x7d4179431f83ea 0xd360fa8cb285e7 0x113a0e1c1f50385 0x7d419a435583ea)) (q (w 0x19e0fa8066866b 0x123208cc1f50231 0x7d4087437183ea 0x1ae0fa806a821f) (w 0x4620fac2650bd9 0x2fac4f54119896a 0x2d6415281f886f7 0x1d341a8873687af))) (q (q (w 0x109e1d982f48803 0x315a215c4990e0d 0x321c0ac8c871756 0x16dc33a40bf817e) (w 0x85c03681f8885b 0x2c6c3ee827a887b 0xefc61f82e08883 0x6e44e7834c888f)) (q (w 0x190a0dcc0d3083e 0x63427c84cf0132 0x80a04cc23f03ba 0xd5c50a420390f6) (w 0xaa402182aa883f 0x1f7433481968087 0x9b41c284a9058e 0x1edc43982fd04f6))))) (q (q (q (q (w 0x1b22155c7110f52 0x15fa09fc6a7027e 0xd9c05f444f8266 0x208453240bf975e) (w 0x115603584d288a3 0xbf2232c4331231 0x432087c2d3021e 0x2b72235c32318d2)) (q (w 0x38c154812b0586 0x11be0cf81ef04aa 0x24e223ac5610e8d 0x2b5c1348337866e) (w 0x17b43138b59037a 0x29dc06c828888f7 0x295433a40d984aa 0xd442a1826088fb))) (q (q (w 0x239c029447f84aa 0x12360b5828880a7 0x32d2150c2a102b5 0x4c436d4495979e) (w 0xd42098c4210d3e 0x14a41a1449987de 0x742fb449d8416 0xd4417684c6899f)) (q (w 0x3962c280e4898f 0x5da11bc2370ce9 0x17b418e83d7007a 0xf601085cb04ca) (w 0x207a1ebcaaf0dc9 0x9f415444dd971a 0xc142bf8a230342 0xa4414682ed05e6)))) (q (q (q (w 0x1eba13ec5cb05e2 0x28043c282f38716 0x3442498afb01de 0x1e4a077c6cb0e8a) (w 0x34407784dd00c6 0x1b2c2498afb0e8a 0xb82031c3d710d6 0x2be403183c30532)) (q (w 0x1e143a286cb01a2 0x1d1406887af0716 0x245a077caf90d96 0x1d44e1429997da) (w 0x135437288770712 0x1eec509851f184a 0x1aa431583cb0f6e 0x1b5402780650116))) (q (q (w 0xc6c1f583a9075e 0xecc2318a731342 0xb8412f86170b96 0x1d14031810d0042) (w 0x2bec07786750d96 0x344179404f8926 0x1b2c3a2849315f6 0xb8a027c04f0f0a)) (q (w 0x19d200bc015002e 0xc8c6214075836a 0x6d616584a081df 0x5d45fb84670511) (w 0x1cec04e873c85e7 0xe261638b58813b 0x253a04dc09b0ce9 0x344309806180c2)))))) (q (q (q (q (q (w 0x58a04ec09d04da 0x2b4433a41638452 0x48e1758122875f 0x9e209ec2c30279) (w 0x10dc18340f781ee 0xc8c57283bd0866 0x1d443ab85110f8e 0x79a13cc75d0eb2)) (q (w 0x3143d841e7845a 0x11d45fd422d8f06 0x812183c273114e 0x9cc40382650bda) (w 0x5340a581fc840b 0xf5e2ee83d28787 0x18ca00cc5b30031 0x25b2233c4ad00ae))) (q (q (w 0x11ec11f44759956 0x11c40fb447b877a 0xc7c1aa43b5876a 0xa5e1da82970b0a) (w 0x11ea238c0390b7d 0xe262f683890cba 0x24c21a6c34d06a9 0xaa223dc4b5096e)) (q (w 0xa9c14444b5834a 0x111e22386ae854f 0x13760d284fd09c5 0xa8c27189c70725) (w 0x161432c86730a8a 0x9b433482c5058e 0x6940ec84e28547 0x62c0c18440834b)))) (q (q (q (w 0x12a40c083850546 0x36e06d86bc83b3 0x2fa19fc33f0d5d 0x2c5b440bf8766) (w 0x6f2270cb650e06 0x31943b041bd8442 0x28443a842218ea6 0x6f614881bc89e7)) (q (w 0x13e63d382050f75 0x1c6227eca670f69 0x5340a8870d1762 0x1efc0da86cc8a03) (w 0x128c5b085868a13 0x1e1404b86dc8a27 0x146e01986748a33 0x20dc42988070a31))) (q (q (w 0x23642c385688a33 0x144c50c8be68a3f 0x129442483e88a27 0x18e031879e8a43) (w 0x1d2a293c8e50ec1 0x1d143a38b791762 0x13c3cf452d9582 0x82c4cf8286809f)) (q (w 0x28da298cc5f02ea 0x119a29cc3b11472 0xa9c1ba415182a2 0x20410e42a782ea) (w 0xb3417d421d87b2 0x10a422a424f849e 0xb34194801e859b 0x137c2668257049a))))) (q (q (q (q (w 0x1d5c0ba84ef0512 0x1d6c39a87590dea 0x93613686770b12 0x1d4212bc84d0ce9) (w 0xb363ac875310be 0xf3419d40498092 0x14643c5432991b2 0xe9c504433b8efa)) (q (w 0x1ffc25284751506 0x4ec2cb43a787aa 0x8cc0e6407380e6 0xbc63941cd8102) (w 0x330c01b88c107b2 0xde643867f00fe 0x11f435a81910a15 0x2041198207135a))) (q (q (w 0x1dc085423383e2 0x8f411c8a8b148a 0x5d4143828b0606 0x19fc05b80cd0eb2) (w 0x176c11986751402 0x8a01bc0370042 0x334501803708fe 0xecc36a40378cfe)) (q (w 0xf840178c5d07e2 0x145c01140778eaa 0x73433a804f00ee 0x280c500867f190e) (w 0x9d40db4077806e 0x2040e68b991536 0x149a040c67508fa 0x1d745458a45155a)))) (q (w 0x90c11e82390586 0x1d620dbc30305fe 0x6dc145828702ea 0x19f401085db0ea6) (w 0x334040804f04ca 0x1cd8cfe 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805962143481282566),(3,98967590600839),(5,481935193277063238),(6,98967590600851),(7,657604719695413264),(8,1540350377290588182),(11,517972787932028935),(12,421967084667289578646179748031015021772834),(13,14563565622),(14,16107331696),(15,264949393471234821048244518918),(16,432),(17,114),(18,8597119600882409939086),(20,96768768688296),(21,8265006132367400755233),(25,1053965471060451424),(26,442401),(27,8670902065881710469175),(28,1823976541990764550),(29,132506252222609),(30,1148624501472269723853804686489857121245683730),(33,1414163272303001611),(36,8043708259922902204438),(37,119307481538614),(39,128657894416490),(41,8264573720826032283670),(43,1841990940500246534),(44,1080993118353195178),(46,8043645193032022056987),(47,5756032738067560767504),(48,12618554844393515974678),(49,128657893703713),(51,123314123386406114666217497),(52,14698274955),(53,168799163856272483143475468774585410043938),(57,23575307942155871548686342),(58,102815948431406),(59,554663333926295607610272309280),(61,6457139642003507781767),(64,8634008577734291365934),(65,6774572423133676807221961864396814),(67,113812004266123),(75,940939013525403961419945697309),(76,61146779983341342497531743780565622832),(77,1058448727105191982),(78,981897976182669337),(79,442414),(80,132504104575133),(81,292759817054060569),(82,1414234190802993194),(83,8670956112923583529107),(90,508963388043681809),(94,981886983818297482),(95,1058466873409658961),(97,96217603424401),(98,508960090113040416),(99,37783175028475312430604314),(100,869294244422115472),(101,4169428074854378496017),(103,15100780598),(108,93695994037013331371630617),(109,864740061018005527),(111,82471090356315),(112,123158187483160),(114,247613398103517349159771635746),(117,11806425149670160793647),(119,123151275647047),(120,123149664657432),(123,102816485187731),(124,63228496027733),(125,132506252345520),(131,8634062628076712738963),(132,120409073770635),(134,428),(135,309515236545796537423426199578),(136,113809789468807),(137,119859250954255),(138,129205166882955),(139,106114684674220),(140,4132543599405718667321),(141,62129386946608),(142,15101190301),(143,3800385093794521276433),(144,2398324453952643661847),(145,52174531574135881825906638357912756270),(146,14161666199),(147,797172871863730201),(152,864776900026048537),(153,1751918947952836614),(155,1433654),(156,85771571437601),(157,1769933346462318598),(158,851265549442179127),(159,79171683098657),(163,563009333223759931),(168,4206335084793312657414),(169,72846414577304898322686109),(170,94018043199622),(171,98416089710726),(172,124804368777350),(173,14905419600110310195234),(174,92918531571846),(175,95117554827398),(176,99515601338502),(177,129205569708205),(178,83016886444082),(180,194621209362531),(187,255045873156951779398740230154),(189,1080987069696376886),(190,8892384608999064420448),(191,129207784128651),(192,35738154893344),(194,1612345298024603689),(196,517946396431998991),(199,927820691297132586),(201,128104917229738),(202,747783487522303715050210590767),(203,33801217365466830882112354177482867187114928603170),(204,72543814183016161840848928),(205,129207314800787),(206,869297543829471378),(210,13355924648405873598509),(213,7600927852608730284065),(215,247605539200129040543652315146),(216,262473513392659557448776220682),(217,10994736881380184383498),(218,4611978784842451255321),(219,7707870304862768425406441139691578),(220,55497297305169081291326929475465396247),(222,11806425149669825126432),(223,842269349062525062),(225,14315123814493300858897),(226,648580473110798360),(227,102266259734699),(228,1053962721006289067),(229,1053937981860438154),(230,4746638510286185719907609779585079),(231,1585320400517333017),(232,1585320401323098144),(235,15772016779),(236,4036603680097959908329919437802384859991392288),(237,1414190210337841178),(238,1657386792527724592),(240,114363102257227),(241,896306371617738378730550288463),(242,3991985854153201052113576856492454261295464482),(243,132503701938349),(244,7084387426824400338976),(245,56079455559735),(246,1711436585126035516),(247,517946396431958042),(250,321),(251,1585320401323032608),(256,481917599077490714),(257,8855495625549576224934),(258,2535585958705718301825463312826400),(260,1058459724771876928),(263,1058448728514551943),(264,96718677764131256539545629),(266,1711436585662906428),(270,1085481321462358161),(272,8043618138999738548256),(275,2271877479334687806636249575604240),(277,84672462856327),(278,8855364952985426395168),(279,2150183024433192946639856491315210),(280,1085495067505189033),(283,132503030603822),(285,1441187618913452064),(287,1657386792259289136),(290,4612194960923368357905),(294,70729023154227310120787990),(295,4612203991212367454255),(296,94018781536390),(299,1085473625686343726),(301,3579064711052024610838),(303,53332488683552),(304,30790016974870),(305,12081062034),(306,413),(309,70730204155719030103605295),(310,420),(311,6369444173129812637842476311650351),(312,1558308699163549770),(313,416),(315,1008908580776525857),(316,479173072761838341074668309702906768474144),(317,424),(318,4828538746751685027472768763911684393686802450),(322,123158188490785),(327,4317051569790144544820),(330,33853944816845430664527916),(331,3925101312742167678799194081404364583195639833),(332,170158797759894530105953503904390208618523),(333,247607352773352924822072737816),(334,481935743771099215),(336,2535548817784198423388617124937762),(337,4036603680097959908329012669650698692985159714),(339,767553956373754371656273543182),(341,39881586242154793436902133908132724768),(342,1585381974309830688),(343,940939013525403965817992208413),(344,517970588104065103),(346,11806208973589042167833),(347,7121285483450149871763),(358,103371201285310717339582486),(363,8855446074958491549792),(367,103915929821352),(368,53332220182560),(369,517972787932479526),(370,63779392733266),(372,555396320233986056471815510634630555992074),(377,886458763679755531976452726806),(378,53332488618016),(379,12618581872587074895927),(380,19647258430254539801411598),(381,481918149437308975),(382,35738154827808),(386,14351922699557398528015),(387,8855491117552640090224),(388,932353984046964811),(389,93700015999211541971271705),(392,37480722275694266527842348),(393,12550791307),(395,14942272559708702466054),(396,284382826427598206187929266003379983757773406944378909),(398,26391433527334),(399,15052993577442018426905),(400,463901001410535438),(403,12322888955985366491143),(404,129207717552335),(405,132505044328583),(407,123159127466062),(410,20771479611373917103784108114372329506),(411,31738066301526758991953954),(412,986402131404865678),(413,126039150752949566467326011),(414,15101288605),(415,356564210929475903285755199520),(416,4243233078743476396079),(417,1080969473349263407),(418,123155772473377),(419,1080993118353334442),(420,8892267496166158344337),(422,1010265462141132823406800633888),(424,517946946456313882),(426,1010265462141132823407404638240),(428,14020088505352482938909),(429,12175256455500821782538),(430,12175328513094859710491),(431,13651108587333000847410),(432,2121223766165842655979432094595885617087930002585692553222),(433,292764765259038737),(434,24025620515),(436,986402130733948992),(437,129206508961931),(439,995415378242396298),(440,477875080486610676357930336270),(441,851265548905308207),(442,463901001343385614),(444,55497419007054343473973257905663180870),(445,16175079581),(447,1630361895557537869),(448,63228093358106),(449,15200626076826045120544),(450,35737886392352),(452,68457533947777467473525530541443792928),(453,56630755057686),(455,103370241644745687009189952),(457,58830449360938),(459,123154966716432),(460,1053928081825964123),(461,1504246261309063238),(462,1504246261309063182),(463,67707446659618315336015904),(464,247613398214215838445227622410),(466,8080367511959618453526),(467,1085496168158019791),(469,12618653923585116872759),(471,1058470170803527726),(474,12987070831176561827872),(481,166029410197518),(483,129665559276849303074037792),(484,113261375864976),(487,846818694760743697756348407833),(488,1585386922112057376),(489,5503500310),(491,2332724715400046393904149307670534),(493,1053956123936522411),(494,7600761199081552543776),(496,986390583378493498),(499,72846488503903778604712080),(503,105565599793213),(506,4612203982416274448410),(508,508963388043436046),(510,846785747436581176239911788595),(511,15772434571),(512,7084387457061372788762),(513,12765709912188456771610),(517,1058448728716075162),(518,563012083009683516),(519,13892796462),(520,8634062628074497917066),(521,12618437690877605838903),(525,8117540287063797440660),(527,13355924648407215857675),(528,85771571175457),(529,96722920708922994317451296),(531,114905475416096),(532,4612203994514123972650),(533,72846414577304898322636956),(534,8633913987295756763182),(535,188021991850006),(542,11142189240628413808657),(543,508942496047562769),(544,517972787999858726),(545,72542633564303475236790304),(547,648586522572480544),(549,1558296054712647754),(550,13577312604387052888081),(551,247603725516224686323537100806),(552,7637740268269564182666),(553,3800385095994014294027),(555,11142342363015744405542),(556,481918149437284378),(558,120410080493714),(559,990912328102002771),(562,16617317566374991287677719870519263238),(565,56630151036942),(567,94907798071184792853372983),(568,1346594981489491974),(573,1657386792058101839),(574,106115221299246),(575,7120961158848318750742),(576,37783101264017565820608544),(577,3948067145969863876622),(579,106390084321065885076029457),(580,12322888965331215573009),(581,12322888965331215327246),(582,1396207697397170198),(583,12765628834750780792858),(584,837755296960430113),(586,869296994744909995),(587,896334482500707629042877595690),(588,58035302232922388087365658),(589,7342826558471187246699661327425632),(590,8707800057076181770287),(591,4612167953620597448730),(592,292766964819165209),(597,194620672491619),(598,194621209395299),(599,11806479192865622130736),(600,227),(602,11585037196439035723821),(606,1053947873639292992),(609,1085484072322039984),(610,837705268711596087),(611,34759015656392787813941270),(615,131950657454192),(616,1621357445551554600),(617,517973337956999210),(619,8892393607402762928297),(620,8634004031248475471914),(622,13356005718149585920045),(623,8633913959253377761318),(624,579421832443596266813348511814),(631,108207494769468566795665455),(633,8855364999164914704442),(636,579390698913874399283051348000),(638,459402900079525930),(639,277331515939561726010775109666),(640,15704399907),(641,8633940981403917746235),(642,108207494796490164559937583),(644,8854941594276938047520),(645,810744151738220686),(648,72543814246066556087255072),(649,15101288593),(650,111225787599529900205940815),(651,4243233054552609906714),(653,1053965471059804206),(654,70730204160225930347110542),(655,123709756661960),(656,8855450586256848289936),(657,864734564131012622),(658,103908211294240),(662,8855491099955688816687),(663,16175079643),(664,51513710602267471505236364312772468758),(665,9597673518),(666,11745312913),(668,932356185285542030),(675,70730204160226479834251398),(683,28723617905),(698,8634062628076712550547),(700,113813010628742),(701,1237131),(703,14315123789751604543522),(706,15089887040847405711394),(709,131957301846209),(711,3547451),(713,14499591230488700059682),(717,3514641),(720,3186971),(724,12885426199),(726,14647165183078376472610),(728,503638508409663170661393010583121042931746),(731,8633913992245169733770),(733,3285347),(736,14698127502),(741,3547439),(742,262473514573395310948597170186),(744,8265127745504016564378),(749,3547447),(750,284756435243629658348332335110),(751,113813011087535),(757,80273610948710),(760,3547457),(762,8043645193034236928064),(763,1080944184179867760),(764,3514715),(766,3187019),(772,3514703),(777,3449175),(779,3514711),(786,102814740168732),(788,3514721),(789,1053922586415644778),(790,563003285842886688),(795,1098997070361600184),(796,93468824289326),(815,981870488995717147),(817,3481963),(820,3449203),(826,1425454),(827,3449191),(829,11585118278274758623261),(831,13892763793),(833,80273610948632),(839,12765561280206010277917),(840,98968060395688),(843,563013732344275036),(849,100954161356840806317154318),(858,12953493680),(874,114363102445713),(887,6510288950),(891,837749804301860922),(895,927821796849270862),(897,981883686357368922),(901,8634058124477420011546),(905,1261714),(909,98967590600828),(911,13892796551),(916,15101296859),(954,1085466478256726191),(967,24832065637),(993,8855446057364291846193),(994,1504258905759932430),(995,12322934004627232383050),(998,123708951339183),(1006,3481959),(1009,132506252378321),(1011,563012083009781840),(1013,11142297321521979711530),(1015,8855419025868775497821),(1017,1053947873706115122),(1020,11142315338119512449038),(1021,1053958323832209555),(1022,12323479003402921959438),(1024,13892968602),(1029,80273610948732),(1031,1008886590141939808),(1035,10335953035),(1038,3481903),(1040,11208343687),(1041,15101264077),(1042,940945658153299779342303985744),(1045,869297544030929050),(1046,1695883),(1050,106114617548957),(1052,113811198787734),(1053,13892796555),(1056,120409073827982),(1057,13651644576718465384498),(1058,1080966725309087856),(1059,102814740168794),(1061,1558308699163549722),(1065,3416411),(1067,8855365002463449587776),(1068,12765583798204147130397),(1071,12618090917005437296662),(1075,869290946491195534),(1078,1053965465825337440),(1080,123159933321309),(1081,562985691509030944),(1083,120960977617083),(1086,70730204160225930346872970),(1087,70730204160200089608994951),(1088,114363102060679),(1089,132502963200105),(1090,1085496168627437740),(1092,8634062630277010899082),(1093,119852807610407),(1094,981870486714064929),(1096,851282596570955932),(1098,113812742193233),(1101,8633918497494601515146),(1105,837748151007264784),(1106,12013748371),(1108,1261591),(1109,11142315338119445266446),(1111,8043645160598039691296),(1112,13355827335),(1113,13208332681418425950255),(1114,13892763783),(1116,129207784136843),(1117,129207784259693),(1120,1058466322848465038),(1122,37782879876059936313393181),(1123,96218677321870),(1124,8633913992245169840270),(1126,3416427),(1127,3506368),(1128,103371201222221288081719318),(1130,13355960682153647882282),(1132,123709756735695),(1133,1085491220020134095),(1134,82469412519982),(1137,1053900590612340775),(1139,123151745146919),(1141,8265006121920630620221),(1142,68010194627865137105731722),(1144,129207717552333),(1147,114363102478511),(1151,15101272268),(1153,981890278393331745),(1154,292765315551846439),(1155,12987070831177165439005),(1159,15100780689),(1162,203417369329699),(1163,563003285842837578),(1166,11806479192865420607517),(1170,13356005721448725102666),(1172,12765709902292852490266),(1173,1085496717980573866),(1174,129207784661197),(1175,13577312604388663763017),(1179,563003285641101341),(1181,1053944575104409658),(1183,13892968595),(1187,16443482301),(1188,12953452601),(1189,132505111371945),(1190,1085491219147604103),(1192,114363102478536),(1193,129758143275051),(1200,1080969472007086127),(1202,1228827),(1203,96718640870643109657436192),(1205,221199),(1207,1062978719843696715),(1209,106114483200145),(1210,4243165518151660650518),(1213,981886983818403975),(1219,12953452605),(1220,12952510513),(1225,103366643843242),(1228,129207784521837),(1230,1080993118353457354),(1232,1540284404378034201),(1234,2028466290842674116884622544617478),(1240,188431),(1242,221207),(1243,132504104689837),(1245,508942495779250208),(1246,8855495625552529318092),(1248,1801504180029521972),(1252,132504104698001),(1255,1504253408134668358),(1258,222108463186019),(1259,1085496717980950733),(1261,132506923425997),(1262,58337533795941580073476154),(1263,13318999609771288756258),(1264,123154966519841),(1265,1080987069696835665),(1266,102815746965650),(1269,16175079644),(1271,1058452027854921882),(1273,5756041752418271895585),(1275,1558308699096301594),(1276,11806479192865622130720),(1279,13097638680886774136866),(1280,13892796561),(1281,13892722715),(1285,8670987639222433071242),(1286,13651153627726985224245),(1287,129206576603275),(1289,1085496168627699915),(1294,15101198540),(1297,64473683330876377718920003313610309666),(1298,123709890822301),(1300,122105197422654854925770786),(1301,120410617757883),(1302,102816485294234),(1303,98967590600758),(1304,986394433816969373),(1306,1414215499172503594),(1307,96218677100678),(1309,12550643854),(1310,114363102445743),(1312,8670987648019868237962),(1313,123708950847630),(1316,13355901074),(1320,94905289007702009469853725),(1324,12617998490),(1326,109416642166244786720997450),(1327,864795044317855900),(1328,98416425255046),(1329,102816082509963),(1330,932341339932147846),(1331,562985691509047338),(1332,132504104640657),(1335,8855274904080005603375),(1336,13651113095329869160503),(1337,1540284403572727833),(1339,11437499272096421175334),(1341,120410684416142),(1342,1013429776818602129),(1346,15101190289),(1350,11745280135),(1351,13651644576717525745714),(1353,99517547561103),(1354,864793943195304000),(1355,8634058116773255315470),(1356,12953542837),(1361,123709689503900),(1363,837755299107913761),(1364,846779544618819726),(1368,103366643605651),(1371,96217066496016),(1372,106115288629383),(1373,806229005225246854),(1376,128650578780214),(1380,120410617364573),(1381,71032730812578761746538634),(1382,10335961222),(1386,12987016787981905428497),(1388,15101198493),(1389,128657558978707),(1391,12953452713),(1392,96768768532615),(1393,8634058125026035581062),(1394,12987016787981905813536),(1395,1085491220020134100),(1399,13355929156955920621615),(1403,113256207949902),(1405,128657893703769),(1409,132506856063145),(1412,6936818041062713122950),(1413,1008921775722152029),(1415,1080977166776803382),(1417,123709756252314),(1419,8634058125027579388042),(1420,12953551019),(1422,1058466322848104590),(1425,114856808354500720858873916),(1426,13208337187767436369967),(1427,981899631557959818),(1428,13825441863),(1429,70730204160226477888061574),(1430,563013732679901276),(1433,114852565058373786857340957),(1435,247606446115881703097323814922),(1436,563003285104230429),(1437,1540287703315791951),(1438,11745280145),(1439,936862533691826311),(1440,8892384607350803529900),(1442,104580717454789895864631322),(1444,106390084321065885076414496),(1445,7121294495597609738408),(1446,132506252288176),(1447,111834272039161269097742352),(1452,1441187618913386528),(1453,120410617364555),(1455,11437499272096421175318),(1458,1053941280395296874),(1459,98967590625448),(1460,927840490828922958),(1461,113254932537383),(1465,16174817449),(1468,1053944571010342955),(1469,67707889381477186628796509),(1472,54408008319310177917214753),(1474,98967590600806),(1475,13651108582381641228307),(1476,1085495067438088337),(1478,14698127495),(1479,14161445043),(1480,1396148323769171987),(1482,11142887295272188502030),(1483,109412398870107956040917039),(1484,106115489980561),(1486,4612194984014454849553),(1488,12953542813),(1492,12953493661),(1499,1053962173465092266),(1505,4612194960923368480800),(1506,8670987648569691291822),(1507,108816532138533191453835302),(1514,132506252411025),(1516,132506252443793),(1518,11585037196439035723823),(1520,59485224696296469153607600217912557602),(1523,15101296785),(1526,262473514573408822846990909467),(1527,7084391996402779259034),(1528,932341891634348167),(1529,981890277923299383),(1530,927827290380312637),(1531,13208332681419029930031),(1535,79169199742992),(1536,111225787599529899735916561),(1537,68174083465271),(1538,1085496717980688557),(1539,508942496047685664),(1540,1080992568462647392),(1541,7600923328665922953231),(1542,981863890114289680),(1547,109416642166234889975349290),(1549,810742502202245148),(1550,1080962878159519856),(1551,13651108582384392953911),(1552,594245071879327059109264850984),(1553,1085496168627544240),(1556,747788327911460538984306098190),(1558,108203104088588605979025455),(1559,827000166606372321210824867887),(1563,106115422855313),(1567,8322293849),(1568,12953395345),(1569,15033221209),(1570,1080992567254687822),(1571,927827291655487521),(1572,981863890114289697),(1577,106114684674218),(1578,129207717535951),(1580,131948911910951),(1581,13892821131),(1582,102261091672122),(1583,91277847448039477437923375),(1584,8043618171438351753274),(1586,563003285842821152),(1589,12322934004626023915534),(1590,981870487519322139),(1591,1080943082251624495),(1593,1080993112984207494),(1594,12322934004627232382990),(1595,123158188392481),(1596,1008911882129981473),(1599,113262583144512),(1600,12953444521),(1601,109412029908202684592807978),(1603,14698537099),(1604,11437814574651831443511),(1605,14698381499),(1606,62266800964106156824993870),(1608,896306371543924372040243961903),(1609,702640711069343769),(1610,1080943082922844193),(1612,106113409359974),(1614,106114617335953),(1618,106113409007632),(1619,109412398870107956041179215),(1622,79167991635984),(1624,72846414721437680665166000),(1626,106115490021547),(1628,8301976199303757439023),(1630,56079455363101),(1631,123709555335325),(1637,869296444720668844)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2526951 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12cc0b481db13fd 0x5b4020839309ca 0x1fe418e801500e6 0xb0c18085310416) (w 0x11640a7824b04a6 0x73428b81a90402 0x1dc040867f019a 0x163c2ed85cb072a)) (q (w 0x24c13988cd0042 0x5601b804f1406 0x237449f8a490bbd 0x230201bc3950cea) (w 0x56445a808b1492 0xdc0f88bc50336 0xde643844906ce 0x23c49f84511191))) (q (q (w 0x22540e740739002 0x22d4045802f0d76 0x1f0c0ca407787c2 0xe92040c75502fa) (w 0x1dc09480cd18ba 0xbfa03bc10d0c52 0x38c16181291912 0x24e12a851717ba)) (q (w 0x176c04980770ea9 0x19d402780210b1e 0x1de643803700e6 0x8a0a7c3751885) (w 0x1ac459407780ee 0xecc0f0892880d7 0x5663a982210ec2 0x4b4066847f0eaa)))) (q (q (q (w 0x17e4400808f01c6 0x22ec0ee4169821a 0xfcc48b417d833e 0x283c505834b032b) (w 0x1d4c11087610766 0x121c3da419b8962 0x7360ba8cad18b2 0x33417f813d0251)) (q (w 0x95453b82890516 0x2845d48b84827b 0x7341578b730dc6 0x4f40ba87b51116) (w 0x43431485f90336 0x19f4010858f0bb6 0x1dc0b4867504ca 0xc5c4ea419b802a))) (q (q (w 0x5d40b983f5183e 0x1c143c687a5027a 0x176c26d819b0eaa 0x19d413686690042) (w 0xea20cdc07702d2 0x22cc264831b1426 0x73649d84ef0eb2 0x8841d983cb0eba)) (q (w 0x13c04987550d3a 0x176c0b486750336 0x9b433b80210b1e 0x560118077002a) (w 0x20045db805100e5 0x19d4040804e80a3 0x4ac1b9830080ef 0x22ac18e80650416))))) (q (q (q (q (w 0x2060d480210b96 0x5a649f81d714c9 0x10422c89891729 0x13ec2ff835b008a) (w 0x134c26e84e70b5a 0x1bc43a08ac1049e 0x9cc46680210b96 0x5bc3a580230e86)) (q (w 0x2de422483950e86 0x321c03986750102 0xdc02780370e6a 0x2dcc5174041802a) (w 0xabc36b80a11752 0x19f42fc858f0e96 0x1cd4132810d0042 0x1bbc31640a18e7a))) (q (q (w 0x10439e873f0e96 0x11ec1bc4015802a 0x10cc1de8ae50646 0x310c0624041886e) (w 0x5be5b58c5902ea 0x66e58c82550149 0x58c02c819f04f2 0x182422484b109b6)) (q (w 0x842c7810d0c52 0x5d409e41cf802a 0x4f20edc5eb0dee 0x73c33a827902de) (w 0x18a4304844909b6 0x5401085db021a 0x67c0528b1882df 0x5ac47386750406)))) (q (q (q (w 0x163c2ed84b1027a 0x5bc3aa82550042 0x5be081817e814b 0x45e0b18235022d) (w 0x317409e81751885 0x22420bfc0210bb6 0x272412183030692 0x5fc17083dd0766)) (q (w 0x11ac621417f971a 0x33403283a515ee 0x76c07f81290256 0xd2c01085db02fe) (w 0x5bc08b86751416 0x45c33a417f8962 0x176c09e88e7039f 0x2940bf87550042))) (q (q (w 0x59c0e340a5802a 0x1f4433417f892a 0x76e2798220838f 0x176c3a9888b0279) (w 0x278c1e841e18042 0x18a409e816b038e 0x76c01085db021a 0x1ed2119c015014a)) (q (w 0x5d45b58c591692 0x434314813d03c2 0x76e0ed80210bb6 0x2940ed82330ce9) (w 0xccc3e241db802a 0x34c096806506c2 0x102406680d501a2 0x29c442f83230562)))))) (q (q (q (q (q (w 0x1e343ce877f07e6 0x76c3cd87550e0a 0x182430b85f90cd2 0x29400a810d04da) (w 0x354069846483b7 0xb341dc862d122e 0x185c3a882210ec2 0x19a41f98915021a)) (q (w 0xefc632423384da 0x1b8c3da8ca50473 0x4f442c817516d6 0x1e3c0f083f30466) (w 0x17e42ed86690cea 0x434010826d022e 0xfd44da83d2822f 0x1dfc3d283f30646))) (q (q (w 0x45c3aa878d0f3a 0x29600a80a503b6 0x45e0948a8d07c1 0x24081836d08b9) (w 0x76e03285c08207 0x13742a081ad089d 0x14ec1fb878b182e 0x12a40b881790a6e)) (q (w 0x1e0437e8255027a 0x842ed87510f06 0x9cc466826d0cd2 0xd5c00b83d6835b) (w 0x2b9421b81b9139e 0x13cc19187c718ea 0x1d5c3ac875d0a22 0xd9408686290c12)))) (q (q (q (w 0x26200bc26d0cee 0x4ac10580650f8a 0x11fc14580e30606 0x101c21b81b916be) (w 0x3141de847b15ca 0x176c08686290c12 0xeac132865d0042 0x13c0d68365002e)) (q (w 0x9b433b810d0c2e 0x2bba00bc0a5002a 0x6a45cb806b80d6 0x1e74436867511ce) (w 0x1d5438287a10066 0x9b433b804f0f36 0x29400b8273119a 0xce11a8c52802f))) (q (q (w 0xcc35a82df0601 0xd043ac4099846a 0x2dcc04c86750ea2 0x2dcc04c86750126) (w 0x13c01085db0b1e 0x8c00b80a5002a 0x296105818e802f 0x6e65c680f51599)) (q (w 0x20211ec1750101 0x1d42121c75116d6 0x326437142538676 0x1bbc0bd427594a2) (w 0x9e600a80170e7e 0x2ce41ce81db0dad 0x28ba0edc10d0c12 0xefc4a5869b14d2))))) (q (q (q (q (w 0x24ac1a581db0766 0x4dc0bf816f1416 0x1cec050873f0962 0x5413c874b0046) (w 0x2e1c10040a1802e 0x204127817704b2 0x2b0433a84dd083e 0x1d045b980990e86)) (q (w 0x9cc466826d0cd2 0x1cec39a874b04f2 0x5400b80a1009e 0xe3447b40158046) (w 0xd9c5e284eb137a 0x2062398358802f 0x14ea050c8f70ce9 0x5d40fd41378956))) (q (q (w 0x1a54371806d0436 0x21c2036c6dd0dce 0x7441708463017e 0xcba05fc10d0c52) (w 0xe4a0b7c3dd073e 0x19a429d83eb16b6 0x10ac014417784da 0x67c0d48675046a)) (q (w 0x5a44bd880083a3 0x24c471813c83b7 0x7ee010858f0bb6 0x1e44636848f0f5d) (w 0x78407183808403 0x344166421b8792 0x162c276424f8d76 0x1a741e087e684b3)))) (q (q (q (w 0x2a13cc7610ea2 0x1e2c59487990782 0xfa425342cd8d5e 0x44c19042df9046) (w 0x4740ba813d14de 0x44e01085db150a 0x1d643da82af0dc5 0x17e42c7867d0226)) (q (w 0x784086802104ca 0xca401181db0cea 0x251c31b4113823a 0x2c641f484791122) (w 0x16447f8a1d0a42 0x12c4289816311e2 0x1a74537811e85c3 0x5d409e811f8ea2))) (q (q (w 0x842ed82e10cea 0xbfe01185130226 0x7741ce84f512dd 0x19d40bf8c6f0312) (w 0x43430484b105c2 0xf043ac82650cba 0x144c35381130f06 0x5fe01182ff0f62)) (q (w 0x2f6487807d0179 0x12941c8838709e1 0x93c2378259143a 0x842c7810d0c2e) (w 0x626258817f0226 0x9660868617049d 0x62433a8175027a 0x5fc08980210bb6))))))) (q (q (q (q (q (q (w 0x38c1fa42ff8046 0xabc371890f0792 0x163c08685f90312 0x44c132867d0042) (w 0x1ed40bf87910eb2 0x147a089c02305fe 0xe2a0bfc8d9088a 0x118c06684a30862)) (q (w 0xf0433a8825022e 0x1d443ad869d023e 0x1e1208bc75d0ec2 0x1942db411f835a) (w 0x11dc50e83b30f8a 0x5ac034811f0e52 0x18240fd813d0cea 0x45c01085db021a))) (q (q (w 0x197433e851302fe 0x2d7a08bc11304ca 0x2e74068820b1292 0x1ebc3da86a70d92) (w 0x45c08f87590f62 0x176c289817f0046 0x209208bc1130042 0xc6c03289250612)) (q (w 0x1d843ad893b18c2 0x4f426f8c290eba 0x842ed85cb0046 0x2334132867d0cba) (w 0x626028867504e6 0x1ebc3da80970dc5 0x6240ba888b0eb2 0x4740288a7d0cea)))) (q (q (q (w 0x842c7810d0bf2 0x45c08982650cfa 0xedc16a828e8313 0x209420684050776) (w 0x96436c8b2d053a 0x1d743b087530eb6 0x94c132867d0cba 0x9cc0c48117121e)) (q (w 0x6b65f384630226 0x2f605e857b1679 0x2f433a81fb0045 0x2f608b8113035a) (w 0x329c25d83c10735 0x1d6c13c869d06a6 0x1d743b087530ea2 0x20d41d984e0835b))) (q (q (w 0x9e66408ba915b2 0x1eec372867b0f25 0x13dc2658318851f 0xb3426e84c10dbe) (w 0x9e414784a906be 0x19d40a581710646 0x4f4183878f023e 0x163c2ed81fb04aa)) (q (w 0x19dc132867d0042 0x2f40d6826d0cd2 0x9cc46681170312 0x2f6089810d0c12) (w 0x8a08fc2cd0f7d 0x32045c240bd817a 0x1b8c33a8ba9106a 0x1ebc3da80971922))))) (q (q (q (q (w 0x1d643d887910f06 0x17e408b8189017a 0x19f4010858f021a 0x44c13988cd04ca) (w 0x44e06886ba817b 0x128c128841711d9 0x22441038a250112 0xc041ef87e30322)) (q (w 0x58c0eb80fb0606 0xec11a80330132 0x22629783a68067 0x1d6c247896b0905) (w 0x276c50e41178ea6 0x118c10d818987aa 0x14bc01d80230cea 0x1d62019c03313d6))) (q (q (w 0xfb44e0403b822e 0x1a3c12585bb042a 0x1e4c14784ad059e 0x7ec5fb87bb0dca) (w 0x94c01d8201047a 0x19d42c7867d0cee 0x99413682730bf2 0x118c08680990042)) (q (w 0x27ac044852f16e6 0x19d2019c03306f6 0x23433a403b8382 0x2460f88090811b) (w 0x19d20c8c2070ce9 0x7c40e541ad846a 0x1f603e86748383 0x19d2047c08f0ce9)))) (q (q (q (w 0x8a433a41cb83fe 0x7fe0f8824683f7 0x19d2100c8c90ce9 0x7c43fd4207918e) (w 0x86e51b8674842b 0x19d2114c1f11415 0x298c33a4235962e 0x92e5658674848f)) (q (w 0x19d2128cab70ce9 0x20e433a42539612 0xa3e570867484f3 0x19d2166ca3d0ce9) (w 0x2cfc33a42d59526 0xc0e5a5867485ff 0x19d2184cb3d0ce9 0x20d433a431995c6))) (q (q (w 0xcee0f88bc48653 0x226a1a4cb990ce9 0x64c33a435783e2 0xd6629a86748327) (w 0x7221adc1f107b5 0x142c33a41c983e2 0xdb6205867486cb 0x19d21b9cccb0ce9)) (q (w 0xa433a437990fa 0x41e0f881068053 0x19d21b4c3690ce9 0x1dd433a42098412) (w 0xe2e64e8674870f 0x19d21c6cbb70ce9 0x2fc433a4087810e 0x83e10786748723)))))) (q (q (q (q (q (w 0x19d216bc1f105ad 0x30c33a43938a3a 0x6fe0df86748187 0x19d20f3c1e70ce9) (w 0xc4c33a41d783ae 0xae01586748627 0x19d20a9c1530ce9 0x8c433a407b80f6)) (q (w 0xe7654686748463 0x19d21cfc7cd0ce9 0x80c33a416382c6 0x1de0f880768407) (w 0x19d20f8c21d0ce9 0x1cc33a41c7838e 0x5a60b4867480e7 0x19d210ec5390ce9))) (q (q (w 0x26433a405180a2 0x1a603486748133 0x19d20acc1590ce9 0xb8433a41db83b6) (w 0xea6640867485c3 0x1e72042c08506d5 0x2084639436b827e 0x71e1c581c700fa)) (q (w 0x35403882a706e1 0x114c5fb84b302a2 0x5d45c8826d0cee 0x71a0a8c0210bb6) (w 0x5443bf41c783ae 0x4d436442a78eaa 0xdc63ce8c990dc6 0x9dc2c7819f0335)))) (q (q (q (w 0x8c258802100b2 0x540b181cf038e 0xc8c53986ba80b3 0x311a0b1c7550ea2) (w 0xa9c0a881ab191a 0x842ed8163027a 0x54620826d0c26 0xdc401b84db02ea)) (q (w 0x1d420a8c01500b2 0x8c09e8755185e 0x182401085db02ea 0x54401b8059021a) (w 0x54600a815106d6 0x42c23f8ba913b9 0x310407180b7019a 0x2140a88a010cfe))) (q (q (w 0x66e00a82770046 0x1ed4318831707e9 0x307c0ba81730956 0x24540cd81ab827a) (w 0x7842ed866907e6 0x54426d802104da 0x37a0cdc02300b2 0x1243b080cd08d2)) (q (w 0x7841f989150356 0x9b433480210bb6 0x4f415340df8046 0x136c3aa879d11ce) (w 0x1640cd80210bb6 0x54402c819b01be 0x321c039405989b6 0x58c3ac405180a2))))) (q (q (q (q (w 0x2640a9842a80e7 0xb403d40df835a 0x4b444889f303be 0xd2423e80ff01ea) (w 0xb6034835900fa 0xb456d81b90271 0x16400a80510a36 0x42c4b98ab8805b)) (q (w 0x4b405b857b01ae 0x1ee1ac807d08fa 0x20945d483291839 0x47c4f18c490272) (w 0x13c06f83a900f6 0x99433e865d0a36 0x5402c8051005a 0xd040498758805b))) (q (q (w 0x1ee010858f0bb6 0x1d4c3b08469022d 0x2de1398853047a 0x8a06fcaa70ea9) (w 0x1fc2e080df0126 0xb4010858f0bb6 0x24e00a8059009e 0x24c121807b0045)) (q (w 0x1ee02c804f005a 0xa1c3a9828b036d 0x99433e8175047a 0x13c01680210bb6) (w 0x1e42049c07b00b2 0x37e3ac87b504ea 0x33405b867f0ea1 0x37c11e80930eaa)))) (q (q (q (w 0xb4010858f00f6 0x4fa03dc059009e 0x1ec03b8277047a 0xb400a80210b96) (w 0x52016c059009e 0x2f400ac02d006a 0x1a6a016c0150066 0x144c170873b016a)) (q (w 0x163c157873d006e 0x434010867d0bf2 0x33c36b873504ca 0x1d2c3a38743002a) (w 0x31a019c023005a 0x118c39e82cf01ce 0x27ac29780230e96 0x33c36b87350066))) (q (q (w 0x1032019c02d002a 0x33c02584a308c6 0x1b5c39a82cf0046 0x1d143a3874b019e) (w 0xde00a802d0066 0x1d2c0e888c50e79 0xdc044852f0e76 0x1b5c39a80330e8a)) (q (w 0x5600a802d019e 0xe140b5820b0321 0xb601085db14ee 0x77416384cb0621) (w 0xce09182fd0236 0x3c201bc0150411 0x1704142404b8282 0x1de06a803880b3)))))))) (q (q (q (q (q (q (q (w 0x2c7203dcb9104f9 0x28d2044c08f01ea 0xd9c58e821d033e 0x2d60ea81b08127) (w 0x2de3b283f30825 0x6440b58113050d 0x842ed83850416 0x1fac01f822e817b)) (q (w 0x31e37a87590642 0x37e25c84b30a6d 0x2e44073c0d50265 0x6cc056847081e3) (w 0xfc009814d03a6 0x1fac53b8283050e 0x16c201fc1750642 0xb1c53b82c502da))) (q (q (w 0xfc3ac870904aa 0xa22056c21901d6 0x9540ba8c751362 0x1dac3b3876f0ec6) (w 0x842ed80150e9a 0x3aa085c10d0c12 0x29da01fc219007e 0x1f434e407b80f6)) (q (w 0x13141c280bd044a 0xbbc0be40bd8eba 0x4a4071835103de 0xecc2588b5f019a) (w 0x2d40ee40eb8bb6 0xa3409180430552 0x136c07582ed0522 0x2d612a858f0766)))) (q (q (q (w 0x301c0de828d018d 0x1d343ae84430432 0x9942f680150eae 0xa22063c0210b96) (w 0x3ae3b581750b52 0x2e4414480130265 0x16c42bf81750642 0x10c154814d0342)) (q (w 0x2b41768291051a 0x4e12a80df0432 0x2b600a80bd0e99 0x82401682051805) (w 0x37c26d8015011e 0x2b412a826d0cd2 0x31463280408227 0x1dbc3b9876310ae))) (q (q (w 0x189c3b587670083 0x43430482650cba 0x89403e86ae822f 0xcc08fc385005a) (w 0xef40628ae5080e 0x1e943da87bf0f16 0x37c0898117040a 0x189c32e858f0cd2)) (q (w 0x54132802104da 0xce056825509b6 0x5d453b80db0511 0x9543b580c5915e) (w 0x17b45e1896681b7 0x36c284811384ca 0x31c25880150676 0x36e01085db09b6))))) (q (q (q (q (w 0x197431380410ed5 0x106086860904ca 0x51c040846901d9 0xa342d084ff0156) (w 0x114c1a8820d0426 0x27e45118289076a 0x31643c382cb10e6 0x44c3df87110f62)) (q (w 0x19a406f80db0082 0x189c33e85cb0bb6 0x8413682550bda 0xcc0cc80c704ca) (w 0x31e2019c4db002a 0x29cc35e4041802a 0x31fc2ab861701b7 0x1d9c3b787730412))) (q (q (w 0xd644f040ed802a 0x1e94165835101c6 0xcc02080ed0096 0x1d944b283f481db) (w 0xa2406684b10676 0x1d3412a876b02ea 0x45e01085db002a 0x3b400a87730216)) (q (w 0x48e02080328217 0x9942f680130f7d 0x842c785db0b96 0x4da009c26d0cd2) (w 0x15fc099863307ee 0xa340ba81730b0a 0x22a413082890522 0x10c0a681a101c6)))) (q (q (q (w 0x4c1658a6706a2 0x42c091825501be 0x9b42ed858f0cd2 0x136c01980ed0042) (w 0x38c58983ee8067 0x80c0cf81ef0552 0x9542d4828902d6 0x842c785db0e9a)) (q (w 0x3b600a80330962 0x3b4085c38f0ec9 0x155c30b80370ec6 0x543b9876b0ede) (w 0xfbc25086ba806f 0x2f605e803681db 0xa4c06f82050da1 0x954136802d0cd2))) (q (q (w 0x300c08f402d811e 0x19a406f82050f7e 0x136c05e825504da 0x23fc65f40bd806e) (w 0x5e00b839f03b6 0x5c127833d0921 0x1d843ae85570c2e 0x2f401b80330962)) (q (w 0x2b6405a8c94802f 0xd6421040b5921e 0x541f7835101c6 0x19a406f80b5023f) (w 0x994010826d0cba 0xdc05e801704aa 0x47436d40178066 0xde3b987650cf6)))))) (q (q (q (q (q (w 0x2e4406a80430265 0x27e405aca230512 0x1efc3888c590596 0x172c13285ed0226) (w 0x37c010858f0bb6 0x9b433480c704aa 0x5419d8036817b 0x95405e80ea806f)) (q (w 0x176c26d8015018e 0x39205ec0170042 0x131401f40c78996 0x543ac874d0eba) (w 0x176c2e582650bda 0x4ec2d3403f8042 0x114c06580d50292 0x1d8c06c8b910512))) (q (q (w 0x1dac3b7803702ea 0x124c25880150df2 0x954010858f0bb6 0xcc00b80bd007e) (w 0x2414144403389b6 0xd4407188a904c2 0x95401980130596 0x842ed80bd007e)) (q (w 0x642009c4db002e 0x24c37b820b0062 0x23041f780ff05fa 0x23c0448369163a) (w 0x842c781d7002a 0x4e0098022802f 0x1dcc42b8c650ec9 0xde27a89528067)))) (q (q (q (w 0xfe086861700e5 0x1b8a039c90f0921 0x10dc5f64089997a 0x245c29f8c6507ea) (w 0xfcc5388773115e 0x1d943b4839509b6 0xcec062409386d2 0x1dac3b382550126)) (q (w 0x842ed80150e9a 0x24e258826d0cd2 0xc6c1a580cd12e9 0x38c16680a104f2) (w 0x8840ac84690766 0x4342fc80170ea6 0x10cc14c40178ec2 0x18b419983f30702))) (q (q (w 0xcec3a9822108d2 0x1d5c3aa8761002e 0x5e258839509b6 0x1ed40ba8c0314ed) (w 0x39a050c0210bb6 0x7cc2bf82890156 0xa341a88043029a 0xb2c533820d0426)) (q (w 0xb4050887313f2 0x24c00b825501be 0x176c13285ed09b6 0x9b433480210b1e) (w 0x8dc0f840178046 0x6543a9402d98ee 0x1dca049c7550ec2 0xf641d640a18142))))) (q (q (q (q (w 0x50c1a5869d1146 0x543aa874d0126 0xdc0a34093872a 0x95408b8a67122e) (w 0x284481846907e6 0xb4258833b0126 0xde00a8013002e 0xb2c1a889b500a5)) (q (w 0x95405080370ece 0xb4258833b0126 0x5e00a8013002e 0x8a016c07f18ed) (w 0x5e0098189002e 0x31fc06d4037807e 0x29cc368403f8ece 0xfc10287a51652))) (q (q (w 0x9b430b866901be 0xdc12a84db021a 0x1d4a01bc017002a 0x5c42c240538466) (w 0x128415a8a77058e 0x9942f680670526 0x19a406f80210bb6 0x1e64368825504da)) (q (w 0x384149830a80cf 0x176c30b803f0096 0xdc00a8021021a 0x1b1201bc023002e) (w 0xa2201fc7a5036a 0xd32049ca2301e2 0xed45c880d500ae 0x9540ba84530512)))) (q (q (q (w 0x1dac3b387630ee6 0x543a686f90ed2 0x842ed82650c4e 0x46205ec037002e) (w 0x82c59d83850866 0xecc1dc852b0bba 0xe6c038806f0992 0xc8c2358b25076a)) (q (w 0x1d5c3ac87510ec2 0x994313850d0dea 0x19dc08686170c12 0xc14511406f84da) (w 0x5d42358a771722 0x1c63c587190f6a 0x28a45c880770511 0xa340a681a703e6))) (q (q (w 0x1c44fc8a6710e6 0x9942f6825501be 0x19a401085db0b96 0x1bc3aa407184da) (w 0x40c114834b00e2 0xdc00984b1002e 0x1d5c029406f817a 0xa24055807680a7)) (q (w 0x69c0f983511452 0xb2c439828d029a 0x28406f89f914ce 0x17b400a805304aa) (w 0x19a401085db04ca 0xfc3aa405384da 0x5c05e806f00a6 0x19ec174403f806e))))))) (q (q (q (q (q (q (w 0x13440a2830d061e 0x15c00086450b56 0xa245c8818d01aa 0x12245928a7314ee) (w 0x31fc12a817508a6 0x1dac3b387630ee6 0x543a686f90ed2 0x1824010858f0bb6)) (q (w 0x9b433b810d0c2e 0x5c01b804b0003 0xfc26d80130a1a 0x1dfc473807a8097) (w 0x12c3aa87050f36 0x143426d803f0002 0x842c785db0026 0x60118017006e))) (q (q (w 0xde3ac8bf70ea1 0x42c009852f0001 0x1dac3b1810d0c2e 0x93a01fc017002a) (w 0x400b80130a5e 0x14e08686170097 0xdec1f7865f06a1 0x95406f82050a5e)) (q (w 0x54136866900a6 0xfc009800109b6 0x176c00a80ea807f 0x24a02bc2550042) (w 0x27e4021814d03e6 0x284165887314ce 0x14c12a80df00ae 0x172c2ed858f0cd2)))) (q (q (q (w 0x994010826d0bda 0xfe0118015007e 0xdec3b2805d07e9 0x47c029c7730a5e) (w 0xfc08686170096 0xdec00a80130002 0xa2201fc0130002 0x176c63688a902ea)) (q (w 0xd4407182550042 0x14c05082cb06f6 0x5c00a803f04b2 0x8c00980010a5e) (w 0x60c0a580188003 0xe1453b82c7058a 0x37c01085db0302 0x4e12a826d0cd2))) (q (q (w 0x117200bc0e306b1 0x9bc257401986ce 0xb2c2f885db0b1e 0x12e1ec86d4807f) (w 0x1d9a019c0330ecd 0x4742484053816e 0x131a02bc0150e9a 0x24bc150405d81c6)) (q (w 0x9e4017854680df 0x67c1c981ef01c6 0x7ac0094071871a 0x87c162844e80ef) (w 0x6040a58179015e 0x176c53b8b5f070a 0x19a412a80df0042 0x9942f681bd04da))))) (q (q (q (q (w 0x38c07a849880f7 0x3342464093802a 0x23c6438279085a 0x118c22f40a18002) (w 0x2b94055c53b0696 0x1d8c3b684bd124a 0x189c3b387730ede 0x2334136866904ca)) (q (w 0x2b2457240b784e6 0x14ec1f582650c4e 0x95413686690952 0x12042a0806e817b) (w 0x2f43c584dd09ee 0x233432e84a90a6e 0x19a412a80df04e6 0x9942f681bd04da))) (q (q (w 0x145410f833680df 0x1e0c3da8389051a 0x14040378013045a 0x1be27c82650cba) (w 0x4cc1aa8333064d 0x10140588c21044e 0xa34148857f0b0a 0x14ec29b841f06a2)) (q (w 0xb2c4fc81a5076a 0x1efc15587870952 0x17b403787110f62 0x43430482650c4e) (w 0x19a406f8273119a 0x28405b84f904da 0x95404980210bb6 0x1be0568001002a)))) (q (q (q (w 0x21b452e80ab028d 0x2dc0378c090f4a 0x176c00a80930142 0x233413686690042) (w 0x2b412a800104e6 0x4047807080df 0x1e2a038c06f015a 0xd42033c7b500ce)) (q (w 0xb2c2408c0d002e 0x197428080671802 0x1c401984f904ca 0x2b4000801500de) (w 0x126c000806f060e 0x1bc038803309f2 0x9cc4668015015a 0xac02c40178002))) (q (q (w 0x33402e405995b6 0x1ff202ec12d0256 0x174032807d13c6 0x4343048a8f1086) (w 0x16412a826d0cd2 0x5400b804100a2 0xb4459b40178002 0xa3410f81ae80b3)) (q (w 0x11c02c81e905fa 0x6f43b08429124a 0x24ec3ad874d0eba 0x17b400a87570eb2) (w 0x413988cd04ca 0x176c04980a0808f 0x16602382550042 0xd3c3f38223018d)))))) (q (q (q (q (q (w 0x150429f83c1173a 0x140c34f84dd124a 0x1dbc3b1876d097a 0x233437c876b0ee6) (w 0x914353406784e6 0xa4c03d406f8f6a 0x23343c586d1083e 0x19a4254853b04e6)) (q (w 0x21ca038c25504da 0x1bc03881b5038a 0x24c1ac806709f2 0x19a412a80df00b2) (w 0x11c000801504da 0x24c1ac80670a12 0x11c12a80df00b2 0x41368669002a))) (q (q (w 0x146000805080b3 0x9b43348255151d 0x217c06886ca80cf 0x185c3c287af0f26) (w 0x1ea037c001021a 0x210c1af841f17e6 0x9b433484a90a76 0x1dc12a8273119a)) (q (w 0x11c028806700de 0xc1c00a800100b2 0x137a023c00100b2 0x1d44191835f0502) (w 0x1d643ad87530092 0xf045a740498002 0x1f402cc7fd0d46 0x19e421805d00ca)))) (q (q (q (w 0x1d4422680730d39 0x1d743b084f700ae 0x197400a875b0e9a 0x11c00b800104ca) (w 0x61c0bc844e802f 0x150417184c107ee 0x31fc26e841f0a76 0x1d8c3b684bd0a06)) (q (w 0x19dc37c876b0ee6 0x95406f8273119a 0x1aa202bc26d0cd2 0x1be3c287af07f2) (w 0x1ed43c583f90d5d 0xbc4146806f066a 0x3342678b5f0a02 0xd6409480650a66))) (q (q (w 0x176c034809300ba 0x15c12a80df0042 0x5c136866900a2 0x1be00a8001008e) (w 0x15c0378067060d 0x11c00b825500a2 0x19a40868609002a 0x2bba00bc00104da)) (q (w 0x12f42828c5f0a1e 0x11e3b5876f0eda 0x5d462f82eb14ed 0x1d32033c25505f6) (w 0x842e58015008e 0x9cc466826d0cee 0xb92023c0170002 0x109400f853b04ce))))) (q (q (q (q (w 0x133406a80d308ae 0x1d7412681751166 0x1d6449d84ef0eb6 0x19dc01085cb0eae) (w 0x5c000826d0cd2 0x19c27e401f808e 0x2d2037c2550352 0x1ebc01f82cb02ea)) (q (w 0x37c037870d0f76 0x11c00f825500e3 0x176c2c78669002e 0x4010826d0b96) (w 0x7e03e8c76802f 0x174095809300a5 0x185c00a8041003e 0x5c011401f821a))) (q (q (w 0x1d9404b86da802f 0x9e2023c369023a 0x92029c08f0402 0x9603f8b8907b2) (w 0x1faa02ec9df09a1 0x65a039c1a3041a 0x163c25482a3096a 0x9cc46686770042)) (q (w 0x9b4334825501be 0x5d403540778522 0x1db43b584bd0352 0x9cc46686770df2) (w 0x9b4334825501be 0x172c03386ca80d7 0x19e14980210bb6 0x2d7c0b580cd00a5)))) (q (q (q (w 0x14a2029c00114ee 0x134c27a855f055a 0x82c5818029033e 0x189c2f6823b070a) (w 0x1d643b084c504ca 0x543ad874d0eaa 0x1ed203dc0170002 0xa203bc71900ee)) (q (w 0x299c105819f1606 0x113a014c07710e6 0x5e40b880af083e 0x14c53b8b5f0ec6) (w 0x1db43b984dd0df2 0xe2029c001002a 0x95420080430162 0xc7a01cc0150df2))) (q (q (w 0x157412f81f706fe 0x19045e381790072 0xa6c0ad85930b0a 0x137429d8053030a) (w 0x1dac25e87730a82 0x1be43b687670fe6 0x176c13286270a1a 0x233433b80210b1e)) (q (w 0x19a412a80df04e6 0x400b807b04da 0x1c640ec4039802a 0x9942f689f90026) (w 0x95406f8273119a 0x13e4014826d0cd2 0x1ec12a80390027 0xa600080170a1a))))))))) (q (q (q (q (q (q (q (q (w 0x8ec1c282d103c9 0x9b433b82650bda 0xa341488be08073 0x1d840ba80730072) (w 0x1d6c3a6893b0eb2 0x143400a86f50eae 0x19dc01085cb002e 0x2bba01cc00104da)) (q (w 0x12f403582fb0ab6 0x9cc466876d0fe6 0x19c01f404384aa 0x10c03787bb0f5e) (w 0x172c2ed80290072 0xa600080150042 0x7c01440398082 0x7c0378042803f))) (q (q (w 0x842e585db0072 0x40148063002a 0x1dcc0238056803f 0x7c00a874d0eda) (w 0x842c782650cfa 0xa6000810d0bf2 0x7c00a837b01d9 0x4a01cc029002e)) (q (w 0x4286803904aa 0x122009c029002e 0x19a402880170a5e 0x47a01cc01f04da) (w 0xa400f801706f6 0x732009c0390026 0x7c49d803707aa 0x41368677002e)))) (q (q (q (w 0x1c402140178026 0x19a4009801704aa 0x9b42e585db0b1e 0x8c00080150042) (w 0xf9411b80fa8003 0x5e000809e8027 0x301a00fcb2b06f1 0xa606786d70592)) (q (w 0x1cd201bca130759 0x3a401e40398002 0x8a41a589f7054a 0x17e416282c7010a) (w 0x1cf410c810d05fa 0x1cdc3a087470e86 0xcec01c8001002a 0x14b201cc4b1002e))) (q (q (w 0x234201ec0170002 0xe401e403f8872 0x17d41c040398046 0x85c012869a807b) (w 0x1cd43a588730416 0x5c00080150e6e 0xa43a340258072 0x400a87370e6a)) (q (w 0xe600080348053 0xe0c0724025804a 0x10dc134818d058e 0x301c08d82650866) (w 0x2c3c10c817b1376 0x1cd437887410e8e 0x5c00080150e6e 0x106000873f004a))))) (q (q (q (q (w 0xd40208029002d 0x4c435e40298002 0x83414b40418842 0x1b22021c87313f2) (w 0x11e36086930916 0x1b04361885f0d91 0x43430b80608093 0x28c021874a80a3)) (q (w 0x9942f686270d72 0x1cd400a87370072 0xdec39f87410de2 0x4012873b0052) (w 0x4c0204039802e 0x10dc21982948027 0x1d2c49b83b50102 0x1cec014850d09b6))) (q (q (w 0x99433e8627004a 0x1cd416482fd041a 0x400a8737006a 0x138c44184c08087) (w 0x10c560874516f2 0x1d0c39d80290646 0x82c13d86630fba 0x9439a82c905fa)) (q (w 0x400a8737006a 0x400b80390dae 0x945ea873e804b 0xb2417e82170d36) (w 0x1cd401a801b0dae 0xa400080150e6e 0x601180170072 0x41b384b1075d)))) (q (q (q (w 0x5e5188000802b 0xb041238b8f1111 0x2012c001145a 0xb64000402984ba) (w 0xee01d80008073 0x2021c1050001 0x3cc00040538202 0x18607e800080af)) (q (w 0x2033c2dd0001 0xaf4000406b8572 0x1c615f800080df 0x2039c2bb0001) (w 0x1d400040778582 0x1ee16d800080eb 0x203fc1bb0001 0x211c00040818566))) (q (q (w 0x24e4db8000810b 0x204bc2150001 0x28ec00040a193de 0x2ae42080008147) (w 0x2056c19d0001 0x296400040af848e 0x2d654a80008163 0x205bc82b0001)) (q (w 0x94c00040bd8496 0x31e15b8000818b 0x2065c3030001 0x42400040d9986e) (w 0x396312800081b7 0x2073cbef0001 0x2e8400040e9908a 0x3b61ab800081d7)))))) (q (q (q (q (q (w 0x2078c9930001 0x21dc00040f386da 0x3ee2ba800081eb 0x207ecc8b0001) (w 0x2ac400040ff820e 0x41608a80008203 0x2083ca2b0001 0x279400041099552)) (q (w 0x44e60280008217 0x2043c0870001 0x2a640004115841e 0x4665168000822f) (w 0x208dc1bf0001 0xc4c000411f83ce 0x3de07b80008247 0xd92000c09b0001))) (q (q (w 0x10fc34d409b840e 0x1b9a098c7370e8e 0x1dbc3d087bf021e 0x8c2099c7110f52) (w 0x26c23081930746 0x1dc0608387001a 0x47c08580250232 0x1e94223878a8137)) (q (w 0x4de47587a48183 0x2341c8803106f1 0x1cf4641873a8063 0x22e405e408d8e86) (w 0x4e405780bc8273 0x2f662284d8815f 0x95a057c4b1015d 0x6b458183730196)))) (q (q (q (w 0x12e425b86968197 0x4f612480728277 0x21c11a88b1003d 0x5c5c0413f811e) (w 0x554407815d02be 0x2b6c299802b05aa 0x4fc08a8168802f 0x21424f86fe8057)) (q (w 0x18402980e301ca 0x23c015812c81cb 0x2bec46a8c428057 0x8c13d83a50cc6) (w 0x33400a821b033e 0x9e404783390696 0x109c17f41158086 0x49422d8463022a))) (q (q (w 0x42a08ac04304f2 0xee01d80f3114a 0x268402340f38086 0x29ec0618065013e) (w 0x46c44480fb07d6 0x182402180250246 0x454079810d0c2e 0xe940778af68187)) (q (w 0xfac06680ef87a6 0xc29988890156 0x10c08a80f30186 0x30e25086c48157) (w 0x1b12062c0c50586 0xda4062828f024e 0x10c00a82790a36 0x22241f583fc802b))))) (q (q (q (q (w 0x21b4091819f02ee 0x1e7c39f8043004a 0x185c3ce877f0646 0x540798023021a) (w 0x7a00ac0ab0e7e 0x9e40008235005e 0x272000c08f010e 0x1f4023401f8872)) (q (w 0x434304812f00ca 0x9600a8001003e 0x185c01280cd0091 0x54000801f021a) (w 0x9654b87628003 0x122000c0010045 0x540154047803e 0x2145bd884a80fb))) (q (q (w 0x184029805701c6 0x21e0668046810b 0x21430b808f873a 0x403e810d0bf2) (w 0xd82000c023002a 0x344069833301f2 0xa7430485f901aa 0x43443683d30016)) (q (w 0x2bc1f982b10f3e 0x1e34382879b0e7e 0x2e3ce877f0646 0x54000807d0046) (w 0x4ac07980168003 0x10c034840f06b2 0x21c09440018002 0xac08686170016)))) (q (q (q (w 0x540478084802b 0x2c08686170bf2 0x600080230056 0x2e3f18b4115cd) (w 0x1e4a00ac4970ed9 0x1e543c887990852 0x1d2c1698b58802f 0x1f639b80cf0dae)) (q (w 0x1f2042c08d0e89 0xea45b3408d83ea 0x4f203ac075022e 0x67c037408f8586) (w 0xfe42fb40ab8586 0x14cc12886ff0bd6 0x1a40958adb00ca 0x14cc06b40698086))) (q (q (w 0x4e2057c1290256 0x12c401d80430056 0x1d8c635869e8077 0x12840e240c58ed6) (w 0x103c03440cf96b2 0x153400540d38076 0x29ec1fd81cb110a 0x408f809b0822)) (q (w 0x103c01d81231112 0x3204dc0d30017 0xea403a80af016e 0x23c0b24075822e) (w 0x33402482930942 0x21400a8533025e 0x185c085819f0236 0x26c13d8663021a))))))) (q (q (q (q (q (q (w 0x23e03a803b081e 0x4c4250819f0029 0x2e4161804900ee 0x185c0978109019a) (w 0x2be13d8663021a 0x67c16180cf0109 0x842f8807700e6 0x210a05bc27b0cc6)) (q (w 0x31405b824900b2 0x23c00e80af00ca 0x434304835900ea 0xec04d826d0cd2) (w 0x5202cc023081e 0xb0c0cf80490942 0x4bc0848639019a 0x9ec331810d0c2e))) (q (q (w 0x1b2c13f8440802b 0x8ec26480490d92 0x72c1618c230942 0x43430b807700e6) (w 0x2c0a039c0210be2 0x1cc0148691070e 0x27c00a8065004a 0x8c04d840f011e)) (q (w 0x16408f803b0196 0x2fd425086c0802b 0x2da40f1871a804b 0x1c0c5c28b65183a) (w 0x1ec0fd83008053 0x9ec33180230052 0x45c1d480990056 0x1b22014c03b0086)))) (q (q (q (w 0x16a4068812105c6 0xfcc1c083d30732 0x67c10583a7002e 0x8c04f831b0062) (w 0x411a8319071a 0x10c029805701c6 0x5e00a80290076 0xe044fb83530731)) (q (w 0x1b7c5f9891c8057 0x9401580318f32 0x842f8810d0bf2 0x38c5a2870b004b) (w 0x4342fc802900ae 0xec00a8043002e 0x1b6c24f8772802b 0x5e3b687630eca))) (q (q (w 0x4fa00ac0150045 0x16601d800102fe 0xec021800b00d1 0x2ac05e400b80b2) (w 0xecc23187fd1646 0x14421884a70946 0x99433e810d0c12 0x4ac0328023019a)) (q (w 0x2c02c80010252 0x4425140698076 0xe041848463019a 0x38c385888d0842) (w 0x1a4014802300ae 0x43430b80150002 0x2e01d80590016 0x47c1bd80cb0025))))) (q (q (q (q (w 0x401d80150016 0x1dcc20187648003 0x1c0c5998c1a8017 0x172008cb650e36) (w 0xc841ba818b0346 0x560ba831c8027 0xa613d881d03f1 0x10ba01dc34701e1)) (q (w 0x194014405985e6 0x19a4506801280bb 0x5d4171833104da 0x143413d87dd185a) (w 0x1a603f81c88027 0x2694041837d0895 0x42a039c3250742 0x9c048407582aa))) (q (q (w 0x2aea03dc12b0252 0x96a041c0010122 0x1af42d488570872 0x172047c76718fe) (w 0xb0c0378109033e 0x1be03d800080bb 0x266085819f031d 0x70204dc10500dd)) (q (w 0x3b4085826302ce 0x301a055c005013f 0x23c057c21900ba 0x1e4095408f803a) (w 0x2f640b8074816f 0x1e7a047c001011e 0x2dc04740c58682 0x1dc0048082811f)))) (q (q (q (w 0xd0c0c7819f0216 0x262065c001011e 0x23c06580050686 0x2b9409b408f8002) (w 0x4cc3148c0717ea 0x15c4388033021a 0x404780e30086 0x17602e82fc8067)) (q (w 0x1b4436682110d61 0x1c2047c4230526 0xd6a038c15502ae 0x1d4085810500fe) (w 0xf3a03fc0330002 0x1af41438439074a 0x176c08686170b52 0x5d439b87670042))) (q (q (w 0x2bc04cc76b0e6e 0x1c7c000807f003a 0xf43b240338066 0xe043ca403d8ece) (w 0x1b7a03fc7a10fde 0x21c41c087990422 0x842f8803d00fe 0xcc071804300ae)) (q (w 0x67c08540338002 0xfe01f876680ff 0x5d401f81410f39 0x176c07083cf050e) (w 0xd408680210c2e 0x1d8a01fc129019a 0x239c17c40af8a46 0x2bc0a082190526)))))) (q (q (q (q (q (w 0x2ec07081070696 0x3f403a82c3003a 0xd4000803f01b6 0x4a4095802700ca) (w 0xcc095802d0066 0x2be02b8284807f 0x1172019c033007e 0xfe085807500aa)) (q (w 0x1a8435383410d51 0x156042818f042e 0x1b0434983bf07a1 0x1fc02a4085803e) (w 0x1d4082881704d6 0x401f8273119a 0x310c02c86ee807f 0x3bc1d2841d065e))) (q (q (w 0x176c0868617019a 0x15613686770042 0x15416180c30e7d 0xfc04c81290202) (w 0x119422540558002 0xee415883f308d2 0x1b2436186d101aa 0xf4435986b90d82)) (q (w 0x17e430b801f008e 0x217a023c10d0c52 0x1e34362879d01a2 0x185c023877f0e7e) (w 0x3143ce407f821a 0x1fa061c77f0e7e 0x15413686690f1e 0x1d201fc03f0152)))) (q (q (q (w 0xbcc35c4055820a 0xe941978c430872 0x19dc01085db01de 0x2941f340c584da) (w 0x406280cd0456 0x13a425889d7033e 0x14085803308ba 0x8e465640a5807e)) (q (w 0x3040fe888b16d6 0x21c097822b00ca 0x43401086170b96 0x42c0cf8001014a) (w 0x1daa043c03f000a 0x21c04f40a586ea 0xfc00280030002 0x4bc0668058810f))) (q (q (w 0x19430b85db0cee 0x11ac086802104da 0xd2c000879d0646 0x21c39f877f08ba) (w 0x310a02cc03f000a 0x8ac06682f710be 0x185c2e5843d0d4a 0x1643c6810d0042)) (q (w 0x14000810b033e 0x1cfc3b3877f007e 0x12c5ff403f810e 0x85c2618315065a) (w 0xb0c0c08b590416 0xfc00081010132 0x4a401085f10066 0xcc01f805513b6))))) (q (q (q (q (w 0x1cf201fc03f0e3e 0x2984076404b8062 0x21e0008c8700b3 0x2404cc0b901d9) (w 0xfc00080c181ae 0x32e10b8524818b 0x2aa062c0c50251 0x401f80c50006)) (q (w 0x1e6408786de807f 0x21c41c0878d0e02 0xf413686690f1e 0xfc021805701c6) (w 0x13a41f184d6807b 0xfe1208107014e 0x2d9c01f814f0139 0x2ec14280e101ee))) (q (q (w 0x1dc0cf8155006a 0x44c1ff807b14c2 0x19401980010962 0xf4094812b004e) (w 0x3fc06d84108067 0x136026810a807f 0xd46218341065d 0xcc031803f00a2)) (q (w 0x4094812b019a 0xce01e80af007a 0xcc057802d0255 0x3104006402d807a) (w 0xb5a019c0b10072 0xb4075803302de 0xa7c2a940338002 0x121420a841909aa)))) (q (q (q (w 0x2ec01c80f5001a 0x2844eb81290202 0x4ec3cd403d81d6 0xf403f88710f5a) (w 0x3ac05484b10066 0xce01680550142 0x4056806900e9 0x2f404280c2807b)) (q (w 0x41328627007a 0x2c2a01fc02d0066 0xfcc14e80eb012e 0xb4027877f0f1a) (w 0x1e3c023800101fe 0x19a401f80a901fe 0xce000803304da 0xcc00180b700f5))) (q (q (w 0x7c36140338002 0x15c43883810f1a 0x7e01980e30086 0xce62d806700e1) (w 0xd9c2e884b11259 0x2fc1e3873e807f 0x245a023c871021a 0xfcc42585fd06ba)) (q (w 0x10cc1e286c30386 0x17e417a8c3f0872 0x9b4334878f021a 0xddc032809480c7) (w 0x173406e857900b6 0x112c02282870696 0x212c068843b086a 0x239c3c686c507e6)))))))) (q (q (q (q (q (w 0x1e3c031873f0dc2 0x17e42ed8669072e 0x8413680470b36 0x21c426d8395021a) (w 0x7c5008001007e 0x1e3201fc02d01d6 0x43417a85f904e2 0x21c41d883b30696)) (q (w 0x44400c802f1102 0x3ac01f80050116 0x1a0a017c02d003e 0x21c4407825f0872) (w 0x20ec017803d0066 0x72019c02d003e 0x1ae456a84a90026 0x30fc21c83971886))) (q (q (w 0xf0c132862704be 0xf602780210b96 0x1e74436801314b9 0xf0c01e87a50e7e) (w 0x2c2c03280df0696 0x25c0978249020e 0x280404380eb01da 0x9b433480210b96)) (q (w 0x40278273119a 0xcc00f883b005e 0xd7c3c64013805a 0x4bc032803d0f3a) (w 0x3b4438824914c2 0x7c41d8a0101d6 0x19a4009878f0066 0xbc000804f04da)))) (q (q (q (w 0xbc41d80ab005a 0x241a009c01f0002 0x1e6436f86c30872 0x9941c086270f1a) (w 0x38c021805710e2 0x36400640138026 0x15ec03d81171882 0x27a00fc1290e26)) (q (w 0x7c000402f809a 0x32d4063401f805a 0x1c4c1a280670192 0x7c4168a0114c2) (w 0xb4094812b004e 0x4d4361401f8026 0x1e32016c3810dbe 0x21c4071802d0702))) (q (q (w 0x4c00f804300ae 0x1e2a00fc5130027 0x1ea016c773067e 0x7e0818001003e) (w 0x86436d846d0ec9 0x118c5ec801d12c2 0xf4c0228072803b 0x10d41f983810896)) (q (w 0x144445804916d6 0xf0c0fe878f003a 0x185c2fc85cb0cd2 0x434010826d0c12) (w 0x67c06680a90052 0x4ac530806500ee 0x7c00980010252 0x2b9a00ec10500aa))))) (q (q (q (q (w 0x26640f640338836 0xd0c019846306de 0x12c4028818f0862 0x33400982650cfa) (w 0x401680b30176 0x1dc161819f01ce 0x244041812f0212 0x402a8105003a)) (q (w 0x243c048401d803e 0x4c0518001020a 0x141c52f401d803a 0x1dc07884ed0076) (w 0x543b5401f8232 0x842f8807d00ba 0x2d342748950802b 0x32e41a1820b093a))) (q (q (w 0x67c00a802d8002 0x280400084b1003e 0x47400e80550026 0x1aba00ac013003a) (w 0x761b1818100be 0x7e1a1808f00f9 0x5406b802f025d 0x264094402f8002)) (q (w 0x5401780010012 0x7410b8bfe8013 0x302c0524015831e 0x1ba00ac0150e6e) (w 0xbe00480b70006 0x10bc25f801f0ed5 0x3164445823f07e6 0xc7430b85f10cba)))) (q (q (w 0xf54086802104ca 0xb406688810766 0xbc088811d0032 0x14000810b033e) (w 0x27c0098009016e 0x2400280030002 0x2b7c10580288007 0x1dc006819f0002)) (w 0x15405880b90072 0x4ac01380650142 0x9c00080c10252 0x2c1290256))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,46),(1,105563451973664),(2,1581210),(3,98967590600839),(5,104580127041835915645526042),(7,657604719695413264),(8,7707895071219119090643939093258300),(9,1835123),(10,62266763962518416826646560),(11,70730204155719030908911642),(13,14563565622),(14,5756032705081607839776),(15,6490965352396553123882978605654048),(16,432),(17,114),(18,38884340952091715727409053165152370714),(21,104580717175516689578188826),(24,792347518684064708554184384544),(26,442401),(27,8892384613398117736590),(29,1080993118353260714),(32,105563586428961),(33,1794203),(37,96722109214363367743430688),(40,981897976182669334),(41,1269899),(43,1286299),(44,8633769863861075230767),(48,1269907),(53,12617924778),(54,747788326878307762868287037468),(59,11946770586),(64,12684976283),(68,85768752603169),(70,1013415472898900000),(71,96722920708922994250342432),(72,7600707155339020124207),(73,16174817453),(77,129206441951376),(78,981897976182669337),(90,105563519238208),(101,851216066855305233),(108,12953428113),(114,927826744383086699),(116,131951798304880),(134,428),(139,1581237),(142,15101190301),(170,94018043199622),(171,98416089710726),(174,92918531571846),(175,95117554827398),(176,99515601338502),(196,132506923573455),(255,8855234387083904811055),(306,413),(310,420),(367,8855450584057825001616),(405,132505044328583),(442,463901001343385614),(448,63228093358106),(467,1085496168158019791),(513,12765709912188456771610),(600,227),(642,108207494796490164559937583),(701,1237131),(741,3547439),(760,3547457),(764,3514715),(789,1053922586415644778),(827,3449191),(901,8634058124477420011546),(1029,80273610948732),(1035,10335953035),(1041,15101264077),(1046,1695883),(1061,1558308699163549722),(1087,70730204160200089608994951),(1094,981870486714064929),(1114,13892763783),(1127,3506368),(1133,1085491220020134095),(1159,15100780689),(1190,1085491219147604103),(1219,12953452605),(1230,1080993118353457354),(1275,1558308699096301594),(1312,8670987648019868237962),(1313,123708950847630),(1328,98416425255046),(1342,1013429776818602129),(1361,123709689503900),(1420,12953551019),(1427,981899631557959818),(1442,104580717454789895864631322),(1459,98967590625448),(1465,16174817449),(1535,79169199742992),(1568,12953395345),(1578,129207717535951),(1609,702640711069343769),(1624,72846414721437680665166000)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2526951 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x243c1ba80890ed5 0x67c01a80650002 0x4c40b8a6100ee 0xc094812b004e) (w 0x3604d8009800a 0x4743648c930ed5 0xd41ba80090026 0x20b45308077033e)) (q (w 0x194094800d004e 0x400280030256 0x9c2bd80908007 0x409580090252) (w 0x4ac0138058800b 0xc002882d0252 0xb9c03540038002 0x55c0af815502c2))) (q (q (w 0xc030805700a6 0xf94593899c800b 0x14421884a71046 0x1403c812d019a) (w 0xc02180530962 0x55452040098026 0x3c065806a801b 0x3e05a815702aa)) (q (w 0x104520819f0029 0x10c02980010962 0x26004800300ae 0x2d12005c00b0db5) (w 0x842fc85f1011e 0x10c02b8017119e 0x11b43c5401581c6 0x2234015884b0dba)))) (q (q (q (w 0x129c012801a8033 0x17e400c801507ca 0x10c0718017119e 0x394405401580ae) (w 0x5400040178c56 0x5600480030026 0x2ffc10b80250119 0x38c009870b003a)) (q (w 0x10400080090086 0x260018057002a 0x560308053002d 0x3646208b671481) (w 0x45c001804300a6 0x3200bc0090962 0xc030804300a6 0x100c368400d8962))) (q (q (w 0x6c04e806d0d86 0x17e455182df0862 0x6601085cb021a 0x6e5b98093000d) (w 0x400b800d0032 0xc02b804301c6 0x360098009022e 0x45c06c8c41000d)) (q (w 0x38c00c8000800f 0x3400a800700ae 0x2400980030086 0x45c00680150036) (w 0x3a003c0030012 0x2a004c06100a6 0x17e42f88041003e 0x22c46780211486))))) (q (q (q (w 0x15c0718001000a 0x4c00380030086 0xe040258764800b 0x236c13284630bda) (w 0x29f402080e318aa 0xc02b80130086 0xc2005c007000a 0x19dc282808d13ee)) (q (w 0x132410585f90be2 0xd2c467802104da 0xcac4a680371962 0x38c00080090116) (w 0x15c0218a7d0082 0x4c00283d50006 0x2c62002c00b000e 0x12c401d40098102))) (q (q (w 0x440ff89868017 0x14c0af815d01d2 0x99433e806100ae 0x600180430002) (w 0x4045887f1169 0x1c53e80530016 0x2408b804300ae 0xe9a000c0030026)) (w 0x4c00280010312 0x8c00380030086 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h31 h43 h55 h59 h61 h76 h79 h80 h91 h95 h97 h111 h114 h123 h124 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u107 := (R u43 Z2170 43)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u124 (R u123 Z3045 123) 124) 127)
  have u115 := (R u127 (R u124 (R u123 Z3049 123) 124) 127)
  have good : Claims4 f s2526951 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1176 u95 95),(R (R (R Z2116 u97 97) u107 107) u121 121),Z3670⟩,⟨Z336,Z1355,Z2370,Z3875⟩,⟨(R u79 Z658 79),(R (R (R Z1656 u80 80) u95 95) u128 128),Z2778,Z3997⟩,⟨Z970,(R u34 Z1918 34),Z3325,Z4106⟩⟩,⟨⟨(R u65 Z115 65),Z1200,(R u43 Z2181 43),Z3739⟩,⟨(R Z400 u80 80),Z1447,(R (R Z2482 u111 111) u128 128),Z3906⟩,⟨(R Z721 u80 80),(R u43 Z1754 43),Z2901,Z4019⟩,⟨Z1025,(R Z1984 u55 55),Z3441,Z4137⟩⟩,⟨⟨(R u1 Z207 1),Z1227,(R Z2249 u60 60),Z3794⟩,⟨(R u65 Z452 65),(R (R Z1499 u95 95) u125 125),(R (R Z2615 u55 55) u59 59),(R Z3928 u76 76)⟩,⟨Z796,(R u98 Z1837 98),Z2972,(R Z4042 u91 91)⟩,⟨Z1064,Z2021,Z3536,(R (R Z4166 u121 121) u126 126)⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1283 u91 91) u121 121),(R (R Z2328 u111 111) u125 125),Z3829⟩,⟨Z590,Z1538,(R (R Z2721 u55 55) u61 61),Z3952⟩,⟨(R u82 Z903 82),Z1880,(R Z3198 u61 61),(R Z4064 u126 126)⟩,⟨(R u82 Z1108 82),Z2055,Z3591,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1181 u95 95) u119 119),(R u34 Z2131 34),Z3686⟩,⟨(R u79 Z343 79),(R (R Z1367 u31 31) u59 59),(R u63 (R u43 Z2388 43) 63),Z3882⟩,⟨Z664,(R u34 (R u1 Z1668 1) 34),(R (R Z2804 u114 114) u126 126),(R Z4005 u115 115)⟩,⟨(R u18 Z981 18),(R u98 Z1937 98),Z3333,(R Z4111 u121 121)⟩⟩,⟨⟨(R u65 Z126 65),Z1210,(R (R u43 Z2191 43) u59 59),Z3762⟩,⟨Z406,(R (R Z1469 u31 31) u61 61),Z2499,Z3913⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u43 Z1766 43),(R (R Z2909 u119 119) u128 128),Z4026⟩,⟨Z1038,(R (R Z2005 u111 111) u119 119),Z3471,Z4145⟩⟩,⟨⟨(R u65 Z221 65),Z1235,Z2276,Z3803⟩,⟨Z491,Z1503,Z2647,(R (R Z3934 u76 76) u115 115)⟩,⟨(R Z802 u15 15),(R u98 Z1841 98),(R (R (R Z3016 u114 114) u121 121) u126 126),(R (R Z4047 u91 91) u121 121)⟩,⟨Z1071,Z2029,Z3542,Z1071⟩⟩,⟨⟨Z306,(R u18 Z1299 18),Z2332,Z3837⟩,⟨Z637,Z1606,Z2736,(R Z3958 u121 121)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1893,(R u63 Z3235 63),Z4071⟩,⟨(R u82 Z1115 82),Z2060,Z3596,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨Z88,Z1186,(R u98 Z2148 98),Z3718⟩,⟨Z349,Z1399,(R u63 (R u43 Z2399 43) 63),Z3886⟩,⟨Z694,(R u34 (R Z1729 u2 2) 34),Z2874,Z4009⟩,⟨(R u82 Z998 82),(R u98 Z1948 98),Z3341,(R Z4127 u115 115)⟩⟩,⟨⟨(R u65 Z130 65),Z1215,Z2223,Z3773⟩,⟨(R u1 Z424 1),Z1479,(R (R (R (R Z2538 u97 97) u114 114) u115 115) u121 121),(R Z3918 u76 76)⟩,⟨Z788,(R u34 Z1802 34),Z2922,(R Z4031 u121 121)⟩,⟨Z1046,(R (R Z2010 u111 111) u119 119),Z3491,(R Z4154 u115 115)⟩⟩,⟨⟨(R u65 Z237 65),Z1245,(R Z2302 u61 61),Z3809⟩,⟨(R u43 Z522 43),Z1513,(R Z2673 u60 60),(R (R Z3939 u76 76) u126 126)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1860,(R u124 (R u123 Z3107 123) 124),Z4053⟩,⟨(R u18 Z1077 18),Z2042,Z3572,(R u18 Z1077 18)⟩⟩,⟨⟨Z319,(R u82 Z1316 82),Z2343,Z3848⟩,⟨(R u79 Z646 79),Z1623,(R Z2751 u125 125),(R Z3983 u91 91)⟩,⟨Z926,(R Z1901 u97 97),(R u63 Z3268 63),(R Z4076 u121 121)⟩,⟨Z1129,Z2074,Z3619,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1191,(R u98 Z2160 98),Z3724⟩,⟨Z378,Z1411,Z2458,Z3900⟩,⟨Z717,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2883 u55 55),(R Z4015 u126 126)⟩,⟨(R u82 Z1010 82),Z1965,Z3392,(R Z4132 u126 126)⟩⟩,⟨⟨Z186,Z1222,(R u43 Z2230 43),Z3787⟩,⟨(R u65 Z446 65),(R (R Z1495 u95 95) u125 125),(R u34 (R u18 Z2561 18) 34),(R (R Z3923 u76 76) u91 91)⟩,⟨Z792,(R u98 Z1826 98),(R (R Z2935 u59 59) u61 61),(R Z4036 u91 91)⟩,⟨Z1053,Z2016,Z3498,(R Z4159 u121 121)⟩⟩,⟨⟨Z261,Z1254,(R Z2324 u111 111),Z3817⟩,⟨Z571,Z1527,(R (R Z2696 u114 114) u115 115),Z3945⟩,⟨(R u82 (R u65 Z866 65) 82),Z1872,Z3194,(R Z4059 u115 115)⟩,⟨(R u18 Z1089 18),Z2047,Z3578,(R u18 Z1089 18)⟩⟩,⟨⟨(R u79 Z331 79),(R u82 Z1332 82),Z2359,Z3866⟩,⟨Z653,(R Z1631 u31 31),Z2756,Z3987⟩,⟨Z937,(R u34 Z1910 34),Z3317,(R Z4097 u121 121)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2089,Z3639,(R (R Z1153 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1177 u95 95) u119 119),Z2117,Z3682⟩,⟨(R u79 Z340 79),(R (R Z1363 u31 31) u59 59),(R Z2380 u126 126),Z3877⟩,⟨(R u79 Z659 79),(R (R (R Z1657 u80 80) u95 95) u128 128),Z2779,Z3998⟩,⟨(R u18 Z971 18),(R u34 Z1922 34),Z3327,(R Z4108 u115 115)⟩⟩,⟨⟨(R u65 Z116 65),Z1201,(R u43 Z2183 43),Z3741⟩,⟨(R Z403 u80 80),Z1452,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3908⟩,⟨(R Z723 u80 80),(R u43 Z1763 43),Z2904,Z4022⟩,⟨Z1027,Z1988,Z3456,(R Z4138 u121 121)⟩⟩,⟨⟨(R u1 Z211 1),Z1228,(R u124 Z2261 124),Z3799⟩,⟨Z460,Z1500,(R (R Z2616 u55 55) u59 59),(R Z3930 u76 76)⟩,⟨Z797,(R u98 Z1838 98),(R Z2989 u60 60),(R (R Z4044 u91 91) u115 115)⟩,⟨Z1065,Z2025,Z3538,Z1065⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1285 u91 91) u121 121),Z2329,Z3830⟩,⟨Z618,Z1540,(R (R Z2722 u55 55) u61 61),(R Z3955 u115 115)⟩,⟨(R u82 Z906 82),Z1881,(R Z3199 u61 61),Z4067⟩,⟨(R u82 Z1109 82),Z2056,Z3593,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1182,(R u34 Z2132 34),Z3688⟩,⟨(R u79 Z344 79),Z1394,(R u63 Z2390 63),Z3883⟩,⟨Z669,(R u34 (R u1 Z1669 1) 34),(R (R Z2805 u114 114) u126 126),(R Z4006 u115 115)⟩,⟨(R u18 Z983 18),(R u98 Z1942 98),Z3335,(R Z4113 u126 126)⟩⟩,⟨⟨(R u65 Z127 65),Z1211,(R (R u43 Z2193 43) u59 59),Z3763⟩,⟨(R u1 Z417 1),(R (R Z1470 u31 31) u61 61),Z2511,Z3914⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z1779,(R (R Z2910 u119 119) u128 128),(R Z4028 u115 115)⟩,⟨Z1039,(R Z2006 u111 111),Z3472,(R Z4147 u121 121)⟩⟩,⟨⟨(R u65 Z231 65),Z1236,(R Z2297 u61 61),Z3805⟩,⟨(R (R Z509 u66 66) u76 76),Z1504,Z2653,(R Z3935 u76 76)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1852,(R u124 (R u123 Z3099 123) 124),(R (R Z4049 u91 91) u126 126)⟩,⟨Z1072,Z2031,Z3543,Z1072⟩⟩,⟨⟨Z307,(R u18 Z1302 18),Z2333,Z3840⟩,⟨Z638,Z1617,(R (R Z2747 u119 119) u125 125),(R Z3960 u126 126)⟩,⟨Z917,Z1894,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R Z4073 u115 115)⟩,⟨(R u82 Z1119 82),Z2064,Z3613,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1187,(R u98 Z2151 98),Z3719⟩,⟨Z353,Z1400,Z2435,(R Z3895 u76 76)⟩,⟨Z695,(R u98 Z1735 98),Z2875,Z4010⟩,⟨(R u82 Z1000 82),(R u98 Z1949 98),Z3349,Z4128⟩⟩,⟨⟨Z146,Z1216,(R u43 Z2224 43),Z3774⟩,⟨(R u65 Z434 65),Z1481,(R u34 (R u18 Z2551 18) 34),(R Z3920 u76 76)⟩,⟨Z789,(R u34 Z1810 34),Z2932,(R Z4033 u126 126)⟩,⟨Z1048,Z2011,Z3493,(R (R Z4155 u115 115) u121 121)⟩⟩,⟨⟨(R u65 Z238 65),Z1247,Z2311,Z3810⟩,⟨(R u43 Z528 43),Z1516,(R u124 Z2690 124),Z3942⟩,⟨(R u82 (R u65 Z859 65) 82),Z1866,(R (R u124 Z3123 124) u128 128),Z4055⟩,⟨(R u18 Z1081 18),Z2043,Z3574,(R u18 Z1081 18)⟩⟩,⟨⟨(R Z322 u15 15),(R u82 Z1319 82),Z2345,Z3849⟩,⟨(R u79 Z647 79),(R Z1628 u31 31),(R (R Z2752 u119 119) u125 125),(R Z3984 u91 91)⟩,⟨Z934,(R Z1903 u97 97),(R u63 Z3272 63),(R Z4078 u126 126)⟩,⟨Z1130,(R u43 Z2076 43),Z3620,Z1130⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1192,Z2166,Z3725⟩,⟨Z382,(R Z1420 u60 60),Z2459,(R Z3901 u91 91)⟩,⟨(R Z718 u80 80),Z1746,(R Z2884 u55 55),(R Z4016 u126 126)⟩,⟨(R u82 Z1011 82),(R Z1979 u55 55),Z3397,Z4133⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),Z1223,(R u43 Z2232 43),Z3789⟩,⟨(R u65 Z447 65),(R (R Z1496 u95 95) u125 125),Z2597,(R Z3924 u76 76)⟩,⟨Z793,(R u98 Z1827 98),(R (R Z2938 u59 59) u61 61),(R Z4038 u91 91)⟩,⟨Z1057,Z2017,Z3517,(R Z4161 u126 126)⟩⟩,⟨⟨Z262,Z1260,(R (R Z2325 u111 111) u125 125),Z3823⟩,⟨Z575,Z1528,Z2700,Z3946⟩,⟨(R u18 (R Z900 u2 2) 18),Z1874,Z3195,Z4060⟩,⟨(R u18 Z1094 18),Z2051,Z3579,(R u18 Z1094 18)⟩⟩,⟨⟨Z332,Z1337,Z2362,Z3868⟩,⟨Z654,Z1643,Z2761,Z3988⟩,⟨Z940,(R u34 Z1911 34),Z3318,(R Z4101 u126 126)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2097,Z3641,(R (R Z1154 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1179 u95 95) u119 119),(R u34 Z2125 34),Z3683⟩,⟨(R u79 Z341 79),(R (R Z1364 u31 31) u59 59),(R Z2381 u126 126),Z3880⟩,⟨(R u79 Z660 79),(R u34 (R u1 Z1663 1) 34),Z2782,Z3999⟩,⟨(R u18 Z972 18),(R u98 Z1932 98),Z3328,Z4109⟩⟩,⟨⟨(R u65 Z118 65),Z1202,(R u43 Z2185 43),Z3756⟩,⟨(R Z404 u80 80),Z1455,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3909⟩,⟨(R u79 Z761 79),(R u43 Z1764 43),(R (R Z2906 u119 119) u128 128),Z4024⟩,⟨Z1032,Z1991,Z3458,(R Z4140 u126 126)⟩⟩,⟨⟨(R u1 Z212 1),Z1229,(R u124 Z2266 124),Z3800⟩,⟨Z471,Z1501,(R (R Z2619 u55 55) u59 59),(R Z3931 u76 76)⟩,⟨(R Z798 u15 15),(R u98 Z1839 98),(R Z2991 u60 60),(R Z4045 u91 91)⟩,⟨Z1069,Z2026,Z3539,Z1069⟩⟩,⟨⟨Z300,Z1288,Z2330,Z3833⟩,⟨Z627,(R Z1551 u126 126),(R (R Z2724 u55 55) u61 61),Z3956⟩,⟨(R u82 Z907 82),Z1886,(R Z3200 u61 61),Z4069⟩,⟨(R u82 Z1113 82),Z2057,Z3594,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1184,(R u34 Z2134 34),Z3706⟩,⟨Z345,Z1395,(R u63 (R u43 Z2394 43) 63),Z3884⟩,⟨Z671,(R u34 Z1719 34),Z2859,Z4007⟩,⟨(R u18 Z985 18),(R u98 Z1943 98),Z3337,Z4124⟩⟩,⟨⟨(R u65 Z128 65),Z1212,(R (R u43 Z2195 43) u59 59),Z3765⟩,⟨(R u1 Z420 1),(R (R Z1471 u31 31) u61 61),Z2512,(R Z3915 u121 121)⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R (R (R Z1796 u97 97) u107 107) u115 115),(R Z2911 u128 128),Z4029⟩,⟨Z1043,(R (R Z2008 u111 111) u119 119),Z3488,(R Z4151 u126 126)⟩⟩,⟨⟨(R u65 Z232 65),Z1239,(R Z2299 u61 61),Z3806⟩,⟨Z512,Z1507,Z2654,(R Z3936 u76 76)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1854,(R u124 (R u123 Z3105 123) 124),Z4050⟩,⟨Z1074,Z2039,Z3546,Z1074⟩⟩,⟨⟨Z310,(R u18 Z1303 18),Z2339,Z3842⟩,⟨(R Z640 u15 15),Z1618,(R (R Z2748 u119 119) u125 125),Z3981⟩,⟨Z922,Z1898,(R u63 Z3266 63),Z4074⟩,⟨(R u82 Z1120 82),(R u43 Z2065 43),Z3614,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1188,(R u98 Z2154 98),Z3721⟩,⟨Z375,Z1402,Z2448,Z3896⟩,⟨Z705,(R u98 Z1736 98),(R Z2880 u55 55),(R Z4011 u121 121)⟩,⟨(R u82 Z1007 82),Z1958,Z3372,Z4129⟩⟩,⟨⟨Z158,Z1217,(R u43 Z2227 43),Z3784⟩,⟨(R u65 Z437 65),Z1490,(R u34 (R u18 Z2557 18) 34),(R Z3921 u76 76)⟩,⟨Z790,(R u34 Z1811 34),(R (R Z2933 u59 59) u61 61),(R Z4034 u91 91)⟩,⟨Z1051,Z2013,Z3495,(R (R Z4157 u115 115) u126 126)⟩⟩,⟨⟨(R u65 Z239 65),Z1248,Z2320,Z3813⟩,⟨(R u43 Z532 43),Z1519,(R u124 Z2691 124),Z3943⟩,⟨(R u82 (R u65 Z862 65) 82),Z1867,Z3188,Z4056⟩,⟨(R u18 Z1083 18),Z2045,Z3575,(R u18 Z1083 18)⟩⟩,⟨⟨(R u79 Z328 79),(R u82 Z1325 82),Z2356,Z3854⟩,⟨(R u79 Z648 79),(R Z1629 u31 31),Z2753,Z3985⟩,⟨Z935,Z1905,(R u63 Z3273 63),Z4085⟩,⟨Z1141,(R u43 Z2077 43),Z3632,Z1141⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1196,(R u43 Z2172 43),Z3735⟩,⟨Z383,(R u124 Z1433 124),Z2460,Z3902⟩,⟨(R Z719 u80 80),(R u43 Z1751 43),Z2897,(R Z4017 u91 91)⟩,⟨(R u82 Z1012 82),(R Z1982 u55 55),Z3399,(R Z4135 u115 115)⟩⟩,⟨⟨(R u1 Z205 1),Z1225,Z2236,Z3791⟩,⟨(R u65 Z449 65),(R (R Z1497 u95 95) u125 125),Z2598,(R Z3925 u76 76)⟩,⟨Z794,(R u98 Z1829 98),Z2965,(R Z4040 u91 91)⟩,⟨Z1058,Z2019,Z3521,(R Z4162 u121 121)⟩⟩,⟨⟨(R Z270 u2 2),Z1267,(R (R Z2326 u111 111) u125 125),Z3826⟩,⟨Z585,Z1529,Z2710,Z3949⟩,⟨(R u82 Z901 82),Z1875,Z3196,Z4061⟩,⟨(R u82 Z1103 82),Z2052,Z3582,(R u82 Z1103 82)⟩⟩,⟨⟨(R u79 Z334 79),Z1343,Z2364,Z3873⟩,⟨(R u79 Z656 79),(R (R Z1654 u95 95) u128 128),Z2762,Z3993⟩,⟨(R (R Z967 u91 91) u115 115),(R u34 Z1916 34),Z3319,Z4104⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2112 u97 97) u107 107),Z3661,(R (R Z1155 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z1180 u95 95) u119 119),(R u34 Z2128 34),Z3684⟩,⟨Z342,(R (R Z1366 u31 31) u59 59),(R u63 Z2385 63),Z3881⟩,⟨Z663,(R u34 (R u1 Z1666 1) 34),Z2783,Z4000⟩,⟨(R u18 Z974 18),(R u98 Z1936 98),Z3331,Z4110⟩⟩,⟨⟨(R u65 Z125 65),Z1205,(R u43 Z2188 43),Z3758⟩,⟨(R Z405 u80 80),Z1464,(R (R (R Z2486 u80 80) u111 111) u128 128),(R Z3912 u115 115)⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z1765,(R (R Z2907 u119 119) u128 128),Z4025⟩,⟨Z1037,Z1997,Z3470,Z4143⟩⟩,⟨⟨(R u1 Z213 1),Z1231,(R (R Z2271 u76 76) u107 107),Z3801⟩,⟨Z472,Z1502,(R (R Z2620 u55 55) u59 59),(R Z3932 u76 76)⟩,⟨(R Z801 u15 15),(R u98 Z1840 98),(R u124 Z3007 124),(R Z4046 u91 91)⟩,⟨Z1070,Z2028,Z3540,Z1070⟩⟩,⟨⟨Z303,(R u18 Z1297 18),Z2331,Z3835⟩,⟨Z628,(R Z1552 u126 126),(R (R Z2726 u55 55) u61 61),Z3957⟩,⟨(R u82 Z910 82),Z1892,(R Z3201 u61 61),Z4070⟩,⟨(R u82 Z1114 82),Z2059,Z3595,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1185,(R u98 Z2145 98),Z3716⟩,⟨(R u79 Z346 79),Z1397,(R u63 Z2396 63),Z3885⟩,⟨Z681,(R u34 Z1720 34),Z2872,Z4008⟩,⟨(R u82 Z997 82),(R u98 Z1944 98),Z3339,Z4125⟩⟩,⟨⟨(R u65 Z129 65),Z1213,(R (R u43 Z2196 43) u59 59),Z3771⟩,⟨(R u1 Z421 1),(R (R Z1473 u31 31) u61 61),Z2513,(R Z3917 u126 126)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1799,Z2921,Z4030⟩,⟨Z1044,(R (R Z2009 u111 111) u119 119),Z3489,(R Z4153 u115 115)⟩⟩,⟨⟨(R u65 Z233 65),Z1242,(R Z2300 u61 61),Z3808⟩,⟨(R u43 Z516 43),Z1510,(R Z2671 u60 60),(R (R Z3937 u76 76) u121 121)⟩,⟨(R u18 (R u1 Z838 1) 18),Z1855,(R u124 (R u123 Z3106 123) 124),Z4051⟩,⟨Z1076,Z2040,Z3560,Z1076⟩⟩,⟨⟨Z316,(R u18 Z1306 18),Z2341,Z3847⟩,⟨(R u79 Z645 79),Z1620,(R (R Z2750 u119 119) u125 125),Z3982⟩,⟨Z924,(R Z1900 u97 97),(R u63 Z3267 63),Z4075⟩,⟨Z1126,(R u43 Z2067 43),Z3617,Z1126⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1190,(R u98 Z2158 98),Z3722⟩,⟨Z377,Z1406,Z2453,Z3899⟩,⟨Z707,(R u98 Z1739 98),(R Z2881 u55 55),(R Z4012 u121 121)⟩,⟨(R u82 Z1009 82),Z1962,Z3384,(R Z4130 u121 121)⟩⟩,⟨⟨Z159,Z1218,(R u43 Z2228 43),Z3786⟩,⟨(R u65 Z443 65),(R Z1494 u95 95),(R u34 (R u18 Z2560 18) 34),(R Z3922 u76 76)⟩,⟨Z791,(R u34 Z1813 34),(R (R Z2934 u59 59) u61 61),(R Z4035 u91 91)⟩,⟨Z1052,Z2014,Z3496,Z4158⟩⟩,⟨⟨Z249,Z1251,(R (R Z2323 u111 111) u125 125),Z3816⟩,⟨(R (R (R Z562 u76 76) u91 91) u107 107),Z1520,Z2692,(R Z3944 u91 91)⟩,⟨(R u82 (R u65 Z864 65) 82),Z1868,Z3190,Z4057⟩,⟨(R u18 Z1088 18),Z2046,Z3577,(R u18 Z1088 18)⟩⟩,⟨⟨Z330,(R u82 Z1331 82),Z2357,Z3861⟩,⟨Z650,(R Z1630 u31 31),Z2755,Z3986⟩,⟨Z936,(R u34 Z1906 34),(R u63 Z3274 63),Z4095⟩,⟨(R (R Z1151 u31 31) u55 55),(R u43 Z2080 43),Z3635,(R (R Z1151 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨Z113,Z1197,(R u43 Z2179 43),Z3737⟩,⟨Z389,(R u124 Z1438 124),Z2472,Z3903⟩,⟨(R Z720 u80 80),Z1752,Z2898,Z4018⟩,⟨Z1023,(R Z1983 u55 55),Z3437,Z4136⟩⟩,⟨⟨(R u1 Z206 1),Z1226,Z2241,Z3792⟩,⟨(R u65 Z450 65),(R Z1498 u125 125),Z2604,(R Z3926 u76 76)⟩,⟨Z795,(R u98 Z1836 98),Z2971,(R Z4041 u91 91)⟩,⟨Z1063,Z2020,Z3524,(R Z4164 u126 126)⟩⟩,⟨⟨Z276,(R Z1282 u91 91),(R Z2327 u125 125),Z3827⟩,⟨Z588,Z1532,Z2719,Z3951⟩,⟨(R u82 Z902 82),Z1877,Z3197,(R Z4062 u121 121)⟩,⟨(R u82 Z1107 82),Z2054,Z3589,(R u82 Z1107 82)⟩⟩,⟨⟨(R u79 Z335 79),Z1349,Z2368,Z3874⟩,⟨(R u79 Z657 79),(R (R (R Z1655 u80 80) u95 95) u128 128),Z2776,Z3994⟩,⟨(R (R Z969 u91 91) u115 115),(R u34 Z1917 34),Z3323,Z4105⟩,⟨Z1158,(R (R (R Z2114 u97 97) u107 107) u121 121),Z3665,Z1158⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
