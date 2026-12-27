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
private def s2526951 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1360112928808026126) (lf 7718215763) (lf 3506491)) (node (lf 13892722831) (lf 16443220149) (lf 120410617757850) (lf 3178869)) (node (lf 102814874558611) (lf 11806208974138999439392) (lf 16175145161) (lf 1335350)) (node (lf 1384489) (lf 6241755211) (lf 1908953) (lf 123159127523406))) (node (node (lf 11208302727) (lf 62125695688721) (lf 14564368595) (lf 3440975)) (node (lf 7674638247921714299016) (lf 12953526453) (lf 14832853197) (lf 3539327)) (node (lf 990878240020267148) (lf 1745097) (lf 62129722712141) (lf 933923)) (node (lf 8560118009301034123400) (lf 44535523139655) (lf 25636634718) (lf 15033319520))) (node (node (lf 5033287691) (lf 132504104607913) (lf 1540282755513466902) (lf 3539291)) (node (lf 14161240211) (lf 103366643761306) (lf 53332555800609) (lf 286744)) (node (lf 35736342700049) (lf 7047094345) (lf 62129722695761) (lf 548918)) (node (lf 129205167038635) (lf 53331750412365) (lf 3211535) (lf 129205167038635))) (node (node (lf 918828891648401546) (lf 63225878437907) (lf 51133398278219) (lf 3391851)) (node (lf 31337759301641) (lf 12685107381) (lf 106994141352965631956762658) (lf 10940022812)) (node (lf 1417385) (lf 50033081278475) (lf 132506990543024) (lf 131953878499386)) (node (lf 11879686315) (lf 132505178595529) (lf 3359023) (lf 11879686315)))) (node (node (node (lf 1204363) (lf 96768768688294) (lf 7718199315) (lf 3375425)) (node (lf 113811198697611) (lf 1396146674501828630) (lf 53332555816989) (lf 3342709)) (node (lf 12550627467) (lf 11806492703664302850080) (lf 1925227) (lf 12886237248)) (node (lf 3825606697) (lf 7315628109) (lf 16443580601) (lf 131955220676686))) (node (node (lf 13355835527) (lf 106114751783085) (lf 16443449557) (lf 3359063)) (node (lf 1204243) (lf 33539064487979) (lf 123709890928797) (lf 95667175669776)) (node (lf 10403111055) (lf 5302198343) (lf 16175177963) (lf 105564793733166)) (node (lf 58827831877675) (lf 12322848423588720623630) (lf 3162371) (lf 15704342630))) (node (node (lf 9597722763) (lf 8855234388183685070992) (lf 6510288981) (lf 3490145)) (node (lf 98966516703378) (lf 35738222026797) (lf 106389051217826615441096736) (lf 12482723864)) (node (lf 319523) (lf 15638012103) (lf 62129454063665) (lf 827446)) (node (lf 129205167022219) (lf 62127843434569) (lf 3162395) (lf 129205167022219))) (node (node (lf 25839664226315) (lf 98968060313746) (lf 12765570287955625001034) (lf 3539307)) (node (lf 84628054252200188107210760) (lf 12953559221) (lf 860261) (lf 105563585773596)) (node (lf 1368103) (lf 120410416455883) (lf 63228563054643) (lf 119859653066816)) (node (lf 15906250925) (lf 132505178595473) (lf 3506479) (lf 15906250925)))) (node (node (node (lf 1105927) (lf 96218677297294) (lf 14228807826) (lf 3547567)) (node (lf 13892968591) (lf 35737953558581) (lf 53332555702301) (lf 3219847)) (node (lf 120409073868939) (lf 12953551024) (lf 1630361895557480490) (lf 15033172003)) (node (lf 12416524455) (lf 15906480331) (lf 16443613373) (lf 14630568026))) (node (node (lf 13745036271623) (lf 132503030849705) (lf 5973368903) (lf 3490135)) (node (lf 3422773267) (lf 1414163272303001626) (lf 14832803997) (lf 113259361976336)) (node (lf 1228942) (lf 56630151012359) (lf 15906726061) (lf 123156980039726)) (node (lf 58827831861259) (lf 114912858267791) (lf 3326211) (lf 15704408170))) (node (node (lf 13624270987) (lf 1466419) (lf 5973286937) (lf 3342691)) (node (lf 30238247673863) (lf 35738221977629) (lf 123709890961617) (lf 14630469656)) (node (lf 1368227) (lf 15638143177) (lf 13577380161132188794928) (lf 933942)) (node (lf 8633913990596238000266) (lf 62128917192781) (lf 3227941) (lf 8633913990596238000266))) (node (node (lf 43433863536651) (lf 7852204085) (lf 121510733439179) (lf 3285391)) (node (lf 50031738724379) (lf 12685058205) (lf 1612345848116297798) (lf 10469810204)) (node (lf 30239724199943) (lf 120410416439435) (lf 1666395090623021106) (lf 128655746220096)) (node (lf 1433647) (lf 132506252353737) (lf 3424567) (lf 1433647)))) (node (node (node (lf 2617434119) (lf 35737416622121) (lf 6241820755) (lf 3342661)) (node (lf 82209907429036952849072136) (lf 31339772715033) (lf 15101305051) (lf 3408255)) (node (lf 51131384602653) (lf 680003) (lf 129758144315562) (lf 15704342563)) (node (lf 15637815465) (lf 14027432077) (lf 16376496316) (lf 15033213024))) (node (node (lf 109962438189190) (lf 106114751766673) (lf 6376022039) (lf 3391835)) (node (lf 10403111059) (lf 103916399583387) (lf 778331) (lf 128652524994576)) (node (lf 53328528777241) (lf 1646665) (lf 15906480301) (lf 131953073193006)) (node (lf 102816082665643) (lf 114363102478478) (lf 3482023) (lf 102816082665643))) (node (node (lf 7453250302387237781643) (lf 63225475784723) (lf 15101272277) (lf 3211625)) (node (lf 10134634630) (lf 106115557187757) (lf 15101264080) (lf 15704342552)) (node (lf 10773348927599370633250) (lf 1663051) (lf 132507057660081) (lf 123157785346106)) (node (lf 7315234859) (lf 123709085573325) (lf 3162407) (lf 7315234859))) (node (node (lf 113809185431691) (lf 16443154611) (lf 120960977617098) (lf 3424627)) (node (lf 10537361555) (lf 35738222010417) (lf 1908841) (lf 10469916700)) (node (lf 88859811084653856798556166) (lf 1053955576194228362) (lf 2007221) (lf 15033172035)) (node (lf 25841409253391) (lf 8265082710607389065360) (lf 3359035) (lf 25841409253391))))) (node (node (node (node (lf 1138823) (lf 97318524510351) (lf 63227623530515) (lf 3522875)) (node (lf 113811198713999) (lf 31339772796967) (lf 1810525) (lf 3195253)) (node (lf 120409073885339) (lf 11806492703664571351088) (lf 16175145129) (lf 12482723875)) (node (lf 3288670247) (lf 7315497035) (lf 1908921) (lf 13825253454))) (node (node (lf 13355786375) (lf 62126769446957) (lf 14832804051) (lf 3457359)) (node (lf 936845489248256140) (lf 12953526441) (lf 121510733389981) (lf 9663873040)) (node (lf 990895282651873428) (lf 1745101) (lf 62129722712109) (lf 1335410)) (node (lf 1400875) (lf 44535523139599) (lf 8657969249) (lf 835685))) (node (node (lf 2885902347) (lf 132503030800529) (lf 1540282755513368598) (lf 3244381)) (node (lf 14161436819) (lf 102816283967642) (lf 70925010280529) (lf 1335320)) (node (lf 53328528744465) (lf 7047159881) (lf 62129722695729) (lf 13825065014)) (node (lf 102816082649227) (lf 62127843434573) (lf 3375377) (lf 102816082649227))) (node (node (lf 918828892453707914) (lf 102816485367955) (lf 51133398278171) (lf 3441003)) (node (lf 48932092846103) (lf 12685107373) (lf 106994141370980030466244642) (lf 95667980976156)) (node (lf 1482921) (lf 58829174300683) (lf 132506722107568) (lf 12483182650)) (node (lf 12684992683) (lf 114912858284177) (lf 3408175) (lf 12684992683)))) (node (node (node (lf 1335435) (lf 792729753094504590) (lf 63228026183699) (lf 3473729)) (node (lf 11745222791) (lf 1396146674501730326) (lf 51133398294557) (lf 3252619)) (node (lf 14698111115) (lf 106115557171377) (lf 1630362445917470794) (lf 13825761358)) (node (lf 7046832169) (lf 100344827939109294114947084) (lf 16443449529) (lf 13825359950))) (node (node (lf 11208417415) (lf 97318524526737) (lf 14564368533) (lf 3408215)) (node (lf 1812127763) (lf 33539064422427) (lf 15101305037) (lf 9664118800)) (node (lf 10335993998) (lf 6912811079) (lf 132507057873101) (lf 11677491246)) (node (lf 32438747488267) (lf 12322848423588720590862) (lf 3187075) (lf 16107044966))) (node (node (lf 13624254603) (lf 8855301943827497320592) (lf 5973385241) (lf 3514795)) (node (lf 116560313360530) (lf 35738222026781) (lf 106390194929471084095537184) (lf 12885426200)) (node (lf 352291) (lf 13490512009) (lf 13577380161132188991568) (lf 835638)) (node (lf 6862972516324592599178) (lf 62128917192783) (lf 3375389) (lf 6862972516324592599178))) (node (node (lf 25839664226311) (lf 1482805) (lf 12765570287955625000986) (lf 3178861)) (node (lf 1269787) (lf 106115557073053) (lf 893029) (lf 113260167282716)) (node (lf 30239724216359) (lf 129206509478091) (lf 1666395641519816786) (lf 123158187999296)) (node (lf 12684992653) (lf 132506252353741) (lf 3522863) (lf 12684992653)))) (node (node (node (lf 1543626759) (lf 1450033) (lf 119860996235410) (lf 3178821)) (node (lf 7600842263877932630150) (lf 31339772813337) (lf 12839352759550854397980) (lf 3416479)) (node (lf 8043618171440365453450) (lf 12953518256) (lf 130307900137643) (lf 15033720928)) (node (lf 15637749927) (lf 13758980237) (lf 16443482301) (lf 128657491050586))) (node (node (lf 40133852274697) (lf 106114751783057) (lf 5973368855) (lf 3539287)) (node (lf 5570256915) (lf 1414163272302936090) (lf 14832738461) (lf 119856431841296)) (node (lf 10335993998) (lf 6912794631) (lf 16175177933) (lf 11677769774)) (node (lf 90067113590792198824411146) (lf 113813078204559) (lf 3350935) (lf 16107061360))) (node (node (lf 11476885643) (lf 32439284441139) (lf 53332287332377) (lf 3408231)) (node (lf 3691192343) (lf 35738221912093) (lf 123709823844560) (lf 15033171992)) (node (lf 1400995) (lf 14564270217) (lf 13577380161131920359472) (lf 105565599039546)) (node (lf 1417261) (lf 53331750395921) (lf 3260709) (lf 1417261))) (node (node (lf 43433863536647) (lf 7852236853) (lf 121510733439131) (lf 3375473)) (node (lf 50031738707987) (lf 12684992669) (lf 1612345848116297766) (lf 10469818396)) (node (lf 56628540203047) (lf 129206509461643) (lf 2007157) (lf 131954281152576)) (node (lf 26941189349415) (lf 123709085524113) (lf 3473719) (lf 26941189349415)))) (node (node (node (lf 4764917767) (lf 26941189333009) (lf 7852433491) (lf 3162443)) (node (lf 97316511015053) (lf 35737953542169) (lf 123709890977949) (lf 3441023)) (node (lf 85835946946058649289785356) (lf 811075) (lf 1062978719843958954) (lf 15704809578)) (node (lf 12416524425) (lf 15906611405) (lf 16376365244) (lf 15033221216))) (node (node (lf 1138699) (lf 132504104607917) (lf 5570617367) (lf 3440987)) (node (lf 12013723795) (lf 846779546229620890) (lf 6376087631) (lf 131951059927056)) (node (lf 35736342732817) (lf 5973286983) (lf 1080994218401956012) (lf 11677876270)) (node (lf 96218878664843) (lf 114363102445710) (lf 3514795) (lf 96218878664843))) (node (node (lf 15944059559947) (lf 32439284424723) (lf 15101272265) (lf 3260777)) (node (lf 31337759301653) (lf 106115557187741) (lf 1859683) (lf 16107044888)) (node (lf 1384611) (lf 50033081294923) (lf 132506789224625) (lf 12483076154)) (node (lf 4094042157) (lf 132505178595533) (lf 3162411) (lf 4094042157))) (node (node (lf 9731956871) (lf 12685090997) (lf 120960977617050) (lf 3473779)) (node (lf 10537361547) (lf 35738222010401) (lf 62129454243881) (lf 11677319203)) (node (lf 96218610196615) (lf 1053962173263995018) (lf 2007273) (lf 16107044931)) (node (lf 1360113478899417126) (lf 8855378520966094717072) (lf 3391803) (lf 1360113478899417126))))) (node (node (node (node (lf 1204359) (lf 96218744414351) (lf 7718264915) (lf 3277117)) (node (lf 11745222795) (lf 30239992635415) (lf 53332555817045) (lf 3277173)) (node (lf 12550627475) (lf 11806492703664571351072) (lf 132506789159081) (lf 12483584058)) (node (lf 3825541159) (lf 6241787981) (lf 1777849) (lf 13825261646))) (node (node (lf 10134610055) (lf 62126769446953) (lf 16443416787) (lf 3490127)) (node (lf 936845489248256136) (lf 105565532881064) (lf 14832853149) (lf 85771570872336)) (node (lf 990895282651873420) (lf 14228750536) (lf 13429720636300764741676) (lf 11677384750)) (node (lf 32438747504683) (lf 44535523106831) (lf 8657969217) (lf 16107044965))) (node (node (lf 5033385995) (lf 132504104607889) (lf 1540282755110715414) (lf 3318163)) (node (lf 15944596496403) (lf 1548349) (lf 53332287299617) (lf 11677319192)) (node (lf 53330676293657) (lf 14027399367) (lf 70926084186193) (lf 14630469686)) (node (lf 129205167055019) (lf 44535523155985) (lf 3490065) (lf 129205167055019))) (node (node (lf 918828892453732493) (lf 837768498751226002) (lf 51133398212635) (lf 3457387)) (node (lf 48932092911641) (lf 12685107357) (lf 1859746) (lf 10469425180)) (node (lf 1482925) (lf 58829979607051) (lf 1085497268139327664) (lf 12885450816)) (node (lf 15906218155) (lf 132506252353743) (lf 3440943) (lf 15906218155)))) (node (node (node (lf 1335443) (lf 96768768688270) (lf 120410819158163) (lf 3506497)) (node (lf 13892706439) (lf 1396146124410372118) (lf 51133398229021) (lf 3449251)) (node (lf 14698373275) (lf 106115490054320) (lf 1630362445917470762) (lf 14630469667)) (node (lf 7046897705) (lf 14027432139) (lf 134155989614776) (lf 123159932829786))) (node (node (lf 13355901063) (lf 132503030849709) (lf 16443482325) (lf 3424599)) (node (lf 3422740499) (lf 32439015923739) (lf 123709890863261) (lf 102264245534736)) (node (lf 1261718) (lf 6912860231) (lf 132507057873069) (lf 113261375242286)) (node (lf 58827831894059) (lf 12322848423038629232654) (lf 3195139) (lf 933990))) (node (node (lf 10403045515) (lf 8855301943827497287824) (lf 6510288969) (lf 3162467)) (node (lf 1237015) (lf 33539064504349) (lf 106390194929471084095471648) (lf 548888)) (node (lf 417827) (lf 14564335817) (lf 13577380161132188991536) (lf 15704342582)) (node (lf 8633913991695816810658) (lf 53331750412305) (lf 3178789) (lf 8633913991695816810658))) (node (node (lf 43431850270727) (lf 7852171315) (lf 12765570287955624935450) (lf 3244397)) (node (lf 32437539397651) (lf 12953559213) (lf 958565) (lf 119857237147676)) (node (lf 56628003282983) (lf 129207314784459) (lf 1666395641519816754) (lf 12885729344)) (node (lf 15906349229) (lf 123709085556881) (lf 3359031) (lf 15906349229)))) (node (node (node (lf 2617368583) (lf 35737416622125) (lf 14631461010) (lf 3227973)) (node (lf 1187857) (lf 35737953558569) (lf 123709890978005) (lf 3359103)) (node (lf 1286173) (lf 581699) (lf 129758144512202) (lf 835619)) (node (lf 12416589993) (lf 14832771277) (lf 15906611389) (lf 131956025983066))) (node (node (lf 110512261177481) (lf 132504104607919) (lf 5973270551) (lf 3178841)) (node (lf 10134659219) (lf 1414162721943142426) (lf 794719) (lf 123154966773776)) (node (lf 18143888220177) (lf 113812943986823) (lf 16175177901) (lf 11677777966)) (node (lf 90068884478223274941366282) (lf 114363102478534) (lf 3416479) (lf 90068884478223274941366282))) (node (node (lf 13624369291) (lf 63225610018867) (lf 53332287234073) (lf 3424615)) (node (lf 3691175955) (lf 11658617006051033448476) (lf 15101296856) (lf 827416)) (node (lf 1466531) (lf 15638012041) (lf 132507057856721) (lf 113262180548666)) (node (lf 3288703019) (lf 62128917192777) (lf 3309861) (lf 3288703019))) (node (node (lf 9961593089371192508422) (lf 12416622771) (lf 121510733373595) (lf 3482023)) (node (lf 50031738707979) (lf 7084401006900703232156) (lf 1612345848116068390) (lf 128653330300956)) (node (lf 56628003266567) (lf 129207314768011) (lf 1675403389523623988) (lf 12885835840)) (node (lf 26941189349391) (lf 132505178546321) (lf 3522871) (lf 26941189349391)))) (node (node (node (lf 9597689991) (lf 35737416622097) (lf 6241853525) (lf 3391821)) (node (lf 114908697059469) (lf 35737953443865) (lf 14832853205) (lf 3473791)) (node (lf 103914386186381) (lf 11953940565911115726914) (lf 129207784521898) (lf 16107044899)) (node (lf 15637881001) (lf 15906480269) (lf 15839494332) (lf 128657893703776))) (node (node (lf 1812062219) (lf 132503030833297) (lf 6375923735) (lf 3473755)) (node (lf 14161207443) (lf 103366643826858) (lf 778319) (lf 9664610320)) (node (lf 53328528777233) (lf 7047028807) (lf 1974385) (lf 12482723894)) (node (lf 129204361732267) (lf 113813011087502) (lf 3547567) (lf 129204361732267))) (node (node (lf 24740957921293) (lf 63225878470707) (lf 123159866671304) (lf 3309929)) (node (lf 31338296188951) (lf 12953559227) (lf 63229100089443) (lf 933912)) (node (lf 1417379) (lf 58829174317131) (lf 132506990739664) (lf 12483084346)) (node (lf 7315267629) (lf 114912858316945) (lf 3244331) (lf 7315267629))) (node (node (lf 113809185431687) (lf 16443187381) (lf 120960977551514) (lf 3506547)) (node (lf 12550643867) (lf 35738221944865) (lf 13282128667113555558440) (lf 11678277678)) (node (lf 92370185240710) (lf 1679437) (lf 2007257) (lf 933955)) (node (lf 1360113478899417102) (lf 1728595) (lf 3440955) (lf 1360113478899417102))))) (node (node (node (node (lf 1335431) (lf 792729753094504590) (lf 6107586579) (lf 3350935)) (node (lf 13892706443) (lf 1396146674501828646) (lf 53332555817037) (lf 3309941)) (node (lf 14698111123) (lf 11806492703664571285536) (lf 131957033337000) (lf 12885426211)) (node (lf 7046766631) (lf 7315529805) (lf 16443580633) (lf 128656685744206))) (node (node (lf 11208351879) (lf 62126769446929) (lf 14832836821) (lf 3539279)) (node (lf 936845489248239752) (lf 1531963) (lf 15101305045) (lf 10939924496)) (node (lf 990895282651824268) (lf 1630279) (lf 13429734148748914294828) (lf 102266258800686)) (node (lf 58827026571307) (lf 12322848423588720623686) (lf 8657838145) (lf 933989))) (node (node (lf 5033517067) (lf 7084346957107568115856) (lf 1777753) (lf 3375457)) (node (lf 46731190542357) (lf 35738222026805) (lf 106390194929471084095537232) (lf 442392)) (node (lf 53330676293649) (lf 14564270279) (lf 62129722499121) (lf 15033172022)) (node (lf 129204361715851) (lf 53331750412361) (lf 3522841) (lf 129204361715851))) (node (node (lf 1171471) (lf 102266662445218) (lf 50033349713947) (lf 3506539)) (node (lf 84628054252200188107210772) (lf 106115557138589) (lf 827491) (lf 102265050841116)) (node (lf 98967590600866) (lf 99740291233316286277107722) (lf 64329148424243) (lf 113262583201856)) (node (lf 12685025453) (lf 123709085573265) (lf 3457327) (lf 12685025453)))) (node (node (node (lf 89070240874630) (lf 96768768655502) (lf 119860996235410) (lf 3522881)) (node (lf 113811198697607) (lf 1515577) (lf 53332555767837) (lf 3187075)) (node (lf 120409073868947) (lf 12953551032) (lf 1630362445917274154) (lf 14631067738)) (node (lf 11879653543) (lf 14832738507) (lf 16443613405) (lf 14630559834))) (node (node (lf 13356032135) (lf 106114751783081) (lf 9003002018649834406036) (lf 3473751)) (node (lf 5570224147) (lf 1414163272303001642) (lf 15101304989) (lf 105562780467216)) (node (lf 1261710) (lf 5302181895) (lf 15906726093) (lf 119858445107246)) (node (lf 58827026554891) (lf 114912858300559) (lf 3293443) (lf 131957099724906))) (node (node (lf 11476787339) (lf 8855301943827363070096) (lf 6510288921) (lf 3309923)) (node (lf 1677910035) (lf 33539064438813) (lf 106390194929471083827036192) (lf 13825064984)) (node (lf 811043) (lf 15638077641) (lf 13577312604388730732592) (lf 16107044918)) (node (lf 8633859947400709554314) (lf 62127843434513) (lf 3195173) (lf 8633859947400709554314))) (node (node (lf 43433863553039) (lf 4094107701) (lf 12765570287405265141786) (lf 3342701)) (node (lf 32437539397643) (lf 12953559197) (lf 57731273252903) (lf 123155772080156)) (node (lf 56628540153895) (lf 129207314800843) (lf 1666395641519685682) (lf 12885737536)) (node (lf 15906218125) (lf 132505178579089) (lf 3408183) (lf 15906218125)))) (node (node (node (lf 4764852231) (lf 26941189365777) (lf 1744981) (lf 3293509)) (node (lf 82208726765350394861289480) (lf 35737953558553) (lf 123709890977997) (lf 3383707)) (node (lf 51131384569883) (lf 614467) (lf 129758144512170) (lf 1335398)) (node (lf 11879653513) (lf 15906513101) (lf 16376496348) (lf 14630666330))) (node (node (lf 92368641532038) (lf 132503030849681) (lf 6376022087) (lf 3359067)) (node (lf 10403094675) (lf 103916399648923) (lf 6510338127) (lf 9664512016)) (node (lf 35736342732825) (lf 13423403142) (lf 132507057627309) (lf 128654538260526)) (node (lf 90068884532266470469812234) (lf 936862535504150670) (lf 3449251) (lf 90068884532266470469812234))) (node (node (lf 13624500363) (lf 63225878454323) (lf 12691792317210304249880) (lf 3457383)) (node (lf 3691175943) (lf 106115557187765) (lf 15101296848) (lf 835608)) (node (lf 1859747) (lf 8560262142083443769480) (lf 132507057856689) (lf 119859250413626)) (node (lf 4094009387) (lf 62128917192721) (lf 3326245) (lf 4094009387))) (node (node (lf 9731956875) (lf 12685058227) (lf 120410684874907) (lf 3391859)) (node (lf 10404368996933625331722) (lf 1581121) (lf 1612345298024710182) (lf 131951865233436)) (node (lf 56628540137479) (lf 981897982156300426) (lf 2007253) (lf 14630469699)) (node (lf 26941189316623) (lf 132506252353681) (lf 3211577) (lf 26941189316623)))) (node (node (node (lf 10134560903) (lf 62126769446959) (lf 7852499029) (lf 3408207)) (node (lf 792713258540826760) (lf 11511056563710483300376) (lf 121510733455517) (lf 3506559)) (node (lf 846763051944411276) (lf 1679561) (lf 1941613) (lf 16107462768)) (node (lf 15637749897) (lf 1695823) (lf 134156258083004) (lf 131956428636256))) (node (node (lf 2885804043) (lf 106114751733905) (lf 1540282755513466950) (lf 3490139)) (node (lf 12013756563) (lf 103366643826842) (lf 1843297) (lf 10469212184)) (node (lf 53330676293661) (lf 5973352521) (lf 70926084186217) (lf 12885426230)) (node (lf 102815948431499) (lf 1712209) (lf 3383707) (lf 102815948431499))) (node (node (lf 42333143965709) (lf 63225610002451) (lf 1794139) (lf 3342697)) (node (lf 48930482233367) (lf 103916399665309) (lf 106993846205060452603936802) (lf 10469269532)) (node (lf 1482915) (lf 58829979639883) (lf 132506990739632) (lf 128655343566906)) (node (lf 7315365933) (lf 123709085573321) (lf 3309867) (lf 7315365933))) (node (node (lf 11745239183) (lf 12685058197) (lf 990912328639266970) (lf 3539315)) (node (lf 14698127515) (lf 35737953509409) (lf 13282160193960214593576) (lf 442403)) (node (lf 95668720124038) (lf 5436448843) (lf 2007225) (lf 119860592590926)) (node (lf 1360113478899384334) (lf 6107603027) (lf 3473723) (lf 1360113478899384334))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ed635a82210e61 0x1ede11082270e51 0x1edc354821f0d5d 0xf2c25b83a68f6f) (w 0x1eee1a683248f73 0x1ef61de83450771 0x183a3dfc6970c11 0x1a5c2f0460f8b7a)) (q (w 0x16fc34a85a08f83 0x1f0e34b86468b7f 0x168432386970d29 0x17e23e3c4cf0f8b) (w 0x16e432b45f98d2e 0x17823e5c4f70f93 0xdbc23c45e18f7e 0x1f3e1c687ba8f9b))) (q (q (w 0xf8c19247d18776 0x1a2c33643dd87ba 0x149618e85250c2a 0x8422e2c64b0b89) (w 0x5cc0fd47d3838a 0x1f5e10f83088fab 0x1f663ca84890ded 0xef23edc69f0b41)) (q (w 0x2e409747dd864e 0x24410747df8262 0x12d425c878c8fc3 0x1f463e883bc8fc7) (w 0x9923f2c1ad03f9 0x7942cc426584ea 0x18223f4c1e30fcf 0x12643b545f98bf2)))) (q (q (q (w 0x14a42ae47eb8ed2 0x1bac1b786f48fdb 0x10843e747ef8dda 0x11f423d84d509ae) (w 0x1fce29485148fe3 0x4ba3fac3e509b1 0x192c32447f78122 0x188e33a86228c93)) (q (w 0x18923fcc3f109b1 0x1fee2f486258c96 0x18da2dbc5b70be1 0x16ec30045f18d2e) (w 0x180634985fa8b77 0x1d622ddc5bb0c7d 0x1da231bc7530b4e 0x3a3fec78d0b4e))) (q (q (w 0x1c24007470f8e1e 0x2006389800e8fff 0x1862382c705001d 0x200e2eb831d0b66) (w 0x129c402c3df0649 0x201e26a84d90956 0x1682404c4971009 0x129c192469b8d36)) (q (w 0xc42406c4ab1017 0x203e176859d03d2 0x204639780910efd 0x179a409c4990fe1) (w 0x182c0ff88158b72 0x200404387808c17 0x1cc240bc4bd096a 0x1daa40cc7810122))))) (q (q (q (q (w 0x12d440c481b896a 0x20761ec83249033 0x42c007481f8ece 0x1a5c2f64821820e) (w 0x18b22f6c28b0c12 0x1a5c314462d8d1a 0x1c06380800e8d2f 0x16842f386750d39)) (q (w 0x17aa411c1ff0bcf 0x18cc0ff85eb8b7a 0x209e3168620904b 0xc420ddc1bb0419) (w 0x20ae17688298452 0x191a416c4a10649 0x20c6221882f8d2e 0x173a314c7bf0c51))) (q (q (w 0x17de0ac85f70d22 0x4ba419c0910265 0x2441064835810e 0x20e6309831c906f) (w 0x16ce0ac85b30bad 0x4ba2ebc0bd08f5 0xb7415f483b810a 0x20fe0868132907b)) (q (w 0x1ffa420c4b50eb1 0x4143874843810e 0x1d9a422c10d0212 0x18042f748439086) (w 0x212614682b1108f 0x18e2425c1070259 0x213e315884d8d26 0xbb4428c23b0621)))) (q (q (q (w 0x1eb4202879090a7 0xc1c3df869490ab 0xb2c37947bf8b42 0xb2c3b148578eba) (w 0x10143ba48598df2 0x1bf4007485b8ed2 0x217625c87688dfb 0x217e25e8843020e)) (q (w 0x1e72385c70b001d 0x70c106486189ba 0x192c34f48638112 0xd341a885628d3f) (w 0x219e0d682b290cb 0x94412e82bf0eb1 0x21ae10e830890d3 0x17f4436c68d0cf1))) (q (q (w 0xef41c6837a90df 0x12041c7837890e3 0x654123487388f6 0x1d140b9879090eb) (w 0x21e634985ee90ef 0x414096487b8cee 0x21fe086812e90fb 0xafa440c3bf0775)) (q (w 0xc12441c27504f6 0x33409848858c12 0x15c421b84f6910f 0x16d42dc86770cae) (w 0x73a21bc5ef0be6 0x195e15f82c303c6 0x1f8c3c0810d010e 0x16a2444c713097a)))))) (q (q (q (q (q (w 0x42e6888b8d1e 0x69c0d7888d82b2 0x224605d812c911f 0xa22449c6930ced) (w 0x22243ac489590f6 0x4b2444c25104ba 0x6b41004897819a 0x15b443d828c9133)) (q (w 0x20640f8888890f7 0x22263d08747097a 0x10f42da865309ed 0x16d62b6887b0cee) (w 0x194e33b86930ca5 0x10e421e857109ee 0x10e421b828c8873 0x16ac2d48000886f))) (q (q (w 0x10f61a283368873 0x16a6001800901b1 0x4ca2d5c0ff025d 0xb41dd487b8b52) (w 0x41c2eb81329137 0x2276085887a8baf 0xee244fc1071001 0x74221ec3bd087a)) (q (w 0xac09848a183c2 0x229634985e29147 0x228410748a78bf6 0x54c10848a18422) (w 0x228645088a982a2 0xc92455c10d08f5 0x97415a48ad87c2 0x16f62de8602915f)))) (q (q (q (w 0x4ca301c0bd0259 0xb409848b1819a 0x13da45ac3bd1167 0x55c27248b782e6) (w 0x22e6046813089cb 0x22ee02980550a39 0xef245ec51f0a2d 0xd3c1fc48bf86de)) (q (w 0x1472460c55f0ac2 0x1202461c04f00a2 0x12d43c048c58c06 0x12f43f1836f118f) (w 0x232e29485169193 0x165a466c5730ad9 0xbc10748cf8ae6 0x234e162859a91a3))) (q (q (w 0x211c14348d58ae6 0x235e2948596908f 0x72c2ca805308f9 0x4ba46cc51d0a2a) (w 0x1b4a46dc053009e 0x127441648dd852e 0x231a46fc479105b 0x12d440048c7897a)) (q (w 0xef446348e1805a 0x4c4085810711c2 0x238e3f188c9025e 0x23440b81071189) (w 0x238c3f188c9118e 0x19de4528676902f 0x23162b5851f119d 0x1992064c0c9085d))))) (q (q (q (q (w 0x238e2ff88c98cea 0x6b445788e58a22 0x165a457c7a10eb2 0x832473c59d0502) (w 0x832474c1e303ce 0xac0be48eb831e 0x63e1068211031e 0x23b645080530421)) (q (w 0x23be0b481730e62 0xaca478c25d0561 0x23ce0d6850f11c6 0x17bc47ac6930cc1) (w 0xacc471850c91ef 0x1e6c39884dd035a 0xbc162851f11da 0x3c420859b0b2e))) (q (q (w 0x3ac085810d084a 0x11e42eb847d0822 0x1c4c3ce882d0f42 0xef41dc8345096a) (w 0x23e646387e3102e 0xd6426e88af0e8d 0x1cc4075879b11f2 0x43440b879d11da)) (q (w 0xbc3d087e30266 0x1c4c2eb800f11c2 0x23e43f188c706e2 0xabc12e8746915f) (w 0x143c33285b90bfe 0x15641068731035a 0x147c0f681d10a76 0xd642cd8597058a)))) (q (q (q (w 0x1f8c47c837106d2 0xeec40b879d0e26 0x16e642088c7115e 0x27a389c4250821) (w 0x13742da409f847e 0x1d1c3cd825d11de 0x16e42b9871308f6 0x175c3d0887f1082)) (q (w 0x205c25a879d0fc6 0x23e423a812e8b6b 0xeea2dac7e30b6a 0x156429d45b987c2) (w 0x1f8e26e85108e27 0x142c33c868d0cc5 0x16f415746798ad6 0x198645286609083))) (q (q (w 0x142a43fc10d0585 0x84c2b148a58a3e 0x1e8426e8436915f 0x16d440c81731112) (w 0x205c25a879d097a 0x16d6347861a886f 0x1e6c25a84370e8d 0x12544044437896a)) (q (w 0x202626a84d90c37 0x1bf240bc3e509a5 0x1c2a40cc08d0122 0x41c40c872d0116) (w 0x4c4096804d1022 0x22261b784809023 0x195e16181530cad 0x231e39c821d0d75))))))) (q (q (q (q (q (q (w 0x231a470c1f1043e 0x2341de48c78f6e 0x228c410812e91df 0x23e625c87690e12) (w 0x234048870902fd 0x23e625e876711f2 0x195247dc4770265 0xf7c40f46558d1a)) (q (w 0x125c192468d8ece 0x23f624b8478903f 0xee247fc4270649 0x23442149018122) (w 0xe3c23d48438ece 0x10a41a983249207 0x241e22d8324920b 0x18e2484c3470649))) (q (q (w 0x11d4096463990f2 0x4c41d784d710ba 0x12f43b34879886e 0x1034421487990f2) (w 0x1d9c1da83bd0d1a 0x10dc43c84bd08f2 0x243634683b49217 0x243242ec90b10b9)) (q (w 0x12e43b38769092a 0x21e442e881b097a 0x207e24a881e90bb 0xee4014885f0259) (w 0x217443c84bd0ece 0x2364127820e90bf 0x7b417a853b02c6 0x109427285970b36)))) (q (q (q (w 0x210c1ec83e707ca 0x43407f87670d1a 0x11e423e80c1097a 0x217c43c88f90e12) (w 0x1d9c1d8813082c7 0x58c1d8c7690976 0x92a0b1c85f10ba 0xec2125c24d02c2)) (q (w 0x58c1ca8325092a 0x10dc42e885f068a 0x1dbc26e877082c7 0xec6462850a849b) (w 0x12e43b484591011 0x206c25e87670d1a 0x4a425e87670776 0x12e43b48821005a))) (q (q (w 0x143a346c1630e12 0x12d43f547099192 0x12e43b4868d08f6 0x210c346812e9037) (w 0x58c25e881b017a 0x1a361ef881c82c7 0x3a40dc0910779 0x84c18946c38d86)) (q (w 0xc4c13d83109043 0x444586129087 0xcc0188613863a 0x39c07480c7018a) (w 0x96c4464031826a 0x56c007403384a6 0x31e1f88324818b 0x1352073c077025d))))) (q (q (q (q (w 0x1dfa074c4d9072a 0x4c20adc4bd0972 0xb64160485d8172 0x200e401815890bf) (w 0x21e618981e7061d 0x222e26b834d09a9 0x10a42cb48c58932 0xd601a832491b3)) (q (w 0x133a47cc0bd01b1 0xdb423e490b87ae 0xdbc1da490d8942 0x240e4818480921f) (w 0x132a488c3ed09ad 0x213434c49138f8a 0x245e2d08469122b 0x97423586390511))) (q (q (w 0xd843094639880a 0x1541bc491986b6 0x15c248dc47b08f2 0x157a48ec511055a) (w 0xd2c01c491f8482 0x66e0cd834b8046 0x2486221882f099d 0xffe20383ff0c25)) (q (w 0x31a203c459120d 0x19d431e40c787d6 0x199628884690cca 0x29c051801d0071) (w 0x19d647582108147 0x23ae02a804d0771 0x241e1b5852f0a29 0xc3a2a5c3cb0a95)))) (q (q (q (w 0x1a7c318492385de 0x1a642d0469f8b42 0x122417286e28d33 0x186630c831c924b) (w 0x4ca493c1450d89 0x21c1de4929810e 0x1a543e184c69257 0x1f0e22786c48d2b)) (q (w 0x1a82318c64b0c61 0x24b62d082b50b7a 0x1a842fac6110be9 0x244a497c5a10512) (w 0xa41da4931828a 0xb41de49338772 0xa3c18949358266 0x1a7634e85a0926f))) (q (q (w 0x24e61da8933066d 0xc7249dc3cb0aa1 0x1a4c34c46158c2a 0x24f615985fb8bf6) (w 0x1a3449fc36b1271 0xdb447e4941864a 0xc7630b831c91fb 0x13c427b818709fd)) (q (w 0x1a5634a85a08c2f 0x18fa4a1c3070e51 0x444240463f8c96 0x145402b83768c97) (w 0x17ec15849458a2e 0x251e25385968bf7 0x11aa3e2c7c50999 0xe9a48ac5a1122a)))))) (q (q (q (q (q (w 0xcb43dc4949865a 0x4b402681308f73 0x253614b83089297 0x9a20bfc15102fd) (w 0x54c0e5426982aa 0x7360a981cc8397 0x73a0e8c15303a1 0x5440be41cf82a6)) (q (w 0x99e0aa826682fb 0x231a132c15504c9 0x21c40c48c785ee 0x6d60a581b49033) (w 0x6da1b3c31706cd 0x13a427e41b78296 0x13fe27484fe89fb 0x149a2bac4ed0ae9))) (q (q (w 0x52c0d9452789d6 0x5e60a481788367 0x137a270c14f09c1 0x53c27144df829e) (w 0x63e454818e89c7 0x223a454c5a31215 0x12d4490488f8296 0x246618b89189217)) (q (w 0x21ffc31907fd 0x16c400045af8b5e 0x62d680008b63 0x5622d6c5cd02b1) (w 0x17440ac45cd8b9e 0x17462e981588b9f 0xe2a0acc5d502b1 0x1a842d0438b8c3a)))) (q (q (q (w 0xe2e349838a8b43 0x19322e3c6110b8d 0x1a3c2e445d38d1e 0x175634785d88b93) (w 0x1a0a2ecc68f0bb5 0x1a4400045db8d22 0x173634885cc8003 0x18522e7c68b0b9d)) (q (w 0x19c432d46118d16 0x174633885d08c2b 0xc722d7c6450b5d 0x181c2d8431d8c8a) (w 0x5460a8800e8b63 0x3a0afc15f001d 0x54c007415782ae 0x5560aa800e82a7))) (q (q (w 0x3a0aec15d001d 0x1c8c00746078e2e 0x191638f800e8c3b 0x3a326c6e1001d) (w 0x1a9c007465b8e36 0x1e0038166801f 0x59a005c00b02cd 0xc6c270400d801a)) (q (w 0x137e18d84de82cf 0x59a18dc31b09c5 0x139c26f416789ce 0xc6e273831a89bf) (w 0x18e2270c3970e25 0xd7c4a444e38972 0x19c6426861e8c73 0x1a0e005800702a9))))) (q (q (q (q (w 0x1a62345c2cb0609 0xd7c48b468f909a 0x1a4e1cd85608d23 0x195a350c053039d) (w 0x1822353c0090182 0xda449c46e18b7e 0x1c5e41383ac8e27 0x4ba38dc84f08dd)) (q (w 0x1441bd471f81d6 0x14ea391c3bb076a 0x24862cd891783da 0xc224a4c2eb0621) (w 0x9fc065494f8dc2 0x4b40908125016a 0x2446256891092a3 0x1bf24a9c04f039d))) (q (q (w 0x2556005800d000e 0x11b24abc0050225 0xe3423c49598d1e 0x2576436862092b7) (w 0x19c4234495f8ad6 0x258e147830e92c3 0xc3c18882a30491 0xaf4082826892cb)) (q (w 0x25a60f089678582 0x25ae15082a312a9 0xeea4b6c213126d 0x25be0288003066e) (w 0x25ce49c897186f6 0x1352212c4250b35 0xa3c186480b9016 0x25de069844092eb)))) (q (q (q (w 0x24624bcc02702a1 0x25f6197897b8652 0x197a4bfc31d0cb9 0x14a44a249818b62) (w 0x142c464862e9307 0xd7c19684dd087e 0x43423e4985880a 0xc4c1098098930f)) (q (w 0x1bf204cc28f01c2 0x1bf623b88eb1266 0x9224c4c067110d 0x262e189830f03ce) (w 0x202a4c6c0eb112d 0x1112405c32508b2 0x1a6c362862d01a6 0x24864908596931f))) (q (q (w 0x15dc2cb49918aee 0xa06140859c9327 0x15724cac86d0c75 0xe3c28a499789f2) (w 0x120c492859c9333 0x1a561e58694924b 0x12c625884b30649 0x12ce07580670255)) (q (w 0x23624cdc5b30cdd 0x247423748d9884e 0x267e1228310933b 0x1ca435486e305de) (w 0x26860a281430272 0x268e1a483450ab9 0x26962b0834f0abd 0x1b124d3c2450ac5)))))))) (q (q (q (q (q (q (q (w 0x14cc48d49a99342 0xe041d349ab8a52 0x4c2d849ad870a 0x26be1d583a70082) (w 0x1b124d8c39106f1 0x190c24949b38272 0xdb428a44938c22 0x1041b346438a56)) (q (w 0x142a1b3c3ab074e 0x197a4dac3890702 0x265c27849b78b66 0x26e61df855c932f) (w 0xb044ddc27704d1 0x1fb24dfc2c3137b 0xc224e0c34d06a2 0x30420849c38c12))) (q (q (w 0xdb447e89c588fa 0x135a47ec323092e 0xcb421f49c7818e 0x1a9e06186a69393) (w 0x78435049cb8822 0x70416049cd857e 0xde423e49cf85b2 0x104400480c113a3)) (q (w 0xa3c18249d39236 0x128c24f832493ab 0x173c2ee81b4893f 0x247c1098942836b) (w 0xc944aa8501134a 0x15e4162836d03c6 0x167428a85170aee 0x20e2251c52911ae)))) (q (q (q (w 0xe041b3c3670b6a 0xf2c3dc844d065a 0xf2c26684cf083a 0x192430784a30e72) (w 0x1a743ed85a10c46 0x1cac399873509ca 0x1b8a251c5090e5e 0x203c4d9896b1246)) (q (w 0x128c2dac9270e52 0x1ce428087ec8947 0x13322e7c3bf0796 0x1f6c32485cf1366) (w 0x120c41684a50dc6 0x128e39787310946 0x165a2e7c32d0c2d 0xd641d848398a66))) (q (q (w 0xec623d847d07fa 0x15b2493c25d0e49 0x1c9c49382b111aa 0x23d41d880eb021a) (w 0x1a6c34c886d0c02 0x1cdc39d873509ba 0xc22251c4a30e5e 0x163c109858d051e)) (q (w 0x269c2ae85630e52 0x111c39c86a90a02 0x244c1df83cb079a 0x1f6c3248483099a) (w 0x1b8c4d985a10c1e 0x1cc4251882d094a 0x14ac28a44a38e5e 0x250e2808324924f))))) (q (q (q (q (w 0x1eee21383950f75 0x11e24d9c52b0ab9 0xb842cd49c5938a 0xd644e249d78af2) (w 0xcb440583a70642 0x17640d949d991fa 0x276439a49db8b5a 0x134c1df87db0c4a)) (q (w 0x2766251872f0932 0xc8c4eec38d1389 0x128c397849909a6 0x1a6c436856a93bf) (w 0x202c19089d293c3 0xe7c24c89d913be 0x135a4ecc72f0946 0x11644efc9c50f9e))) (q (q (w 0x1cbc4f1c407092e 0x1672251c4a313b2 0x279629889d985e6 0x202a4f3c57912a9) (w 0x263a405c3210646 0x101439a8725065a 0x146a251c73b0946 0x31c3f6451b86b2)) (q (w 0x6c420585b0931f 0x249430c8727133a 0x1cac3998487090a 0x142c28f85110df6) (w 0x12244f286e2933b 0x10144e449e58906 0x26ce06389b29393 0x159234fc69f1391)))) (q (q (q (w 0x7b42cd49e9847a 0xe6c1c8847893d7 0x27be191845c93db 0x15724f8c3950649) (w 0x14d42cc49f3871a 0x27de16c830c93eb 0x4ba4fcc5d30b59 0x27f607589fb8102)) (q (w 0x18fc220898d08d5 0x3fc4fd49ff8c62 0x50c37186a91403 0x280e48986c50272) (w 0x28161da83471271 0x1f6a503c4210f99 0x27124ffc40513fe 0x7940e54a0986d2))) (q (q (w 0x15c413685749417 0x15dc1924a0d8ad6 0x27fe3e189fe941f 0x25da508c5310b31) (w 0x19c3ee4977889e 0x1cb43e18a029427 0x26441924a038946 0x28561918a089323)) (q (w 0x264e41689930649 0x1cc44ff8a030e5d 0x13c1dc49ff8e76 0x281e2138a069407) (w 0x1bf2493c36b124d 0x1f3423e86fd8182 0x20643ee4a1786de 0x11f41fe80c1087e)))))) (q (q (q (q (q (w 0x25523eec36f0f9a 0x16ca50cc2ed05d2 0x166a50dc223044a 0xe3c47f4a1d9432) (w 0x22b61ed88ac91ff 0xc9249fc31f127d 0x287e29489c111b2 0x1a1a510c055025d)) (q (w 0xd042784a23863a 0x191c34b87dc944b 0x285c1df8731099e 0x128c39689ff0906) (w 0x285e206847a8fbb 0x72a0d8c1b10a21 0x249428a851706e6 0x19f2492c52913ca))) (q (q (w 0x2041dd49e58c62 0x1aa4514c327144f 0x133c454843f077e 0x16fc3ed86470c62) (w 0x1cb427289250e72 0x101439889ff0946 0x16c2492c72f0e76 0x2b430c899d06ca)) (q (w 0x10fc2b8801b0656 0x18fc47a88930882 0x13743ed86990c62 0x1ccc49287370e6a) (w 0x121424386fb0e56 0x1cec202873113fe 0x1bee39887c30e5e 0x1ce240cc1071031)))) (q (q (q (w 0x13c427c85410aba 0xefc1dd851f064e 0x195426788190a16 0x1a6434d864711ea) (w 0xd6439b84dd0b7e 0x1cc423c847b0f9a 0x128c39689ff0906 0x150639d87350df6)) (q (w 0x133c1d883bf0df9 0x1a6432388f51126 0x1bf639b84dd0b7e 0x150437e87dd0df5) (w 0x1bec4ff84830e62 0x1cec39a84a30e5a 0x15043e187308a83 0x165c1cb89168a83))) (q (q (w 0xcd41dd46fb8b36 0x1f0e20284408dfb 0x15023e6c405087d 0x1cc44ff84830b6a) (w 0x16d620384d88a83 0x213c22247dd8d1a 0x16ec159481988d2 0x249624b8406922f)) (q (w 0x27124cec0d30515 0x135a4ffc407092e 0x202c3468a2b901a 0x116c2a084a30e5a) (w 0x116c5154a2d8a82 0xd1c4e087229457 0x28b426c49c1863e 0x128c396880b0d1a))))) (q (q (q (q (w 0x126426b44a38a82 0x161c50c85988a83 0x202e3f685290a06 0x287628185871439) (w 0x2864516c5790b35 0x158c29a824112aa 0x166250eca1d0aba 0x161c1928a190736)) (q (w 0x28be21383510a06 0x157428f89850e69 0x202c39b8a1d145e 0x1ce42d38729088e) (w 0x14cc5074a318b46 0x140c50c859d0b36 0x15e42c64a338a02 0x14d4120896b12aa))) (q (q (w 0x279a51ac55d0ac6 0x28642b085990476 0x155c4b5830c93cf 0x140c50c89e70a6a) (w 0x28c439d49e7946a 0x1ce42d3872913ce 0x247c50c4a318b46 0x261439d4a358b3a)) (q (w 0x147c29487370e6a 0x111c3dd8a33146a 0x168c39c85a70e52 0x10b41924a379462) (w 0x28cc50c83950b32 0x28ce1a785550a06 0x28644aa85790b31 0x8ee2af891f0476)))) (q (q (q (w 0x25ac2c685910619 0x28cc11d85590a6a 0x1ca43968a31146e 0x1cc42d187390b4e) (w 0x116c406491f8e5e 0x28ae51584d89463 0x165a51bc4a3123e 0x1eec1cb8a398afa)) (q (w 0x203426a4a3b880e 0x18e251fca3b147b 0x16324b0c35f12c2 0x14c4520c58f12d6) (w 0x10144b08737128a 0x120c272873b0e6a 0x28fc18f834f09aa 0x1ca451b83bf1476))) (q (q (w 0x1cb439787390b4a 0x101a51dc4a3123e 0x15542cb4a3f87d6 0x291631286669487) (w 0x129c51fca3f09a9 0x247c51d8a37018e 0xe6c2ae491f8946 0x27045178a37864a)) (q (w 0x169c3948a1d084e 0x25da51dc5a30e72 0x1c9432384050d2e 0x1b8c24484c90e76) (w 0x1b142bb859b05de 0xf843dd83251352 0x111c51d83bf07b6 0x1ce42d387290e5e))))))) (q (q (q (q (q (q (w 0xa8c50c46e38b46 0x1cbe519859b0b1a 0x25aa271c0d309c5 0x28cc11d858d0a6a) (w 0xf6c1f083250aee 0x1ca439c86e313ce 0x247c25185a70b46 0x28662c385968dc7)) (q (w 0x135a51dc5330aba 0x116c203880d07b2 0x1b8c398891f148f 0x1b8c398891f100e) (w 0xcb406988308dc7 0xf3439a87250992 0x1ca422389a70d52 0x1ce436289a10b4e))) (q (q (w 0x28742418a2f0b46 0x168c39c85a70e52 0xc94210891a9063 0x8ec2998529123f) (w 0x20c41a687bb1466 0x169c2d187290e72 0x1cb639686e30946 0x101c22c8497138d)) (q (w 0x268606184109063 0x1b8c39685410e61 0x101c22c89dc9493 0x1cb439884991492) (w 0xf4c511472d8dc6 0x15b426484010aea 0x18b443686490882 0x97428586630cce)))) (q (q (q (w 0x9ac39384dd01a6 0xb0439d87350e4a 0xd6423a81cf12aa 0x147c2ca86a900a2) (w 0x1b140f482411352 0x15744d383bb076a 0x28bc19c834710ca 0x287439b8483105a)) (q (w 0x168c39487391016 0x111c39587330b4e 0x116424c8a0887a7 0xf4c39886a9880e) (w 0xf4e39686e30946 0xac2395c3d9080d 0x137412e850b11c6 0x1cd4393873b0e4a))) (q (q (w 0xb1416e835901d6 0x10842cd847908f6 0xc9428f87370852 0x1ce41ed8993143e) (w 0x1cc42d385a30e52 0xf4c1a687bb0e56 0xf4e39686e30946 0x168c39489e70e71)) (q (w 0x136439847278b4e 0x1cb61e984a30e4e 0x274a399c49509a9 0x15dc51a85330a52) (w 0x290239aca330e5e 0x28cc39a823b0a6a 0x169c2d187290e72 0x1cb41e984a30e62))))) (q (q (q (q (w 0x126426a423b8dc6 0x8ec1e986e30e5b 0x1cd62d786868477 0x20b419285770e5d) (w 0x1ca439c83db07c2 0x1c9e2d385a30e4e 0x1c9c398849909a5 0x1ca4399868c8e53)) (q (w 0x205a393c7270e62 0x1c9c11d47298932 0x8ee25186e307a6 0x1ee21e9c1e90b31) (w 0x17c1c544a386b2 0xe2e040813080bf 0x11aa0cdc19b0149 0x113c36346e381e2))) (q (q (w 0x16b42ec81b68e4f 0x1cce07c87008e5f 0x1b1a39bc1410d8d 0x71416147398286) (w 0x238e09c86c69017 0x83a4d4c1370d8d 0x3ec39949dd8466 0x279e0e482c28e67)) (q (w 0x282610a82190b59 0x287625684a90649 0x288e163829b0609 0x28be10a821902b1) (w 0xb0a519c10d0901 0x1c0251ac2c104ee 0xb02520c00d0016 0x8d41044a498206)))) (q (q (q (w 0x29060038a409497 0x842526c2370419 0x11e2527c67502fa 0x101a528c47d0182) (w 0x4ba4d9c4591366 0x2441dd4a5381fa 0x12040e2837894ab 0x295252bc2c31206)) (q (w 0x1c5c4e4487190e2 0x1c6c4e44717865a 0x213c21f471b880a 0x4143804a5988de) (w 0xe441bb4a5b8212 0x135a52ec51d0a2e 0x8e44a44a5f87ce 0xeec1c789089293))) (q (q (w 0xb9c18749098772 0x49405b812694c3 0x67c1aa80a2816f 0x7a42ce40a3814e) (w 0xb406c412583ce 0x298e0c9817c86ab 0x299616080bf0579 0x182533c1e70ac1)) (q (w 0x29a6090812303d6 0x29ae3a783cf0d55 0x842536c32d0e95 0x1f244cb4a6f82d2) (w 0x29c6416847a932f 0x15aa539c8f70515 0x9e41344a758ca6 0x2ec012815484f3)))))) (q (q (q (q (q (w 0x29e62f581fc94ef 0x55253dc38d07f1 0x108c4f84a7d8176 0xd1453fc48108fa) (w 0x2a060eb888c868b 0x842541c1c3137d 0x293a542c15302a2 0x5143684a8780ae)) (q (w 0x229e45382b29513 0x1d1a545c1ad0f39 0xfa435a4a8d91ba 0x2a3e10f821d0f3e) (w 0x1d6244fc10b113d 0xd2c1dd4a8b9516 0xac20cfc0a5033e 0x282c28a434b908e))) (q (q (w 0x198428748478a3a 0xef41a283b89417 0x5d40b6888c868b 0x2a4e11086ac9523) (w 0x16b254ac25d0add 0x224c2b745d98bb2 0x2a662f581fa952f 0x253254dc25d050d)) (q (w 0x17840fd494d843e 0x2a761eb87b28bc3 0x2a7e08380bd0265 0x2a8607f84a508f9) (w 0x192c208842308f9 0x2a8e21184108c97 0x16e2552c1730f35 0x10945384335866a)))) (q (q (q (w 0xcda212c321093a 0x14e42ce45b987c2 0x6b426e850c8a73 0x2aa639584d4954f) (w 0x201a555c08d025d 0x56c21b8a47948e 0x25a60b28968955b 0x1354557c72b09ad)) (q (w 0x13743c94ab1886e 0xd261a483369567 0x21c55ac5a90261 0x2ae61a38336956f) (w 0x223255dc0fb025d 0x15b202dc05b00ba 0x14042ae405d89ba 0x145c1c8851c957b))) (q (q (w 0x2b0619683aa957f 0x208a2f3c5e70401 0x2a943a3482382e6 0x2b0e07e812c954b) (w 0xea2562c52d0a2d 0xcb41d64ac78796 0x152a564c7890f56 0x434160454b8b46)) (q (w 0x210642085a09597 0x2b360d985af0bbd 0x2b3e35e82330ee9 0x2b4600580070c39) (w 0x2b4e1178229000d 0x2b5600580070e09 0xea256bc08b0261 0x5441044ad98ce2))))) (q (q (q (q (w 0x2b6e005800702a6 0x834104804d12f1 0x2b560068ad492f3 0xb0256ec4830b39) (w 0x29944bc4adf8212 0x2b6e0068ada95c3 0x2b860dc8ae10581 0x104e23984230825)) (q (w 0x1c005800d0ffd 0x2b8e04587fe88e7 0x2b96042808b02bd 0x1dba571c08515c5) (w 0x9ec15e4ae7865a 0x6540c8820895d3 0x2bb6171896695d7 0x22824f5c9eb0b2d))) (q (q (w 0x145a577c211037a 0xb02578c1bd0a62 0x2ba2579c1b911d2 0xf5c3c44ae984ea) (w 0x12243734af5879a 0x14a42af4af78eb2 0x22c0c8817c95f3 0xe9a57dc20d0412)) (q (w 0xe640934afd86be 0x3a093c4ad09ae 0x2bfe045807f010a 0x2c0615082a3000d) (w 0xb02581ca7d0265 0x2c16084812f009e 0xafa583c2690585 0x1d2a53bc12f14ee)))) (q (q (q (w 0x2c1453b4b0989ba 0x2c1609a86aa94ef 0xffa585c06f0d55 0x14ea586c36106b6) (w 0x16640e28b0f8736 0x2c4613e8ae90b36 0x4b215dc2630575 0x6441074b1394fa)) (q (w 0x2c5e0e28a5c962b 0x1f4a58cc1c50a39 0x2c041874b1b8056 0x166c2bf830e963b) (w 0x2c8622d84d8963f 0x135c25484ad064a 0x2430188729647 0x2c9e1018310964b))) (q (q (w 0x166a594c2a30625 0xc3a587c599161e 0xc92588c2d71622 0x83a595c3ed07e6) (w 0x27c2596c0250056 0x6542af49f1885a 0x2cc61e584cc965f 0x2cce107804f03a1)) (q (w 0x6540c8816115d6 0x10fc41383a6966b 0x14a414088d6966f 0x16644f8859c8503) (w 0x15e4170859893e3 0x2cee06384d29673 0x11b259ec5290b31 0xfd41924b3f86be))))))))) (q (q (q (q (q (q (q (q (w 0x2d0e081847a9683 0x264253aca7509e1 0x6b42864b45901a 0x2d263fd81fe968f) (w 0x5142d38297129d 0x13743e5869c929f 0x2d2e20288188f97 0x1b8a4acc0f112b1)) (q (w 0x194c2b84b4d880a 0xc8c1fd465389e2 0x42c0a84b4f8642 0x113c3674b51820e) (w 0x1e7422786d896a7 0x1b7422787a096ab 0x8a4176830c96af 0x2d6e0f68ada96b3))) (q (q (w 0x2d76107804f0411 0x10143e189e50ae1 0x6640c9820e93cb 0xc7c1bd87bc8327) (w 0x2c006865a96bf 0x2d8615182a11602 0x29f25b1c263057d 0x2d9615f82c10386)) (q (w 0x2d9e3a783cb0e85 0x29025b4c04b00c5 0x1fc25b5c239047e 0x7a42704b6d8936) (w 0x306060841289c3 0x1a0a209c02f02f9 0xf8455e4683801a 0x1f0e25c87c296df)))) (q (q (q (w 0x272231cc4bb0c71 0xd344e049c98976 0x2cc62d18b309383 0x242234fc4bb0d3d) (w 0x52c5664909884e 0x2c460b28b10959b 0x1c4a592c1071649 0x168c34a4713863e)) (q (w 0x1c6e25d871a8d2b 0x206252cc4b914b1 0x52454848198972 0x2cde25e8b369523) (w 0x24c24ffc45913fd 0x37404c49318b4e 0x37625a89768133 0x2b1a3e6c4b90f99))) (q (q (w 0x12dc5984977896e 0x24263dd8908958f 0x2532541c0091505 0x12dc34a494d8b4a) (w 0x1a4625d8690896f 0x258234ac4bd0e2d 0x2444384717897a 0x2cc625c8b4a92c3)) (q (w 0x1efa4c2c4bd1309 0x11d41bd4b4b8596 0xa841874b7180aa 0x22c603388b096e7) (w 0x13ca5bac48308f5 0xc4ab4b7789ba 0x2de61b7834492af 0x29ae119823514d5))))) (q (q (q (q (w 0x15842b1819d16b5 0x2d6e18983111086 0x8245ae81e503a1 0x2dee19684f496bb) (w 0x16e648085b91035 0x10f25becb5f066d 0x4e43744b7f80ae 0x145402b81ca9703)) (q (w 0xc2c2cc4b838a2e 0x2e1e4db84fc970b 0x22825c4c08d0669 0xf3c3c04b8b86de) (w 0x1fc0984b8d8d6a 0x2e46047889a971f 0x2b923dec36f0f79 0x2d343f54b93964a))) (q (q (w 0x345424b4d8906 0x8bc569800b172b 0x343034b978452 0x8bc1148ad30016) (w 0xc1b9843c9733 0x1e843e1878c86e7 0x2e761af846e9737 0x18a5cfc35f0a21)) (q (w 0x20c050439d873a 0x2e8e05c82be9743 0x1672350c6a1057d 0x10142b54ba58a6a) (w 0x2c0068156974f 0xf3c3c54ba9800e 0x17443024bab8d7a 0x2eb627c858c8c0b)))) (q (q (q (w 0x234604788d10779 0x2ebe151822f0619 0x2dd25d8c3590901 0x9741444b7587fa) (w 0x2ed617082be9767 0x1b0a305c60b0605 0x2ede003800b001a 0x3400580070cb5)) (q (w 0x2eee0dc8a649773 0x2ef6006800702a5 0x3400580070e15 0x1e140b98742977f) (w 0x6b450587e49783 0x142c33081fe9417 0x1cf43ae84dd02e6 0x7ea5e1ca0b0ec6))) (q (q (w 0x15c233bc56d0cee 0x2f1627b828d0876 0x17f43e485b710da 0x6b40b982af0bfe) (w 0x2ee426e8a4b12aa 0x5440a986071196 0x2b5412e8ba9058a 0x255617482dd05da)) (q (w 0xc3c17682e9000d 0x2b440058954978f 0xc3c17682e91482 0xba4176800d178e) (w 0x25fc27f4bc7861e 0x2f2e26e87909793 0x2f363c0835f0f19 0x2f1c120c2411651)))))) (q (q (q (q (q (w 0x2d1c0b98a72978f 0x137415e896b15aa 0x54c4aa80d31496 0x2edc56881510c0e) (w 0x340038bb91482 0x14a429a800b0d06 0xa8c150828f0a3e 0x2e142af4151978e)) (q (w 0x2f1c2c1857f02a2 0x2d1c47b828682a3 0x160e12e84dd02e6 0x25fa47bc2dd0579) (w 0x62c27f83830836 0x14442b8856d067a 0x160c0fd84f309ee 0x1f2440a84dd035a))) (q (q (w 0x17bc44985f31192 0x17be0b9825d050e 0x17ce0b481a30411 0x113c3e1882f0991) (w 0x1bc3c5482f81a6 0x1cf40d6874c92ab 0x2004244870e92d7 0x34003897f8c9a)) (q (w 0x1c4004a4b8016 0x1b4a539c00b001a 0x2e1635a86ef026a 0x1c326813d001d) (w 0x1a8a5e3c00b001a 0x8325e7c13d0272 0x2f46001802703a2 0x2c00680070c0d)))) (q (q (q (w 0x2f56174830e97a7 0xea2568c00d15a1 0x16823fdc1fd0ff6 0xfa42b14a999532) (w 0x7ec01f8a8097af 0x940964a8183fe 0x2f6e10f830697b3 0x2a525eec25b0519)) (q (w 0xd7c3d44a95880a 0x2f7e1d583a9065a 0x238647087b70ee5 0x1d345f0c1730f51) (w 0xc425f1c1ff0fca 0x1fc5264be58466 0x2f9e11c8310949b 0x2fa6346808d0df9))) (q (q (w 0x4b248bc91708d9 0x2fae07e8a7794ee 0x7ec0ff803f036d 0x5e600c817897db) (w 0x14925f7c07f025d 0x232428645258712 0x2fce07d80e697e3 0x1e45fac3710771)) (q (w 0x2fe616d8bea97ef 0x136426a84a91655 0x2ff6075883297f7 0x293c001802f12c1) (w 0x2e406c4bff8422 0x1f7c55a81129803 0xa845304ab5825e 0x30160f18afa9807))))) (q (q (q (q (w 0x20b205fc0bf0259 0x9c5314c07934a 0x302620d857494c7 0x13522eac5d50b59) (w 0x17ea605c9c708b2 0x16a40894c0d84ba 0x116c3fc4c0f8172 0xb3c2d64c11901a)) (q (w 0x305613e859a9827 0xd12516c2e91459 0xdbc423810b1186 0x13dc19e84fe982f) (w 0xe6c1924c1989e6 0x2d1a60dc56110ca 0x28c2b24c1d82ce 0x5c40b580328147))) (q (q (w 0x210260fc1a50356 0x101c3fc4841835a 0x12a425687dc9843 0x12b625684068fbb) (w 0x15c2611c5771159 0x137c604c56d1812 0x16b42d985d30d12 0x174e147892289bf)) (q (w 0x7ea612c82d0b35 0x14a42b04c27834a 0x30ae1fb84d69853 0x306a616c4af0b39) (w 0x15e40654c1b884e 0xe641cb80b70b3e 0x13542038459024e 0x135205bc4af1646)))) (q (q (q (w 0x30c62cd8c2f8b16 0x30ce0f081e90a31 0x15842b185371285 0x250e1f78b408a6f) (w 0x6b415745378a6e 0x9f413d85989683 0x30de26e8570986b 0x149a4cdc99b0a4d)) (q (w 0x1a246044c398706 0x30f62bc8b0e9877 0x137434c88f50a21 0x16cc32f8c18987f) (w 0x310e4e089709883 0xfb4622c40709a9 0xfcc40643ed89ae 0x31265158c4787da))) (q (q (w 0x312e25480c71645 0x229e0d688a70fc9 0x8ea626c08f041d 0x19c0b481f7041e) (w 0x181416a41f78426 0x181619688b685ab 0x1aea627c08f0421 0x2bd657a86b10796)) (q (w 0x1a8a628c44f0d95 0x158a629c6ab052e 0x31561f485030486 0x2b12115c22b0419) (w 0x87c3df4ac58382 0x2ef60058bbc98af 0x31660b9832d0f95 0x2e92350c6a10579))))))) (q (q (q (q (q (q (w 0x144c4d84ba585c6 0x87c49d49b180ae 0x1d9c03786ae9277 0x317621c866a98b7) (w 0x2d260b98b491581 0x29ea50cc5331431 0x169462b4c5f934a 0x4fc0a386a498af)) (q (w 0x2dee0b98b7a98c3 0x482631c32d09ed 0x343264c658f76 0x1672326c00b000e) (w 0x343224c67894a 0x1baa634c00b000e 0x4fc5a54c6b827e 0x1ddc4014c6d8b4e))) (q (q (w 0x16ba386c78f0e1a 0xffa3bbc0f301ea 0x17dc14f48038782 0x11fe1fe847e853f) (w 0xad22fbc4010c25 0x1ba2309c57110de 0x7845de4c6f8912 0x2dda639c19918e3)) (q (w 0x5443d74c7582e6 0xbb41748ba898ef 0x5941748b0e98f3 0x1d840d687ae98f7) (w 0x2a4e549876098fb 0x31fe36d81450ee5 0x3400580070e1d 0x320619687aa8e1f)))) (q (q (q (w 0x23da641c3cb0f8d 0x50c3524c85977a 0x19325e7cbcf0d7e 0x2f9a643cbb70272) (w 0x8fc5944c8985da 0x323622786d69917 0x323e36781390dd5 0x324636d81390ded)) (q (w 0x2e0a25bcc8f096e 0x230c1b94c938a52 0xafc21289a0992b 0x40e08184a51686) (w 0x26863c583cd0d79 0x28421e9c3d3161d 0x7a41244a1185da 0x326626e83b0992f))) (q (q (w 0x1b2264dc44f0db5 0x113c35f4c9d889e 0x236e46d81ca993f 0x214244ec0771139) (w 0x255435e485185d6 0x2dc61c78b7092ab 0x23820f7c1ef0739 0x12f4560439d83e2)) (q (w 0x2b0625d8afc91c3 0x1f5a57ec0bb1745 0x13a45c347d78b4a 0x276e0a589da970f) (w 0x307a292c4eb0a49 0x13ac4cd4ba3829a 0x2f7e25c8bde9337 0xca25ac4b5105d))))) (q (q (q (q (w 0x12f462c4033829a 0x40e1728102897b 0x2fa20b1c1631699 0x12ec59f482f8642) (w 0x24ee2d2893a8977 0x14da25cc4b913c9 0xf344704537847a 0x2cfe028864a93cb)) (q (w 0x1044211832313a1 0x1f343be442390e6 0x26c18849d1862a 0x1acc24486a4969b) (w 0x307e0f28bbc97d3 0x1bd2341c6831909 0x2459f4c5981e2 0x321627c8564967f))) (q (q (w 0x1ae2650c62311c1 0x328e0d68c7d0442 0x1ec2652c04d0125 0xb6c5244ca78a32) (w 0x1f0c19687909493 0x32940964ca98886 0xf3c4704ca58262 0x1bcc07887909957)) (q (w 0x20a61758828995b 0xee2657c7b50f3d 0x2ccc1044cb18406 0xc44270859c9667) (w 0x32ce25782ef09ae 0x238265ac1b91779 0x50c3574cb78796 0x2b8c0a38afe9973)))) (q (q (q (w 0x1d4c0a286c895c7 0x32f603c83729977 0xc1a5f5c2e517d5 0x32e436545e18bc2) (w 0x31be63787689973 0x1d9a65fc4a508f5 0x2e763b88769173a 0x21aa660c32d0f15)) (q (w 0x15c50146e18dc2 0x30de2028c369407 0x1f0c2218cc10f59 0x232c0f18c929983) (w 0x326664c87709987 0x301a0aac1550cad 0x32643ba4c078b2a 0x2b9c3b34c998ede))) (q (q (w 0x331e45683b4998b 0x15602a804d0879 0x1dd2664c4e10b2d 0x1dc43b78753154e) (w 0x333613d82f49997 0x1a8a667c3af06ed 0x2e7a668c147028a 0x33563b38cd389ba)) (q (w 0x3184374813d0d5d 0x17de20485f699af 0xaca5fbc3e917ed 0x65465a45f98bf2) (w 0x20d265ac20f0422 0x24454248358216 0x2e5c0dd800a99b3 0x24088864a8377)))))) (q (q (q (q (q (w 0x285e0838a168c97 0x336e19183911389 0x11f266ec1c5048d 0x246a66fc37111d6) (w 0x21bc478495b92b6 0x3341478bb290df 0x338e1b8864a99c3 0x29da5d6c28f1759)) (q (w 0x4ec3514ce5821a 0x4dc0a086a499cf 0x339e67386be8d4b 0x21ea674c00306f5) (w 0x1c8c1bd83b311d6 0xd5c0cb803690f7 0x78466e40378ac6 0x158428b855d0332))) (q (q (w 0x7440b08412832f 0x23fc49c45179142 0x136426b845b02b6 0x150421b4cdd886e) (w 0x70c5274cdd99ba 0x2ab430d8ab099d7 0x135423b89fe8c37 0x126466e895b0fe2)) (q (w 0x26423f8caad086e 0x33741ec83e507be 0x1fc455684370932 0x256e5948ada8fe3) (w 0x4ba556c8fd1889 0x4ca461c8bb1186 0x12645564ab1811a 0x186c21b87f102b6)))) (q (q (q (w 0x339a0adccdd086e 0x4dc37344378d4a 0x56c2df461b8d92 0x1fc65ae85608b7f) (w 0x1e043b381470d61 0x1ae40a186d8955b 0x337607584ba96bb 0x1bb2347c15b0d1d)) (q (w 0x1da2673c6d1026e 0x51436c4a899512 0x50435a4ced8ee2 0x179a668ccd10da6) (w 0x1a4a2f3c15b02e6 0xe561c78c33072a 0x992349c3f309b1 0x78c46d4cef8176))) (q (q (w 0x1f160ad87c499e3 0x1e52679c22f1651 0x2f4a67ac77f0796 0x33de6018c8b1292) (w 0x2692676cced0f39 0x334465c4cf98a52 0x33f610f830299f7 0x33fe2d185a70ee5)) (q (w 0x32e66688cb90ed5 0x1aaa635cc6b0ecd 0x1d62680c6b702e6 0x19245634cbb9976) (w 0x70e0e181529a07 0x34163d581730e9d 0x1e0234dc15b0d35 0x56c48a4c6b98d6))))) (q (q (q (q (w 0x341e281855c922b 0x56c1af8ad908d1 0x10fe0ad843e95b3 0x132a267c15b099d) (w 0x56c23644cb82b6 0x11ae0ad846a88db 0x1332234c15b08d1 0x56c26444cd82b6)) (q (w 0x131e0ad84c68993 0x1112221c15b0885 0x56c220444582b6 0x11be0ad846e8883) (w 0xeaa1d4c15b0751 0x56c1d343ab82b6 0xeb60ad83ac874f 0x22a2489c15b1225))) (q (q (w 0x56c49748a982b6 0x16860ad85a0925f 0x1f6a34cc15b0d31 0x56c34e47db82b6) (w 0x26be0ad89ae8d3b 0x26b2496c15b1259 0x56c1b349ad82b6 0x8ee0ad823a86cf)) (q (w 0x2b22332c15b0cc9 0x56c3e34ac982b6 0x25660ad89588f8f 0x1f2a371c15b0dc5) (w 0x56c4f047cb82b6 0x24c60ad893093c3 0x2d2a4a7c15b129d 0x56c3fd4b4b82b6)))) (q (q (q (w 0x17ee0ad85fa8ff7 0x210248bc15b122d 0x56c3df484182b6 0x30fe0ad8c3e8f7f) (w 0x208a54cc15b1531 0x56c5a4482382b6 0x7de0ad81f69693 0x31b249ec15b1279)) (q (w 0x56c62b4c6d82b6 0x30360ad8c0c98af 0x1b82654c15b1951 0x56c5ce46e182b6) (w 0x33060ad8cc0973b 0x1eca0adc15b1905 0x28e2641c5a302a2 0x24e42698d098722))) (q (q (w 0x544406899107b2 0x101a685cc830f42 0x205e40688171476 0x16943d087b307ca) (w 0x342e68587750b4e 0xf9440b83e51641 0x2c862c0855c902f 0x136426b84070736)) (q (w 0x343e6018ad09a1b 0x28fa428c24110a2 0x143a51fc3f1143a 0x8243cb81a306be) (w 0x8741fe823b1236 0x23d43168301088a 0x189c30f86210c1e 0x8ea310c7b10f16)))))))) (q (q (q (q (q (q (q (w 0x2384033806f196a 0x64436e80d30c42 0xa3c13d8ad105ea 0x155429a82c50b1a) (w 0x1d44196851f09c2 0xefc3c585970b36 0x5443ba813b11ae 0x20342bb87ad0df2)) (q (w 0x1af41f583f1102e 0x28fc063845907ee 0x18c422143f79a1a 0x5cc41284428c43) (w 0x3c448b462781a6 0xa400e8356904b 0x164c2ad858c803b 0xc3c1898c0b09b2))) (q (q (w 0x9c0be40299062 0x1fe440f4831841a 0xa601485851816 0x161615985bb0dc5) (w 0x28fe15182a115b5 0x298e1048a630419 0x186265ac8e10f21 0x1fea229c45308aa)) (q (w 0x7fa22ac35f035a 0x1e41dd4d0d92aa 0x13341c4855080f3 0xf461e886470ce6) (w 0xf061e084870999 0x299a688c1450db9 0x6345c34a678a6a 0xa441638302970f)))) (q (q (q (w 0x6940d585af02b2 0x7fc0fe816b02e2 0x1872689c60f0bd6 0x1b7268ac07b00ee) (w 0x345e5f986bd0286 0x2f9e6458be71a1d 0xb9c08e809f15a1 0x4bc00f8be705d6)) (q (w 0x34443ba8d150c3a 0x345c36e81430d7a 0x27e5a6811e803f 0xbac1738c8b15a1) (w 0x2d405c812f013e 0x1b740a186bd003e 0x1b7200fcd110eea 0x7e00f86f90272))) (q (q (w 0x1e2a04fc23f15a1 0x3454098411d876a 0x1be4173c12d01f2 0x1b740a181390d7a) (w 0x27c189401f803e 0x47a04fc94914c2 0xc4204dc09b0616 0x345405a809b05de)) (q (w 0x187204dc09f0252 0x27c04d87df1602 0x26e5f9894905ce 0x27e00f8b230f41) (w 0x20a46018cf315a1 0x229c46d8ca6823f 0x1d8c09382c505d6 0x3ac07c80fd0196))))) (q (q (q (q (w 0xe5c1cc895512a2 0x101c22c872b071a 0x1eec00f87a11806 0x47c39d8221013e) (w 0x1eca04dc09b0d7a 0x135204dc09b10a2 0x1e8404d809f895e 0x28ac3d0409b803e)) (q (w 0x1e84623801f0197 0x1be409a86bd003e 0x279a04dc6dd0136 0x183c2d0411f8212) (w 0x12a45958b22824f 0x50435e801f0f42 0x1dd436e81370df2 0x1e844888c450136))) (q (q (w 0x1be40a086bd003e 0x26c3ba86dd026e 0x26e0e28674803f 0xe2173c1710065) (w 0x6b4496403986a6 0xc2e1c68cce85d7 0x243a1a9c94f0db9 0x1cfa33ac34d068e)) (q (w 0x1f0c3b4482981a6 0x43c05e887290a3 0x238441389c89293 0x279e2028914929f) (w 0x2d361fa83ef1325 0x11ba5f3c3bf074d 0x21bc54a4c47880a 0x333e4e588aa90df)))) (q (q (q (w 0x104262ecc5d0a4d 0xe3c1bb4d0f953e 0x8420983569a23 0x1c5ca435782fa) (w 0x12c0f74b958016 0x2e82025c3b90142 0x169c5394d15846e 0x34660f38d1788e6)) (q (w 0x33fc3cf85a50ed5 0x1dd42f7873e9a37 0x1db43b2876f0ee2 0x34762d38a8e8ecb) (w 0x1e743d085ef0e8d 0x347e3cc87790f36 0x1d9668f85a70ec9 0x299c1234d1f8476))) (q (q (w 0x16641718d169a43 0x32c40e74d239672 0x32c60f08a0306f6 0x201625384ab100a) (w 0x16340ca8c351779 0x156c2ac88ad0aee 0xe3c49c4d2583c2 0x346c6928cb1063e)) (q (w 0x15ec41c4805900a 0x346c299855d1a4f 0x1632694c4d31962 0x80c0c98195141e) (w 0x92c12783df07b2 0x20146948d251a36 0xf645a2419383c2 0x1612125cd1b07be)))))) (q (q (q (q (q (w 0x1bbc20282cb01e2 0x1322127c5a70f42 0x1b8c2f8864718a2 0x1ba43ba813d080a) (w 0x18dc127876b0d5e 0x68c0b085351a46 0x2dfa09ec4830aee 0x7340e880030112)) (q (w 0xf662818d22839b 0xc5bf44c98abe 0x1f822c2c1cf12a6 0xdec468843d040a) (w 0x4f40e6858510c6 0xf6c1f083bf0962 0x64c1f288ad0ffa 0x169c3b7413d8496))) (q (q (w 0x78c2cf42058f36 0x23442dc45f18a6a 0x1614431837b0b73 0x15dc09e85f1039a) (w 0x64c12583db115a 0x14041bd8938827b 0x15842b18a030a66 0x1ecc2d287748497)) (q (w 0x1fa448085848be3 0x218e20287ea8fc3 0x218c2d284050f29 0x644c0486399fe) (w 0x18c427b8617088a 0x19ec33e83650f92 0x1eac26e856b0cca 0x1dec3d287950f5e)))) (q (q (q (w 0x14fc5f840198e3a 0x13742b58a750cf6 0x642d287710ede 0x17c43f0857310c6) (w 0x24e40a983390152 0x1c8c1bd83271266 0x12ac24181a31406 0x4f41258d1b09a6)) (q (w 0xa5c36d40198326 0xa2c5d6854e827b 0x17943e085b70ce6 0x8ec3db817303f6) (w 0x92e4038d1a8327 0x18b429fc0dd0d95 0xd6420284690c76 0x139439f85150eea))) (q (q (w 0x235c241880d0ed6 0x24fc192454f8a52 0x153c2bb8665915a 0x153e2948b6f0ed2) (w 0x1322332cb6f0cc9 0x209431b81971a4a 0x1ff4272851506b2 0x12c440682c50dde)) (q (w 0x15dc46b85990906 0x169c5b781a30cca 0x6412585290a9e 0x30d468c89f08033) (w 0x13842ad858d032a 0x1e742d38770832f 0x97407886128a9f 0x6b4127873f0dd2))))) (q (q (q (q (w 0x101426e8a630476 0x153c10287fd1a16 0x157c2cb84b10906 0x642bb84c90c6e) (w 0xf6c1928577032e 0x12d2127c3e507c2 0x1cfc3658bcf0912 0x17b225ac76b0dd2)) (q (w 0x1b4c180817301a6 0x169c6688a8f0e8e 0x1d9431b82e5096a 0x9ec68b8aeb0476) (w 0x15542c68d0b051e 0x64162824f0a6a 0x15dc3fe83bf0a7a 0xf841ed8325040a))) (q (q (w 0x2ba44b3424f87ca 0xa3c3b286370993 0x16342aa89f08bdb 0x82641882088c27) (w 0x14f42f68afb0475 0x65c12786130ccb 0xf6c19285770032 0x232a0cbc3e507c2)) (q (w 0x65e00c819709ca 0x93e28181950ac5 0x158c299850112e5 0x345a3dbcc290ac2) (w 0x16623e0ca6704f6 0x16263db85570b12 0x1c8c20980910421 0x157429a8533048e)))) (q (q (q (w 0x643e085890fda 0x1fd40cb824f0f6e 0x13742d387a08b13 0x6b4102850d1996) (w 0x1cfa3f0c6370a9e 0x5cc403c7470b4e 0x1f8433485eb03f6 0x814118823b035a)) (q (w 0x134c31b8d170a9e 0x15e42c7859112ce 0x14d429485570b1a 0x345a412c2130a3e) (w 0x20c62ce88e714ce 0x232c1bd838f09a6 0x24e4272850312de 0x16244128b6f0aba))) (q (q (w 0x6600c81970f6e 0x65e54a89950dc5 0x1d8200cc0190495 0x1cb468d424b84ba) (w 0x2cd468f45898032 0x322412c28f0c6e 0x26ea064c10f08ee 0x3245388657081a)) (q (w 0x338c4c383af041e 0x345c0c888250206 0x15542ac858d04f6 0x264c4f5859b0a7a) (w 0x15dc46b83230642 0x32600c85890e52 0x1556281824f0b19 0x103423b8aab02bd))))))) (q (q (q (q (q (q (w 0x155468b827f085e 0x27ac0648cdf1272 0x1ca419085770b36 0x343a064c0190b12) (w 0x104400280370766 0xc9428088ad08f6 0x6406489c506d2 0x169c3ba48d18b12)) (q (w 0x7419a493f8f42 0x57c0628d16803b 0x14d44688107003a 0xdc41928b6f0a02) (w 0x3244e288ad06d2 0x32600c85890e52 0x23ac501808900b1 0x2404123405986e2))) (q (q (w 0x14d42c785550ac6 0x20b41f0850116de 0x23462c480190192 0x11d41d988831141) (w 0x91c01b805911a2 0x15542c68d1706ae 0x14a42b1801d00ca 0xf8428085350b1e)) (q (w 0x20b425084a516de 0x642c487290192 0x7622d8d1a8033 0x6424c834d09ad) (w 0x642be859a806f 0x29dc5e1823a80b3 0x19c28f82130122 0x1f44487854f06b2)))) (q (q (q (w 0x16423a83470642 0x21941a6855d006e 0x16600c8351003a 0x2f0a032c24f0f81) (w 0x1654048823b199e 0xd6401b854f00b2 0x157428f88650426 0x743e8806706a2)) (q (w 0xd1c1a6890f0642 0x7466389c10032 0xde00c8321068e 0x23404880c5048d) (w 0xdc41dd8563142e 0xc9446c8535105a 0x16600c8369006e 0x73447989790475))) (q (q (w 0xd6450b88ab0c6e 0x15641b7854f01d6 0x236429a851f00b2 0x1164538859b058a) (w 0xc94214882d0842 0x160400c803706d2 0x84411d40598032 0x18dc0e888f30193)) (q (w 0x2ae4017854f1156 0x3ac02c83b308b2 0x147c29a8a71058a 0x10a446c84210b36) (w 0xdc00c882d064a 0xdbc1b8836906b2 0x1642038d1a80b3 0x104202cc01906d2))))) (q (q (q (q (w 0x20b446f8a510842 0x16602c80370032 0x24e2127c3e51271 0x6c39a43b3806e) (w 0x3cc07a814d0b13 0x1f0c3e689d1141a 0x18b443682b31682 0x6b433486630b7a)) (q (w 0x137420286370fc2 0x1ca6102854f127e 0xa5c22086290601 0x34743a386d301a6) (w 0xb9425a85a719a2 0xefc00c84470e52 0x1643fe893f080a 0x16e411d4301858a))) (q (q (w 0x236428f85590602 0xf6c50f87bb0b36 0xecc4568429082e 0x93e00c8037049e) (w 0x1164502881d1a35 0x93c00c8d1b006e 0xc06467856a849f 0x93c47f8aaf1a35)) (q (w 0x31721d9c0370032 0x69c0d780cf0036 0x1f0c3e684690712 0x18c431f850b0a22) (w 0x101433d867d1192 0x140c690859e835f 0x14cc3db855d0b0e 0xe2602c801907b6)))) (q (q (q (w 0xc0288055025d 0x1641d9838906f6 0xdc00c824f11fe 0x346a02ac50903e2) (w 0xdac50f832508b2 0xdae12780370032 0x2ae452c802d17f9 0xe262238a55064e)) (q (w 0x1644b78a3b06f5 0xdc00c824f11fe 0x2a1a25ac3b306d6 0xf6c1d7837b0006) (w 0x93c02c83b3096a 0xdac3b880550476 0xdc47f8a3a80ab 0xebe1278019080e))) (q (q (w 0x1c7411d81af0601 0xe2420287af0ef6 0x1ebc2f8840509ba 0xebc3ca87ab0db6) (w 0x23fc1b584070722 0xd6402c8037088e 0x6402a85a5049e 0xdc00c8459103a)) (q (w 0x28340678588835f 0x18b443687c30f9a 0x147c46c4301880a 0x137418086630a16) (w 0xdec369803b127e 0x111c3e783db082e 0x1643fe8d1b06b2 0x93c3888779040a)))))) (q (q (q (q (q (w 0x169c1b5879d0032 0xdea01dc1af00aa 0xdac01d896f13de 0x16401b8019035e) (w 0x2d0462c4019849e 0x1d842d28752806f 0xde01b87928077 0x15637b85a50dd1)) (q (w 0x1663b485a50f29 0x6be36d85a50d95 0xd644798d150475 0x147c5fb847903de) (w 0x20c11b820a83df 0x7bc11d80390042 0x147c23d80eb11e6 0xc9c04087d08043))) (q (q (w 0x111c1fe8421087e 0xe40108c428073 0xd6428586630c5a 0x14cc28f8a05039a) (w 0xbc416289d70c6e 0x14a42a7893f09ba 0x345c2bc859b040a 0x346c62a88310a6a)) (q (w 0xeea010c4d70032 0x57c03e804b0046 0x1edc217896f081a 0x14042ab83251272) (w 0xbc413f80210b1a 0x345c2bc859b00ca 0x315441885350a66 0x8600c84d71a36)))) (q (q (q (w 0x641f483e71a35 0x8ec2c285ec8047 0x16542c782370b1a 0x2dbc29b85630fda) (w 0x64416849d0a02 0xe668d853d0046 0x155c40285ed0b19 0x8ec29e85290b2a)) (q (w 0x8f468b8579046e 0x315401180390f6e 0x232a025cd1b0032 0xe3c272837b0396) (w 0x2dbc59c893912de 0x8f411b8d170096 0x8c01080390f6e 0xe600c8d1b18aa))) (q (q (w 0x57c50582bb0c6d 0x11d4033807d12a6 0x331c3e8807906b2 0xc942a783471382) (w 0x147c29985290b2a 0x109c29b8d170426 0x306c11b823b18aa 0x6401180210072)) (q (w 0x346c01c8b211a36 0x270434940398046 0xe424c8019101a 0x1a4a025c0230042) (w 0x12ac0258325003a 0x640108039094e 0x33a450240198046 0x12ea010c7231572))))) (q (q (q (q (w 0x169c3c040238c7e 0x18ba01cc0190ece 0x26144e4851f132e 0x19e2025c4dd065a) (w 0x21b42318a0d083e 0x1db2032c50b0cc6 0x12a03cc7990b4e 0x24fc01c8d1b088e)) (q (w 0x28ec48f404b8ffa 0x1814585407d905a 0x198c2f586550fca 0x8c411d87e10cd2) (w 0xa9c01c8d1b0486 0x153c102893f09ba 0x10244c041cb8426 0x1c400a81490632))) (q (q (w 0x1f940fd843f0c2e 0x198c2f5862d0caa 0x14f40d687e10cd2 0x137415380791a36) (w 0x814196854f127e 0x2e4c09841ef8072 0x6a42e6420b819a 0x14340a481870cb2)) (q (w 0x232427884f70c2e 0x82c221862f0f92 0x14f40e58d1704d6 0x24fc26e80791a36) (w 0xe4102832d0a9e 0x84c0f7823b0032 0x147c29a84470672 0x12c03e8865157a)))) (q (q (q (w 0x81468d80190a9e 0x12c2c087ec8097 0x161c691404b9a36 0x346c29487ed1a0e) (w 0x15742c383d88397 0x261449f41ef9a36 0x93e01c84470ffa 0x61c32c81a70b99)) (q (w 0x13dc30b850d0292 0x61e3e488c909e2 0x3345658953107d 0x8ec0c3862f0886) (w 0xaf41288c08830f 0x143432c81a30bb6 0x1f2446488930c2e 0x82c221862f0c56))) (q (q (w 0x111c00c826b030e 0xcb403c8d1b0a7a 0x24fc26e83390072 0x15c32541878a9e) (w 0x345c4b38231039e 0x644e98595030e 0x346c29985350a3e 0x93c03e88650642)) (q (w 0x72c2a781ef0a3e 0x64102804b0c6e 0x97433b404b9a36 0x169c35a407d82e6) (w 0xe400c806f18b6 0x1eec2ac8a38830f 0x1ff20e5c04b1a36 0x2d34102893f129e)))))))))) (q (q (q (q (q (w 0x7be1df80391a36 0x287c2a7824f0409 0x111c0f7851f07de 0x287c48d804b1a36) (w 0x644a183ef0842 0x7be02587bb1a36 0x16f44c388670c6d 0x15cc26e856b0cfe)) (q (w 0x153c1fe80eb058a 0x11e453f89f10b2e 0xfe41cb8a7b0c86 0x82e68d8019127e) (w 0x6b41d48a450a21 0x330c2a784dd06be 0x7c401c8d1b0c6e 0x266c12a8806849f))) (q (q (w 0x142c2b6814b034e 0x187c47a88930a22 0x153c26e835f0752 0x15cc2c3818115f2) (w 0xb8417185971a2e 0x82c3fe859d049e 0xe5c49f820509ca 0x72c0f783f906fa)) (q (w 0xe468d853d0032 0x12c1a687bb077e 0x147c4c282048397 0x1ff42a78039088e) (w 0x1eec1f78a1f1236 0x250c210893f0032 0x250c46c8d1b0096 0x61c0f7cd1b0096)))) (q (q (q (w 0x239c68b41cb8396 0x82e68d822d0462 0xe5c1058a190abd 0x72c11d81ef07f2) (w 0x346c02587bb069a 0x72e22c804b8032 0x72e0e580c70095 0xaca0f7c8290d95)) (q (w 0x12a127c1df03b2 0x12ac51d42bb880e 0x72e02581cb0576 0x157215dc32d0c4d) (w 0x16943d543018b1e 0x2cdc31c8cc506d7 0xd7c0e584470032 0x540588acc86fb))) (q (q (w 0x12e4288891d03b2 0xcb44c284f7007a 0x1dec3d58ac909ba 0x18bc46487c90c46) (w 0x18ac426846f1126 0x2c61af84050882 0x16942a289850edd 0x18bc311837d0162)) (q (w 0x7c422380190882 0x2c60e585f1080a 0x1c6a1b5c36b0edd 0x3341b586950966) (w 0x72c22385f10162 0x2cac26b40b186be 0x316c15d873e86fb 0x6bc2238019073a))))) (q (q (q (w 0x72c1b580b10476 0x116419284ab06fa 0xaee0e5804b003a 0x1aec03786950be1) (w 0xdac15d85a506fa 0x111c1af80b10476 0x7422c83250956 0x3422058c04b0396)) (q (w 0x116400e83250956 0x12ac4e281cb0096 0x12c00e8459064a 0x2c60e580b100b2) (w 0x643b385a50f11 0xdf62978a388577 0xc9425585a50f5e 0x2c4025801d08b2))) (q (w 0xdf21c4c1cb0576 0x7422c83250956 0x72c15d80b10ee2 0x1cb400ec3890096) (w 0x4b9a36 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(12,13893107841),(14,14564196481),(15,933921),(16,8634058130525808877772),(17,15827788350986566361114),(20,132506252435649),(24,3122240455364105195389349438561857214248787978),(25,2028404386284037923462673126735878),(26,954875282531164297),(27,52176945458194211648724393209652174875),(28,123158188269646),(29,1080969476168491066),(37,131956093747329),(42,1080969474155225116),(44,1080983770222305370),(45,16616688715103144019930474951534026758),(46,13651113095330943262770),(47,1032474637155697984122497769489),(50,7545341131412402209402262718595099),(60,123158188269669),(62,2353044271366085089298874074783786),(76,673497714993779046120530518030),(77,1058448728514699406),(79,15101264029),(81,8892393607401084952716),(91,15101034653),(95,12013715603),(96,14832787611),(98,92918531571846),(99,132506252378321),(100,93469629595694),(101,13959577696),(110,1540284404378034201),(115,10335953035),(116,15101264077),(129,14698373277),(142,936859786455957582),(143,129205167079563),(146,14765400237),(147,2629760),(158,1080925487582617655),(168,1974465),(169,94018043199622),(170,70729060313450381449445510),(171,124804368777350),(172,14905419600110310195234),(173,4722875442959758254112),(174,95117554827398),(175,99515601338502),(177,856721307421084549534565490717),(179,194621209362531),(188,10847144907794660253719),(190,11275657350),(191,11678310534),(195,8265006115323828887567),(199,96218677174414),(201,2720984950090757108769693778823324532088324118),(203,287236849126132926577954447389),(205,7674741852705658118286),(207,8597119600882409939086),(215,131954281291800),(216,13355924648406880313355),(217,10994520702001000833034),(218,2150183021712667094620374800023562),(219,10994736881380184383498),(221,7121253956603356496011),(225,842269349062525062),(230,1053956124741828779),(231,1053937981860438154),(232,1053944578930204810),(247,12885426199),(251,3288653839),(258,123158188269670),(260,96768768688296),(261,71334888489505626204266625),(277,788225053955334286),(285,1425454),(288,16174817449),(293,8855274888140710928435),(294,1053947873639292992),(295,1414190210337841178),(306,102266997989522),(307,12483723443),(308,12081062034),(316,16443138194),(320,132506923532469),(335,247607352773352924822072737816),(349,131954281291854),(362,247606446115881701997610811420),(371,16616688732438838669019731254139215882),(373,4722848400468722704410),(384,1103514415427985616),(389,981899631356141706),(397,194621209395299),(398,14942313105852063088706),(410,1085481323139809415),(418,986402131404865678),(420,15637995654),(421,18136064262251954405949466),(425,513463688196710448),(426,13355901074),(427,8560262142083443523751),(435,454634856505781752285016908601761049657410),(437,131954281291878),(441,129206508961931),(453,13892763793),(458,1085496717645291693),(462,1080969473349263407),(467,1504246261309063238),(468,1504246261309063182),(469,1504246261309030414),(470,1504245711217672206),(472,916185044975410292786373419106),(480,106390194929469433955590176),(488,124524082295749764014538784),(489,1099010266178748593),(494,116562259992721),(502,15101296785),(507,16175079538),(511,247615513981974117185715519494),(515,15101272268),(521,13356040359),(529,8634062628074497917066),(530,120410818969754),(539,85771571175457),(540,14351864145614343323654),(542,113813010628742),(543,188022394601542),(544,188022394601494),(545,188022394503190),(546,188021991850006),(553,123314123386405014953541657),(554,264946674421302480245042307086),(564,1558296054712647754),(565,1558296054712647706),(566,1558296054712582170),(567,1558295504352788506),(569,864790096045736000),(575,990912328102002771),(585,247616118703174372530829410332),(591,121510733349021),(593,12323339334091656667215),(598,123709890961565),(600,14832697501),(603,72543149938050993176117281),(605,12765628834750780792858),(606,38689869460746877066993711),(611,12987084341976316444752),(612,103366643884202),(613,12987084341976316444704),(614,12987084341976316379168),(615,12987084341976047943712),(623,61479127544630898690383651207710572578),(624,130307833077937),(625,284754017687061764280986845209),(626,227),(638,1621353597059530792),(639,1621357445551554600),(651,70729503089362892556976266),(653,1062978719843696715),(658,32947139713123221101887532),(659,1639371844329504812),(667,132505379643537),(668,120960037912749),(671,12618437690877605838903),(672,15101288656),(677,13577312604388730871887),(679,1053965470992965738),(682,1099010814726766761),(698,204517015191604),(705,284758853980834193189330411567),(706,1053956123936522411),(720,3539072),(724,1237131),(725,14698127502),(726,14315123789751604543522),(727,14942159955973048975366),(728,15089733908562725388294),(729,15089887040847405711394),(730,15101198540),(731,3449143),(733,2842939),(734,3547451),(735,3383424),(738,3514641),(739,3547417),(740,3186971),(743,891425031278863905493223071816),(744,14794739135668052885538),(745,12953296953),(746,10884029392041627942946),(747,120960977100942),(748,11031603344631304355874),(752,316932297315451575566866890784),(755,4722830383870988599310),(757,3547439),(758,4746638502427466880100124995747887),(759,19109924334234076596652248870003597359),(760,131954281291890),(761,96768767647783),(762,3547447),(763,2332724717515814161207132285911046),(764,1445688469694529562),(765,576493741612089370),(768,3416379),(769,14161232019),(770,13208332681419029930031),(771,80273610948710),(773,316932297315487604913977212942),(775,3547457),(776,14647165200672710262850),(777,73753367300028339561398456),(778,3285353),(779,891425031278863905493223014470),(780,15052993570294320398402),(781,837755296960430113),(782,80273610948722),(784,235851150311446),(785,3481935),(786,3514703),(790,3449175),(792,3514711),(795,1008911882130563130),(796,12322906983029065515087),(799,3514715),(801,1085496717980950733),(802,1080944184179867760),(804,3514721),(806,810742502202245148),(809,34760454700612563551961138),(810,3449191),(811,8633918497494601515146),(813,1053922586415644778),(816,2973999),(818,4888640138125368425061925185208449),(824,2842959),(826,1058466323519627465),(833,869297544500707496),(837,96718788228419618752167965),(838,123709286916303),(839,2842752),(840,4722848418613416312911),(841,123709555286161),(843,3383639),(844,3408000),(845,3440768),(846,3473536),(847,4722884453457749278799),(848,8633923006042299809964),(850,702640711069343769),(851,1053958323832209555),(852,123709756743887),(865,80273610948632),(880,4722659247634904252433),(881,12765561280206010277917),(893,1099010266179010769),(894,936862535436583047),(896,80273610948662),(898,837749804301860922),(900,1914089222441615402),(901,927821796849270862),(902,539769061058762446553242501160),(903,981883686357368922),(905,120410483581133),(907,32342566118351713591754831),(911,1163291),(915,6510288950),(917,123709622460623),(919,2150183023526277184971203076702218),(921,86322065752118),(923,35737752051729),(924,53329938096145),(946,579423645315587138119583334447),(955,122407096840672632358789126),(986,8264925050529462878257),(987,1085487370924056752),(988,12322934004627232383050),(989,14832836817),(990,1058466322848489614),(991,576496490458251296),(993,1540294300586934294),(994,576514084792041504),(995,576514084523606048),(996,3481959),(997,4722884455657577693222),(998,1540294300586934342),(999,119311240405195),(1001,1058448728514674830),(1002,11142297321521979711530),(1003,11806425149669892284448),(1004,8855419025868775497821),(1005,3506304),(1006,123709890879645),(1007,1204366),(1009,13355960682153647882282),(1010,11142315338119512449038),(1011,134153036472491),(1012,16375980203),(1013,995401077208334400),(1014,132506923630800),(1015,7490080713748104462364),(1016,72846414644858892733243558),(1017,132506923581642),(1018,132506252411087),(1019,13892968602),(1020,132506252411081),(1021,24181431311148993462222862),(1022,1008926176184377434),(1023,864771402066083904),(1024,1008886590141939808),(1025,16617317566373177972753288620104826886),(1027,123158188269622),(1028,123709756735695),(1029,1058448728716075162),(1030,15101305032),(1031,14765531309),(1032,82469412519982),(1033,15101288602),(1034,3481903),(1035,16175079631),(1036,3394610782213591580694),(1037,113813011087535),(1039,123709890977992),(1040,12953518129),(1041,4722830383871055749134),(1042,579423645315843883437900439664),(1043,2810191),(1045,12953444525),(1046,14832853192),(1047,123708951306375),(1048,596758433824042806924681740417),(1049,113811198787734),(1050,14698537099),(1051,113811266068650),(1052,134156593627341),(1053,11745312907),(1054,106115422896282),(1055,120409073827982),(1056,4722848401019082522671),(1057,12953493680),(1058,102814740168794),(1059,8670987639222433071242),(1060,18136064257745605194104854),(1061,14698070163),(1062,3416411),(1063,2842967),(1064,103371201222221288081719318),(1065,16174817453),(1066,14630568019),(1067,837755299443515453),(1068,837755300248821821),(1069,119859653009472),(1070,10403078286),(1071,869297544030929050),(1072,8634085096041432768608),(1073,72543703619648610645205075),(1076,67706782567808519551508531),(1077,96718788228417968880746513),(1078,3449203),(1079,35063091929821754662772762),(1080,70730204160225930346872970),(1081,8634062630277010899082),(1082,7084382987553988771984),(1083,119852807610407),(1084,12953518253),(1085,8634058125577939419339),(1086,12550586515),(1087,120409074057386),(1088,113812742193233),(1089,102816753819802),(1090,15200693613227128848416),(1091,1163287),(1092,1058466323049865370),(1093,15101296841),(1094,2028404384168011861222355525255174),(1095,2170465435547780508135207559380998),(1096,12013748371),(1097,3416435),(1098,1670866251771428886),(1099,1261591),(1100,11142315338119445266446),(1101,936862532081139847),(1102,14698029195),(1103,1008926723457204320),(1104,8633913992245169733770),(1105,11208343687),(1106,1630433364417462346),(1107,32340979549718945017839630),(1108,12987016787981636993041),(1109,120960977617083),(1110,132505379938511),(1111,132506722107441),(1112,10334953487),(1113,13355827335),(1114,113813010628743),(1115,13208332681418425950255),(1116,13892763783),(1117,129207784136843),(1118,129207784259693),(1119,1058466322848465038),(1120,72846488503903778604712080),(1121,15772434571),(1122,15101288649),(1123,1080959577744744497),(1124,3481963),(1125,132506923581610),(1126,1666466560019808306),(1129,16376365117),(1130,14764908605),(1131,134156593750236),(1132,15839469781),(1133,102266259734699),(1134,1008859097451667511),(1135,120410617757896),(1136,1504258905759932430),(1137,53329938096157),(1138,1418692713071067178),(1139,15839494325),(1140,103915594293390),(1142,8633913992245169840270),(1143,113813011087495),(1144,11585073225236054728730),(1146,3416427),(1147,106115422896298),(1148,14161207430),(1149,986404330495197326),(1150,129207717552333),(1152,114363102478511),(1153,120410617782426),(1154,134704738697353),(1155,129207784562893),(1156,121510599188622),(1157,38689205292379185615208470),(1158,129207314784410),(1160,123708816728209),(1161,576514084792107040),(1162,576511335945879578),(1163,27808651491857247890653210),(1164,2028466290842674116885172300431366),(1165,8634067138824709456076),(1168,1099010266179010764),(1169,12953518237),(1170,123709890978009),(1171,1085496717980852429),(1172,113809789468811),(1173,113813011087499),(1174,576493191252230170),(1175,576491542320398358),(1176,436899747295928345),(1177,114363102478471),(1178,932356183876026503),(1179,12953452601),(1180,114363102478536),(1181,111225344855148633803726895),(1182,576493741612023834),(1183,123158188269682),(1184,1058469621718966472),(1185,132505379938449),(1186,8707921672962785788108),(1187,134156258123989),(1188,70730241049204429214081162),(1189,1228939),(1190,96718234826095207838384153),(1192,990908476791406732),(1194,927820695726317583),(1195,981886983818403975),(1196,4722780864068108902429),(1197,869293695941599404),(1198,3039567),(1199,1508769654561849426),(1200,8634058125027579388042),(1201,12953550905),(1202,8855306453474438643856),(1203,103366643843242),(1204,103366643818669),(1205,1053944571010342955),(1206,12952477745),(1207,936862535571275915),(1208,70730204164734479723225288),(1210,106115489988665),(1211,12322934001327489499150),(1213,2028466290842674116884622544617478),(1214,247615514018881117783767400466),(1215,67707889381477186628796509),(1217,8892389113699881304268),(1218,34760602292582301121052751),(1219,120960977551547),(1220,188431),(1221,8855306451275415355536),(1222,221207),(1223,1085496718383653076),(1224,1080992568194990280),(1225,129757070590152),(1228,1062978719844114637),(1229,33853944681719847509622818),(1230,1396146674501730329),(1231,132504104698001),(1232,927820695726727249),(1233,132506990485703),(1234,132506990485680),(1235,1085495067505336465),(1236,35737752051741),(1237,8892398117600668303566),(1238,1504253408134668358),(1239,8296332496021207130562548075782162),(1240,130305953980587),(1241,1085496718383653081),(1242,1630361895557636173),(1243,13318999609771288756258),(1244,132506990739537),(1246,842271548018737298),(1247,102815746965650),(1249,15200693613226860347424),(1250,120960977633482),(1251,132506252443860),(1252,12618090917005437370447),(1253,1053958875198742702),(1254,70729097265498520244568235),(1255,1058452027854921882),(1257,8634067138824843673804),(1258,11806749443478283321376),(1259,14765482165),(1260,129757137445021),(1261,247605539200129040543652315146),(1262,869290946491195534),(1263,1013430877136036052),(1264,576524531696156754),(1265,15101288665),(1266,12322888965331215327246),(1267,576523980396781594),(1268,8892393620597372199057),(1269,16376365229),(1270,130306826453197),(1272,129756399468732),(1273,1085497268139303115),(1274,134156593365165),(1275,869297544769175725),(1276,13097638680886774136866),(1277,13892796561),(1278,13892722715),(1279,123709756743882),(1280,120410416062609),(1283,1058466323519676623),(1284,117269494144196338226946082),(1286,13726043985930529439826),(1288,134156190752941),(1289,113813010046991),(1290,120960977592525),(1291,120960977641619),(1293,123616834470152191827386402),(1294,123709890822301),(1295,132506923507916),(1296,13624262795),(1297,96718788228419618550841369),(1298,13208332681419164295238),(1299,114363102445713),(1300,114363102011463),(1301,1843408),(1302,14765531317),(1303,122105197422654854925770786),(1304,15101305049),(1305,120410617757883),(1306,102816485294234),(1307,8892375600151817486536),(1309,1085488471039672525),(1310,15101264072),(1311,869296444720668844),(1312,98967590600758),(1313,1099010815867715793),(1315,1843407),(1316,986394433816969373),(1317,67707889489577873350295645),(1318,132502896590993),(1319,96218677100678),(1320,120960977551507),(1321,12550643854),(1322,114363102445743),(1323,542281213413427157804422217866),(1325,102814740168758),(1326,8670987648019868237962),(1327,123709823770769),(1328,106115221594269),(1329,128104917229738),(1330,103366643761299),(1331,132505111339181),(1332,66498447057536491931697290),(1333,7121240445798635397174),(1334,5302181942),(1335,96218677100583),(1337,1008905284121591904),(1338,35063091988392191936053318),(1339,12617998490),(1340,1950085030084952078),(1342,98416425255046),(1344,3367548648892260790728930442054176270729756678),(1345,102816082509963),(1346,788210208669253766),(1348,981890278393331745),(1349,8634085135073625366571),(1350,123151745294393),(1351,67707557569739948162424879),(1352,2089335797133173826439968242941962),(1353,8855274904080005603375),(1354,13651113095329869160503),(1355,1878064824006098994),(1356,576487143736950822),(1357,11437499272096421175334),(1358,1080926589241925649),(1359,120410684416142),(1360,14698496157),(1361,14832787602),(1362,123151745146919),(1363,109412029912708484048576559),(1364,123709823787215),(1365,13892796551),(1366,8265069192107898028065),(1368,113809789468807),(1369,8634058074443668545626),(1370,119859250954382),(1371,1695883),(1373,10537255051),(1374,132506990543049),(1375,129207784546474),(1376,12322906976431257542726),(1377,12550643862),(1378,1085496717980688557),(1379,12987016787981905813536),(1380,12323506018405763858446),(1381,120409141239978),(1382,163425616307353245215308726278),(1383,797233348962942992),(1384,98967590600818),(1385,869293696008708231),(1386,837768498281513018),(1387,11745280135),(1388,32342160285473544417697806),(1389,810744701695393960),(1390,15839232093),(1391,103366643761291),(1392,846779546095444141),(1393,7084337934513203847201),(1394,99517547561103),(1395,105558418448448),(1398,102816418209962),(1399,6862977020473640075402),(1400,129207784300717),(1401,842269349196808334),(1402,1080977169931051089),(1403,8264979100320718872634),(1404,132506923630768),(1406,103366643605651),(1407,96217066496016),(1408,106115288629383),(1409,806229005225246854),(1410,648548035370131481),(1411,842272097774551186),(1412,63229100056630),(1414,247615513981987629636415406086),(1415,1099010266178748588),(1416,1080970025991839919),(1417,98416626581638),(1418,833262699832221838),(1419,71032730812578761746538634),(1420,1058470170803527855),(1421,8670811983991209574535),(1422,106115489955975),(1423,14765531324),(1425,15101198493),(1426,128657558978707),(1427,869298093920968847),(1428,12953452713),(1429,123709286916241),(1430,96768768532615),(1431,1085497268139139241),(1432,4243165518151660650518),(1433,8633913992795529773222),(1434,1053944579802652841),(1436,15839223989),(1437,1085491220020134100),(1438,134156593750204),(1439,986391133067272331),(1440,11585037196439035723823),(1441,990912328639144093),(1443,13355929156955920621615),(1444,31132791689943105130586126),(1445,4722659249284238802973),(1447,1080981022584717456),(1448,120407731691654),(1449,113256207949902),(1450,128657893703769),(1451,15033319513),(1452,106115221545133),(1453,1085481872359030959),(1454,1053921484756230177),(1455,8634058125027780444298),(1456,1053948428093325418),(1457,846779546430816403),(1458,6936818041062713122950),(1459,1080977166776803382),(1460,918845935957803149),(1461,869293696008462390),(1462,123709756252314),(1463,132506990534857),(1464,128657693171867),(1465,12953551029),(1466,120406858768467),(1467,13208386729564038815782),(1468,1058466322848104590),(1469,13208337187767436369967),(1470,70730204160226477888061574),(1472,7084252339176946802713),(1473,8707921672960638042284),(1474,1008892088102420513),(1475,31738066224965565326655522),(1476,132505044328583),(1477,542280306608377477140784988298),(1478,8265069165717538734161),(1479,11745280145),(1480,936862533691826311),(1482,810744151738220686),(1483,869293696008708238),(1484,869293696008708198),(1485,12618581872587074895894),(1486,856725237389638869256136818714),(1487,13355924648408021327914),(1488,62871780364736984255660168),(1489,247607957310063223079140941863),(1490,132505916629165),(1491,1666395641519816795),(1492,124806650757288),(1493,927820695726858321),(1495,106115489980585),(1496,120410617364555),(1497,11437499272096421175318),(1498,102816485359770),(1499,98967590600728),(1500,1053941280395296874),(1501,846779546028318867),(1502,98967590625448),(1503,927840490828922958),(1504,113254932537383),(1506,7505378012115240624332666365689894),(1507,54408008319310177917214753),(1508,277330306792417224490123542568),(1509,981847947866824794),(1510,8265123242997524987979),(1511,85771571437601),(1512,70729023428980979902242951),(1513,98967590600806),(1514,12953518261),(1515,1085495067438088337),(1516,10335936647),(1517,96718788444595699669393440),(1518,11437247068317056942099),(1519,12323478933583933595662),(1520,1053900590612340775),(1521,11142887295272188502030),(1522,106115489980561),(1523,1504317179809054790),(1524,8043483056850581823504),(1525,1532061),(1526,747805852612901954708832616486),(1527,11745312913),(1528,1914089222441812010),(1529,10537279627),(1530,986402681496125579),(1532,12953542813),(1533,123709554925713),(1535,8634058125026035843214),(1536,10403111046),(1537,12953493661),(1538,851282046211186861),(1539,1085489020929548464),(1540,13726043985930529177650),(1541,16175079644),(1542,4722884429816101527578),(1543,981886983818403991),(1544,16175079645),(1545,960671695881713977011655163933),(1546,120958897037493),(1547,8670987648569691291822),(1548,108816532138533191453835302),(1550,896375582583995310105178890287),(1551,130304208887976),(1552,132506252312777),(1553,134706349351119),(1554,134155117068476),(1555,11142099159290017587238),(1556,132506923434160),(1557,132506252443793),(1558,129757473112221),(1559,134705275699385),(1560,123709823615161),(1561,129206173704365),(1562,15839207605),(1563,13651108587333000847410),(1564,1639371844329496620),(1565,15054209559237616894002),(1566,1080992566047318188),(1567,4722884455657577725994),(1568,59485224696296469153607600217912557602),(1570,15101296844),(1571,1558308699096301594),(1572,1843345),(1573,132506252451997),(1574,932341891634348167),(1575,932341341542989959),(1577,79169199742992),(1579,508942496047685664),(1581,7600923328665922953231),(1583,596758433823993266230007300240),(1584,702640713217089569),(1585,1612345298024783910),(1586,8006828266634064593036),(1587,129757070459037),(1588,1080962878159519856),(1589,8265069192108703334433),(1590,436884901942657053),(1591,8043645193034236928064),(1592,98967926169768),(1593,128105185681579),(1594,108203104088588605979025455),(1595,128655813378154),(1596,124807523311784),(1597,1099010266178789557),(1598,8855491099955487432747),(1599,1080969471202172961),(1600,131948912173127),(1601,106111530057825),(1602,1085497266528452713),(1603,6641602578040792817697),(1604,12953428113),(1605,12953395345),(1606,6845898841),(1607,927827291655487521),(1608,1080949679992872993),(1609,8892389113697733558444),(1610,129207784562827),(1611,8855504605810728960144),(1612,916185045491923666189163905088),(1613,131948912320601),(1614,102261091672122),(1615,85768417255452),(1616,1914086471850647566),(1617,594281947880267333963476230187),(1618,927837190817448070),(1619,1062960574143283306),(1620,12618554794363924897814),(1621,12322934004626023915534),(1622,981870487519322139),(1623,8855446057364291846193),(1624,70730204164734479723012267),(1625,128657961525405),(1626,12323406875440139853838),(1627,12322934004627232382990),(1628,123158188392481),(1629,1008911882129981473),(1630,129206508986507),(1631,120410617389210),(1632,1540344328365998102),(1633,8892389113697934983342),(1634,113262583144512),(1636,1099006966704513201),(1637,109416420616143826665865263),(1638,7084401006901038776476),(1640,123154966519841),(1641,109412029908202684592807978),(1642,7342742365850772844723108072390698),(1643,864776900026572833),(1644,932341339932147846),(1645,130306893635789),(1646,12765845015779298992207),(1648,11437814574651831443511),(1650,14698381499),(1651,981870486714064929),(1653,842269347116310662),(1654,1053965470992777249),(1655,102266997989527),(1656,103916332499115),(1657,12953444521),(1658,8855419053355559501905),(1659,106113409359974),(1660,132506923376816),(1661,1008911879311728673),(1662,96718788444595699669467183),(1663,131954281291873),(1664,79167991635984),(1665,15827815375333176762400),(1666,131948911910951),(1667,132506990543017),(1670,91281500088043892751327270),(1671,120410752049294),(1672,995415378242396298),(1673,4828285576670432177931104467669742351640838158),(1675,8265006135117924860033),(1677,131956429291649),(1682,8892303535960373993643),(1683,132506789314765)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2526951,get4 s2526951 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2526951 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x101431c84dd12bd 0x72e3498a3c8163 0xdf600e84d51a35 0x71442681630075) (w 0x7422281930c56 0x12bc02a877319fe 0x163c0f781a31a36 0x1dc428a851d0a3e)) (q (w 0x10141be84830e2e 0x1cfc1b58cc50be2 0x12c3b4801909ca 0x346c0e586af079e) (w 0x11a20c9c773003a 0xcb420283a70ce2 0x72c35783cf0ed2 0x120c1ac8773003a))) (q (q (w 0x17c40c9804b1a36 0x144510438986d6 0xe24269838d06ee 0x7400c804b0326) (w 0x1f4c11d404b9a36 0x5cc01d80670f5e 0x2ecc4708ac102d2 0x18bc2fa86230516)) (q (w 0xa5c06984450c66 0xcb402585a50e9e 0x1b6c2f8840506d6 0x126402c804b0b4a) (w 0xdaa01dcd1b06fa 0x5dc48c4193865a 0xa24145844b04be 0x18cc2e385f50062)))) (q (q (q (w 0x218c598844506c2 0xdac2f8829701a6 0x1e943bd871d0e9e 0x126402c83390906) (w 0x1aec1e284af00aa 0xec0d7801d0396 0x12c2d2837d101a 0x28f2018c1931a36)) (q (w 0xc0459d403b8ff2 0x12e2bb857b018e 0x101402ac3f7127d 0x7401d40598062) (w 0x14dc62f40c78062 0x15dc17a8a6703ce 0x642cb88e70b3a 0x11ec45580ff1356))) (q (q (w 0x2d220c9c01908f2 0x30d42c641af830e 0x812180c01d0af2 0x8c40d7c23b035e) (w 0x1f21b0c2130062 0x153c0d6820509ba 0xea203ec23b127e 0xd641b5c56d12ba)) (q (w 0x1f4465851909b6 0x8ec2cc81870ae6 0x345c11681e703c2 0xfd4109825d06c2) (w 0x2af44d28807077e 0x1404180893f0c6e 0x31c3fe8193105a 0xdde01883fd00b2))))) (q (q (q (q (w 0x2b2c02b81c110e5 0x706086848105c6 0xdf60048057160d 0x33e41df83f506c1) (w 0x201c1be88730fda 0x43424081c11a2e 0x140400c830106ee 0x31c3fe8193105a)) (q (w 0xdde01883fd00b2 0x4cc1c4c18f0475 0x15c02885ed072f 0x128400c847506f2) (w 0x15641ab8210875f 0x345c332823b15ca 0x18dc41281d10eca 0x1204083810d0216))) (q (q (w 0x163c2c6828f075e 0xddc29a85290b2a 0x1ff40c9882d0a02 0x741fe8059018e) (w 0x228202cc0310a7a 0x156468b835715ca 0x17b433288250476 0x16542c781d10b1a)) (q (w 0x74280853d0a6a 0x16642b9807c818f 0xd8468b81e7045a 0x201c1df83f50426) (w 0x31c1808abd134a 0xc40c9882d0a02 0x43431b810b020e 0xd5e2728514818f)))) (q (q (q (w 0xc424080c70a52 0x61c26d836a818f 0x8ec465857304ba 0x8b40f085990c6e) (w 0xd8468b81e70382 0xc041df83f5100e 0x6429487ed19f2 0x64c4168501127e)) (q (w 0x70606383590062 0xfd410981870ff5 0x6b455e89a5077e 0xc40c9882d0c6e) (w 0x7042a780c706b2 0x64c23a837c86c3 0x8b41188b9486d7 0xdac1b089a50476))) (q (q (w 0x14441685010602 0x64c25081c106f2 0xd8606380190062 0x16542c783af0b19) (w 0x140406381c106c2 0x14f400e8193105a 0xc8420840c78062 0x14a429983790012)) (q (w 0xdf441241938032 0x10942c6827b1a2e 0xde40c983250aee 0x14d429e801908ee) (w 0x64e00e85290a66 0x261c2cd8ccd0b19 0x74192882d0aee 0x30430141c19542)))))) (q (q (q (q (q (w 0x14a400c89d30822 0x14d429981c10642 0x97432940c18326 0x13744038637065a) (w 0x345c102893f13ae 0x13e42808503105a 0x14d4294854f0182 0x30606380590062)) (q (w 0x14044c9882d1a4d 0x7060f3855e8327 0xdae25083618b3a 0x84c1168c3300f9) (w 0x16642b989a5100e 0x264c1b084710382 0x1f20e0c63706d6 0x15cc109823106ae))) (q (q (w 0x129417a8599134a 0x201c31b882d08e2 0x1f618081c11a2e 0x82c1d481870475) (w 0x15742af83bf1286 0x2a8433d83590c46 0x15cc2bb82f50ade 0x97403e85970b3a)) (q (w 0xc0431b81c1100e 0x31c0608193127e 0x6ba03ec03100b2 0xefc4a182130416) (w 0x15dc018855d0abe 0xc40c988070b2e 0x80c16141878182 0x104468789cb0186)))) (q (q (q (w 0x12742af84e50a2a 0x1f4086818708e2 0xc406380c10326 0x185419f861680fb) (w 0x1a144c2832d0c72 0x18fc237846900ca 0x198c33386550c4a 0xc429e84dd0a16)) (q (w 0x19649f835f00f2 0xe341c78d071061 0x6600c85151306 0xcb40f38c8514e9) (w 0x165c47385731a2e 0x153c26e80590b3a 0x15410284e50032 0x2c203cc03100fa))) (q (q (w 0xefc058c5970ae6 0x153c10287fd00f2 0x1f402a84e50032 0x2c43fe40798062) (w 0x139400c854f040a 0x26e4018807d00aa 0x1e601880790a06 0x15c426182850e8d)) (q (w 0x18b443687cd09ee 0xcb438b88190f92 0x120c234863d0c76 0x153c1af84dd00f2) (w 0x8143fe80590032 0xc403e805509ca 0x14a4032854e8033 0x1ff410280190a3e))))) (q (q (q (q (w 0x6602c803100fa 0x6202ac03d0871 0x6600e80310076 0x2b6a018c577128d) (w 0x14042b14059962a 0x1e629a89d880cb 0xe203eca430b19 0x6415d801d0076)) (q (w 0x762df89c28033 0x2f8c3ae88230e79 0x2c6202846a8073 0xd2401689571065) (w 0x2ce466182030776 0x299c1bd88cb177a 0x16644b7838f0962 0x15ec2ab89390b2e))) (q (q (w 0x1edc27285010a06 0x299440a80388183 0x1634062869d0b22 0x20411d8875048e) (w 0x19c0488087011a 0xee2063c2130032 0x61e65880c710f6 0x61a0c9c4050889)) (q (w 0x157429987b70a6a 0x1c12060c0c10fda 0x1874303865b154e 0x175c2c78554830f) (w 0x5cc3e541af801a 0x1874303865b0e02 0xc942bb85548383 0x8ea003c335000e)))) (q (q (q (w 0x6bc0038a850382 0xeec1dc832706e2 0x1e29487130032 0x1c04007821d1045) (w 0x3e00c86070ffe 0x3428180c70ac5 0x20411d8585001e 0x19c0488087011a)) (q (w 0x1e29480c1000e 0x6be192882d142d 0x220c0e880c7025d 0x6bc28085630b1a) (w 0x304389815f020e 0x31e00385790a52 0x10ba0afc08717e9 0xeec13f802d11f6))) (q (q (w 0x234192882d184a 0x15e40638b891266 0x3040af8713000e 0x31e5b78992800f) (w 0x1c4c0638535000d 0xefc3e240078182 0x1d6434586ee8183 0x1daa063c0190ed6)) (q (w 0x643e285bf110a 0x8ec3e28a8e82bf 0x49c0e6830714c6 0x7062ad83e5077e) (w 0x1632093c1270609 0x1f120e6c503165e 0x6453984b1178e 0xefc00c87c48407))))))) (q (q (q (q (q (q (w 0x245a102c3e9179e 0x145407881a306b2 0x4ec0e0878d1196 0x1ad43778759105a) (w 0x163427282050ed6 0x80c13d82f105c2 0xfa41f283e10032 0x164c0e682c5077e)) (q (w 0x30343d041c18b2a 0x1d64416878d01e2 0x80e00c87470dde 0xb8c1018cd70f89) (w 0x6416281c105e6 0xefc1f483e507c2 0x2a3c63087c48383 0x3c5328ccb0072))) (q (q (w 0xefc0338087011a 0x1a6447a85a10bd6 0x44c49a42038032 0x10f20c3c37b030e) (w 0x2adc1bd8187000a 0x1a6447a82030992 0x12c44f886130a3e 0x6411d8c23105a)) (q (w 0xfa41f283db07c2 0x61e0e084e51196 0xf8441b855913e1 0x27c20c3c1c1030e) (w 0x104c43842038a52 0x184c1078ab70322 0x244611882d1a4a 0x1612102c3e10406)))) (q (q (q (w 0x80c1028c2313ea 0x61e1f081c1030e 0x10f20e0cc230b35 0x32e40af4205916a) (w 0x234007415f851e 0x2f3c3b5400f80ce 0x57a105ccd10b56 0x1f416283bf07ca)) (q (w 0x61c1f48c230382 0x14d42ac805882bf 0x1f413d857f0b2e 0x326202cc0911846) (w 0x23d41828ccb021a 0x1a6c34c860910da 0x61e10580190b7e 0xb140c3837b0409))) (q (q (w 0x61e2cb851f051e 0x1dac63782e51995 0x8146688304840b 0x16fc34c860911ea) (w 0x147c0c3800f035e 0x235c03e8597051e 0xb1402c823b1846 0x57c24181c1156e)) (q (w 0xf841f283e90032 0x33443b5400f87b6 0x1a03ecbcf00b3 0xe344a24007801e) (w 0x8b4570400f8a2a 0xe540f1859c82bf 0x1a6a0c3c5351196 0x165a0d7c56d10da))))) (q (q (q (q (w 0xb2c4ea41c19356 0x14043758c6b0b1a 0x7044168499094a 0x15cc1fe84050efe) (w 0x21b412e856d0ae2 0x1d0c2df86090d36 0x81600c80070ece 0x244c1478433125d)) (q (w 0x14043c08c6b0b1a 0x704241882d0932 0x159c202877f0206 0x1e2c00c874307fa) (w 0x720e0c573000e 0x1f1414783bf115e 0x14043c08c6b0b1a 0x64241882d0932))) (q (q (w 0xec2105c0070ece 0x21b4081820b021a 0x6434c88f50d36 0x1c3c582050eaa) (w 0xc1409b86ce848f 0x1bac281858d051e 0xb1417182e5177e 0x2efa13fc59b13ae)) (q (w 0x2ed42ca82e3039a 0x120c4f380eb057e 0x944123877f04fe 0x21b42b981c10ae2) (w 0x1d9c2df86090d36 0x1e2c10287550032 0x26e43e241c1800e 0x246a0e6c4830b1e)))) (q (q (q (w 0x7344d5847913e6 0x12c2bd878118d6 0x10143bf8103048e 0x640e089e107fa) (w 0x1e2c10287550a12 0x31ac060404b800e 0x12642528abd0f02 0x1e2c26e804a8183)) (q (w 0x82a025c0070f0a 0x15c46b8d11094a 0x1e1c46585290a2a 0xc92081c0070096) (w 0x120c1c78d110182 0x2ab43df40c18032 0x2be44c789430426 0x78c5df85031a0e))) (q (q (w 0x15dc060859d058a 0x145402b81030af2 0x14a400c87671196 0x1394003804b0f0e) (w 0x154c2df8672800f 0x30619584f08097 0x8aa081c2270aa1 0x18c422241c1837a)) (q (w 0x8161718538839b 0x1a62105c21f0039 0x643df422b952e 0x9fe311869c848f) (w 0x2fea15dc3e90ac1 0x1a72172c911080e 0x27463242f18e12 0xc06464869c85eb)))))) (q (q (q (q (q (w 0x9a2013c02702fd 0xf5c266417f8186 0x82e2d2820a8657 0x1a3219ac3cb099d) (w 0xd26269859b0aee 0x1721abc48908d9 0x59461e43618ae6 0xdc61418c1886d7)) (q (w 0xc3a1bbcb290411 0xd7c178437d8992 0xe5642d8b9c85e3 0x1d34202835f08dd) (w 0x25c21d7c7450e86 0x2a4a1d8c939071e 0xece0ff82011946 0xee6224844d0c31))) (q (q (w 0x68c15c893d0e79 0x18621e2c0eb058a 0x31c21e1c3c90786 0xf26188830f032a) (w 0x4ba1ecc1510e9d 0x11b21edc09114b6 0xf143ed863f15ba 0x2584289801901d6)) (q (w 0x313c3fb80030e8a 0xb41de83590056 0x4345c543c58122 0x300c08943e18122) (w 0x25841e281c515a6 0x2cb462783bd07c2 0xc048802b005a 0x24409887f7000a)))) (q (q (q (w 0xf860488a4e878b 0x2402983551251 0xf6c04883e10a2e 0x5840be43e7878a) (w 0xef402b81d11142 0xf141ed809107ce 0xf6e1e28091149e 0xf821f3c85d0fed)) (q (w 0x24442e43ef878a 0xf6c1f781c70e02 0x71e048812f078a 0x63a1abc0f106ad) (w 0x1c04097813100a6 0x17e418343c58fbe 0x3ac372873d0596 0x1f6c56e802287b7))) (q (q (w 0x1d343a282f10a3e 0xf6c3e9810d0572 0x1d0c00c873f026e 0x1b1c09780eb038e) (w 0x8440d18b2d0426 0x8e37283c50056 0x44c1748499163d 0x8c56982351622)) (q (w 0xf140028003165a 0x89c3df4023825e 0x8e0118130878b 0xbdc09d82cb048d) (w 0x91e1508bd48277 0x1cfc11782291482 0x1aac37282130276 0x1c04082873d00fe))))) (q (q (q (q (w 0xf6e011808b010a 0xc441898c05147d 0x111c01d43ef8032 0x1d44655869f0e9e) (w 0x1d0c3a587db0c4a 0x41c1ed83ef0e8a 0x2143808067038e 0x8c03f86ab0116)) (q (w 0xcb431087da8077 0x6453583ee87b7 0x18c431187db11c2 0xfe60e387430c5e) (w 0x101426a84990e89 0xfe42218445088e 0x3343a8874b065a 0x19c0e38743025a))) (q (q (w 0x2902011c03b0046 0x12bc011403b99e6 0x135c1cc812087f3 0x1c0405a83f914d2) (w 0x20ec5f7812d0116 0x111205ac023025e 0x621fcc40514da 0xacc162869b163a)) (q (w 0xfe4319862d0b7a 0x84457781a30ea2 0x1d1409880cd0056 0x3ec39980ff0116) (w 0x1d0c39e80b501d6 0xfe205ac023038e 0x1d1434d87510c5a 0x4b45b68019019a)))) (q (q (q (w 0x8c05a80fd17f2 0x1d3a011c1c70e86 0x642d183ef046a 0x18c43ed80230e8e) (w 0x2d60e3874307f2 0x84600c85a307b1 0x113c11b815b0e9d 0x1c043638139165a)) (q (w 0x4c42d580b90dca 0x1d0c03f8bef113a 0x8c3a38211038e 0xf3410887c6846f) (w 0x71c3a182370d56 0x1d1a0e3c0230e8e 0x71a1f7c0230e72 0x8dc35583ef0e4e))) (q (q (w 0x279a0e3c0230e8e 0x3ac39986e50912 0x334098812d0116 0x8440e38745016a) (w 0x8e3a880230e8e 0x7205ac8790031 0xe0c4cd41c78426 0x8de18085108423)) (q (w 0x47e08f81c91379 0x1cc40d688e51681 0x13743a3820904ba 0x78c17187590f36) (w 0x1e740b082c503ce 0x15b2180c7a106b2 0x16742b98b7110d2 0x198c43687470fd2)))))))) (q (q (q (q (q (q (q (w 0xd640d181e50a22 0x1e843cd84dd0602 0xa3c54d43ef8f3a 0x64334830d0bea) (w 0x6b40b982370a22 0x8244b387310eb2 0x13740b081650e8e 0x1e8418083ef0f36)) (q (w 0x23321f7c79d06b2 0x6434c83d31126 0x1e6c26e822d0452 0x259c3ac825d0f3a) (w 0x1d1c18081e102ca 0x1f521fcc7a107de 0x1cc40d685110cc2 0x1e6c3ac84dd07f2))) (q (q (w 0x84c0f0874712ce 0xd643d0830107de 0x259a180c79d02ca 0x19545e243ef82ca) (w 0x178c2f288930b6e 0x1e6c12e87d502e6 0xfbc3ac81ad0e8e 0x7840f382130f3a)) (q (w 0x13743cd43f98f42 0x1cc41fc87a10813 0x79c4b443f98f3a 0x15b42b98598884b) (w 0x1024449874704ba 0x1e8421287590d32 0x7a41fc82290032 0x1a621fcc79d03ce)))) (q (q (q (w 0xc3444984098032 0x10be2b9857f0ada 0xa3c47a830d0811 0x8243988583168e) (w 0x10bc2cc851f03ca 0x1d1c3cd825d09ba 0x7963ce83f902c2 0x1cc442082ed0031)) (q (w 0x78c3a3820904ba 0x1e740b081e5058a 0x15fc3f341e587f2 0x6416c89f712ce) (w 0x284c3c0430d82ca 0x5cc25e85e70f96 0x10260d181b90e62 0xef454780671045))) (q (q (w 0x1f2c3c08327076a 0x1cc43b58173097a 0x10244b3820905b2 0x5943a3879b061a) (w 0x1e740f2875902c2 0x7963d083f90602 0x7ea180c25d1259 0x287c00341fb843e)) (q (w 0xed614b86dc861b 0xfe63a880d30db9 0xc9401a834d0141 0xd361da801c8143) (w 0x294053804900c5 0x43c3538872814b 0x9f4568410f8012 0x9f6188830f032a))))) (q (q (q (q (w 0x66661481990fd9 0x10262538b2b12c9 0x2b7a028c0510615 0x13740d7430b8392) (w 0x1e1c61b8784835f 0x1e6a217c77f0f16 0x2dd4220446390c2 0x11c634d862d1226)) (q (w 0x2da20c9c32d0325 0x12ac10243938726 0x1e5c02e8792840b 0x17602e86f48943) (w 0x1e7a259c0190fb5 0x101425044b59936 0x32a43bf44a18ade 0x130e24487c48973))) (q (q (w 0x132657a8b8d0f3d 0x13363a1868d1645 0xc4a26dc341170d 0x34c22144f18466) (w 0x2441f34517889e 0x14e6272892687cf 0x151634686fd1281 0xeea2a7c0eb1025)) (q (w 0x30dc3b445558106 0x155e3b8876f0eea 0x1dc43b781af0ee9 0x59457641af8032) (w 0x159e1718ad08ab3 0x15ae19085771849 0x277a2bdc5030ac5 0x4ca2c1c4d50852)))) (q (q (q (w 0x87c63e458995fa 0x164609c86d88b1f 0x622dcc89d0cb5 0x54400345c79906) (w 0x17362d28bda800f 0xcaa014c0290031 0x168c19a432b8b46 0xe6e1cd8cda866b)) (q (w 0x25221e8c5a307a1 0x52c0da45d78012 0xc360a8830c836b 0x17da2edc5330b39) (w 0x2408f45ed8632 0xbdc00c8306823f 0x4460888b3e860f 0xdea0adc5a302b5))) (q (q (w 0x5ec10345f18722 0x33422042078116 0x17e627484f28bef 0x1592309c35917cd) (w 0x287c48d45058a0a 0x15044e383eb0842 0x185e5ef8cb48c2b 0x188611488e90621)) (q (w 0x28e0f581ed0145 0x1acc3ca8cab0f21 0x189e13f8caa83db 0x2152314cca10d39) (w 0x128611588930942 0x3c2b08c730ab9 0x822295cabf0a56 0x14ac4c141bd837a)))))) (q (q (q (q (q (w 0xea44bb8b8c8a57 0x18be196843e8c57 0x11f623e8aa30901 0x120628a8c1f0a39) (w 0x18de08581070ffd 0xac01688bf1141 0x4c408686370216 0x1f1a015c091025e)) (q (w 0x34c36b46378286 0x18f664087888c77 0x192e0b481730191 0x28da329c2331085) (w 0x1d2a213c4270f76 0x18be31784410c76 0x18ee3b983cb0ecd 0x15ea32cc3cb0ec1))) (q (q (w 0xc5c1b3457b8462 0xd9e1d383178702 0xe063c48b490f55 0x6d2330c8c70f7d) (w 0xac4157804303aa 0x12c42ed832483ab 0x1f3407184448bb7 0x8845a440e3880a)) (q (w 0x30bc2cf466380de 0xd3c2ad85068ccb 0x141e0b0834f89b2 0x3ac07882c10ebd) (w 0x1d0c20281968ab7 0x65e3bf87550dd6 0x199e1ac835f194d 0x256400c82391a19)))) (q (q (q (w 0x62334c21302e6 0x19a434c823b0452 0x11b4320884d0bd6 0x7840f4839f0cce) (w 0x291c3c5464181e2 0x199c32087508ccf 0x1be424c87970906 0x19063d68125095e)) (q (w 0x78432083ef0ec5 0x225454a43ef83ce 0x1bb437280d304ba 0x15fc2cc46418d7e) (w 0x8a44c581e703d2 0x199e0b081510472 0x1afc37282970c81 0x2cac35146418dd2))) (q (q (w 0x4ec3df813709b2 0x213432081630596 0xa942c685730d32 0x126425384af097e) (w 0x58409285070032 0xfbc333821302ca 0xd7c28c855a8277 0x58e235846906b2)) (q (w 0x65a152c5590dcd 0x1a644268163148e 0x16642b984990906 0x7a41528405084a) (w 0x79c0f08125095e 0x58c2bf80b482c7 0x58e0f381e90b32 0x4ec0b185590ead))))) (q (q (q (q (w 0x49424c81e107de 0x1a7431183ac824b 0x58e1af83a88277 0x65e17681250621) (w 0x29611f80350149 0x7a600c868f0729 0x2a52152c1ad1279 0x224c30088f111aa)) (q (w 0x1b4414b8768872b 0x40e1e7810287df 0x1e543d78c370f55 0x87c2a844258f66) (w 0x1f0c42786e288d7 0x34c1ed4507880a 0x282461385ac8ab7 0x179a320c291052a))) (q (q (w 0x2f72333c1ab00e2 0xe1c285466981aa 0x614279437f86fe 0x22b40324185831a) (w 0x24c45c04065864a 0x1b4c09f86ca870f 0x51463744f38d7e 0x4dc3774387870e)) (q (w 0x13cc1c3876b0ce3 0x1d7c26e875c870f 0x19e6584874c8cef 0x1f5233dc09117fd) (w 0x19d4192468f835a 0x18941d64675940e 0x64573813a8d2b 0x1da43b8835f0277)))) (q (q (q (w 0x14a44cc89828d4f 0x17ec5d1893c8dc7 0x1c2609b86d68dfb 0x16aa1e6c3cd0c6d) (w 0x135231bc0ff17b2 0x2e9c3d347138fba 0x1c5e27684e70f1e 0x1ae2250c4a10d31)) (q (w 0x7238dc6b7186e 0x9444d4723918e 0x2f405c88888e53 0x1cd663b80188e5b) (w 0x226001808919d5 0x1de07d80770255 0x2c8a39ccc8d0f35 0x2ec43e4765877e))) (q (q (w 0x2d5c489477984d2 0xc3a3e0c7a10b8e 0x9d63bc82d704ea 0x1d4454c81730f59) (w 0x1f465b983c88ef3 0x9d613a88f705ba 0x1f4e2e38a470f41 0x289c040819b0625)) (q (w 0x1e820cdc24507d2 0x2e0a1fbc5c707ee 0x16742558407032e 0x2b423f0c27509ca) (w 0xc3c15187e78542 0x31123f0c7e10a62 0x13945c1852f0b2a 0x1f863f082ed04ea))))))) (q (q (q (q (q (q (w 0x2ca4453823f12a9 0x3c415188210fa6 0xba417686f915a2 0x1f843d882c505de) (w 0x9d439d87630f2e 0x11523f4c5c70f42 0x1e2c4aa8bab0426 0x2b443e983111912)) (q (w 0x1fa418782a30542 0xfdc3d987e10f62 0x1d8c39d85c70f42 0x30721fbc79704ea) (w 0xcc2d7824f0c9e 0x4bc075892d04b6 0x5c40b5806700d2 0x1c8454c868f03fa))) (q (q (w 0x6b43a887a70efa 0x23242d085bd0bd6 0xb144b1464f8d3a 0x2e8c37e892f0fc3) (w 0x16842f581fd03fe 0xa3c37e828a8fd3 0x1bf61888313058a 0x16842fa87e90426)) (q (w 0x1fb60d18a5c8fd3 0x1e9c3be83f90fd1 0x287455443f98ea2 0x2aec30e882f0e52) (w 0x19c4aa87df0262 0x5621fcc76307f2 0x5ac49787770526 0x7fc0d282ad02e2)))) (q (q (q (w 0x1ca62d085eb03fa 0xa3c49782e70515 0x84c10d82170626 0x19c06686dd0e52) (w 0x3ac07a871f025a 0x1c842d085f507f2 0x1e5c3a887a70efa 0x9d43b183f70d7a)) (q (w 0x255c65242e78e76 0x25543f480cd025a 0xb9c37c80f1148e 0x1d8c3a887a70efa) (w 0x1cec13a83f70f2e 0x5ac135888c85cf 0x2b440d581a502e2 0x8fc11c81fd03fe))) (q (q (w 0x1e9c3be87210426 0x34401943f98ea2 0x1df456881810dba 0x69417687510f4e) (w 0xb1449e85fb0356 0x2a41fc83111086 0x4c4026811300ce 0x16842f580cd025a)) (q (w 0x1e5c3b186f901e2 0x16842fa86fc809b 0x1fa40338ab481a3 0x1d443d3877d009a) (w 0x1e5c3b186f901e2 0x9d439d82e705ca 0x2d5c454404d87ee 0x91c56841ab8f42))))) (q (q (q (q (w 0x33407580d1047e 0x2046448131025e 0x5443d981ab0d7a 0x1e9c3be87db0c92) (w 0x9d43b187510e76 0x1e2c00f804d07ee 0xea407a88028357 0x2c343ed86250fd2)) (q (w 0xffc24384c685cf 0xcbc1738071074a 0x34c28b80dd0652 0x1df439086dd16ae) (w 0x192431887510f4e 0x1343d081ab0fb6 0x9d43b1879707ee 0x2d5c3e3404d8e76))) (q (q (w 0x6ae2e3801f097e 0x914189819d134d 0x6740518ad0833b 0x1ecc122899f1086) (w 0x6ac1df83cb1342 0xe6c20340a3873e 0x12642c184d50b2e 0x125c610881e833b)) (q (w 0x6743d042459816 0x4b2051c04d0146 0x305a0cec1070e5a 0x28c3c5827509ca) (w 0x1f4c32742e7809a 0xe6e3d887630442 0x171c3b181ad0ef1 0xaba1d2c7b10f42)))) (q (q (q (w 0xcc37c82b5022e 0x19c03580690b56 0x86c10b87ad0bce 0x171c34c8601074a) (w 0x1e9c3be87a10f82 0x1d8c3d881ad0ea2 0x7c1cd87b3102e 0x13413a873b05ce)) (q (w 0x2b42019c0a30f16 0x8e411f827d18f6 0x180415980d1058a 0x4bc34c80cd01d6) (w 0x1df404087d30262 0x1ec40d687510f4e 0x1d8c39d82e70336 0x1af4051878b04ea))) (q (q (w 0x5cc4ce40338066 0x17d43a887ad052e 0x1dd400c873b0b42 0x1862019c6dd0066) (w 0x244c3e38485078e 0x1f6c32483c108a6 0x86414e801c809b 0x6341a18bc880d3)) (q (w 0x2fcc185885880d7 0xa5c00e40a3858a 0x2cb43a8821301a3 0x4c405c80a30c3a) (w 0x1fc5f780190eea 0x7c162803317ca 0x169406887508147 0x7c35e87b3044e)))))) (q (q (q (q (q (w 0x20ac0ca87e681a3 0x3443ba830f0622 0x1b7405182c50066 0x20ec27288ba8147) (w 0x45e0458b1a81a3 0xc4413e823507a5 0xcc00c82dd1056 0x86e17085668337)) (q (w 0x1582101ccf90405 0x156213ec9a513e2 0x10d41d542e78372 0x2b3c11a8a9c8617) (w 0xc2a1cdc0330eea 0x1dd2185c15b0796 0x4fc26143a5876a 0xef402b8870876b))) (q (q (w 0x10f402b8b5e87ef 0xd4c3a843f9866e 0xffe2b187b286a7 0xefc19383a10239) (w 0x155435e411d86b2 0xcc1e583d70f16 0x1fc4d043a1877e 0x83c10d856b0f6e)) (q (w 0x47427a81690fe2 0x82419281a30a1e 0x147c29987b10f5a 0x158461485630a02) (w 0x1a6c32a80330af6 0xefc2e3869d1192 0x1eb208ec2130356 0x20c107816909ea)))) (q (q (q (w 0xe843c586bd064e 0x4743d983cb07ae 0x171c34d86550066 0xffa08ec2130356) (w 0xefc08e84f90a92 0x4761a982130356 0x104a10dcb5b0065 0x1e2c041820f1916)) (q (w 0x86c3d983cb0742 0xe6c1df80330d7a 0x86e08e87750356 0x86c1eb8b5b0f65) (w 0x6ac1cd83bf0066 0x30a208ec11d0eea 0x641a641ab8406 0x27c2101c01f05ee))) (q (q (w 0x8bc1148ad105d2 0x84c27082030eea 0x2ca4568421b8066 0xd3601988431056) (w 0xd321a9c55b0f15 0x34c660421b8436 0xf9430a87970dba 0x4743d084d5088e)) (q (w 0x47422c87a08737 0x1af411382028743 0xe6c3d983a11656 0x4743d0880d09aa) (w 0x643ed86310eea 0x20343d042038436 0x4743d084d7023a 0x18e43cb42038406))))) (q (q (q (q (w 0x1ec4462821b8f5a 0x1e2c1df87db0c4a 0x4743d0820307be 0xd1c52a83528737) (w 0x1eb401984d9088e 0xe6c08e87a10dba 0x47406543478406 0x12ec07887628197)) (q (w 0x86c30f884d0336 0x12bc24c86f90f2e 0xf7c3c5888b0906 0x80c1a380cb077e) (w 0x32e08e87a10f62 0x25140cdc5950fa1 0x344445849914ba 0xc7c01984e50032))) (q (q (w 0x80e08e87a107be 0x4bc58680eb1229 0x1894033806d074e 0x1e5c3ed832d0c4e) (w 0xce43d687a70e42 0xfc43d983bf0932 0xfcc35e83df0f16 0x1e8444584830406)) (q (w 0xc7c2da80cb023a 0x28a036c11d0f42 0x7416282130356 0x643ba83a5024e) (w 0x2b4200fc0cb003e 0x20341a6822f145a 0x1e84272803315e2 0x7c03680cb023a)))) (q (q (q (w 0x3c4374401f8ea2 0x96420185708067 0x19ac33684390c22 0x62c2a185271336) (w 0xcf4020801703ba 0x17ac5bb82011532 0x224c34e87c90b42 0x137411b83830d32)) (q (w 0x28e13f8ac080db 0x1a8a065c6871419 0x17cc157411d844e 0x9742fa85bd1536) (w 0x1cc19783aa8407 0x112426084691232 0x7a10dc44d098a 0x86c2204259880a))) (q (q (w 0x2a431286310c7e 0x33403d86c30fb6 0x1b54360812d025e 0x2fcc2d38bef0d8a) (w 0x13042fb81308437 0x169c3ed89150c62 0x3ec07c86c300f6 0x13cc12c821b01d6)) (q (w 0x3ee66886d305ee 0xef41ac8c47003d 0x3ac07c86c3005a 0x18fc5f989fb0262) (w 0x3ec36780810fb6 0x1b4c17b84f30b4e 0x280436840fb99a2 0x334417b84f301f6))))))))) (q (q (q (q (q (q (q (q (w 0x131431486d68437 0xf6c36b42598d9e 0x169c06686cf04b2 0x4b42d580670436) (w 0xbdc27986d301fe 0x1b6a07dc0fb0da2 0x1a0a10dc5a302a2 0xc4411a822f1622)) (q (w 0x1d1a12cc2e705ba 0x1b4a13fc74f0b46 0x168c3c6421b8436 0x198c3c0432f8f2a) (w 0x1e6c3a386b50f3e 0x1d3a19cc4c90e62 0x132a1a3c6db01a6 0x2e6a1a6c8a917d2))) (q (q (w 0x2a2a1a9c6d301a6 0x8ec0a88c7d0b46 0xe862d187348737 0x6454d80990519) (w 0x17a42e285b704ba 0x1ea45f181730bca 0x8fc35c806f003e 0x2d418782e91772)) (q (w 0x1e1c3a688210626 0x1e7451583bf148e 0x199204cc0190742 0x65c1888c9709a2) (w 0xa8c5b082ed1912 0x1d7c0f886d90132 0x14f4515801904ea 0x2661d0879d0e6a)))) (q (q (q (w 0x2d60f8839b0031 0x4bc2d480250125 0x30046524197825a 0x2b621cdc19712ae) (w 0x1ab4037801f080a 0x126425387571656 0x1f0a1d2c3bf0906 0x27143ab8163104e)) (q (w 0x1bc36480d3003e 0x1ab45a784470f9e 0xefc1d283ed09aa 0x5445238a2b0eaa) (w 0x2640d6801912d6 0x26416e837c8133 0xe0204cc1a30032 0xe7c3a786bb00de))) (q (q (w 0x164c1a7858c82c7 0xd3e00c830f0626 0x259a1bec1510031 0x2d41be82dd06d6) (w 0x2660d180190132 0xa3205ac21b0031 0xe843ce421b9162 0x15c421d84f68703)) (q (w 0x19542f1889309ba 0x1f542f285b7051a 0x2fc13243a182e6 0x64187827519de) (w 0x9961888018817f 0x99c13482b71121 0x2a6a05fc0bf04ee 0x20542db87d512da))))) (q (q (q (q (w 0x97415785ff0bfa 0x4ba133c1730032 0x273447b42778226 0x1d842d18758856f) (w 0x1bdc2d186ee874b 0xf962b4801e87bf 0xfc663485a314e5 0xffe00c8239047e)) (q (w 0x100e1ff8b2907e1 0x1eaa1d0c25d0741 0xf4a209c79b0b46 0xe8420943d386fa) (w 0x84c04c83a5087b 0x2fc15b837d003e 0x922229c01903e2 0xc3c0ca858b024a))) (q (q (w 0xdf4229801907a6 0x28c409243d383e2 0x65464b82490cca 0x2b541d08bd2824b) (w 0x8e411f830f0542 0x84c00f82b707a6 0x2fc04c81f10032 0xc3a05fc0190622)) (q (w 0x1a4c15bc265024a 0x7c4255880d080e 0x2fc1c0801906fa 0xc3c1f6812487a7) (w 0xe041e9801904ca 0x2fe1be81f1017e 0x2fc13f8c49056d 0x2fe1be81f10032)))) (q (q (q (w 0x1154453854f0e89 0x28ac3a183bf00de 0x31243558221148e 0x9fc3a6874f0e7a) (w 0x2fc16e82c506fa 0x27141cd41258032 0xe6a132c4d50f9e 0xbbc16e82650932)) (q (w 0x291c5158b4f0032 0x99605f837d03e2 0x143410b82930421 0x13741d085ef0a22) (w 0x1e943bd86bb0826 0xe041be80990e3a 0x1ed421e42118302 0x2640f882110b46))) (q (q (w 0x232405a838106fa 0xfc412e82af0bfe 0x26400f8265074a 0xba417682c506fa) (w 0x49400c80bf05ba 0xbb41be84028133 0x26400c80bf05d2 0x2d46248098816b)) (q (w 0x2d63ef82768133 0x101c26a85950811 0x291c00785310a5e 0x13940f880191456) (w 0x1f3c4ff40bf8132 0x312452384d5169e 0x2fc092c4990a82 0x307c0058a5c817f)))))) (q (q (q (q (q (w 0xd3c4a282a10a5a 0xa412087f501d2 0x26ca005c4e50032 0x2fc605800b0b02) (w 0x120c1ca400b8132 0xa8c15083f08053 0x58c3c440bf8032 0x3a626483390b46)) (q (w 0x2c0f882130472 0x305c188801906fa 0x26413a81f109ca 0x14620b1c01905da) (w 0x11a41ac831103c2 0x101454a867d0c7e 0x7c2418163065e 0x284429885730b3a))) (q (q (w 0xe9404c827f05da 0xdf4005801904ea 0x6940c0829e82c7 0x34c27682710296) (w 0xd2c437826707e2 0x3c416282e91092 0x5cc49183df061e 0x2fc00f825d05ee)) (q (w 0x9fc13a83a502c6 0x104c00c800b06fa 0x2c197800b06fa 0x305c074421186fa) (w 0xc4c174821307fe 0x9d404c81f1061e 0xdf40b180bf0032 0x2e27282110016)))) (q (q (q (w 0xdaa04cc4470f85 0x27c32640e982a2 0x2c11d8baf01d2 0xdac1f841638032) (w 0x85e415823a8423 0x844132c0190016 0x544005823b175e 0x20342cd42118032)) (q (w 0x138a133c45b0b16 0x120c24c870f01e2 0x2b54133816309aa 0x7c5db86831482) (w 0x994187828f0542 0x2c11d8baf0422 0x49402841638032 0x2e5c5de851d1456))) (q (q (w 0xa8451f80bf1752 0x8ec00c8151175e 0x6418781630016 0x64005823b1056) (w 0x8ec176895a80a3 0x6402882e90016 0x23c42dd8c46817f 0x1c3c00f835901e2)) (q (w 0x2b541f881250902 0x8bc63c864d1482 0x2c11d80bf046a 0xba417782ed058a) (w 0x2fe00c805105ba 0x15cc2a084991991 0x137461b856d0e1e 0x7c05f8bb91732))))) (q (q (q (q (w 0x8ec11a822f07e2 0x14417482ed0016 0x204c38740bf8032 0x16f447880eb01e2) (w 0x7c12e80bf0cfe 0xfc4177864d058a 0x2c11d8235045e 0x6402882e905da)) (q (w 0xba41768ada817f 0x64005823b00a2 0x2fc5944125817e 0x8ec01d8019024a) (w 0x14417482ed0016 0x33cc56a403b8032 0x2c11d82e905da 0x6402882dd0076))) (q (q (w 0x66085883a8017 0x168201dc3cf0cc5 0x2fe2fa80518016 0x28940514125851a) (w 0x2b342ee83310c22 0x19541af82370366 0x4ca0b1c00b0d36 0x120c66e41b380fe)) (q (w 0x34c07d81ee8423 0x99e07d86ca84cb 0x1f6a13bc00b19f9 0x2c025427f8016) (w 0xa7e4be83a88097 0x62412e829103a9 0x2c066892e8313 0x34040378bc083ab)))) (q (q (q (w 0xade6018c8e8547 0xc0a16ec00b0611 0x2c26742ed8016 0xc0e00584ca85ef) (w 0x1532184c00b0aa1 0x2c182432f8016 0xcc60058552860b 0x244a1a5c00b1215)) (q (w 0x2c497434f8016 0xe0600585be86fb 0x1a621cdc00b0d35 0x2c34e43a18016) (w 0xf4e0058690874b 0x288a1efc00b0d3d 0x2c3e343f18016 0x100e00587ca87ff))) (q (q (w 0x2d2a204c00b13c1 0x2c3e244138016 0x114e005860a887b 0x210222ac00b0bf5) (w 0x2c3df44598016 0x12060058c3e88b7 0x21aa243c00b1531 0x2c41144978016)) (q (w 0x12f600584bc8987 0x1b82262c00b1819 0x2c2f044c78016 0x133e00585e68997) (w 0x279a1e0c00b0781 0x2c00e44d18016 0x13ce0058d12803b 0xc0201cc00b0071))))))) (q (q (q (q (q (q (w 0x2c34543018016 0xf6e00583da89eb 0xbc211bc00b046d 0x2c23842f18016) (w 0x8ae005822a88e3 0x198227bc00b0c4d 0x2c1e245198016 0x49e0058126878b)) (q (w 0xbaa081c00b0205 0x2c33342eb8016 0x71e00581c68a4f 0xa92034c00b00d1) (w 0x2c39142a58016 0x128600584a08a5b 0x11aa026c00b0099 0x2c1e6446b8016))) (q (q (w 0xed600583b4879b 0x28a036c00b00d9 0x2c1a640a38016 0x1dbc66a87688017) (w 0x14c614b8126869b 0xdf2299c2970d91 0x13745f8454984ba 0x1e143c3854d874a)) (q (w 0xbc45e5850c8a9f 0x1d72178c3a51192 0x8aa2a8c75f0806 0x16f412b8b4104e6) (w 0x136c197422b80a2 0x286c61d42738612 0x1bb417286b2865f 0x2a2409b81410f1a)))) (q (q (q (w 0x1cf226dc6d10ed2 0x154e3af875d18ea 0x155639f825d035d 0x30222accc750e7d) (w 0x15643b8455b8d0a 0x56c3aa45598ede 0x15222b0c7610eb2 0x1dcc36d874f052e)) (q (w 0x159e12e82ea8ac7 0x13422b4c8e3069d 0x56c3a7458d81e2 0x2e8401380a08b2b) (w 0x162c5208b6b0342 0x241429d839311ce 0x2484214832506a2 0x248421489c51912))) (q (q (w 0x1d0c3558a150cea 0x120c29e815b1152 0xefc37284890e8a 0x9e1ec844705ee) (w 0xd6455e86791149 0x1d3450a89c5064a 0xd6433c850a8143 0x108446c88df0a3e)) (q (w 0xe9446480a10642 0x28650a86750e9a 0x19543a586790b9d 0x6863a187490736) (w 0x6821a8ca3b143d 0x1d0c1e3831d0cba 0x12443a087490142 0xefc3a78351091e))))) (q (q (q (q (w 0x12243a2844705ee 0x116a050c4830dca 0x151c2ce81a1858a 0x19e41ac850b0a3e) (w 0x14f44c88321138a 0xe94464874d142a 0xcd43a18a150cea 0xbdc013873f0142)) (q (w 0x12243a28483088e 0xe0432340278dca 0x9e37288e3004e 0x9c37284470ad1) (w 0x297c58286c6804f 0x16c430c83290e86 0xacc6238261008e 0x1234245811908aa))) (q (q (w 0x1cf42c680f10906 0x1d0437f874904ea 0x1442de827f0c7e 0x11c4d4873e808f) (w 0x19e42b98408808f 0x12ac1f581991072 0x9cc240874c8143 0x147c29781a30082)) (q (w 0x25c2ce89670b5e 0xb14169805b02b2 0x7422d829b01c2 0x604050874f044e) (w 0x12ac10289d71482 0x1d0437f8749080e 0xe0433985c3080a 0x1d1c3e6801b008e)))) (q (q (q (w 0x1b1c06786e5004e 0x1d1413f86310f86 0x16c08d4097888e 0x13d41f8829d01b6) (w 0x25c39e82cb01e2 0x18243a086ff0e92 0x6c02383810b96 0x1b9401387470f9a)) (q (w 0x18c43e186c7019e 0x16e223874504fe 0x120c62b8c2b0e9d 0x296a04bc58d0596) (w 0x1cf4098812d00f6 0x1aac5c7823b012e 0x6c02380cd00b6 0x9fc31887cd0f86))) (q (q (w 0x9c3a38745088e 0x291c3a140478dca 0x1d2436380cf12f6 0x122c623801b0dfe) (w 0x9d439e858d01e2 0x1f0c3e680470e7e 0x1d1413f86310c7e 0x9c3a386e5088e)) (q (w 0x9e013874713c6 0x2542023c08b0475 0x29a202dc3250732 0xc8c21585a905ea) (w 0x135c097812d00b6 0x16e07f849b1116 0x7ac024809d00c1 0x12609081230256)))))) (q (q (q (q (q (w 0x311c4bd88b90e85 0x33c02480eb0e66 0x10fc220801b019a 0x9fc20286310c7e) (w 0x1d2419184170856 0x1d1436384470dfe 0x6e01384d700b6 0x1f0c024c62d0735)) (q (w 0x25e1ef874a80c3 0x135c00d868d0e86 0x111c013805b0e8a 0x2daa00dc027095a) (w 0x1b9417783111806 0x50c09c873f0d56 0x3124355405b828a 0x1d1c25786e5026a))) (q (q (w 0x1d1a02dc6c700b6 0x1b1c37281391892 0xc4460a8b6a813b 0x1d1a050c2ef1246) (w 0x28439f814505ca 0x27604e86c700b6 0x50c3a382ef1861 0x274355805b0d8e)) (q (w 0x1cdc39f405b9246 0x16e04e86ab00b6 0x16c37281350d8d 0x29202dc09d0d56) (w 0x27640f849507e6 0x13da050c0230e49 0x1d2c39280cf80de 0x312c01184cd0e9e)))) (q (q (q (w 0x7c00d84d50952 0x1c4a06dc2e50d56 0x301a070cb230e56 0x2af208cc9f503ce) (w 0x2af208dc43d077e 0x1bc26141218a6a 0x84c116823b0247 0x250c35a827d0257)) (q (w 0x1c08d879b0242 0x4644168593093a 0x46629a84830932 0x1dac08dc297038d) (w 0x1eec18185650da6 0x20b42808119088e 0x191c29a84830932 0x27a208cc1510702))) (q (q (w 0x1f408c419987ea 0x14d441685010332 0x4660a884a50932 0x15b20f5c0eb0989) (w 0x19dc5bb81270506 0x19543ae87530ebe 0x11fa102c39b10da 0x974262856f01d6)) (q (w 0xa6c03e82048537 0x1e45338537071a 0x5441cd886d0ae6 0x2cec280899309f2) (w 0xb140f184e51196 0x7c5d285350b3a 0x4644f585870aee 0x4642ce81e70abe))))) (q (q (q (q (w 0x19c26141198a6a 0x37c5d9801e83cf 0x17d41338cbb070e 0x4fc3ac40df80a2) (w 0xda09fc7530dce 0x9742628cc308b2 0x16f409f801f09ca 0x1f4526823b00a2)) (q (w 0xbcc16281510232 0x302a01bc2e303c6 0xde01b813f9822 0x37c2ce821114ed) (w 0x136c1c38ced01ca 0x31ac1d0884d04ce 0x1f411e81ab0576 0x14d408c8151006e))) (q (q (w 0x1f62808198806f 0x14d403e84b100f1 0x54401b8cfb00fb 0x54401b807d00b2) (w 0x14d46164037827e 0x484258405985e6 0x18e43cd407d80f2 0x10f4311878d0f3a)) (q (w 0x120c27286e3074a 0x1f41df8007073e 0x1e402c80370232 0xd3c316835280fb) (w 0x120c03e84470736 0xdc08c805900f2 0x197c1b88c0880b3 0xa542e885b30d0a)))) (q (q (q (w 0xb1413e40798522 0x1c0c03c81c7024e 0x14d40e9853d0eb6 0xe6c4368655006e) (w 0x37e10c8c4080fb 0x6e4104412182e6 0x17e4090419982c2 0x71c0cc823b02e6)) (q (w 0x19540e9853d003a 0xa0c2fc41218736 0x53412a812100f2 0xb8c2cc85730ada) (w 0x14d40e9853d00fa 0xe6c4368655006e 0x260c1cf830c80fb 0x2dbc2134121830e))) (q (q (w 0x14d400387870b0e 0x14dc09586b8830f 0x15dc0c3853504fa 0x19dc171859d0b32) (w 0x48429a807d09ba 0x259a03ec11909ca 0x4ae3b88b9f0346 0x4ac00387bb0ab9)) (q (w 0x57c11d855909f2 0x1dc4171859d09ba 0x48403e87690ea6 0x1954272853502ca) (w 0x214c1d288c90736 0x71c13e407d8232 0x1b5a095c2e30a6a 0x1dbc095815f852e)))))))) (q (q (q (q (q (q (w 0x214c01b807d0eba 0x1dbc16584c480fb 0x1e2095ccad0de6 0x68c3c788cb1566) (w 0x23c415780f10296 0x74c29e82cb09ea 0x183c12e84e5006e 0x21b432a80510b7a)) (q (w 0x214c03e812b0736 0x15520c3c11900b2 0xb1446585990ae6 0x3c418084c50346) (w 0x214c29a81870ed2 0x61e03e84e50232 0x1720e3c4dd0de9 0x14d42cc85730242))) (q (q (w 0x232c0e3807880bb 0x17416281e3024e 0x61c36f86e90de2 0xe6c32a886d0256) (w 0x14f4272807d04ba 0x214c02c803703a6 0xcc3b440378232 0xde01b801e8067)) (q (w 0x1663b38c5b0d4d 0x1761448179050d 0x1b44268898d06f9 0x16c14786c904ba) (w 0x1f61338bf91246 0xdf4030825d0ead 0x2ecc22787588233 0x1442fa85d30232)))) (q (q (q (w 0x1f413a805b01a6 0x46624184af094a 0xfbc090c0e500c1 0x16c13280bf1766) (w 0x120c252807d1976 0x1f65f584af0232 0x1daa05fc1450ce1 0x2fe13380bf1702)) (q (w 0x1a4c22381ef00c1 0x20343f581350d5e 0x2fc25f86e90d96 0x16d405f411980fa) (w 0x46421b80bf1656 0x1f405f84a70956 0x138c07285068233 0x1b42095c0f101a6))) (q (q (w 0x5e635986ed026a 0x16c13a812b0d59 0x5e408c8483026a 0xdf2095c07d0932) (w 0x1b9c12e80d30242 0x46402d812b04ea 0x1f424c8c4902f2 0x9d42c686c88243)) (q (w 0x31240bc81210d7e 0x126408c807d0906 0x4ae147837c8243 0x16c0bcc2e9061e) (w 0xf744a184b6830f 0x9740c38c87014a 0x9d464f80d30dce 0xc8418f813900b6))))) (q (q (q (q (w 0x46403e8c890906 0x2ecc11f8936814b 0x18cc0c385f5190e 0x34c37387c304ba) (w 0x20b43768275193e 0x322402d8139014a 0xc4a052c11900fa 0x29ca095c23f0256)) (q (w 0x1d6412e812b02f2 0x322402d827501a6 0x29609080a50232 0xc3c11f82a1176d) (w 0x322c643412b8622 0x294369812b05d2 0x46403e81211912 0x2945e78b84814b))) (q (q (w 0x29ca03ec07d0242 0xefc1ff40a585d2 0x6c3a3844700b6 0x272420084928233) (w 0x1d043a4874b0c5e 0x9c08a8447078e 0x4861c2801b0e8e 0x19d43a28a290f99)) (q (w 0x18b409087430232 0x1d1c1a783ff0736 0x4ae02d84470036 0x1022010c45f0041) (w 0x32a0bcc401083e 0x5e4249831d080a 0xf5c355812b0cf2 0x4543a0874907aa)))) (q (q (q (w 0xffc1a78385004e 0x6c3a3844700b6 0x302065c39b10da 0x19e40bc84930682) (w 0x32c3a78a1f0042 0x1d2409087430e96 0x46401381150e82 0x16c1ff834f070a)) (q (w 0x18b400d8747088e 0x1172010c39b0caa 0x84191831f0036 0x68c53782868037) (w 0x16dc478830105f6 0x9741d086010736 0x22c57188008043 0x16543a34027810a))) (q (q (w 0x1632060c05b0e86 0x19343878ad51496 0x1d640698bb28197 0x42454141198e8e) (w 0x12241ca86e48243 0xe84268848315ee 0x61e5a987808257 0xa5c20280dd0ed5)) (q (w 0x73413f41c787de 0x41c0858704839b 0x8263fb823a840b 0x1d4a108c49b1685) (w 0x103a11ec7610416 0x105213ec32306d2 0x4ba144c0bd06de 0x234144837b08ee)))))) (q (q (q (q (w 0x2f406c85a904fa 0x1b94244832a84fb 0x1d1c3a786ab0e8a 0xa6e01688f88513) (w 0x196c38281ad099d 0x19c094851d0586 0x54c0ab8a7d077a 0x8ec05e86070e02)) (q (w 0x4a613e829b1036 0xa7613e829b1255 0x9f414e88ef0251 0xa8c53c41298536) (w 0x271213ec48700a2 0x304a14dc32306da 0x3b422c8439059a 0x5c42b3825d01de))) (q (q (w 0x3ac15240ed82d6 0x2cd456d40ef858a 0x2f3214ec8430626 0x1fc3158801164a) (w 0x189403380850116 0x2163c0879d04fe 0x22e106862103a1 0x23b40b488870515)) (q (w 0x7463a3839b0b6e 0x7443cf80910109 0x1e7a0e8c25902a2 0x7443fb8151010a) (w 0x292042c1d1025e 0x2d64189830f045e 0x216042828f014b 0x1b320e8c29f0755)))) (q (q (q (w 0xc540e6420d81a6 0x1cba106c20d0632 0x8343a0429f83ae 0xa86346800e841b) (w 0x8da151c2df16c5 0x4ca159c509049a 0x28d45ca42bb80f6 0x26e0e2809b15e6)) (q (w 0x6f2166c1e31779 0x8644cd416182c2 0x125a0dec1dd043e 0x122467a42df8282) (w 0x10e2179c34f07fe 0x1c6106807300e2 0x232a039c6e30501 0x15431a41c98392))) (w 0x246422b83ad08de 0x55841a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14499438098204019736582),(3,16175005774),(5,871575679870109442291643645984),(6,98967590600851),(7,8707921672962785812686),(12,14698274955),(13,14563565622),(14,35737886392352),(15,114),(16,433321934859523318918655778842),(17,1433654),(19,8265006132367400755233),(20,126034759864846841744384026),(21,986402130733948992),(24,15839535317),(25,8043645193032022056987),(26,954875282531164297),(27,16174653495),(28,11142887365091176865806),(29,4169428074854378496017),(35,9597673518),(36,343),(37,62129386946608),(38,1010189298781438891347935494169),(40,432),(42,2121223766165842655979432094595885617087930002585692553222),(44,70730204155719030103605295),(45,442401),(46,767611684168065468537604784168),(47,1032474637155697984122497769489),(48,63228026224662),(50,1085484072322039984),(52,292759817054060569),(53,277330306792439746886575341625),(54,156548001685547136136507382776407676731426),(56,14351922699557398528015),(57,8892389113699881304245),(59,86321730297995),(60,4126125165187520389393436947090803875570352162),(62,14832001057),(66,1053965471060451424),(68,113812004266123),(69,70729281728434558066606218),(75,517963990832898102),(76,1540350377290588182),(77,1058448728514576526),(78,4564089396515205748241955189653649),(79,15101264029),(80,442414),(81,481935193277063238),(82,1008912431752536160),(88,1558308699163549722),(90,981886983818297482),(91,15101034653),(95,123158188490785),(96,1080987069696376886),(98,92918531571846),(99,792349332072929274772731658272),(100,93469629595694),(101,554663030920018898366984585331),(103,508963388043681809),(104,15772016779),(109,15100780598),(110,1540284404378034201),(111,3991985854153201052113576856492454261295464482),(112,15101190301),(113,12618090910406958063641),(115,10335953035),(116,128655814000821),(118,19109822904843713711790809726998298653),(119,851265548905308207),(125,123149664657432),(129,13577312604387052888081),(135,8634062628076712738963),(136,120409073770635),(139,1058448728514551943),(140,93700015999211541971271705),(141,797172871863730201),(142,648580473110798360),(143,129205166882955),(144,12550791307),(145,3800385093794521276433),(146,30239925518358),(147,35738154893344),(148,14161666199),(149,67706708789839424035446810),(157,864734564131012622),(158,1080925487582617655),(159,1974497),(168,1974465),(169,94018043199622),(170,70729060313450381449445510),(171,124804368777350),(172,14905419600110310195234),(173,508960090113040416),(174,95117554827398),(175,56079455559735),(176,129204428857517),(177,80076315231497168894443141128726043989931039884722186),(179,194621209362531),(188,63228496027733),(190,11275657350),(191,14161445043),(194,1612345298024603689),(195,123159127466062),(196,427413762655321143917864083924467887513646),(199,96218677174414),(201,12618090917005437296662),(203,113261375864976),(204,102816149790893),(205,130306960531627),(206,129207314800787),(207,8597119600882409939086),(208,103908211294240),(213,132506923270320),(215,1053947873706115122),(216,13355924648406880313355),(217,96217603424401),(218,262473513392659557448776220682),(219,10994736881380184383498),(221,7121253956603356496011),(222,32946032782360415232712738),(224,1058442131310518414),(225,842269349062525062),(227,846818694760743697756348407833),(228,1085496717980688523),(229,15101264017),(230,5503500310),(231,1053937981860438154),(232,6774572423133676807221961864396814),(234,83016886444082),(242,128657894252640),(243,644071375254192175),(244,8634058124477420011546),(245,698121168188039223),(246,100954161356840806317154318),(247,12885426199),(251,3288653839),(253,11142342363015744405542),(257,1072109273214080734491128037431),(258,986390583378493498),(259,792729753094529159),(260,13892796462),(261,508942495779250208),(262,67),(264,1013430326775996573),(267,12953428014),(269,11437674910282462576655),(277,4243233067197262110767),(283,58830449360938),(285,1425454),(286,72542633564303475236790304),(288,16174817449),(290,16175079643),(291,1581237),(293,8855274888140710928435),(294,1053947873639292992),(295,1414190210337841178),(300,12953542831),(306,1008911873338515479),(307,123158187483160),(308,12081062034),(313,7464206541237453734074509424951330),(314,1581243),(315,11806425149670160793647),(316,16443138194),(318,927820691297132586),(319,428),(324,871582331471207806791682801696),(333,129207382008013),(334,8633945523490546639020),(335,2150183024433192946639856491315210),(336,71335294344914990272250065),(337,842272646657949843),(338,481918149437284378),(345,7084067697090454093866),(347,7600927852608730284065),(349,84672462856327),(358,103915929821352),(362,247606446115881701997610811420),(366,1441187618644951072),(367,11806208971939372015633),(370,15100780689),(371,12550791341),(373,481917599077490714),(374,1441187618913452080),(376,8043298389475321307178),(377,72543592885088743304986653),(379,1585320401054597152),(384,517946396431958042),(385,1585320401323098144),(386,1441187618913452064),(387,1441187618913386528),(388,1657386792527724592),(389,100949475338874791158538254),(390,132506923401294),(395,454634856505789181738788928763192979030086),(397,194621209395299),(398,14942313105852063088706),(405,12987016787981905428497),(407,61479127561961454703740739341942923298),(408,1657386792259289136),(410,12987016787981637378080),(412,8855446074958491549792),(418,986402131404865678),(419,16107044887),(420,1013430876934627516),(421,3579064711052024610838),(422,896334482500707629042877595690),(423,53332488683552),(425,12618581872587074895927),(426,13355901074),(427,12765583798203610259485),(432,13651694059682874056754),(435,55497419007054343473973257905663180870),(437,131957100347573),(441,129206508961931),(443,106114684674218),(446,30790016974870),(447,1630361895557537869),(448,413),(452,93468622962734),(453,13892763793),(458,126038633780181512552374298),(459,93468824289326),(461,420),(462,1080969473349263407),(464,416),(466,424),(467,1504246261309063238),(468,1504246261309063182),(471,104580717454789895864631322),(472,8634071641874446803144),(473,747788327911460538984306098190),(474,436899197003243549),(476,15052993577442018426946),(480,12986944727088460570656),(481,123314603015258981840576578),(482,508942496047562769),(484,106115490021547),(486,436897547668365329),(488,15200626076826045120544),(489,481935743771099215),(493,56630755057686),(495,517970588104065103),(496,113811198918790),(498,6644457523),(499,13892968595),(502,15101296785),(503,981890277923299383),(504,11806208973589042167833),(507,70730204160225930347110542),(508,70730204160226479834251398),(511,53332220182560),(513,517972787932479526),(515,15101272268),(516,63779392733266),(521,292766414593589277),(529,8634062628074497917066),(530,13651671607113128214578),(531,1085495068377948360),(535,13651644576718465384498),(539,85771571175457),(540,14351864145614343323654),(542,53332488618016),(544,188022394601494),(545,188022394503190),(546,188021991850006),(553,19647258430254539801411598),(554,32989308665882),(556,481918149437308975),(557,35738154827808),(561,1053965465825337440),(564,1558296054712647754),(565,13577312604387119996975),(566,1558296054712582170),(567,1558295504352788506),(568,8080367511959618453526),(569,864790096045736000),(574,120410080493714),(579,26391433527334),(591,121510733349021),(592,1053962167357694002),(593,12323339334091656667215),(601,3506368),(602,131956428636249),(604,103371201285271682999320598),(605,12765628834750780792858),(606,4243233078743476396079),(609,463901001410535438),(610,517946946456313882),(611,292764765259038737),(612,1080987069696835665),(613,19647258394225192691089440),(615,463901001343385614),(616,63228093358106),(623,61479127544630898690383651207710572578),(624,130307833077937),(626,227),(632,106115221545105),(633,589385676195812714046778662438842814054414),(634,11806208973589243494429),(635,508963388043436046),(638,1621353597059530792),(639,1621357445551554600),(642,8892393607402762928297),(651,1540284403572727833),(652,8855220860884947009568),(653,1062978719843696715),(658,32947139713123221101887532),(659,3800385095994014294027),(661,8892389113699881304244),(662,8855220860884946976800),(664,292766964819165209),(665,837705268711596087),(668,132506923425997),(671,12618437690877605838903),(672,15101288656),(674,8670983141121772863623),(676,517946396499173398),(677,13577312604388730871887),(678,517973337956999210),(679,8634004031248475471914),(680,8633913959253377761318),(681,108207494769468566795665455),(683,13651644576717525745714),(684,108207494796490164559937583),(685,14759061654058264068146),(688,72543814246066556087255072),(689,8855301909738475184150),(691,4243233054552609906714),(693,14698586300),(698,204517015191604),(701,132505111224489),(705,134705275699419),(706,1053956123936522411),(708,846779544618819726),(711,72544183090809514660061227),(712,1053900593430798365),(724,1237131),(725,14698127502),(726,14315123789751604543522),(727,14942159955973048975366),(728,15089733908562725388294),(729,15089887040847405711394),(731,3449143),(732,8634062595088545005674),(734,3547451),(740,3186971),(742,11806425149670160719904),(744,14794739135668052885538),(746,10884029392041627942946),(747,8634062628076712550547),(748,11031603344631304355874),(749,1085484071852146845),(757,3547439),(758,284756435243629658348332335110),(760,1067481769178652810),(762,3547447),(769,14161232019),(770,13208332681419029930031),(771,80273610948710),(775,3547457),(777,1504317188130594886),(779,12323479003402921959438),(780,15052993570294320398402),(781,837755296960430113),(786,3514703),(790,3449175),(792,3514711),(795,14698127495),(797,8855365002463449587776),(798,131955220676679),(799,3514715),(800,64473683330876377718920003313610309666),(801,1085496717980950733),(802,1080944184179867760),(804,3514721),(805,765690008891220007),(809,106115020218513),(810,3449191),(811,8633918497494601515146),(812,8855274878243026100282),(820,1396148323769171987),(827,1053944575104409658),(828,128650578780214),(829,1053962173465092266),(838,123709286916303),(839,91277847448039477437923375),(841,123709555286161),(842,1932087675817869326),(843,3383639),(848,8633923006042299809964),(850,702640711069343769),(852,123709756743887),(865,80273610948632),(893,1099010266179010769),(896,80273610948662),(898,837749804301860922),(900,56079455363101),(901,927821796849270862),(902,539769061058762446553242501160),(907,24832065637),(909,111834272039161269097742352),(911,1163291),(915,6510288950),(921,86322065752118),(924,15033221209),(946,15100780625),(955,122407096840672632358789126),(988,12322934004627232383050),(990,1058466322848489614),(993,1540294300586934294),(996,3481959),(1000,12953551019),(1002,11142297321521979711530),(1003,11806425149669892284448),(1004,8855419025868775497821),(1006,123709890879645),(1008,12952510521),(1009,13355960682153647882282),(1010,11142315338119512449038),(1013,995401077208334400),(1014,8670987648019867975723),(1015,7490080713748104462364),(1017,132506923581642),(1019,13892968602),(1024,1008886590141939808),(1028,123709756735695),(1029,1058448728716075162),(1031,14765531309),(1032,82469412519982),(1034,3481903),(1037,113813011087535),(1039,123709890977992),(1045,12953444525),(1049,113811198787734),(1050,14698537099),(1052,134156593627341),(1054,106115422896282),(1055,120409073827982),(1057,12953493680),(1058,102814740168794),(1059,8670987639222433071242),(1061,14698070163),(1062,3416411),(1064,103371201222221288081719318),(1067,837755299443515453),(1071,869297544030929050),(1078,3449203),(1080,70730204160225930346872970),(1081,8634062630277010899082),(1083,119852807610407),(1087,120409074057386),(1088,113812742193233),(1092,1058466323049865370),(1093,15101296841),(1095,2170465435547780508135207559380998),(1096,12013748371),(1097,3416435),(1099,1261591),(1100,11142315338119445266446),(1102,14698029195),(1103,1008926723457204320),(1104,8633913992245169733770),(1105,11208343687),(1108,12987016787981636993041),(1109,120960977617083),(1110,132505379938511),(1113,13355827335),(1115,13208332681418425950255),(1116,13892763783),(1117,129207784136843),(1118,129207784259693),(1119,1058466322848465038),(1120,72846488503903778604712080),(1121,15772434571),(1124,3481963),(1125,132506923581610),(1129,16376365117),(1132,15839469781),(1133,102266259734699),(1134,1008859097451667511),(1135,120410617757896),(1136,1504258905759932430),(1142,8633913992245169840270),(1146,3416427),(1150,129207717552333),(1152,114363102478511),(1153,120410617782426),(1155,129207784562893),(1156,121510599188622),(1158,129207314784410),(1168,1099010266179010764),(1169,12953518237),(1170,123709890978009),(1177,114363102478471),(1181,111225344855148633803726895),(1189,1228939),(1190,96718234826095207838384153),(1195,981886983818403975),(1200,8634058125027579388042),(1203,103366643843242),(1205,1053944571010342955),(1210,106115489988665),(1215,67707889381477186628796509),(1220,188431),(1222,221207),(1225,129757070590152),(1233,132506990485703),(1238,1504253408134668358),(1239,8296332496021207130562548075782162),(1240,130305953980587),(1242,1630361895557636173),(1243,13318999609771288756258),(1247,102815746965650),(1255,1058452027854921882),(1257,8634067138824843673804),(1259,14765482165),(1261,247605539200129040543652315146),(1262,869290946491195534),(1266,12322888965331215327246),(1270,130306826453197),(1272,129756399468732),(1276,13097638680886774136866),(1277,13892796561),(1278,13892722715),(1288,134156190752941),(1293,123616834470152191827386402),(1299,114363102445713),(1301,1843408),(1303,122105197422654854925770786),(1305,120410617757883),(1306,102816485294234),(1315,1843407),(1316,986394433816969373),(1319,96218677100678),(1320,120960977551507),(1321,12550643854),(1323,542281213413427157804422217866),(1326,8670987648019868237962),(1328,106115221594269),(1330,103366643761299),(1339,12617998490),(1342,98416425255046),(1344,3367548648892260790728930442054176270729756678),(1345,102816082509963),(1350,123151745294393),(1352,2089335797133173826439968242941962),(1353,8855274904080005603375),(1354,13651113095329869160503),(1357,11437499272096421175334),(1359,120410684416142),(1360,14698496157),(1362,123151745146919),(1365,13892796551),(1368,113809789468807),(1371,1695883),(1377,12550643862),(1378,1085496717980688557),(1379,12987016787981905813536),(1380,12323506018405763858446),(1385,869293696008708231),(1386,837768498281513018),(1387,11745280135),(1389,810744701695393960),(1394,99517547561103),(1406,103366643605651),(1407,96217066496016),(1408,106115288629383),(1409,806229005225246854),(1415,1099010266178748588),(1417,98416626581638),(1419,71032730812578761746538634),(1420,1058470170803527855),(1425,15101198493),(1426,128657558978707),(1427,869298093920968847),(1428,12953452713),(1430,96768768532615),(1433,8633913992795529773222),(1434,1053944579802652841),(1436,15839223989),(1438,134156593750204),(1440,11585037196439035723823),(1443,13355929156955920621615),(1447,1080981022584717456),(1448,120407731691654),(1449,113256207949902),(1450,128657893703769),(1454,1053921484756230177),(1455,8634058125027780444298),(1458,6936818041062713122950),(1459,1080977166776803382),(1466,120406858768467),(1467,13208386729564038815782),(1468,1058466322848104590),(1469,13208337187767436369967),(1470,70730204160226477888061574),(1475,31738066224965565326655522),(1479,11745280145),(1480,936862533691826311),(1482,810744151738220686),(1496,120410617364555),(1497,11437499272096421175318),(1498,102816485359770),(1499,98967590600728),(1501,846779546028318867),(1502,98967590625448),(1503,927840490828922958),(1504,113254932537383),(1507,54408008319310177917214753),(1510,8265123242997524987979),(1511,85771571437601),(1512,70729023428980979902242951),(1513,98967590600806),(1515,1085495067438088337),(1520,1053900590612340775),(1522,106115489980561),(1524,8043483056850581823504),(1525,1532061),(1526,747805852612901954708832616486),(1527,11745312913),(1537,12953493661),(1539,1085489020929548464),(1540,13726043985930529177650),(1543,981886983818403991),(1547,8670987648569691291822),(1557,132506252443793),(1563,13651108587333000847410),(1564,1639371844329496620),(1571,1558308699096301594),(1572,1843345),(1574,932341891634348167),(1577,79169199742992),(1579,508942496047685664),(1581,7600923328665922953231),(1585,1612345298024783910),(1587,129757070459037),(1588,1080962878159519856),(1590,436884901942657053),(1591,8043645193034236928064),(1592,98967926169768),(1594,108203104088588605979025455),(1595,128655813378154),(1599,1080969471202172961),(1604,12953428113),(1605,12953395345),(1608,1080949679992872993),(1609,8892389113697733558444),(1610,129207784562827),(1613,131948912320601),(1614,102261091672122),(1621,12322934004626023915534),(1622,981870487519322139),(1623,8855446057364291846193),(1625,128657961525405),(1627,12322934004627232382990),(1628,123158188392481),(1629,1008911882129981473),(1630,129206508986507),(1631,120410617389210),(1633,8892389113697934983342),(1634,113262583144512),(1641,109412029908202684592807978),(1644,932341339932147846),(1648,11437814574651831443511),(1650,14698381499),(1651,981870486714064929),(1656,103916332499115),(1657,12953444521),(1659,106113409359974),(1660,132506923376816),(1664,79167991635984),(1665,15827815375333176762400),(1666,131948911910951),(1672,995415378242396298)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2526951 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5240a78c630e29 0xbd622782f68503 0x1b6a039c0730a55 0x224217bc63d0a2e) (w 0xa142224315820e 0xc5432b43198806 0xca605e884a8647 0x22621a0c107197e)) (q (w 0xd0437b80ed0436 0x20542db874f04ba 0x1c7411d83a50736 0x22243d7801f0f4a) (w 0x8343b081070652 0x22840b4812481db 0x244198091019a 0x3b408383291112))) (q (q (w 0x1d3c00f876104ba 0x3b4004832281db 0x41c194888907ce 0x41c18a82be81db) (w 0xefc10980a68437 0x4bc03383a903fa 0x7c43c48197006a 0x189424e887f0346)) (q (w 0x18c1d2881504fe 0x1dcc16b82db18d2 0x78c3a786db0a62 0x22ac43f890306b2) (w 0x86c16280091466 0x27201ac10701da 0x22ac3cf86bb1206 0x31a437b8c91026a)))) (q (q (q (w 0x1b6c16b82d905b6 0x1e7c10886f680c7 0x18c3b98c7f026e 0x86c08380350db6) (w 0xd452b823a806b 0xd608380ed0012 0x1b6c3cf84b50799 0x41c301803480c7)) (q (w 0x10341924035862a 0x27624f847b0536 0x8bc11482e918d1 0x158c147830f0626) (w 0x41c09680cd06fa 0xd43b0874f04ba 0x341414640a7803e 0x16dc083812d019a))) (q (q (w 0x1d843a7825d0736 0x29c11d801f006a 0xd6c224806a806b 0x2b245bd83db0516) (w 0x1e243d287ab1a0a 0xe943e4827f0c4a 0x8343a7839b0b6e 0x9fc31281d080d7)) (q (w 0x1f646488302814f 0x78e14b82de81db 0x3414146825d003d 0xf9c11d421181a6) (w 0x1442fa86db0422 0x12d407642118e9e 0x1ac3cf40ed8f3e 0x19c11d82e5068e))))) (q (q (q (q (w 0x3e4108812f17de 0x110a035c0350f2a 0x86e13f86310c7a 0x86c2258765014d) (w 0x1aec031812f00ce 0x1c74054834700d6 0xd43ca86db0f4a 0x18e07c82110f12)) (q (w 0x112c26c83bf014d 0x2d4033821b088e 0x1c740548009068e 0x1e2415386db0f4a) (w 0xd43ca80630422 0x1e7c25a82f280d7 0x1bdc035879f1922 0x18e01a821100c6))) (q (q (w 0xd1c035c061003d 0x29e01a8795096a 0xafc16285310e9d 0x18c3b081050db6) (w 0x2d441e8772816b 0x2c4c0318761020a 0x1d840828009000a 0x9d43b940b580c6)) (q (w 0x1d8436d80b5026e 0x1e2205ac6f700c6 0x13541df87dd03a2 0x184223844b09b2) (w 0x1e543d2871d0152 0x294c03380cd0db6 0x2d413f86251586 0xd40318761014e)))) (q (q (q (w 0x8344474035803e 0x29e10685ae80c7 0xc72054c20d0b61 0x83430c40b5841a) (w 0x7461068438826f 0x26ba000c20d0001 0x8345484211841a 0x8be1068a808437)) (q (w 0x1dda14dc20d0a49 0x83427942d9841a 0xb7e10683b885b7 0x13218ac20d0785) (w 0x834036404d841a 0x58e106816280db 0x2cca074c2e901d1 0x984175420d97a2))) (q (q (w 0xc1c15581fc84c3 0x1d1c19586aa863b 0xefc21e43238e9e 0xd06450823a8653) (w 0x1be10e806f03f9 0xd1e5bb87c90749 0x10d410889ad05bd 0x2d432e421181aa)) (q (w 0xc240c6852109fa 0xd8c0d843518662 0xabc02182b08363 0x1f2443680788563) (w 0xe6c00e84dd0592 0x1e943d7845b074a 0x2dd4181435b8e3a 0x183434b86490882)))))) (q (q (q (q (q (w 0x50c36b43038c12 0x7442d641438d6e 0x1fc04886b086d3 0xdc64518cd886db) (w 0x16f45d982fb055d 0x9741cd80510b6e 0xe16036854c86f7 0xe1e196869504fd)) (q (w 0xabc09782c5164d 0x68c180825d01d6 0x92e125874e871b 0xcd41378343170d) (w 0x1824323830705ba 0xe4e278823a8687 0x97426287e106f9 0x49655281248733))) (q (q (w 0x1ba21d5ccf10791 0x4d621b86af026a 0x50635681410ea5 0x15221d6c0350c89) (w 0x4da1dcc4c505f6 0xf410d43c38b66 0xe043048487063a 0x1bd218ec0510bd6)) (q (w 0x18dc2dc43c78b22 0x69414182ae8793 0xb6c03885ad0c82 0xbfc14a829105f6) (w 0xf6c3d440718bd6 0x3e44fd87870507 0x1d3406984bf16aa 0x1ac3c943cd8db2)))) (q (q (q (w 0x1d3406983cd0792 0x2d7436c84bf16aa 0xf5c63b406b878e 0x145c1938a270d72) (w 0x9fc1ff8631077e 0x2d5436c874d00d6 0x69414d4327897e 0x2d5406982828537)) (q (w 0x1e1c36c874d097e 0x5c2014283864e 0x11411b4017802a 0x6e411d40438086) (w 0x6e61968738808b 0x5cc30283e50519 0x1d0c04b8744864f 0xf1e1648306812f))) (q (q (w 0x8ea1e4c4a50ddd 0x18425c409b8136 0xe6c069862d079b 0x8a40b04097812e) (w 0x8a62bd823a82c3 0x6221eacb190475 0xb140f5418985f2 0x40608082a283d7)) (q (w 0xf2c224844d062d 0x15843dc832d158e 0x1d843ae87550eb6 0x66611681988547) (w 0x8b63c2815b0f55 0xe84449824b0849 0xf662f681cc862f 0x194202ec5d500b9))))) (q (q (q (q (w 0x7fa054c31b0152 0x11b2100c2010b1e 0xcc218dc43d0746 0x177a198c3cb0686) (w 0x19cc19840a7814e 0x152a198c609078e 0xaba1a1c4e909d6 0x7ec38e43a38352)) (q (w 0xab414643c78292 0x160c37d8540855b 0x311a1eec499048a 0x153a1f2c78d179a) (w 0xf943ce42f185e2 0x143461c823687cb 0x19bc3448c090552 0x21b416382c90b66))) (q (q (w 0x77428642a98736 0x60c1a341dd8352 0x49c00e82a90316 0xcec09b434789ba) (w 0xcee24c83c8826f 0x9fc31f84890635 0xf262f8859c8637 0x1d52112c22505b9)) (q (w 0xa5411242dd8cb2 0x324c0f081aa844b 0x176a0f0ccc31196 0xfae16288570ad6) (w 0x13741a381dd00f1 0x27b42cb41dd86b6 0x15c42b983fd1242 0x1a4c40f43478ada)))) (q (q (q (w 0x21411d435b89aa 0xd6c49283ec87e7 0x135c44583fa86b7 0x1ae035879c87db) (w 0x1e721fdc51f13e1 0x25d414542838506 0x100634781730426 0xc8a054c14f0151)) (q (w 0xab4267414f8906 0xccc03142ad82e6 0x13ec12f8255070a 0x5cc2a9828d0aa2) (w 0x1cf43ae87030eb6 0xe6c32a85b70ebe 0x1d5c0c987548647 0x12602483338eba))) (q (q (w 0x1d743aa803b0d59 0x1d400085c08077 0x22a03ac0130003 0x1d2045c0830466) (w 0x237a01ec03d0156 0xe2c04081290f7a 0x6445ca407586de 0x83c0e083931086)) (q (w 0x2ae0f880830466 0x2b545308cbd0225 0xa3c189823f0472 0x3343ae81730516) (w 0x8ec4fd838b0172 0x1d402885f50156 0x1d41cc801e80eb 0x1d61c580cd13fa))))))) (q (q (q (q (q (q (w 0x2f9459a827b0375 0x8ec1c980830116 0x8e41748ad48107 0x22e189830f047e) (w 0xa3c14581730eb9 0x20c02885f50116 0x27e2045c38b019a 0x143c2738167049e)) (q (w 0x40b58041046e 0x84c3f28487002a 0x96c16283110802 0xbac152814d04a6) (w 0x3340458567035a 0x17ac1cf80830716 0x23d402885bd0bea 0xa0c4fe80950742))) (q (q (w 0xd5440d400180ea 0xe7c11d881107ce 0x2341aa88be802b 0x305c0ce81571172) (w 0x117c1b7801503e2 0xdc44764015906a 0x1063fb809107ce 0xb4364888105e9)) (q (w 0x20e10288b9011a 0x4b40668c9d08e1 0x20e13f86490106 0xb140968ce1061d) (w 0x9742b38b4101d6 0x22c04187588117 0xa0c02885bd0bea 0x20d400a80410476)))) (q (q (q (w 0x25626787388107 0x22da041c083003d 0x300c569406d80da 0x3440a98113165a) (w 0xf82055c091031e 0x2ac020800300a6 0x1fdc04883e70262 0x68c45e83088157)) (q (w 0x1d843ea83d70173 0x13943ae81e11526 0x1442f586ad0476 0xa6a089c3810ce6) (w 0x10743ea8309089a 0xf5c19582211152 0x55e3c886b30f2a 0x33403382ad1959))) (q (q (w 0x166c096812f05de 0x11a42b980eb0906 0x55c2028a95188e 0x78464a884706b2) (w 0x9fc324863f09ca 0x19cc02885f50bd6 0x8ec1cd886d0702 0x44e05581130a12)) (q (w 0x33465781e70261 0x13943cd812503c2 0x55e3ac825d0476 0x4b2089c0ab0226) (w 0xa3c066830f03d6 0x59e12e8a9b051a 0x44e04180010225 0x19c09880cd0645))))) (q (q (q (q (w 0x13bc0a887610766 0x19dc2a9875d116e 0x22c1cd86550bd6 0x1442fa85bd0476) (w 0x408980ab0506 0x102000c01f0106 0x14e3fb867b00a6 0x84c09780ef0621)) (q (w 0x17ac44c848700ce 0x3362041c1ad00a2 0x53a055c3e701a2 0x3be0838a5113f6) (w 0x1b1c1db83bf05e9 0x1c0445c808d005a 0x3be41a874701de 0xd6411b8679003d))) (q (q (w 0xa0c13f864901de 0x20d4020823b12d6 0x3be0008151002a 0x27ec0ca8a110491) (w 0xbbc39983110afe 0xd641ab86e51246 0x8e011873d108e 0x1b1c066844f0f85)) (q (w 0x139464a80231172 0x18c43a3801f0e8a 0xad2011c27f0c7e 0x16f412b822b08ce) (w 0xb64130411380a2 0xd9408981590436 0x19e42a685110a46 0xe8447a86ff0e92)))) (q (q (q (w 0x44e3a5817502da 0x8ec4b58083003e 0x1cf4011828300a6 0x3bc0a8874f0e8a) (w 0x189415140018002 0xd9a011c27f0c92 0xf2c563832d0686 0x1b5c041c44d0892)) (q (w 0x117c2278b530db6 0x194c6458b9481df 0x3bc1ff84c900fe 0x192431285091056) (w 0x41c0867304fe 0x5cc39c815a81df 0x3bc11d8bc11a0a 0x1442fa802302ce))) (q (q (w 0x8e000845f0a12 0x3340968ad7113d 0x8ec052828f06fa 0x1442fa8167154a) (w 0x8e011875904ba 0x181c382817302cd 0x8e0a8802281df 0x53e1d5816511b5)) (q (w 0x32a0b6c07f13b9 0x1f4417482ef19e6 0x32e272882b14ba 0x17d43ab887702cd) (w 0x2c04077417580a2 0x120c49180f9101e 0x18fc07580b10256 0x5d402885f504fe)))))) (q (q (q (q (q (w 0x32c0a78a5c81df 0x8c27288c309ca 0xdd423e40238002 0x252a07cc0090216) (w 0x7ac211410b8b52 0x644158b0f164a 0x8ec2b685730257 0x97404584dd085e)) (q (w 0x16f42fa87550f0a 0x53e1cd886d00a2 0x26b41b1801707b1 0x32dc563844d0422) (w 0x158416e832d0f72 0x18943ad875d0ec2 0x1954140827f0c92 0x23841a8418f8736))) (q (q (w 0xc4c097821300ce 0x2ecc1cc828f01d6 0x2b1c20e844d0422 0x18940ad83cb0686) (w 0x1442fa827f0c92 0x63c17b83810ce6 0x18c4141814f0502 0x41cd865504fe)) (q (w 0x1b45a3414f8046 0x8ec55281ad00db 0x1c44042879b08c6 0x195414187990eb2) (w 0x53c1d088f50736 0x8d414e40858046 0x8d41bb414f8476 0x210c1668310831f)))) (q (q (q (w 0x1d720c7c235031e 0x63c11d8755097a 0x63c11d808b0482 0x1442fa85bd0482) (w 0x21401180010506 0x216041815a8047 0x189419685170db6 0x19cc13f86490c62)) (q (w 0xc9c0e641918702 0x149c33480a901ae 0x14240b9832d0c0a 0xe6c32a80510bea) (w 0x8e011801e8153 0x3020cac21304f9 0x401187470e4e 0x240411d400182a2))) (q (q (w 0xff45d882368047 0x6761cd886d0ae2 0x6ee05589570fed 0x17d40458be102cd) (w 0xee01d80510b7a 0x1e4465684bb0f51 0xa601484d08383 0xd6c24c88fd07d9)) (q (w 0xfb429782a083cf 0x66c52e41eb969e 0x1342007c0d1001e 0x8ec0cb817501d6) (w 0x13940f58483001e 0x31245158a4703ce 0x9741a3400f803e 0x1b440788394832f))))) (q (q (q (q (w 0x111c04b86bf0d92 0x34c19940f189aa 0x192c0e0419b8d92 0xe8465980f10906) (w 0xe342fa81670c7e 0xec11d80510b7a 0x10bc30b8067062e 0x18c4624819b04ba)) (q (w 0x7c1ee839b10da 0x189451583bf148e 0x8ea007c00f04fe 0x2a4c091403b8466) (w 0x5cc0b387550d5a 0x48e28f851a81e3 0x1b220cdc6a91011 0x71411d41c181a6))) (q (q (w 0x23e047823a838b 0x24a0bdc17b0475 0x83c11d409383e2 0x7ae118823a83cf) (w 0x8ea0e7c1f1039d 0x24411d407f80fe 0x816476823a8123 0x8ea107c81b0475)) (q (w 0x7c4423421b949e 0x8ae4b0823a8443 0x195a118ca830475 0x2c5c11d423383e2) (w 0x8e656d823a846b 0x8ea11fcaff0475 0x20cc11d424196ca 0x93e596823a8493)))) (q (q (q (w 0x8ea129cae50475 0x2e3c11d42579722 0x836106823a84b7 0x305a130cbbb0475) (w 0x7c40aa427b83e2 0x7860f881e082ab 0x8ea140cbe50475 0x7c42c2429b97de)) (q (w 0xa865ca823a853b 0x8ea152c80b0475 0x7c435042ad90e2 0x43e0f8810e856b) (w 0x8ea103c2070475 0x7c428c402b8056 0xbae0f8852c859b 0x8ea177c67b0475))) (q (q (w 0x313411d40898112 0x45e08b823a85eb 0xce2173c2e70475 0xfdc11d430f83e2) (w 0x80e101823a8623 0x8ea0d9c1b30475 0x8411d41c38386 0x6660cc823a8043)) (q (w 0x8ea068c0d10475 0x48411d431399b2 0x9e013823a8243 0x8ea12cc2590475) (w 0x2ccc11d40a5814a 0xcce56b823a8657 0x8ea0b0c1610475 0x7c40ab433986da)))))))) (q (q (q (q (q (q (q (w 0x5b60b6823a82af 0x8ea020c0410475 0x32c11d40ab8156 0x4ae095823a8197) (w 0x8ea029c0530475 0x6411d418f831e 0x6ee0dd823a8033 0xdca0f8ccf30475)) (q (w 0xba411c4087810e 0xa0401d8b5102f6 0xa8201dc29b02da 0x5840f881bb1806) (w 0x1820b6c0150122 0x11a409684c1019a 0x55c202835901de 0x1d40b681750442))) (q (q (w 0x7c27283a1109a 0x560008087002a 0x1d5201dcc890075 0x59c11087610946) (w 0x1442fa801f09ca 0x5440b9827f0c4a 0x1e040b380a880eb 0x17d40b980750eb2)) (q (w 0x1b5a03ac01500a2 0x1e6c67b86f30272 0x444e803b00ea 0x7c415b8bbe8077) (w 0x19c2d58bce8153 0x462077c0a911c2 0x29605286d3051e 0x7c05280ef0285)))) (q (q (q (w 0x2960a884c902c2 0x50c02885f501e1 0x294077c30f003e 0x189402885f50076) (w 0x40a8801504fe 0x344065801e8077 0x32b4014801e814b 0x1d43ae879119ee)) (q (w 0xec05283a10216 0xec05280ef002a 0x560008151002a 0x1d5419685170d91) (w 0x20d4020403b8eb2 0xec3ae404180a6 0x9741b08bd28077 0x3a400f82170256))) (q (q (w 0xe6c43681f1031e 0xe6c316803b0082 0x14e00a80410506 0x3ac06683990091) (w 0x185c033812f0262 0x7c05483170796 0x18941f98217029e 0x4020805304fe)) (q (w 0x22c3ae4053802a 0x1442de85f5097a 0xe2c03383b280eb 0x5cc19180cd0262) (w 0x1d43ae87610eaa 0x17ac0a8801f0116 0x14c02885bd0bea 0x200ac0150506))))) (q (q (q (q (w 0x3c000c01500b6 0x33c355400f82a2 0x291c62480a10e86 0x3c3a7874b0002) (w 0x2440f3400182a2 0x5a410981e6801f 0x1442fa8a9b003a 0x14e2d580be802b)) (q (w 0x2de2038c66900e1 0x1ab203ac09101fe 0x144c107408b8396 0x1a34016838911b2) (w 0x24404f8b230262 0x7640da409f8156 0x2a61088192814b 0xac3b484050a7d))) (q (q (w 0x20c23280288197 0x1d9c0ad8ac70f72 0x1dbc3b587730196 0x191c1d080010ea6) (w 0x18c431283810ce6 0x704145408384fe 0x7410981e702d2 0x14cc065c0510bea)) (q (w 0x244284801f0106 0xb6406b8060819f 0x5641f782df0052 0x1afc16480750b66) (w 0x624636845b07a2 0xa5c14886d50d82 0x411280cf002a 0x16f41c086090742)))) (q (q (q (w 0x142400f808300a2 0x4f400a40618122 0x20c030876100eb 0x1860488509003e) (w 0x1843ac88dd0029 0x142400f80830122 0xb740548ac680c3 0x1d843aa85610546)) (q (w 0x191c381875b0eba 0x9fc31886250702 0x7dc18583388153 0x2ecc54d8015044e) (w 0x189402885f5003a 0x11840e640cf84fe 0xcb43dc81910422 0x1b3c1e5815b158e))) (q (q (w 0xa5c36b86d50d82 0x191c00f8509019e 0xbdc13f86250702 0x18c400f85090152) (w 0x46436940a984fe 0x20c03080a911ba 0x7c28480510bea 0x1fc2d581c680c3)) (q (w 0x32e405f8cbb1766 0x17d4318826704ca 0x7c000805104fe 0x35c117406180c2) (w 0x1f5414686690296 0x1a042ba408382e6 0x107c13880d703a2 0xa3433480f508d2)))))) (q (q (q (q (q (w 0xa42028a95050e 0x1dbc3b4825d02e6 0xe8400087530e0e 0x9fc31f80510bea) (w 0xa7a054c39b10da 0x1d7426187d5007e 0x1c5426f40cf8e06 0x33c12e82c90106)) (q (w 0x315c112820b04de 0x17ac1c08609043e 0xe6c43680510bea 0x4407a81d08107) (w 0x2a6c33486410052 0x1d8468287950c8a 0x2a4041871d006a 0x21c38b822106b2))) (q (q (w 0xe8428484e504f6 0x21b402885f50bd6 0x46030801f0736 0x56c56382110519) (w 0x1d9c31d825d02e6 0x1db43b7876b0ee6 0x191c00087530e0e 0x189402885f50702)) (q (w 0x139c2b640e984fe 0x2dec3c140ef89da 0x195404184e90f46 0x742078c0e90736) (w 0x4f454d40f581ae 0x3c43b0810b9a0a 0x7c02885f501d2 0x4603085090022)))) (q (q (q (w 0x75c0db80ad014d 0xa2c01f80130296 0x130c3ea8a9b050e 0x5ac26f40a782e6) (w 0x9741648a9b058e 0x9dc053875d0e2a 0x69426f40ad843e 0xa5c07d40e9855e)) (q (w 0xe043048509015a 0x1c5c02885f50bd6 0xd64054839b10da 0x9ec0088c950442) (w 0xb6a078c06109ca 0xa3401482ff007a 0x1e540a38a9b0cd2 0x1c743b08d050496))) (q (q (w 0xd6405480f10f3e 0x9ec64a87170442 0x1442fa83a109ca 0x44030839b10da) (w 0xa3201ec01f073e 0x9740b98cb71312 0x1dbc3b587730ece 0x1442fa80010ea6)) (q (w 0x9da054c27f0c4a 0x1ee2053c21f014e 0x1d643aa893b0246 0xa3407a85ac81e3) (w 0x97433481a501de 0x29c14a829101e2 0x1f5401f814b0346 0x139428481730986))))) (q (q (q (q (w 0xa4407440a7843e 0x97405682fb052a 0x29c3ae87150f46 0x1c454d40a78a12) (w 0x1d84038cd050f12 0x2a4053871d0f4a 0x17ac1c086730c12 0x189402885bd0bea)) (q (w 0x1841cd886d04fe 0x4600f803d0022 0xac01980290ed1 0xe840008753013e) (w 0x14cc04880ca8053 0x3a019c0110052 0x7454d821302d2 0x1afa007c0510bea))) (q (q (w 0xb141658349095e 0x3c14b818908b6 0x1442de825d01de 0xcc203839b10da) (w 0x4428489070052 0x7bc5d9400f89ca 0x134c30984788053 0x1da43f5844707fa)) (q (w 0x7bc07183db039a 0x1d9c66280290d96 0x12fc00087530ede 0x189402885f50022) (w 0x3e007827f0c62 0x32c113807f0d59 0xce3b08533003a 0x1fc351403d801e)))) (q (q (q (w 0x2ecc00a822701a6 0x5602885f5003a 0xb1416580b70d7d 0x5414b818908b6) (w 0x3bc02885bd0a12 0x561cd886d04ba 0x3441d6804700e9 0x44007803d002a)) (q (w 0x40c203808a801f 0xd6428a851f0a5e 0x1d843aa832d074e 0x291c000875d0ea6) (w 0xf6a00aca2b077e 0xa40f786cb01ca 0xf6523876f0ece 0x131418082fd0171))) (q (q (w 0x2ecc066812d01d6 0x1862fa83bf09ca 0xac415780a50611 0xbec14a82910312) (w 0x16f41df850900c2 0x1c7c010406184ba 0xf403083ad008e 0x5412e80ef01a2)) (q (w 0x19cc2fa862510da 0xe04028827f0736 0x4272800f1456 0x33a007c01f0022) (w 0x87c62b82250522 0x1d6c3a98761047a 0x17ac1c086090002 0x7bc146403d80a2))))))) (q (q (q (q (q (q (w 0x17d43b7817300c3 0x20a03ac25d00a2 0x42c1cd886d01de 0x401e825d00ea) (w 0x3c02885f50a12 0x19cc00a8010807b 0x139413f86250702 0xa3400981d0802b)) (q (w 0x16b40b984c30cd2 0xabc0a581a509be 0xbec14a82910562 0x974077821f015a) (w 0x4c38e80708027 0x9740778a4700ea 0x1424000803d002a 0x17ac1c086090022))) (q (q (w 0x21b402885bd0bea 0x3e00f800f0736 0x4600080330ea5 0x8200ac0011975) (w 0x86048820901d6 0xce13f86310075 0xc3201dc7090de5 0x3c01ec39f0a72)) (q (w 0x1d60408cb880e3 0x31c416285791679 0x68c67c82af03d6 0x190c29488cb1326) (w 0xce03880328107 0x139402885bd0105 0xce007803304ba 0x2a6c164816f0b65)))) (q (q (q (w 0x13414b853107e2 0x1442fa83810c12 0x9741cd886d01de 0x1c40198072809b) (w 0xce00f800f09ca 0xcc00784e503c1 0x20e27280728067 0x3c019824500e2)) (q (w 0x60c0a4805c801f 0x7454d82c9058e 0x3bc02885f5024e 0xce12e839b10da) (w 0x10dc12d8c0f0535 0x80c10982ec80bb 0x7e416d40718c1e 0x3ac22a830105fa))) (q (q (w 0x2a6c0778149025a 0x17d443680cd01aa 0x974028839b06fa 0x27e1f48a268117) (w 0x186a052c1070491 0x29e000875301c2 0xee2054c1410d91 0x13741a340ad81d6)) (q (w 0x215c16584750fde 0x3fc01784c5041e 0x294124831301d6 0xd040b4828d019a) (w 0x422f802b106a 0xe6c43680510bea 0x2441cf825d001e 0x92401683f8814b))))) (q (q (q (q (w 0x68c188830101d6 0x3c04880a505de 0x10f42418346814b 0x21b43b5863b049a) (w 0x21b40cb40b78736 0x2143d440b98736 0x191c3ce87af0f0e 0x9fc31283810ce6)) (q (w 0x9c45d9408588be 0x2d43438c090866 0x10f41a7837f067e 0x15b405c841b0906) (w 0x23d402885f50ae2 0x21b412e80ef0742 0x57c01940cb8736 0x32e06584dd019f))) (q (q (w 0x31c2098291065d 0x118c05c84a50676 0x21406587110f3e 0xe043048001016e) (w 0xe6c436825d01de 0x21600880a5001e 0x2de1cd886d0aad 0x2bc11182c706d1)) (q (w 0x74093814902ee 0x1442fa8a9b1766 0xe6c436825d01de 0x2e61c08609044a) (w 0x1ea43c9804d0db1 0x1363ce87190f0e 0x31e1cd886d085d 0x302422680b50d0d)))) (q (q (q (w 0x6c44da80b90522 0x106c0638335158e 0x191c26e85710ada 0x3bc1d088f50702) (w 0x2d61cd886d04ba 0xf040518485026d 0xa441e58ac71436 0x8b43c283310f22)) (q (w 0x191c05a87150066 0x21b412e80ef0702 0x1eaa019c04d0736 0x23d432a871d03ba) (w 0x21b412e80ef0742 0x2a3405c40b58736 0x1e0423185710362 0x13405a80330f36))) (q (q (w 0x40528085016e 0xe8447a839b10da 0x46008825d001e 0xce592802700a5) (w 0x4c409780cd0159 0x1fc2648616809b 0x155c217804d00ce 0xe6c436827f0c4a)) (q (w 0x54020803304ba 0x4600780010022 0xce008800f07b9 0x167a020c00f0081) (w 0xea424185470342 0x58c021803f0976 0x15b420d840b0ae6 0x9fc31f86250ae2)))))) (q (q (q (q (q (w 0x147c669839b10da 0xd7c28585210a46 0xc52029c3a111ea 0x12ec23783a90832) (w 0x276c2d98043007e 0x142c291805304aa 0x1043aa8cd306be 0x23d413f863f0c4a)) (q (w 0x1d743ad87030742 0xcc3ab875f0cee 0xe043048761044a 0xfe0008753001e) (w 0x21b4029c25d0aad 0x34c36c40858736 0x1e1c3d487930326 0x296007827f0c62))) (q (q (w 0x30dc0d883ef0171 0x21b426e8571085e 0x9741d088f50736 0x10404280a5019e) (w 0x40078033007e 0xce0078033062e 0x3c00080530ea5 0xfc01080a6807f)) (q (w 0x3c1cd886d07ba 0x30dc14285508043 0x1d5c0248755065a 0x106007875d0ebe) (w 0x185c0f683cf0e35 0x134033807f0093 0x84020825d085e 0x18941ee8317007e)))) (q (q (q (w 0x3c1cd886d04fe 0x156a008c0330022 0xce03185d104be 0x8040fd81d7002e) (w 0x5cc27d85cd0522 0x1d7c3a98761047a 0x1d6c3ae86770aa6 0xe0430480010e06)) (q (w 0x21b432a80510bd6 0x106008800f0736 0x15643478543168d 0x1dbc3b98771049a) (w 0x21600786d880a7 0xe0430487af129a 0x23d4008804100a6 0x17ac1cd86550742))) (q (q (w 0x296000800f00a2 0x5cc34782f91535 0x21da053c25d08b2 0x5c428f82d918ce) (w 0x8940fd827302b2 0x1eac42b821f0416 0xb1416382c9014e 0x6b42b38459078e)) (q (w 0x9740778053014a 0x19cc30480010082 0x1442fa85eb0702 0x23d41cd886d0caa) (w 0x106008800f0742 0x17ac00080530ea5 0x23d41cd865500a2 0x14e008800f0742))))) (q (q (q (q (w 0x18c2b8826d0811 0x35c06a81fb0876 0xc8c0b988b709f6 0x19dc2a9875f0ec2) (w 0x1442f5875b0eba 0x3c1cd886d0caa 0x1eba031c0530022 0x17ac1c086090026)) (q (w 0x21b402885bd0bea 0x14c008800f0736 0xdea009c04100c6 0x4c0d68567131a) (w 0x14c008804100c6 0x4e03f8cb88023 0xaba008c011003d 0x922020c1a9059e))) (q (q (w 0x67a029c091040a 0xcaa031cbd707d2 0x132052c1690426 0x91402e40138026) (w 0x204031404d8022 0x12bc61580a880bb 0xb52031c61b0002 0xa1c0c0808184aa)) (q (w 0xcac106816902fa 0x49c00e821303b6 0x1d6c3818037001e 0x17d400880010ea6) (w 0x1b2414b801f00a2 0x2a608a80010ea6 0xcf4056c9b709fd 0x5f42a88b770302)))) (q (q (q (w 0x84c195820d02d2 0x49c00e82d305a2 0x1d6c38180370a7a 0x1d7400087530ebe) (w 0x3c00f839b0caa 0x43a985330022 0x202054c0a90dce 0x7414381db0432)) (q (w 0x20602885f5024e 0x2d60d382150fa9 0x7404082d101bd 0x14f433b8079024e) (w 0x5cc3ad87030022 0x2d41cd886d0caa 0x1d4c3ae80510bd6 0x7c007875f0002))) (q (q (w 0x401440818152 0x10c05980f68053 0x6a4159830108ce 0x1a0434285c90ba2) (w 0xa414982991812 0x1442fa81150d96 0x15c43b8870701de 0x9740078001049a)) (q (w 0x3022014c39b10da 0x6c413581d10d02 0x14c0f5876708e6 0x5dc06680af0656) (w 0xdc54d8bb302d2 0xe8447a80510bea 0x400787710e0e 0xe6c436825d0ae2))))))))) (q (q (q (q (q (q (q (q (w 0x1042e840438022 0x9c40c28c090d0a 0x93401486e90086 0x1c1c3b881af0ede) (w 0x1442de800f0002 0x21b412e80ef0caa 0x1e2014c0810736 0x29400e40418746)) (q (w 0x17d401b800f1536 0x21201bc01100a2 0xaa40204043852e 0x195402885bd09ba) (w 0x97407783a111ea 0x1b5c14a839b10da 0xdc14b80110a7a 0xdc14b80430d82))) (q (q (w 0xa600f80810052 0x9340d6817300d9 0x195438387710ede 0x97407783a111ea) (w 0xde201bc39b10da 0xfac550805d063e 0xc0416c879100ee 0xb1c10981f3145e)) (q (w 0x5c406686b70de6 0x49c00e814902e6 0x2a6c5d984c709ea 0x1442fa83810c12) (w 0xe6c436825d01de 0x2040088029006e 0x1b62020c001001e 0x1442fa85eb014e)))) (q (q (q (w 0x10414b86d7052e 0x2040078001006e 0xaba014c01f0052 0x17440d4854d03be) (w 0x9c460481850d0a 0x1dc40d7876f049a 0x195402885bd0e0e 0xde1cd886d01de)) (q (w 0xdf200ac0150051 0x5412e800104ca 0x116400940418052 0x974020803705f6) (w 0x3c0358001002a 0x12bc46940138052 0x144045804d00e2 0x18c12e84a10ae6))) (q (q (w 0x9141cd886d007e 0x3c01480110026 0x2c8c1df8616802b 0x324026842f00ce) (w 0x9fc312800f0042 0x225c14681690346 0x131407585bd055e 0x18c12e801505f6)) (q (w 0x9141cd886d007e 0x1442fa80110026 0x7e401c40218052 0x3ac44b828d0042) (w 0xbfc17d84c5055e 0xfc031825d002a 0x17ac2fa85bd10da 0x91400780510736))))) (q (q (q (q (w 0x7c01480110026 0xc7c2138838801f 0x4e00780a08023 0x315a00acb7d0559) (w 0x8606d86e50596 0xc72014c00f0e79 0xd6462382ab01e6 0xb1c16480870442)) (q (w 0x87c13f845b0c7e 0x1d243a7874b0e8a 0xa400780010e7e 0xde272801304f6) (w 0x44c1ac8aa10e89 0x104c24382370dca 0x19e44b5874d043e 0x3c000873f0e9e))) (q (q (w 0x113c42840398026 0xa401b8038807f 0x31bc2684029803e 0x1c00d801e806f) (w 0xa6014800f073e 0x1cfc39e80210e9d 0x16a010c00f0002 0xa60148039801e)) (q (w 0x63416483d10785 0xe04224844d04de 0x3041058c570096 0x1d243a78b67043e) (w 0x439f873d0dfe 0x1d1c0148013001e 0x840094029801e 0x86007805b0052)))) (q (q (q (w 0xa621b81350d95 0x1b3c35189e50dad 0x1b440c986d68083 0x18c41e640438d9e) (w 0x6f422d404b84fe 0x2d1c15485110706 0x78433c874d12d6 0x2324363806907e2)) (q (w 0x13941c083a50c12 0x439f80390a7a 0x843a486ff0e7a 0x600f8013001e) (w 0x13941ea400f854e 0x2c3a009c00106de 0x2924000402184f2 0x8c40bf88728073))) (q (q (w 0x1360008a350586 0x2029c2630001 0xb84000405d85ae 0x1a60e2800080c7) (w 0x2036c10d0001 0x3f400040718212 0x1e6082800080ef 0x2040c2bd0001)) (q (w 0xafc00040858582 0x22e1618000810f 0x2022c0450001 0xb8c00040a5837e) (w 0x2a615c8000814f 0x2057c8450001 0x275c00040b3939e 0x2de41f8000816b)))))) (q (q (q (q (q (w 0x205cca650001 0x8cc00040c18462 0x32653b8000818f 0x2065c85f0001) (w 0x2ce400040cf846a 0x36e120800081a3 0x206fc00f17d9 0x98400040e3976a)) (q (w 0x3e00782d481cb 0x2074c1110001 0x259c00040ef82aa 0x3ce152800081e3) (w 0x207ac8ab0001 0x339400040f78bae 0x3f615a800081f7 0x207fc10f0001))) (q (q (w 0x47c000410395fa 0x41e5198000820b 0x2084c5890001 0x2b14000410b937e) (w 0x2260448000821b 0x2087c1170001 0xb9c000411184ea 0x4565f580008227)) (q (w 0x208bc87f0001 0x66400041198386 0x4860908000823f 0x2091c2590001) (w 0x26c00041018202 0x60e480008137 0x1cfc3a783c50d55 0x29441c889d28257)))) (q (q (q (w 0x7ac2818c070abe 0x4d604380e3001a 0x23c17a802f0559 0x1d146698742805f) (w 0x22ec067408f8e96 0x2e40108080826f 0x4dc06080ce8043 0xbcc0ad86ea8103)) (q (w 0x20627280808173 0x392060c251010d 0x1342053c00d014e 0x22cc00a40cf8912) (w 0x39604880890456 0x3140ae8039178d 0x9c12981531002 0xf22013cb25008e))) (q (q (w 0x2445af80230762 0x8c27089f08047 0x24400a802f16be 0xbe24484ba8047) (w 0x4c4072810f0155 0x33c37540398122 0x1f8c39c40ab8efe 0xe9423888c916aa)) (q (w 0x4c10d81a3003e 0x2441a28359019a 0x95a062c06d0492 0x11ec24180c50652) (w 0x31603682490252 0x1a407988910215 0x102067c06d00d3 0x6cc03380a101ba))))) (q (q (q (q (w 0x21cc07b83fd153e 0x1b402681210232 0x33c13f86310c4a 0x6e45a940dd818a) (w 0x334079c1cd08e2 0x11c43980b707fa 0x31406780dd0006 0x14c436940b780da)) (q (w 0x36e06d82c5018b 0x36c127811b0da5 0x4c12483f30056 0xff418c401380da) (w 0x4840d1819d10e6 0x1d1c036804d08c6 0x1e6c3c0832d0f3a 0x33c00f827f0c62))) (q (q (w 0x4e05b87470026 0x26c115802d0029 0x5604880890492 0x102015c44f012d) (w 0x1894099806700fe 0x4c00a802b04fe 0x10406680428083 0x54015827f0c62)) (q (w 0x10a00ac01f0026 0x4c01c40418056 0x2bc4bf80b0809b 0x1e4038807701d6) (w 0x1344178879280ff 0x2d406884830a3e 0x10606680408113 0x2d411381a101e1)))) (q (q (q (w 0x10f42418be90fb2 0x10419940918992 0x18fc03f86310137 0x4c00a804d04fe) (w 0x5e402a4015803e 0x35c06980d5067e 0x28c1e986250c7e 0x1e7413f8463039a)) (q (w 0x1d1c040840507be 0xcb43c687110f32 0x7c02ac79b0f02 0x4e0098015009a) (w 0xa6c09780cf004d 0x4c03680190412 0x154020812c8027 0x5601c827f0c62))) (q (q (w 0x18fc00a809b00fd 0xe402a827f0c62 0x1dc2009c013003e 0x23c3a64015869a) (w 0x91c0f88bbc804f 0xb140604045808a 0x16042be8010809b 0x13dc3224011880e)) (q (w 0x11c11f870b0c0e 0x640978b2500ce 0x11c06c401980da 0x4da02ac12d025e) (w 0x1394034806d0072 0x1d9c65586ae8073 0x14c408e40698ede 0x82400c4081860e))))))) (q (q (q (q (q (q (w 0x103409a408f8072 0x21cc08f84230186 0x26e10480390242 0x32c006408f811e) (w 0x91c0f8804500aa 0x14c402681d4808b 0x4cc0668043052e 0x4640138015008e)) (q (w 0x9fc318810b0346 0x82404783a51192 0x52026c0450072 0x22c09585310346) (w 0x33405d82c50086 0x9fc31881330212 0x9a02ac3a51192 0x21c0d182c50102))) (q (q (w 0x2324028860f0116 0x1242174081874a 0x19c034808104a2 0x114026803500aa) (w 0x21b413f86250536 0x82401c808f0736 0x14c400a4045803e 0x33416281a30086)) (q (w 0x18c40998109072e 0x561d288c904fe 0x8a4053805301c5 0x440038617077e) (w 0xe413f86250026 0x134050801500ce 0x54400f808f0412 0x8a008c0450072)))) (q (q (q (w 0x1b403882ef0152 0x17a00ac0110072 0x1dfc359835d0a42 0x3c38687950f26) (w 0x7424181db09a2 0x112c298829709aa 0x12c021844708a2 0x312409883bf019a)) (q (w 0x9fc31883a11456 0x604250814d04aa 0x2245878bbd0ae6 0x18fc1d781a30152) (w 0x48c07581e904fe 0x1b41cd886d0e2e 0x44c0088039002a 0x84c103400f8026))) (q (q (w 0x14c41838bb70d86 0x183c01082c500c6 0x11c007402180a2 0x1c408980210232) (w 0x9fc31f83af00f2 0x1b409180eb03d2 0x4fc0088039002a 0x392007c01f0026)) (q (w 0x4601c80130336 0xe4036809b0031 0x1f426a40158022 0x7c066804b088e) (w 0x440078013025a 0x26426a4019802a 0x134412d8483019a 0x3ac0f48ce7086e))))) (q (q (q (q (w 0x64091801f00ee 0x9fc318800f0026 0x3e01c8011002a 0x37a008c0610e7d) (w 0xa1a009c1d70bb2 0x22a00ac2550522 0x2b200cc2510346 0x130c267818b034e)) (q (w 0xa5400981fa8043 0x4e10f8c570fae 0x7f2011c173090d 0x111201cc3a5102a) (w 0x19c01c4043864e 0x22b44d183bb008b 0x34442168213064a 0x16640d58475071e))) (q (q (w 0x1fcc0d180a90b3a 0x3c46585290002 0xe14201400189ca 0x52c1e38706808f) (w 0x740c680328093 0x31d4436801703ea 0x11c0d3839b0caa 0x1442fa8173002a)) (q (w 0x7fc10f8020802f 0x17d42f58015002e 0x195463a833d00a2 0x560b984030736) (w 0x42a00bc06306d5 0x94049401d82a6 0x2b1a010c12f025a 0xce3b3876b18de)))) (q (q (q (w 0x2e4369894d0ed5 0x31a023c0510c1e 0x136001800504d2 0x14e00780e701dd) (w 0xe416281a301e1 0x19c019821f18ae 0x3fc0638a7d0266 0x3c0298009006a)) (q (w 0x13408a827f0c92 0xbc369404d801e 0xfbc0c38b550d7e 0x3b41058047129a) (w 0x3ac03681e9075e 0x18fc0078115009a 0x144307827f0c92 0xe41668c5a805f))) (q (q (w 0x42c04381a3058a 0x2c0a023c39d04d2 0x14026c00f0126 0x3c0238009018e) (w 0x18ec227834a808f 0x1dac66286cb03de 0x2a946818bc080a7 0x132c24180558c1a)) (q (w 0xb1407a81a3060e 0x29f408180bd022e 0x14c096800f043e 0x17e082801d006a) (w 0x87c2e680550995 0xa5c181830480ab 0x1e7c36d874f1936 0xb1407a848300aa)))))) (q (q (q (q (q (w 0x9a419080870822 0x68c4d880d11326 0x42c23e80cd00a6 0x243402f80050576) (w 0x2a940fd4055801e 0xaec02080ed00a6 0x3c085801d0346 0x17ac13f86490c62)) (q (w 0x68c022404180a2 0x11616280850212 0xd4019821f0b9a 0x144324860f0082) (w 0x3c082805504fe 0x5c0174033822a 0xac18d86be805f 0xe45528bc110ee))) (q (q (w 0x87c02885eb03f6 0x192407680530fda 0x3ac038806d04fe 0x3c08a802f0066) (w 0x84007402f89ca 0x11a020c1050067 0x11e0178041002e 0x10f40d1809118dd)) (q (w 0x11c036807704fa 0xbc1ce84c9061e 0x5940e7402f801e 0x11e063810b04d2) (w 0x11462b4053800a 0x1ec0974055843e 0x1861f7874480bf 0xa72022c04508b5)))) (q (q (q (w 0x740858105014a 0x71a031c02f001e 0x1b2c145844f08e2 0x17d413f863103de) (w 0x5cc39f876b00a2 0x154034c76f0e7e 0x2aac0078063006a 0x25fc2684055805e)) (q (w 0x1dc03880eb015e 0x1da2031c06d00f2 0x11aa01bc76b006e 0x3c1df83e307f6) (w 0xd64623806080f7 0x82c162807b1266 0x18fc00780ed18ae 0xe04339827f0c92))) (q (q (w 0xed43794061806e 0x340443b817307ae 0x17ac3078013154a 0xb7c005401380a2) (w 0x74c0f285b307a2 0x142400b826901fa 0x183c1c082250026 0xe6c436871700a2)) (q (w 0xbac166826f058a 0x2e13f86490512 0x1e7c3ec84d10f29 0xbc030800a8027) (w 0x17ac024806300f2 0xdc009821f00a2 0x154075806d00ee 0x68c085400b801e))))) (q (q (q (q (w 0x5e01f876a8027 0x5cc00b81450f35 0x17d413381c70516 0x16c13f80510c62) (w 0x1d9a00bc12d019a 0x2a94229402f8276 0xbc0a2821f052e 0x2f4133810706b2)) (q (w 0x3ec00e82c5006a 0x16c007801701d2 0x4b4097802500ce 0x2c09780750016) (w 0xbe03b80be802f 0x11f2005c00b002e 0x5e085801d00ae 0x1ac435b84bd0d71))) (q (q (w 0x4c013827d043a 0x7408280e700b2 0x3c00b83a111ea 0x1ce402187268027) (w 0x3cc2388431030e 0x17d413f8631019a 0x5e1cd865500a2 0x5c16280c50e8d)) (q (w 0x4c034812d0206 0x12f436c4017801e 0x492013c6c70dae 0x9c015874701a6) (w 0xd61cd886d085e 0x20c01a8251018d 0x3c0098009002e 0x41400e40138016)))) (q (q (q (w 0x113c19386c6802f 0x3cc23881870e72 0xe6c32a80510bea 0xaec0ca88c0803b) (w 0x68c007801d019a 0x11f428984e50c86 0x4c002810b0016 0x11c00584e500e6)) (q (w 0x4c0028003001e 0x4cc0668042803b 0x19c31885f50caa 0xe1c13f80510736) (w 0xd64007879b065a 0x743a3878108fa 0x1ce201ac013000a 0xaec06683530326))) (q (q (w 0x18c42f5806f0d6a 0xd43c6827f00a2 0x14007810b0346 0x1d1c3b587810026) (w 0x27c6294013803a 0x8740328321066e 0xb1409383070426 0x4c007810300d2)) (q (w 0x4b4028860f0016 0x2c00980170a72 0x31a009c0131556 0x2ec063401d94fa) (w 0xfe06c8009006b 0x10e0968013001e 0x4c021800300a5 0x40054013801e)))))))) (q (q (q (q (q (w 0x137400a40438026 0x1b5436c86d70d82 0x2ac0158026802b 0x10c13f863f07ca) (w 0x1b403b80eb001e 0x1b403f40278026 0xb1429880148057 0x6c2be89090b36)) (q (w 0xe7c0078001000e 0x9fc31f802b011a 0x1dc075800b006e 0x6013801300da) (w 0x27428983f50a09 0x25a003c243020e 0x4045de8007012a 0x16c05e80bf04ce))) (q (q (w 0x29f404581a302a6 0x139408688c30042 0x94033800b001e 0x1e000812d025e) (w 0x2e07f80e90845 0x61a009c04f0215 0x12c02d8739097a 0x334003806b0016)) (q (w 0x4007812d025e 0x4ba003c001005e 0x4003802f00ea 0x4c02340018222) (w 0x841ad8000800f 0x2005c0f9001e 0x1cc1ce40139892 0x3c00dc4e504fa)))) (q (q (q (w 0x4c026808b0346 0x42005c00b020a 0x1dbc0b980230032 0xf41ce80450e7e) (w 0x27ec00780510bea 0xa2a005c00b002e 0x1c09940119a02 0x1e007800b01b2)) (q (w 0x3c00480350259 0xca003c00b000e 0x26003805f0006 0xb41de85130061) (w 0x240468ab10a8a 0x400380050216 0x14001800f008e 0x84c01c4003800e))) (q (q (w 0x340d1800f1652 0x32405d805d0116 0x9403380b3002e 0x3c01f812d025e) (w 0x16096812f004a 0xb94267803b0edd 0x68c02d8067001e 0x40738a7d0116)) (q (w 0xc096812f004a 0x260208007800a 0x38436b86a50edd 0x16c26780070002) (w 0x2adc53e808b0346 0x19c0968009004a 0x3c0028003025e 0x942d480928007))))) (q (q (w 0x3c0978007025a 0x4bc012801c800b 0xc0028ab7025a 0x1fb400d4003801e) (w 0x1b4038800f09ca 0x42002c0130006 0x540f1829701a6 0x1dc0098029075e)) (q (w 0x7a402885f50c1e 0x1b400284b30c7e 0x444007800301d6 0xc52380008007) (w 0x3e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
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
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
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
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u124 (R u123 Z3045 123) 124) 127)
  have u115 := (R u127 (R u124 (R u123 Z3049 123) 124) 127)
  have good : Claims4 f s2526951 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1155 u31 31) u55 55),(R u43 Z2067 43),Z3595⟩,⟨(R u79 Z335 79),(R u82 Z1332 82),(R (R Z2328 u111 111) u125 125),Z3842⟩,⟨Z650,(R Z1627 u31 31),(R u124 Z2690 124),(R Z3984 u91 91)⟩,⟨Z970,(R u34 Z1910 34),(R u124 (R u123 Z3105 123) 124),Z4105⟩⟩,⟨⟨(R u65 Z117 65),Z1192,(R u98 Z2145 98),Z3683⟩,⟨Z402,(R u124 Z1433 124),(R u126 Z2363 126),Z3886⟩,⟨(R Z719 u80 80),(R u98 Z1736 98),Z2756,(R Z4011 u121 121)⟩,⟨Z1021,Z1959,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R Z4138 u121 121)⟩⟩,⟨⟨(R u1 Z207 1),Z1226,(R (R u43 Z2193 43) u59 59),Z3741⟩,⟨(R u65 Z450 65),(R (R Z1497 u95 95) u125 125),Z2448,(R Z3920 u76 76)⟩,⟨Z794,(R u34 Z1811 34),Z2871,(R Z4036 u91 91)⟩,⟨Z1058,Z2013,Z3384,Z1058⟩⟩,⟨⟨(R Z296 u66 66),Z1254,Z2281,Z3803⟩,⟨Z573,(R u126 Z1533 126),Z2512,Z3942⟩,⟨(R u82 Z906 82),Z1867,(R (R Z2909 u119 119) u128 128),Z4061⟩,⟨(R u82 Z1103 82),Z2043,Z3536,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1177 u95 95) u119 119),(R u43 Z2080 43),Z3614⟩,⟨Z342,(R (R Z1364 u31 31) u59 59),Z2333,Z3849⟩,⟨(R u79 Z658 79),(R Z1631 u31 31),Z2700,Z3988⟩,⟨(R u18 Z981 18),(R u34 Z1922 34),(R u124 Z3112 124),Z4110⟩⟩,⟨⟨(R u65 Z127 65),Z1210,(R u98 Z2157 98),Z3716⟩,⟨Z406,Z1452,Z2368,Z3900⟩,⟨(R u79 Z761 79),(R u43 Z1751 43),(R u126 Z2781 126),Z4019⟩,⟨Z1032,(R Z1982 u55 55),Z3317,(R Z4153 u115 115)⟩⟩,⟨⟨(R u65 Z221 65),Z1231,(R u43 Z2224 43),Z3762⟩,⟨(R (R Z506 u66 66) u76 76),Z1502,Z2457,(R Z3924 u76 76)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1828 98),Z2878,(R Z4042 u91 91)⟩,⟨Z1069,Z2017,Z3441,Z1069⟩⟩,⟨⟨Z303,(R (R Z1285 u91 91) u121 121),(R Z2297 u61 61),Z3809⟩,⟨Z590,(R u126 Z1539 126),(R u34 (R u18 Z2557 18) 34),Z3946⟩,⟨Z917,Z1880,Z2932,Z4069⟩,⟨(R u82 Z1115 82),Z2047,Z3542,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1181 u95 95) u119 119),(R (R (R Z2114 u97 97) u107 107) u121 121),Z3620⟩,⟨(R u79 Z346 79),Z1395,Z2344,Z3868⟩,⟨Z664,(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R Z2726 u55 55) u61 61),Z3999⟩,⟨(R u82 Z998 82),(R u98 Z1937 98),(R u126 Z3221 126),(R Z4127 u115 115)⟩⟩,⟨⟨Z146,Z1215,(R u43 Z2172 43),Z3722⟩,⟨(R u1 Z423 1),(R (R Z1470 u31 31) u61 61),(R u126 Z2374 126),Z3906⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z1765,(R u126 Z2788 126),Z4025⟩,⟨Z1043,Z1991,Z3327,(R Z4159 u121 121)⟩⟩,⟨⟨(R u65 Z233 65),Z1235,(R u43 Z2232 43),Z3774⟩,⟨Z520,Z1512,Z2472,(R Z3930 u76 76)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1839 98),(R Z2883 u55 55),(R (R Z4047 u91 91) u121 121)⟩,⟨Z1074,Z2025,Z3491,Z1074⟩⟩,⟨⟨Z316,(R u18 Z1303 18),Z2307,Z3823⟩,⟨Z628,(R u126 Z1545 126),(R (R Z2615 u55 55) u59 59),Z3953⟩,⟨Z934,Z1893,(R (R Z2938 u59 59) u61 61),Z4074⟩,⟨Z1129,Z2054,Z3575,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1187,(R u34 Z2122 34),Z3641⟩,⟨Z378,Z1402,(R u126 Z2358 126),Z3882⟩,⟨Z687,(R u34 (R u1 Z1668 1) 34),(R (R Z2750 u119 119) u125 125),Z4007⟩,⟨(R u82 Z1009 82),(R u98 Z1944 98),(R (R u126 (R Z3225 u125 125) 126) u128 128),Z4133⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),Z1222,(R u43 Z2183 43),Z3735⟩,⟨(R u65 Z443 65),Z1481,(R u63 (R u43 Z2394 43) 63),Z3913⟩,⟨Z790,Z1799,(R u126 Z2799 126),Z4030⟩,⟨Z1051,(R (R Z2008 u111 111) u119 119),Z3335,Z1051⟩⟩,⟨⟨Z244,Z1245,(R u124 Z2261 124),Z3794⟩,⟨(R (R (R Z562 u76 76) u91 91) u107 107),Z1528,(R (R (R Z2486 u80 80) u111 111) u128 128),(R Z3935 u76 76)⟩,⟨(R u18 (R Z900 u2 2) 18),Z1852,Z2901,Z4056⟩,⟨(R u18 Z1083 18),Z2039,Z3498,(R u18 Z1083 18)⟩⟩,⟨⟨Z330,(R u82 Z1323 82),(R (R Z2323 u111 111) u125 125),Z3837⟩,⟨(R u79 Z645 79),Z1617,Z2647,(R Z3958 u121 121)⟩,⟨Z940,(R Z1901 u97 97),(R u126 (R u124 Z3004 124) 126),Z4085⟩,⟨Z1141,Z2059,Z3589,Z1141⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1158,Z2074,Z3596⟩,⟨Z336,Z1343,Z2329,Z3843⟩,⟨Z654,(R Z1628 u31 31),(R u124 Z2691 124),Z3985⟩,⟨(R u18 Z971 18),(R u34 Z1911 34),(R u124 (R u123 Z3106 123) 124),Z4106⟩⟩,⟨⟨(R u65 Z118 65),Z1197,(R u98 Z2148 98),Z3684⟩,⟨(R Z403 u80 80),(R u124 Z1438 124),Z2364,(R Z3895 u76 76)⟩,⟨(R Z720 u80 80),(R u98 Z1739 98),Z2757,(R Z4012 u121 121)⟩,⟨Z1023,Z1962,(R u63 Z3272 63),(R Z4141 u115 115)⟩⟩,⟨⟨(R u1 Z211 1),Z1227,(R (R u43 Z2195 43) u59 59),Z3745⟩,⟨(R u65 Z452 65),(R (R Z1499 u95 95) u125 125),Z2452,(R Z3921 u76 76)⟩,⟨Z795,(R u34 Z1813 34),Z2872,(R Z4038 u91 91)⟩,⟨Z1063,Z2014,Z3392,Z1063⟩⟩,⟨⟨(R Z298 u66 66),Z1267,Z2283,Z3805⟩,⟨Z575,(R u126 Z1535 126),Z2513,Z3943⟩,⟨(R u82 Z907 82),Z1868,(R (R Z2910 u119 119) u128 128),(R Z4062 u121 121)⟩,⟨(R u82 Z1107 82),Z2044,Z3538,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1178 u119 119),Z2083,Z3617⟩,⟨(R u79 Z343 79),(R (R Z1366 u31 31) u59 59),Z2336,Z3854⟩,⟨(R u79 Z659 79),Z1643,(R (R Z2721 u55 55) u61 61),Z3994⟩,⟨(R u18 Z983 18),Z1929,(R u124 Z3113 124),(R Z4111 u121 121)⟩⟩,⟨⟨(R u65 Z128 65),Z1211,(R u98 Z2158 98),Z3718⟩,⟨(R u1 Z417 1),Z1455,(R u126 Z2369 126),(R Z3901 u91 91)⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R u43 Z1754 43),Z2782,Z4020⟩,⟨Z1037,(R Z1983 u55 55),Z3318,(R Z4154 u115 115)⟩⟩,⟨⟨(R u65 Z227 65),Z1232,(R u43 Z2227 43),Z3763⟩,⟨(R (R Z509 u66 66) u76 76),Z1503,Z2458,(R Z3925 u76 76)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1829 98),(R Z2880 u55 55),(R (R Z4044 u91 91) u115 115)⟩,⟨Z1070,Z2019,Z3451,Z1070⟩⟩,⟨⟨Z306,Z1288,(R Z2299 u61 61),Z3810⟩,⟨Z618,Z1540,(R u34 (R u18 Z2560 18) 34),Z3949⟩,⟨Z922,Z1881,(R (R Z2933 u59 59) u61 61),Z4070⟩,⟨(R u82 Z1119 82),Z2051,Z3543,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1182,(R (R Z2115 u97 97) u121 121),Z3632⟩,⟨Z349,Z1397,(R Z2354 u62 62),Z3875⟩,⟨Z669,(R (R (R Z1657 u80 80) u95 95) u128 128),Z2736,Z4000⟩,⟨(R u82 Z1000 82),(R u98 Z1938 98),(R u126 Z3222 126),Z4128⟩⟩,⟨⟨Z159,Z1216,(R u43 Z2174 43),Z3724⟩,⟨(R u1 Z424 1),(R (R Z1471 u31 31) u61 61),(R u126 Z2375 126),Z3908⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u43 Z1766 43),(R u126 Z2793 126),Z4026⟩,⟨Z1044,Z1997,Z3328,(R Z4162 u121 121)⟩⟩,⟨⟨(R u65 Z237 65),Z1236,Z2236,Z3786⟩,⟨(R u43 Z522 43),Z1514,(R (R Z2482 u111 111) u128 128),(R Z3931 u76 76)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1840 98),(R Z2884 u55 55),Z4050⟩,⟨Z1076,Z2026,Z3493,Z1076⟩⟩,⟨⟨Z319,(R u18 Z1306 18),Z2309,Z3826⟩,⟨Z637,(R u126 Z1546 126),(R (R Z2616 u55 55) u59 59),(R Z3955 u115 115)⟩,⟨Z935,Z1894,Z2965,Z4075⟩,⟨Z1130,Z2055,Z3577,Z1130⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1188,(R u34 Z2125 34),Z3661⟩,⟨Z382,Z1406,Z2359,Z3883⟩,⟨Z692,(R u34 (R u1 Z1669 1) 34),(R Z2751 u125 125),Z4008⟩,⟨(R u82 Z1010 82),(R u98 Z1948 98),(R (R u126 (R Z3226 u125 125) 126) u128 128),(R Z4135 u115 115)⟩⟩,⟨⟨Z194,Z1223,(R u43 Z2185 43),Z3737⟩,⟨(R u65 Z446 65),(R Z1494 u95 95),(R u63 Z2396 63),Z3914⟩,⟨Z791,(R u34 Z1801 34),(R Z2802 u114 114),(R Z4031 u121 121)⟩,⟨Z1052,(R (R Z2009 u111 111) u119 119),Z3337,Z1052⟩⟩,⟨⟨Z249,Z1247,(R u124 Z2266 124),Z3797⟩,⟨Z568,Z1529,Z2488,(R Z3936 u76 76)⟩,⟨(R u82 Z901 82),Z1854,Z2904,Z4057⟩,⟨(R u18 Z1087 18),Z2040,Z3517,(R u18 Z1087 18)⟩⟩,⟨⟨(R u79 Z331 79),(R u82 Z1325 82),(R (R Z2325 u111 111) u125 125),Z3839⟩,⟨(R u79 Z646 79),Z1618,Z2654,Z3981⟩,⟨Z949,(R Z1903 u97 97),(R u124 (R u123 Z3099 123) 124),Z4095⟩,⟨(R (R Z1151 u31 31) u55 55),Z2060,Z3591,(R (R Z1151 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1167,(R u43 Z2076 43),Z3602⟩,⟨(R u79 Z340 79),Z1355,Z2330,Z3847⟩,⟨(R u79 Z656 79),(R Z1629 u31 31),Z2692,Z3986⟩,⟨(R u18 Z972 18),(R u34 Z1916 34),(R u124 (R u123 Z3107 123) 124),(R Z4108 u115 115)⟩⟩,⟨⟨(R u65 Z125 65),Z1200,(R u98 Z2151 98),Z3686⟩,⟨(R Z404 u80 80),(R (R Z1441 u76 76) u91 91),(R u126 Z2365 126),Z3896⟩,⟨(R Z721 u80 80),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2778 u62 62),(R Z4017 u91 91)⟩,⟨Z1025,Z1965,(R u63 Z3273 63),Z4145⟩⟩,⟨⟨(R u1 Z212 1),Z1228,(R (R u43 Z2196 43) u59 59),Z3756⟩,⟨Z460,Z1500,Z2453,(R Z3922 u76 76)⟩,⟨Z796,(R u98 Z1826 98),Z2873,(R Z4040 u91 91)⟩,⟨Z1064,Z2015,Z3397,Z1064⟩⟩,⟨⟨(R Z299 u66 66),(R Z1282 u91 91),Z2285,Z3806⟩,⟨Z584,(R u126 Z1536 126),(R (R (R (R Z2538 u97 97) u114 114) u115 115) u121 121),(R Z3944 u91 91)⟩,⟨(R u82 Z910 82),Z1872,(R Z2911 u128 128),Z4065⟩,⟨(R u82 Z1109 82),Z2045,Z3539,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1179 u95 95) u119 119),Z2097,Z3618⟩,⟨(R u79 Z344 79),(R (R Z1367 u31 31) u59 59),Z2338,Z3861⟩,⟨(R u79 Z660 79),(R (R Z1654 u95 95) u128 128),(R (R Z2722 u55 55) u61 61),Z3997⟩,⟨(R u18 Z985 18),(R u98 Z1932 98),(R (R u124 Z3123 124) u128 128),Z4124⟩⟩,⟨⟨(R u65 Z129 65),Z1212,(R u98 Z2160 98),Z3719⟩,⟨(R u1 Z420 1),Z1464,Z2370,Z3902⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u43 Z1763 43),Z2783,Z4022⟩,⟨Z1038,(R Z1984 u55 55),Z3319,(R (R Z4155 u115 115) u121 121)⟩⟩,⟨⟨(R u65 Z231 65),Z1233,(R u43 Z2228 43),Z3765⟩,⟨Z512,Z1506,Z2459,(R Z3926 u76 76)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1836 98),(R Z2881 u55 55),(R Z4045 u91 91)⟩,⟨Z1071,Z2020,Z3488,Z1071⟩⟩,⟨⟨Z307,(R u18 Z1297 18),(R Z2300 u61 61),Z3813⟩,⟨Z624,(R u126 Z1541 126),(R u34 (R u18 Z2561 18) 34),Z3951⟩,⟨Z924,Z1886,(R (R Z2934 u59 59) u61 61),Z4071⟩,⟨(R u82 Z1120 82),Z2052,Z3572,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1184,(R (R (R Z2116 u97 97) u107 107) u121 121),Z3635⟩,⟨Z353,Z1399,Z2356,Z3880⟩,⟨Z671,(R u34 (R u1 Z1663 1) 34),(R (R Z2747 u119 119) u125 125),(R Z4005 u115 115)⟩,⟨(R u82 Z1007 82),(R u98 Z1942 98),(R u126 Z3223 126),Z4129⟩⟩,⟨⟨Z186,Z1217,(R u43 Z2179 43),Z3725⟩,⟨(R u65 Z434 65),(R (R Z1473 u31 31) u61 61),(R u63 (R u43 Z2388 43) 63),Z3909⟩,⟨Z788,Z1779,(R u126 Z2794 126),(R Z4028 u115 115)⟩,⟨Z1046,(R (R Z2005 u111 111) u119 119),Z3331,Z1046⟩⟩,⟨⟨(R u65 Z238 65),Z1239,Z2241,Z3787⟩,⟨(R u43 Z528 43),(R Z1525 u62 62),(R (R (R Z2484 u80 80) u111 111) u128 128),(R Z3932 u76 76)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1841 98),Z2897,Z4053⟩,⟨(R u18 Z1077 18),Z2028,Z3495,(R u18 Z1077 18)⟩⟩,⟨⟨(R Z322 u15 15),(R u82 Z1316 82),Z2311,Z3830⟩,⟨Z638,Z1547,(R (R Z2619 u55 55) u59 59),Z3956⟩,⟨Z936,Z1898,(R (R Z2991 u60 60) u62 62),(R Z4076 u121 121)⟩,⟨Z1132,Z2056,Z3579,Z1132⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1190,(R u34 Z2128 34),Z3672⟩,⟨Z383,Z1411,(R u126 Z2361 126),Z3884⟩,⟨Z705,(R u34 (R Z1729 u2 2) 34),(R (R Z2752 u119 119) u125 125),Z4009⟩,⟨(R u82 Z1011 82),(R u98 Z1950 98),(R (R u126 (R Z3227 u125 125) 126) u128 128),Z4136⟩⟩,⟨⟨(R u1 Z205 1),Z1224,(R u43 Z2188 43),Z3738⟩,⟨(R u65 Z447 65),(R (R Z1495 u95 95) u125 125),(R u63 (R u43 Z2399 43) 63),(R Z3915 u121 121)⟩,⟨Z792,(R u34 Z1802 34),Z2859,(R Z4034 u91 91)⟩,⟨Z1053,(R (R Z2010 u111 111) u119 119),Z3339,Z1053⟩⟩,⟨⟨Z261,Z1248,(R (R Z2271 u76 76) u107 107),Z3799⟩,⟨Z571,(R u126 Z1530 126),Z2499,(R (R Z3937 u76 76) u121 121)⟩,⟨(R u82 Z902 82),Z1855,(R (R Z2906 u119 119) u128 128),(R Z4059 u115 115)⟩,⟨(R u18 Z1089 18),Z2041,Z3521,(R u18 Z1089 18)⟩⟩,⟨⟨Z333,(R u82 Z1329 82),(R (R Z2326 u111 111) u125 125),Z3840⟩,⟨(R u79 Z647 79),Z1620,(R Z2671 u60 60),Z3982⟩,⟨(R (R Z967 u91 91) u115 115),Z1905,(R u124 (R u123 Z3100 123) 124),(R Z4097 u121 121)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2064,Z3593,(R (R Z1153 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1176 u95 95),(R u43 Z2077 43),Z3613⟩,⟨(R u79 Z341 79),(R (R Z1363 u31 31) u59 59),Z2331,Z3848⟩,⟨(R u79 Z657 79),(R Z1630 u31 31),(R (R Z2696 u114 114) u115 115),Z3987⟩,⟨(R u18 Z974 18),(R u34 Z1917 34),(R u124 Z3111 124),Z4109⟩⟩,⟨⟨(R u65 Z126 65),Z1202,(R u98 Z2154 98),Z3688⟩,⟨(R Z405 u80 80),Z1447,(R u126 Z2367 126),Z3899⟩,⟨(R Z723 u80 80),Z1746,(R Z2779 u62 62),Z4018⟩,⟨Z1027,(R Z1979 u55 55),(R u63 Z3274 63),(R Z4147 u121 121)⟩⟩,⟨⟨(R u1 Z213 1),Z1229,Z2223,Z3758⟩,⟨Z472,Z1501,Z2456,(R (R Z3923 u76 76) u91 91)⟩,⟨Z797,(R u98 Z1827 98),Z2875,(R Z4041 u91 91)⟩,⟨Z1065,Z2016,Z3439,Z1065⟩⟩,⟨⟨Z300,(R (R Z1283 u91 91) u121 121),Z2294,Z3808⟩,⟨Z588,Z1538,(R u34 (R u18 Z2551 18) 34),Z3945⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1877,Z2922,Z4067⟩,⟨(R u82 Z1113 82),Z2046,Z3540,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R Z1180 u95 95) u119 119),(R (R Z2112 u97 97) u107 107),Z3619⟩,⟨Z345,Z1394,Z2342,Z3866⟩,⟨Z663,(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R Z2724 u55 55) u61 61),Z3998⟩,⟨(R u82 Z997 82),(R u98 Z1936 98),(R u126 Z3220 126),Z4125⟩⟩,⟨⟨(R u65 Z130 65),Z1213,Z2166,Z3721⟩,⟨(R u1 Z421 1),(R (R Z1469 u31 31) u61 61),(R u126 Z2371 126),Z3903⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u43 Z1764 43),(R u126 Z2787 126),Z4024⟩,⟨Z1039,Z1988,Z3325,Z4158⟩⟩,⟨⟨(R u65 Z232 65),Z1234,(R u43 Z2230 43),Z3773⟩,⟨(R u43 Z516 43),Z1508,Z2460,(R Z3928 u76 76)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1837 98),(R Z2882 u55 55),(R Z4046 u91 91)⟩,⟨Z1072,Z2021,Z3489,Z1072⟩⟩,⟨⟨Z310,(R u18 Z1299 18),(R Z2302 u61 61),Z3817⟩,⟨Z626,(R u126 Z1542 126),Z2604,Z3952⟩,⟨Z926,Z1892,(R (R Z2935 u59 59) u61 61),(R Z4073 u115 115)⟩,⟨(R u82 Z1121 82),Z2053,Z3574,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1185,Z2117,Z3639⟩,⟨Z374,Z1400,Z2357,Z3881⟩,⟨Z681,(R u34 (R u1 Z1666 1) 34),(R (R Z2748 u119 119) u125 125),(R Z4006 u115 115)⟩,⟨(R u82 Z1008 82),(R u98 Z1943 98),(R (R u126 (R Z3224 u125 125) 126) u128 128),(R Z4130 u121 121)⟩⟩,⟨⟨(R (R Z188 u66 66) u76 76),Z1218,(R u43 Z2181 43),Z3733⟩,⟨(R u65 Z437 65),Z1479,(R u63 Z2390 63),(R Z3912 u115 115)⟩,⟨Z789,(R (R (R Z1796 u97 97) u107 107) u115 115),Z2795,Z4029⟩,⟨Z1048,(R Z2006 u111 111),Z3333,Z1048⟩⟩,⟨⟨(R u65 Z239 65),Z1242,(R Z2249 u60 60),Z3789⟩,⟨(R u43 Z532 43),Z1527,(R (R (R Z2485 u80 80) u111 111) u128 128),(R (R Z3934 u76 76) u115 115)⟩,⟨(R u82 (R u65 Z866 65) 82),Z1850,Z2898,Z4055⟩,⟨(R u18 Z1081 18),Z2031,Z3496,(R u18 Z1081 18)⟩⟩,⟨⟨(R u79 Z328 79),(R u82 Z1319 82),Z2320,Z3835⟩,⟨(R Z640 u15 15),Z1606,(R (R Z2620 u55 55) u59 59),Z3957⟩,⟨Z937,(R Z1900 u97 97),(R u126 (R u124 Z3003 124) 126),Z4083⟩,⟨Z1135,Z2057,Z3582,Z1135⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1191,(R u34 Z2134 34),Z3682⟩,⟨(R Z400 u80 80),(R Z1420 u60 60),Z2362,Z3885⟩,⟨(R Z718 u80 80),(R u98 Z1735 98),Z2753,Z4010⟩,⟨(R u82 Z1012 82),Z1958,(R (R u126 Z3229 126) u128 128),Z4137⟩⟩,⟨⟨(R u1 Z206 1),Z1225,(R (R u43 Z2191 43) u59 59),Z3739⟩,⟨(R u65 Z449 65),(R (R Z1496 u95 95) u125 125),Z2435,(R Z3918 u76 76)⟩,⟨Z793,(R u34 Z1810 34),Z2870,(R Z4035 u91 91)⟩,⟨Z1057,Z2011,Z3341,Z1057⟩⟩,⟨⟨Z262,Z1251,Z2276,Z3800⟩,⟨Z572,Z1532,Z2511,Z3941⟩,⟨(R u82 Z903 82),Z1866,(R (R Z2907 u119 119) u128 128),Z4060⟩,⟨(R u18 Z1094 18),Z2042,Z3524,(R u18 Z1094 18)⟩⟩,⟨⟨(R u79 Z334 79),(R u82 Z1331 82),(R Z2327 u125 125),Z3841⟩,⟨(R u79 Z648 79),Z1623,(R Z2673 u60 60),(R Z3983 u91 91)⟩,⟨(R (R Z969 u91 91) u115 115),(R u34 Z1906 34),(R u124 (R u123 Z3101 123) 124),Z4104⟩,⟨(R (R Z1154 u31 31) u55 55),(R u43 Z2065 43),Z3594,(R (R Z1154 u31 31) u55 55)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
