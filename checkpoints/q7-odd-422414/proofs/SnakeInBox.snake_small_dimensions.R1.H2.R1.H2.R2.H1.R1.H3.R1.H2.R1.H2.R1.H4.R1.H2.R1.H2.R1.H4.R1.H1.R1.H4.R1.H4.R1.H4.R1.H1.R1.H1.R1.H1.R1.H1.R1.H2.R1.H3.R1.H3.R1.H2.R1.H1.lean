import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s2577046 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 13087719478) (lf 90119) (lf 90119)) (lf 1360112928808026126) (lf 1777753) (lf 8658067577)) (node (node (lf 3154239499) (lf 136354475212896) (lf 3154239499) (lf 3154239499)) (lf 66524279021593) (lf 139103322218701) (lf 3522871)) (node (lf 14429642899) (lf 118210990497927) (lf 62129454243881) (lf 3211625)) (node (lf 1297089471455658000) (lf 62127843385361) (lf 1666395090623021106) (lf 136349106503696))) (node (node (node (lf 79187223900077411688054791) (lf 12483076154) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 16174686383) (lf 103972048137830297449857048) (lf 3547567)) (node (node (lf 114908697059465) (lf 138554169589866) (lf 114908697059465) (lf 114908697059465)) (lf 12550824091) (lf 1843297) (lf 3293509)) (node (lf 119309428007061) (lf 15638077641) (lf 1925227) (lf 3482023)) (node (lf 88859811084653856798556166) (lf 63228026200147) (lf 112434528969722038816768052) (lf 133051108442136))) (node (node (node (lf 84122371432583) (lf 15704342595) (lf 84122371432583) (lf 84122371432583)) (lf 92487031319405306755432466) (lf 136903761928345) (lf 3490077)) (node (lf 10403094675) (lf 12685090993) (lf 63229100089443) (lf 3342675)) (node (lf 10537361547) (lf 7315497035) (lf 13429734148749317144652) (lf 3473785)) (node (lf 58827831894059) (lf 6241820755) (lf 13872528070709319761976) (lf 133051376877596))) (node (node (node (lf 11476885643) (lf 133055269191766) (lf 11476885643) (lf 11476885643)) (lf 1396146674501828646) (lf 53332555817045) (lf 3326251)) (node (lf 30238247673875) (lf 1679555) (lf 1612345848116297798) (lf 3375457)) (node (lf 990878240020267148) (lf 1504253957957566478) (lf 13577380161132188991536) (lf 3539327)) (node (lf 1548459) (lf 9003002018649834406036) (lf 2072701) (lf 100067235512366)))) (node (node (node (node (lf 1204359) (lf 12214640694) (lf 1204359) (lf 1204359)) (lf 96768768688294) (lf 53332287348809) (lf 8658034785)) (node (node (lf 9731956871) (lf 16107044965) (lf 9731956871) (lf 9731956871)) (lf 16711622839) (lf 139103053652125) (lf 3391803)) (node (lf 14429905047) (lf 1646665) (lf 66528037642281) (lf 3457387)) (node (lf 417827) (lf 132505178579089) (lf 16309313715) (lf 95667712540696))) (node (node (node (lf 10134610055) (lf 133053390143546) (lf 10134610055) (lf 10134610055)) (lf 16174686353) (lf 123709622509769) (lf 3178765)) (node (node (lf 936828446616682632) (lf 136355683172466) (lf 936828446616682632) (lf 936828446616682632)) (lf 33539064504349) (lf 106390194929471084095537232) (lf 3342663)) (node (lf 972878684850667668) (lf 15638012041) (lf 58830516477995) (lf 3391859)) (node (lf 127005875298439) (lf 63227757748243) (lf 136905641320661) (lf 95667980976156))) (node (node (node (lf 109961364504713) (lf 16241279043) (lf 109961364504713) (lf 109961364504713)) (lf 133053390676114) (lf 9150593986187708924056) (lf 3178789)) (node (lf 14161207443) (lf 1540272) (lf 133606435250403) (lf 3473751)) (node (lf 837755303000948874) (lf 14027432139) (lf 132507057873101) (lf 3375485)) (node (lf 10994736874783047434250) (lf 7852466261) (lf 136904835801273) (lf 12214255651))) (node (node (node (lf 86321394720907) (lf 827482) (lf 86321394720907) (lf 86321394720907)) (lf 101717107957911) (lf 68725718605909) (lf 3457327)) (node (lf 47832447000599) (lf 1745101) (lf 128108608643271) (lf 3490145)) (node (lf 10403111055) (lf 6510223437) (lf 132506789224625) (lf 100065222246416)) (node (lf 1450125) (lf 47834326425623) (lf 68726792364093) (lf 117659421818926)))) (node (node (node (node (lf 1597587) (lf 133053121708086) (lf 1597587) (lf 1597587)) (lf 1450033) (lf 66526426882073) (lf 3260675)) (node (node (lf 783705509597364358) (lf 128658296356966) (lf 783705509597364358) (lf 783705509597364358)) (lf 33539064487979) (lf 1135030266232406172) (lf 3522875)) (node (lf 48929945346069) (lf 5973352521) (lf 108807751488355205353373736) (lf 3244397)) (node (lf 30239724216359) (lf 132506252353681) (lf 2007157) (lf 13087473688))) (node (node (node (lf 13355901063) (lf 14362894422) (lf 13355901063) (lf 13355901063)) (lf 63225610018867) (lf 119311441666201) (lf 3293461)) (node (lf 3422724115) (lf 1423205656064065564) (lf 123709890961617) (lf 3440975)) (node (lf 32437539397651) (lf 7181393995) (lf 1630361895557480490) (lf 3277173)) (node (lf 3288670247) (lf 102158438020455122562727954) (lf 138555110105300) (lf 13087506460))) (node (node (node (lf 5033287691) (lf 16912449603) (lf 5033287691) (lf 5033287691)) (lf 4094107701) (lf 51133398212635) (lf 3309861)) (node (lf 15944596496403) (lf 680003) (lf 827491) (lf 3359067)) (node (lf 85837127663781805736280084) (lf 14027432077) (lf 16175177933) (lf 3473789)) (node (lf 12550758539) (lf 16443416787) (lf 136904768684216) (lf 737315))) (node (node (node (lf 13758505101) (lf 16241279066) (lf 13758505101) (lf 13758505101)) (lf 100617260679318) (lf 68725987057749) (lf 3277107)) (node (lf 10256777027746147745798) (lf 6912811079) (lf 127558852821190) (lf 3260771)) (node (lf 1261710) (lf 7583965257) (lf 132506722107568) (lf 117657408552976)) (node (lf 1433647) (lf 12617996332616565440534) (lf 14020102025498287898684) (lf 126455514972206)))) (node (node (node (node (lf 2617368583) (lf 13087752250) (lf 2617368583) (lf 2617368583)) (lf 62125695639569) (lf 66526963769417) (lf 3350935)) (node (node (lf 82209907429036952849072140) (lf 138553901154406) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1414163272303001642) (lf 794719) (lf 3178821)) (node (lf 84628054252200188107210760) (lf 14564270279) (lf 136905372803273) (lf 3375473)) (node (lf 56628540203047) (lf 1080987069898621072) (lf 68727329415253) (lf 10201374744))) (node (node (node (lf 40133852209159) (lf 15033983072) (lf 40133852209159) (lf 40133852209159)) (lf 63225878470707) (lf 136903762026649) (lf 3424537)) (node (lf 3422773267) (lf 1548445) (lf 15101296848) (lf 3162451)) (node (lf 50031738724379) (lf 112163810721930) (lf 68727060930667) (lf 3375481)) (node (lf 7046832169) (lf 963886882651390098) (lf 13872528070710125199448) (lf 10469810204))) (node (node (node (lf 10403029131) (lf 14362124374) (lf 10403029131) (lf 10403029131)) (lf 1499191) (lf 12765570287955625000986) (lf 3309863)) (node (lf 86321931657363) (lf 1728707) (lf 1892455) (lf 3490139)) (node (lf 121506572230797) (lf 5436432455) (lf 62129722695729) (lf 3408255)) (node (lf 129205167055019) (lf 14564368533) (lf 1990891) (lf 16107044899))) (node (node (node (lf 1140973579) (lf 126458870415456) (lf 1140973579) (lf 1140973579)) (lf 31339772715033) (lf 68725718491165) (lf 3408183)) (node (lf 12282175639) (lf 6912794631) (lf 127008761233574) (lf 3424615)) (node (lf 53328528777241) (lf 7583965201) (lf 64329148424243) (lf 126453501706256)) (node (lf 11142049619144025096206) (lf 972895731106496662) (lf 139104127525053) (lf 136351119769646))))) (node (node (node (node (node (lf 286727) (lf 117659958689846) (lf 286727) (lf 286727)) (lf 97318524510351) (lf 53332287348821) (lf 8658067569)) (node (node (lf 3154239495) (lf 138553498501216) (lf 3154239495) (lf 3154239495)) (lf 11511025036863824265240) (lf 123709890863261) (lf 3211577)) (node (lf 118209782145171) (lf 127008023044231) (lf 66527500755017) (lf 3228009)) (node (lf 1297089471455625232) (lf 62128917192721) (lf 16443662547) (lf 138548129792016))) (node (node (node (lf 9597689991) (lf 126456320278586) (lf 9597689991) (lf 9597689991)) (lf 132503030849681) (lf 123709622509781) (lf 3383707)) (node (node (lf 114910844559503) (lf 133057014022256) (lf 114910844559503) (lf 114910844559503)) (lf 12550758555) (lf 53332555800657) (lf 3342661)) (node (lf 119309428007049) (lf 14027399305) (lf 59930565173323) (lf 3506545)) (node (lf 88859811120682653817520134) (lf 63227623530515) (lf 112434676543674628493180980) (lf 136349643374616))) (node (node (node (lf 110511187435657) (lf 15705071722) (lf 110511187435657) (lf 110511187435657)) (lf 133602945163411) (lf 9150593986187843240136) (lf 3522845)) (node (lf 12013707411) (lf 12617973936) (lf 106993846205060452603936802) (lf 3359063)) (node (lf 12550643867) (lf 6241787981) (lf 13429788191944845590604) (lf 3539321)) (node (lf 58827026554891) (lf 7852433491) (lf 136905641238745) (lf 136349911810076))) (node (node (node (lf 13624369291) (lf 136353804124246) (lf 13624369291) (lf 13624369291)) (lf 1396146674501828630) (lf 53332555817037) (lf 3359023)) (node (lf 47830433718291) (lf 1745091) (lf 1612345848116297766) (lf 3408225)) (node (lf 990895282651873428) (lf 1504253957957533710) (lf 13577380161132188794928) (lf 83572547584016)) (node (lf 1400973) (lf 1761367) (lf 68727329366109) (lf 102266258800686)))) (node (node (node (node (lf 1597575) (lf 126456051843126) (lf 1597575) (lf 1597575)) (lf 96768768688270) (lf 66526963769431) (lf 8657969249)) (node (node (lf 11745239183) (lf 16241279077) (lf 11745239183) (lf 11745239183)) (lf 16711622809) (lf 1135030266232471756) (lf 3440955)) (node (lf 118209782145159) (lf 5436416071) (lf 66527500509225) (lf 3506539)) (node (lf 811043) (lf 132506252353737) (lf 16309182643) (lf 100065759117336))) (node (node (node (lf 11208351879) (lf 136351925076026) (lf 11208351879) (lf 11208351879)) (lf 16174686353) (lf 136904298930391) (lf 3375377)) (node (node (lf 936845489248256140) (lf 138554706460786) (lf 936845489248256140) (lf 936845489248256140)) (lf 68723570860085) (lf 106390194929471084095537184) (lf 3424585)) (node (lf 972878684850667656) (lf 1663051) (lf 1630362445917470794) (lf 3424627)) (node (lf 100067236438150) (lf 63228026183699) (lf 139104933028053) (lf 100066027552796))) (node (node (node (lf 1138699) (lf 16241942642) (lf 1138699) (lf 1138699)) (lf 3825639475) (lf 52233044189267) (lf 3195173)) (node (lf 12013756563) (lf 1507504) (lf 128658297348290) (lf 3490135)) (node (lf 1286173) (lf 14832738507) (lf 16175177963) (lf 3391869)) (node (lf 12550791339) (lf 7852499029) (lf 136905574121688) (lf 12482723875))) (node (node (node (lf 9731940491) (lf 15435874394) (lf 9731940491) (lf 9731940491)) (lf 101717107859607) (lf 51133398294557) (lf 3506479)) (node (lf 47832446984211) (lf 116561924391106) (lf 128108608643239) (lf 3514795)) (node (lf 10335993998) (lf 7583965261) (lf 132506990739664) (lf 102264245534736)) (node (lf 1941681) (lf 12617996333166656897094) (lf 14020102025498824900700) (lf 11677679662)))) (node (node (node (node (lf 106662426919046) (lf 136351656640566) (lf 106662426919046) (lf 106662426919046)) (lf 26941189333009) (lf 66526963769429) (lf 3285391)) (node (node (lf 1187857) (lf 131956831289446) (lf 1187857) (lf 1187857)) (lf 33539064487963) (lf 1135028616360984732) (lf 3277117)) (node (lf 48930482233367) (lf 7047094345) (lf 136905372803303) (lf 3309933)) (node (lf 56628003282983) (lf 1008921229187940496) (lf 68727597867123) (lf 117657945423896))) (node (node (node (lf 13356032135) (lf 737347) (lf 13356032135) (lf 13356032135)) (lf 63225878454323) (lf 136903762043033) (lf 3162391)) (node (lf 1812127763) (lf 1548475) (lf 123709823844560) (lf 3457359)) (node (lf 50029725442067) (lf 6107521035) (lf 15772442795) (lf 3309941)) (node (lf 3825541159) (lf 133605092925651) (lf 2039929) (lf 117658213859356))) (node (node (node (lf 2885902347) (lf 16913031292) (lf 2885902347) (lf 2885902347)) (lf 7852204085) (lf 52232909905947) (lf 3326245)) (node (lf 29139004497941) (lf 811075) (lf 860261) (lf 3391835)) (node (lf 85837127663781805736280076) (lf 15906611405) (lf 16980484301) (lf 3539325)) (node (lf 15772115115) (lf 14295916693) (lf 2072819) (lf 15033172003))) (node (node (node (lf 13758603405) (lf 16643981402) (lf 13758603405) (lf 13758603405)) (lf 1515577) (lf 68725987057741) (lf 3309875)) (node (lf 10268893331) (lf 4899528711) (lf 127558852821158) (lf 3309923)) (node (lf 1228942) (lf 5436416017) (lf 1085497268139327664) (lf 9664413712)) (node (lf 26941189349415) (lf 119311441748119) (lf 16980549853) (lf 128654538260526)))) (node (node (node (node (lf 4764852231) (lf 117660227125306) (lf 4764852231) (lf 4764852231)) (lf 1450159) (lf 53332287234073) (lf 3449251)) (node (node (lf 82209907429036952849072136) (lf 131957099724906) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1414163272303001626) (lf 6376087639) (lf 3195205)) (node (lf 101715094462613) (lf 15638012103) (lf 131957033582792) (lf 3408241)) (node (lf 56628003266567) (lf 1728595) (lf 68727329415221) (lf 126454038577176))) (node (node (node (lf 22541666230281) (lf 1597541) (lf 22541666230281) (lf 22541666230281)) (lf 63225610002451) (lf 136904298930377) (lf 3490073)) (node (lf 5570256915) (lf 2072765) (lf 15101264080) (lf 3195219)) (node (lf 50031738707987) (lf 1679437) (lf 62129722712141) (lf 3408249)) (node (lf 7046897705) (lf 1089987672217763986) (lf 13872528070710125199416) (lf 126454307012636))) (node (node (node (lf 10403045515) (lf 126458199326806) (lf 10403045515) (lf 10403045515)) (lf 31339772796951) (lf 12765570287955624935450) (lf 3326247)) (node (lf 116558434312338) (lf 1859779) (lf 57731273482311) (lf 3539291)) (node (lf 121508719730843) (lf 5436432399) (lf 70926084186161) (lf 3441023)) (node (lf 129204361715851) (lf 16443482325) (lf 1990843) (lf 16241279011))) (node (node (node (lf 25839664226311) (lf 128657893703776) (lf 25839664226311) (lf 25839664226311)) (lf 66524279136297) (lf 105181121517887267174711324) (lf 3424567)) (node (lf 14429659287) (lf 56630687883271) (lf 1908841) (lf 3457383)) (node (lf 53328528777233) (lf 62128917192781) (lf 1666395641519816786) (lf 128652524994576)) (node (lf 1360113478899417126) (lf 118761685926038) (lf 1139544861982818492) (lf 138550143057966))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12214550582) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 97318524477583) (lf 66526426882133) (lf 8658067553)) (node (node (lf 9731956875) (lf 15435874405) (lf 9731956875) (lf 9731956875)) (lf 11511308765289616048152) (lf 139103322218653) (lf 3277113)) (node (lf 12282159239) (lf 963880284776317062) (lf 66527500754985) (lf 3309929)) (node (lf 319523) (lf 132506252353741) (lf 134706483716307) (lf 85772107743256))) (node (node (node (lf 10134560903) (lf 128655343566906) (lf 10134560903) (lf 10134560903)) (lf 1450129) (lf 136903762043093) (lf 3424519)) (node (node (lf 114910844559497) (lf 136355548954736) (lf 114910844559497) (lf 114910844559497)) (lf 846779546229620890) (lf 53332555735073) (lf 3211591)) (node (lf 828746454143238280) (lf 15638143177) (lf 59930565173291) (lf 3539313)) (node (lf 127005875364007) (lf 63228026216531) (lf 112434676557187076642734132) (lf 138548666662936))) (node (node (node (lf 109960827576454) (lf 16107044931) (lf 109960827576454) (lf 109960827576454)) (lf 102266796662930) (lf 8265118743802991411352) (lf 3178785)) (node (lf 10403111059) (lf 12617973936) (lf 106994141352965631956762658) (lf 3408215)) (node (lf 12550627475) (lf 7315529805) (lf 13429788193594314358860) (lf 3187075)) (node (lf 58827831861259) (lf 5704933397) (lf 136905641238713) (lf 138548935098396))) (node (node (node (lf 15944059559947) (lf 138552827412566) (lf 15944059559947) (lf 15944059559947)) (lf 1396146674501730326) (lf 68725987057755) (lf 3408175)) (node (lf 30238247673863) (lf 1679561) (lf 1612345848116068390) (lf 3440993)) (node (lf 990895282651873420) (lf 1504253957554880526) (lf 13577380161131920359472) (lf 85771570872336)) (node (lf 1941675) (lf 48934106587207) (lf 68727329366077) (lf 11677491246)))) (node (node (node (node (lf 1204363) (lf 128655075131446) (lf 1204363) (lf 1204363)) (lf 96768768655502) (lf 53332287348761) (lf 3162371)) (node (node (lf 11745222795) (lf 16643981413) (lf 11745222795) (lf 11745222795)) (lf 136351858475160) (lf 1008927826794610844) (lf 3473723)) (node (lf 7896026202252887867526) (lf 5973286983) (lf 108807456308923179341512744) (lf 3539307)) (node (lf 1315106070263562274) (lf 123709085524113) (lf 133605898215603) (lf 102264782405656))) (node (node (node (lf 13355835527) (lf 138550948364346) (lf 13355835527) (lf 13355835527)) (lf 1466419) (lf 123709622509721) (lf 3522833)) (node (node (lf 936845489248239752) (lf 138555109113976) (lf 936845489248239752) (lf 936845489248239752)) (lf 68723570860061) (lf 106390194929471084095471648) (lf 3359055)) (node (lf 972878684850651272) (lf 6107537483) (lf 1630362445917470762) (lf 3506547)) (node (lf 126455515504774) (lf 102157552558725185994768402) (lf 136355885498580) (lf 102265050841116))) (node (node (node (lf 1812062219) (lf 16643981379) (lf 1812062219) (lf 1812062219)) (lf 4094074931) (lf 52233044189211) (lf 3227941)) (node (lf 14161240211) (lf 581699) (lf 133056343859394) (lf 3539287)) (node (lf 33537319477275) (lf 14832771277) (lf 139104396091597) (lf 3416479)) (node (lf 11745452171) (lf 14564368595) (lf 136905574121656) (lf 1597475))) (node (node (node (lf 112710479093899) (lf 15704342618) (lf 112710479093899) (lf 112710479093899)) (lf 101167352135830) (lf 68725718605901) (lf 3522863)) (node (lf 47832446984199) (lf 1630279) (lf 128108608413863) (lf 3539297)) (node (lf 10335993998) (lf 5436448785) (lf 132506990739632) (lf 9664225296)) (node (lf 1548429) (lf 12617996333166656897046) (lf 14020102025498824900668) (lf 123156980039726)))) (node (node (node (node (lf 1105927) (lf 138550679928886) (lf 1105927) (lf 1105927)) (lf 62125695688745) (lf 53332287332377) (lf 3293443)) (node (node (lf 44532435656719) (lf 133056342933606) (lf 44532435656719) (lf 44532435656719)) (lf 33539064422427) (lf 6510338139) (lf 3350935)) (node (lf 48932092911641) (lf 99135754527527676485877768) (lf 132506789404873) (lf 3342701)) (node (lf 56628540153895) (lf 1080978823225868432) (lf 66528306159701) (lf 10201284632))) (node (node (node (lf 7305658333200028598407) (lf 1597530) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 63225475784723) (lf 136904298930389) (lf 3277079)) (node (lf 3422740499) (lf 12685107357) (lf 123709823844560) (lf 3490127)) (node (lf 32437539397643) (lf 7181262859) (lf 1062978719843958954) (lf 3342709)) (node (lf 7046766631) (lf 118211795902611) (lf 66528306077785) (lf 10469720092))) (node (node (node (lf 5033385995) (lf 14362034262) (lf 5033385995) (lf 5033385995)) (lf 7852236853) (lf 50033349713947) (lf 3162407)) (node (lf 46731190542357) (lf 1630403) (lf 893029) (lf 3440987)) (node (lf 103914386186389) (lf 14832738445) (lf 1974385) (lf 3359103)) (node (lf 15771984011) (lf 14832836821) (lf 2072811) (lf 15435874339))) (node (node (node (lf 1171471) (lf 16912449626) (lf 1171471) (lf 1171471)) (lf 31339772813337) (lf 68725987057693) (lf 3506485)) (node (lf 118207768879251) (lf 6912925767) (lf 1044962122311188646) (lf 3342691)) (node (lf 10335993998) (lf 7584096337) (lf 1990771) (lf 123154966773776)) (node (lf 26941189316623) (lf 119311441649815) (lf 16980484317) (lf 131953073193006)))) (node (node (node (node (lf 2617434119) (lf 12482986042) (lf 2617434119) (lf 2617434119)) (lf 16174686383) (lf 66526963769369) (lf 3482023)) (node (node (lf 97316511015053) (lf 133056611369066) (lf 97316511015053) (lf 97316511015053)) (lf 1414163272302936090) (lf 778331) (lf 3227973)) (node (lf 101715094462601) (lf 13490512009) (lf 136355080093896) (lf 3441009)) (node (lf 56628540137479) (lf 50033618231379) (lf 68727597867093) (lf 128653061865496))) (node (node (node (lf 40133852274697) (lf 15435874371) (lf 40133852274697) (lf 40133852274697)) (lf 63225878437907) (lf 123709622395033) (lf 3522841)) (node (lf 5570453523) (lf 16980091037) (lf 123709823844560) (lf 3277139)) (node (lf 50031738707979) (lf 5436448843) (lf 68726792478797) (lf 3424633)) (node (lf 1400875) (lf 1744981) (lf 13872528070710125068344) (lf 128653330300956))) (node (node (node (lf 11476787339) (lf 128657222615126) (lf 11476787339) (lf 11476787339)) (lf 31339772698647) (lf 12765570287405265141786) (lf 3162411)) (node (lf 116558702747794) (lf 11953940565911115726914) (lf 57731273482279) (lf 3244381)) (node (lf 121508719730837) (lf 5436399631) (lf 62129454063665) (lf 3473791)) (node (lf 1053944579064422538) (lf 14832803989) (lf 1925307) (lf 16643981347))) (node (node (node (lf 1140973575) (lf 131956428636256) (lf 1140973575) (lf 1140973575)) (lf 66524279136281) (lf 139103322218709) (lf 3473719)) (node (lf 118207768879239) (lf 98531217821732469624815622) (lf 66528037642343) (lf 3506535)) (node (lf 53328528744465) (lf 62127843418129) (lf 1666395641519816754) (lf 131951059927056)) (node (lf 1360113478899417102) (lf 118761685827734) (lf 1056863) (lf 102266795671606))))) (node (node (node (node (node (lf 1138823) (lf 123157516910646) (lf 1138823) (lf 1138823)) (lf 96218744414351) (lf 48934106603545) (lf 8658034801)) (node (node (lf 96216999387275) (lf 15704342629) (lf 96216999387275) (lf 96216999387275)) (lf 12416639129) (lf 139103053717661) (lf 3359035)) (node (lf 14429642887) (lf 1035937878814244998) (lf 66528037642313) (lf 3391851)) (node (lf 352291) (lf 123709085556881) (lf 16309313747) (lf 10200834072))) (node (node (node (lf 13355786375) (lf 131953878499386) (lf 13355786375) (lf 13355786375)) (lf 1974449) (lf 119311441764505) (lf 3522823)) (node (node (lf 792713258540826760) (lf 138554572243056) (lf 792713258540826760) (lf 792713258540826760)) (lf 1548349) (lf 53332287299617) (lf 3293511)) (node (lf 972861642219094152) (lf 14564270217) (lf 59930564976683) (lf 3359091)) (node (lf 127005338427527) (lf 50033618214931) (lf 139104933028083) (lf 10469269532))) (node (node (node (lf 109961364447366) (lf 16107724912) (lf 109961364447366) (lf 109961364447366)) (lf 133053122240658) (lf 9150562459341049888920) (lf 3244321)) (node (lf 12013723795) (lf 1540280) (lf 106994141370980030466244642) (lf 3424599)) (node (lf 12550627467) (lf 7315628109) (lf 139104396091627) (lf 3219847)) (node (lf 10994520702000933650442) (lf 6241853525) (lf 136905641107641) (lf 11677319203))) (node (node (node (lf 1207006482650996746) (lf 15033172058) (lf 1207006482650996746) (lf 1207006482650996746)) (lf 1396146124410372118) (lf 53332555816989) (lf 3440943)) (node (lf 47830433718279) (lf 1745097) (lf 1612345298024710182) (lf 3473761)) (node (lf 990895282651824268) (lf 1712209) (lf 132507057856721) (lf 95667175669776)) (node (lf 1548465) (lf 48934106488855) (lf 68727329235005) (lf 13087653934)))) (node (node (node (node (lf 1597579) (lf 131953610063926) (lf 1597579) (lf 1597579)) (lf 96218677297294) (lf 66526426882121) (lf 3187075)) (node (node (lf 11745222791) (lf 16912449637) (lf 11745222791) (lf 11745222791)) (lf 1531963) (lf 1135030266232471708) (lf 3506491)) (node (lf 1253401) (lf 7047028807) (lf 108807751456828358694338600) (lf 3178861)) (node (lf 1368103) (lf 132505178546321) (lf 1099011914909499570) (lf 10201096216))) (node (node (node (lf 11208417415) (lf 14362001475) (lf 11208417415) (lf 11208417415)) (lf 32439284441139) (lf 136903762043081) (lf 3178773)) (node (lf 1204243) (lf 68723570810909) (lf 106390194929471083827036192) (lf 3408207)) (node (lf 1269787) (lf 7181279307) (lf 1630362445917274154) (lf 3178869)) (node (lf 126456052375686) (lf 102158438002440724053245970) (lf 138554908754132) (lf 10469531676))) (node (node (node (lf 2885804043) (lf 16644595832) (lf 2885804043) (lf 2885804043)) (lf 7852171315) (lf 51133398278171) (lf 3260709)) (node (lf 14161436819) (lf 614467) (lf 133056612294850) (lf 3178841)) (node (lf 33537051025421) (lf 15906513101) (lf 16980517101) (lf 3441021)) (node (lf 15772016811) (lf 14832804051) (lf 136905573990584) (lf 14362001443))) (node (node (node (lf 10537279629) (lf 16107044954) (lf 10537279629) (lf 10537279629)) (lf 101167352037526) (lf 68725718605853) (lf 3162419)) (node (lf 10256632912558071889926) (lf 5839069255) (lf 127008828350631) (lf 3162467)) (node (lf 1261718) (lf 6510223433) (lf 132506990543024) (lf 13087408144)) (node (lf 1941693) (lf 12617996333166656798742) (lf 14020102025498824769596) (lf 11677769774)))) (node (node (node (node (lf 1543626759) (lf 12482797626) (lf 1543626759) (lf 1543626759)) (lf 62125695688721) (lf 66526426865689) (lf 3326211)) (node (node (lf 44533509529617) (lf 136354877866086) (lf 44533509529617) (lf 44533509529617)) (lf 32439015923739) (lf 6510338135) (lf 3547567)) (node (lf 84628054252200188107210772) (lf 14027399367) (lf 136904835915977) (lf 3285391)) (node (lf 30239724199943) (lf 1080987069898653840) (lf 66528306159669) (lf 123155503644696))) (node (node (node (lf 13745036271623) (lf 15033172035) (lf 13745036271623) (lf 13745036271623)) (lf 32439284424723) (lf 123709622493337) (lf 3375385)) (node (lf 5570224147) (lf 16980091067) (lf 15101296856) (lf 3539279)) (node (lf 50029725442059) (lf 58829979607051) (lf 1941613) (lf 3252619)) (node (lf 3825606697) (lf 133605092909203) (lf 66528306077753) (lf 123155772080156))) (node (node (node (lf 9597722763) (lf 123159664394326) (lf 9597722763) (lf 9597722763)) (lf 93091568025198314593337364) (lf 12765570287955625001034) (lf 3211559)) (node (lf 10182981059645553156114) (lf 1663171) (lf 958565) (lf 3473755)) (node (lf 121506572230805) (lf 8707854109071898132620) (lf 62129722695761) (lf 3383707)) (node (lf 102816082649227) (lf 16443449557) (lf 2072763) (lf 15704342563))) (node (node (node (lf 25839664226315) (lf 15033213024) (lf 25839664226315) (lf 25839664226315)) (lf 66524279136309) (lf 68725718556701) (lf 3359031)) (node (lf 10268893319) (lf 5839052807) (lf 127558852591782) (lf 3359079)) (node (lf 18143888220177) (lf 6510223377) (lf 64329148555347) (lf 9664503824)) (node (lf 25841409253391) (lf 118761685926086) (lf 16980484285) (lf 133052584837166)))) (node (node (node (node (lf 4764917767) (lf 123157785346106) (lf 4764917767) (lf 4764917767)) (lf 11879702673) (lf 66526426767385) (lf 3514795)) (node (node (lf 97316511015049) (lf 136355146301546) (lf 97316511015049) (lf 97316511015049)) (lf 1414162721943142426) (lf 778327) (lf 3260741)) (node (lf 119309428007063) (lf 14564335817) (lf 136355549880520) (lf 3457393)) (node (lf 88858040197222780681601030) (lf 63227757764691) (lf 68727597867061) (lf 131951596797976))) (node (node (node (lf 40134926016521) (lf 15436636262) (lf 40134926016521) (lf 40134926016521)) (lf 92487031301390908245950482) (lf 136904298930329) (lf 3375389)) (node (lf 10134659219) (lf 16980091037) (lf 1859683) (lf 3293523)) (node (lf 10537361555) (lf 6241755211) (lf 68727060930637) (lf 3449251)) (node (lf 32438747488267) (lf 5973385299) (lf 13872496542763149099064) (lf 131951865233436))) (node (node (node (lf 13624270987) (lf 131955757547606) (lf 13624270987) (lf 13624270987)) (lf 30239992635415) (lf 1810525) (lf 3244331)) (node (lf 1237015) (lf 1646787) (lf 57731273252903) (lf 3318163)) (node (lf 846763051944411276) (lf 1504253957957566534) (lf 13577380161132188991568) (lf 3506559)) (node (lf 1450155) (lf 16443416725) (lf 138554707361978) (lf 16912449571))) (node (node (node (lf 3154255887) (lf 133055940280416) (lf 3154255887) (lf 3154255887)) (lf 66524279119897) (lf 123709890928797) (lf 3506487)) (node (lf 12282159251) (lf 127008023060679) (lf 62129454243913) (lf 3539303)) (node (lf 1297054836503805968) (lf 62128917192777) (lf 1666395641519685682) (lf 133050571571216)) (node (lf 1360113478899384334) (lf 118211594469526) (lf 25636634718) (lf 12214362166))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22be3ba82170fd9 0x22c61ba849906bd 0x22ce16682d309c1 0x22d60c2818b09c5) (w 0x1bda45bc31f05d5 0x1cfc33346f78eae 0x21e427e88809173 0x22f620e879a9177)) (q (w 0x229443e841d0f3d 0x225c45e8878917f 0x230639f873c917b 0x1c7639e873f0e39) (w 0xbaa461c4c909e1 0x1d5c33148c58862 0x231e39f86e48cc7 0x16e239ec4af0e7a))) (q (q (w 0x1d542ff48c989fa 0x1d5c39c48cb8c46 0x233e3ab86e0919b 0x1b84468c7570ea9) (w 0x235625788d38bfe 0x1de2343c7570d0d 0x1bea46bc8930706 0x236e27388d98c3a)) (q (w 0x17fc468c8d10e71 0x237e466867691bb 0x1c62470c349116d 0x23963aa88e38eae) (w 0x1c42473c5ff0aca 0xb742a1869d0e6e 0x23a60cc81fa8a87 0x1efa331c6630e31)))) (q (q (q (w 0x17fa475c86f08ce 0x18843b048ed8ebe 0x5f425748ef8bfe 0x3f41fe48f18706) (w 0x23ce0e081fc81fb 0x1924337c7450cdd 0x147247ac18d047e 0x17b247bc31b09da)) (q (w 0x23e6300859f0556 0x23ee10a85090ac1 0x23f618b831f07f9 0x13f42e0871d0ac1) (w 0x15b247fc6010a72 0x10fc09649018a26 0x241621e84ba9207 0x241e3a5874d0dc5))) (q (q (w 0x5ba484c0fb02e5 0x24363f4890b81f6 0x5bc07c80fb1005 0x24464188012921f) (w 0x214c3fd808d0025 0x245631187489227 0x1aca374c6eb0dd1 0xe2c25d49178e42)) (q (w 0x1ad637586b49233 0x186c33d466b8cd6 0x1b463ab86d09237 0x187c347491d8dc2) (w 0x24863a68688923f 0x4a48fc91f0db1 0x1b443a44923906a 0x249e4298012924b))))) (q (q (q (q (w 0x4a494c8390025 0x4fc0a0892b9032 0x24be0f382ca925b 0x18643514931858e) (w 0x24d632982dd1267 0x1a023adc75b0bfd 0x11f417548ef91de 0x7ac16449378902)) (q (w 0x231621388c49273 0x215249dc1a50411 0x19a249ec49d093e 0x9cc132493f8c3a) (w 0x250e3ab86769283 0x1b1a30fc61f0cfd 0x1d5c36149458e7e 0x16f41f787390d87))) (q (q (w 0x25264008012928f 0x17fc33487210eb9 0x4924a5c1ff0cd3 0x19b24a6c28701f2) (w 0x1b340ff866d8c42 0x253e4a286b08d9b 0xaec4a8c21b0591 0x200c205881292a7)) (q (w 0x1b0c3704955900e 0x25663a6874a92af 0x1ff24adc21b0ff5 0x184c338495d8566) (w 0xb72309c64f0482 0xaec16446718d32 0x63430c865292bf 0x194e04681708c33)))) (q (q (q (w 0x5144b0c0f302dd 0x51c0a2892292c7 0x51c046817492cb 0xb5416c83fe92cf) (w 0x25ae490867892d3 0x25be133896d8536 0x1ab248ac9150d59 0x25ce37089718eae)) (q (w 0xe2c49b497586c6 0x25e63a686d292ef 0x25f622c897b8d8a 0x203a481c28b1205) (w 0x25de400881512ee 0x12e24bfc5a70b95 0x144c42d4981870a 0x1804440498390be))) (q (q (w 0x182c44049858c0a 0x254c3f649878c0e 0x22e433d49899106 0xb224c5c1ff1173) (w 0x263e15d898d844e 0x26463d286030f3d 0x3724c9c2871261 0x2fc0aec3dd02ba)) (q (w 0x4b409584b7132b 0x3040aa80dc932f 0x25344cb816f07b2 0x265e14382c701f2) (w 0x22544ccc3a510d5 0xb5416d84f89337 0x267e27e84e4933b 0x4a4d0c7e70025)))))) (q (q (q (q (q (w 0x55c06e49a392d2 0x21ea06ec0c107ba 0xed41fd49a58982 0x1472213c427134f) (w 0x26a62b7856d0642 0x22923afc6eb0ebd 0x261e4c3887d0c12 0x26ae18f83250ae1)) (q (w 0x1fe238fc61d0e3d 0x219a4d6c7e90816 0x26be3db888308de 0x1c762af871d0b81) (w 0x26c615681c10539 0x1a2c395c73f0e55 0x26d624e88669367 0x21aa393c7570e4d))) (q (q (w 0x19e23abc8050332 0x26e639489b78e9a 0x4a4ddc7390b81 0x217a4dec1070202) (w 0x1c724dfc3670ade 0x1c762fe853909fa 0x16ec2f589590e75 0x270e45c82609383)) (q (w 0x18324e2c8b90401 0x1432489c78e8a 0x70e0e189c9831a 0x16f24e5c4fb0b75) (w 0x10742de49cd8b2a 0x1ca63a68728939f 0x27462be89b904c5 0x99a4e9c1c10401)))) (q (q (q (w 0x1124dcc57d1372 0x183400249d5864e 0x256438d460d8c1e 0x275e2c9857e8c1f) (w 0x276613288df0b81 0x276e344874d0cc9 0x277641581c10ff1 0x9924dac4991369)) (q (w 0x8e414f49df8332 0x1886310869093c3 0x5d2348c27d139d 0x66427349cf81be) (w 0x2796343874893c7 0x1ab24f3c61d0cf9 0x25ac13048e391c6 0x27ae13e879293d3))) (q (q (w 0x5ba4f6c2390b01 0xf5c2d649ef8192 0x25ae4b5829893e3 0x1a344f9c7210e11) (w 0x7840f3820a93eb 0x279e4f386fa93ef 0x14ba4fcc2390535 0x1d3438349fb8382)) (q (w 0xa744fa852c8e0f 0x27f6310829893eb 0x15aa331c66303f9 0x1d1435c49ff8a6e) (w 0x1702500c6990d73 0x2b2501c57109f6 0x63c1324a05864e 0x282629c85f0940f))))) (q (q (q (q (w 0x1be2505c5390ac5 0xcc1ff46f98e7e 0xf541754a0d805e 0xd3447e83fb141f) (w 0x1ab646686ac9423 0x7ec27185250ac1 0x284e28e856a919b 0xbaa50ac3d705d5)) (q (w 0x7ea50bc4230852 0xbaa45cc2651172 0x26dc3694a198876 0x26de11682708da7) (w 0x172a50dc3cf05d5 0x3340b74a1d8b5e 0x288620885bc943f 0x288e344874d0d5d))) (q (q (w 0x279e27289e704c9 0x2332512c4fb0ba1 0x187438c86670df6 0x19ec33e86230c36) (w 0x9f427e82650cee 0x172a30dc1990bfa 0x85c30d461d8a36 0x188e0ed820e8c37)) (q (w 0x158233bc9f30a5d 0x24fc0fe467b89ba 0x7bc49c46fb8d1a 0x289e0d68270919b) (w 0x248a514c7910025 0x11c0544a2b893a 0x271c34c4a2d810a 0xdc4e3c2dd000a)))) (q (q (q (w 0x46406a80d1007a 0x2722517c177022e 0x21ca518c22f046e 0xad42494a33893a) (w 0xf3c25b4a35856e 0x28aa51cc3fb146f 0xa341634a3b819a 0x28fe1c582ea947b)) (q (w 0x59a520c08502e1 0x12744024a438572 0x291e24e8794948b 0x292625d834d096d) (w 0x292e17282e9088e 0x29360b880c502e5 0xb1a49ac9350319 0xc7c25b4a4f83ce))) (q (q (w 0x127c3f44a518972 0x295619084ba94a7 0x295e42a81390f65 0xc1252cc46f0be1) (w 0xba42484a5b8632 0x231407e448f891e 0x1246309818c81fb 0x12e2309c4ef0999)) (q (w 0x23442de4a5d870e 0x297e2c988d18bfe 0x1d62530c8d30955 0x17fc22b8a6392f2) (w 0x1254302846514cb 0xec140811894cf 0x1164369826294d3 0x271a369c3a50472))))))) (q (q (q (q (q (q (w 0x13da535c32d0666 0xfea536c321062e 0xa5c2c04a6f8856 0x14e42954a718a62) (w 0x9c18e804694e7 0xc762898570804f 0x255e1f78957095d 0x29d61d3839d138d)) (q (w 0x29de21e843705d5 0x28fa50cc4351431 0x7ac2b54a3f870a 0x1c8436b4a798ae2) (w 0xcc429884570e12 0xbac1a785348e13 0x1702470c31f11c2 0x1cf627e841d0e7a))) (q (q (w 0x2b40558023008d 0x29f6232845a94f7 0x1b642bd86eb0e59 0x13fc1bf855e8e5b) (w 0x2a061ba84ac94ff 0x5aa477c8ef04c5 0x187c3654a83810a 0x17fa542c2630c3f)) (q (w 0x1acc390875d8eba 0x12aa390c3650d67 0x157a363c6c7118e 0xdbc25748c786ea) (w 0x17fc3af86ca950f 0x2a263ac85fe8ebf 0x2982545c47514c1 0x1d343ac4a8d88ca)))) (q (q (q (w 0x1d662ff874b8e96 0x1a8c16e4a8f8bd6 0x2a463a485ec8d47 0x12a2549c11d014d) (w 0x1b2a3aac755119e 0x1d2c2f846cb8dd6 0xd9c1af474b8bfe 0xa7c3108760919f)) (q (w 0xc1c1fb4a958bfe 0x1a0634b8680952f 0x2a66074827d11dd 0x1d2a54dc2ad0f51) (w 0xc41fd4a9d855a 0xab414d4a9f87ee 0x2a8e13982ca9543 0x2a5a552c68104cd))) (q (q (w 0x10ac30e4a97953e 0x2aa621584b2954f 0x1ea2555c8dd1191 0xbd41f54aad82c6) (w 0x239647285fe955f 0xb7437787450d31 0x2ac627e84e08d33 0x17aa34ec69d05b9)) (q (w 0xc12559c55f0c1e 0x2ad627884f30066 0x147c2784ab789f6 0x1a243a68a889573) (w 0x172a3a6c29d0d13 0x1f9c4de4abb8a26 0x2afe2158a96957b 0x180c560c5d30ff5))))) (q (q (q (q (w 0x2b161b384b89587 0xb72563c3670979 0x24cc32d46a18d42 0x6d4288465b85ba) (w 0x17fa288c4e109ce 0x280416e47558eaa 0x1b6637586d89267 0x28063f88aab0fe9)) (q (w 0xa6a564c423152d 0x234c25646898d12 0x2b2e15382c491a7 0x298e2ff8a6308b1) (w 0x2b3625c83d50975 0x22c2567c2f506bd 0x144c2b54ad185ea 0x2b56097816e95a7))) (q (q (w 0x2b5e0b7805b02e5 0xd8a56cc2890fc1 0xa242e74adb85da 0x133616d84cc95bb) (w 0xee2309c2d50c25 0xb5418243b985b2 0xeee16c83ba860b 0xc1a19cc2d70671)) (q (w 0xb5452d430785aa 0x7260c381c894b7 0x1432464c6071191 0x135c2d1450d89a6) (w 0xbf616682fc8b47 0x1692287c4d30a1d 0x135c2d045a589ae 0x9060c482408b43)))) (q (q (q (w 0x67a11fc189047d 0x13542a2419f830a 0x150626a85408a8b 0xeb21d8c2d10761) (w 0xb441d743ad85a2 0x71e0c381c6875f 0x6820d1c1850345 0x62c26241a1830a)) (q (w 0x130e0c584c2898b 0x2572263c18b098d 0x3d4213495d850e 0x109e304869081eb) (w 0x29f2311c08d0c45 0x182c4784691892a 0x23ee30388fa91e3 0x284247ac18911e9))) (q (q (w 0x11fc25b4a1192d2 0x70e0c381c294fb 0x29aa4abc49712ad 0x12545464a6b859e) (w 0x29d61688a7495bf 0x1239ec6090e79 0x185c00246158c2a 0x1630880048c2f)) (q (w 0x82308c6250041 0x19240c640218c4e 0x189e325818c8c4b 0x632324c64d0319) (w 0x19440c6464b8c9e 0x95e33a8256831b 0xb72326c69b05b9 0x1aac18a42dd8d3e)))))) (q (q (q (q (q (w 0x17fe3b085fe862b 0x184231cc73f0c71 0x1cfc18a46118e7e 0x18ee375863a862b) (w 0x18b2320c6eb0c81 0x1a5c31e462d8d2e 0x190e34b86428c7b 0x1bba010c6970041)) (q (w 0x1d14319464f8e8a 0x19463a286548c67 0x1aea32ac7450cb9 0x1d1c313465d8e8e) (w 0x19363a3864c8c4f 0x192233ac7370e05 0x1cdc34e46498e6e 0x1a6e38b86f08d2f))) (q (q (w 0x192a002c7170009 0x1c5c16e464b8e2e 0x18c636f863085bb 0x1afa34ec6df0d4d) (w 0x1b7c30a469f8dbe 0x1a8636f86a08c2b 0x185a330c6950cc1 0xb4c26246178d2a)) (q (w 0x130e16984c2898b 0x1312263c2d3098d 0x134426144c589a2 0x131e26884c68987) (w 0x4a34ac2db0995 0x1f3400946a785b6 0x1aee41d80128d57 0x4a35fc83f0025)))) (q (q (q (w 0x211c00946df9096 0x1bbe3d880128dd7 0x4a378c84f0025 0x1dbc00947039086) (w 0x1cde3028ade8e2f 0x1a82369c49b0da5 0x131a39fc40f080a 0xcc456747458de6)) (q (w 0x157c29c8ac08e8f 0x1d862ec87f309fa 0x116c567c9790d5d 0x1fcc1b383310e8e) (w 0x1ea409c84bb0bb2 0x2b7e22f83d508fe 0x141628185051269 0x1d1a570cac50ec1))) (q (q (w 0x14742b84ae386ce 0x2b8c572ca1303d6 0x245c38f8ae10fea 0xbac3fc8adf0eba) (w 0x17643f987eb0fce 0x1fc43f48a530fc6 0x2a8609c8aa095bf 0x2b8c259847f0f52)) (q (w 0x1d7454489171242 0x1fa45298adf086a 0x1fac3f382eb0fe2 0x1fec11685d90fe6) (w 0x9a41224adf8fc6 0xbac5648ade95c3 0x132c2ed85d30b1e 0x98a56fc5d90fce))))) (q (q (q (q (w 0x3a409c82ad12da 0xfec23f87e90f52 0x1e2406180c707c2 0xa2c13987e1048a) (w 0x1fe421a85cf0512 0x1fec3f18adf0c02 0x163c2e985db045a 0x1fac3f382eb0996)) (q (w 0xf6c25b40c38bb2 0xbac06183d707c3 0xf3451b40c38fce 0x30e3f382eb0186) (w 0xd9c1c287610fe9 0x1ea424184b90ec3 0x2a2438f89211542 0x1f8c116849d0eba))) (q (q (w 0x163c2e985db0ff6 0x1fac06187e70996 0x12e24b6c7f10bb2 0x12743f54a3788be) (w 0x2b9e198845c95bf 0x120c22c81390f51 0x1d8425c8ae988be 0x1d74476871f0db2)) (q (w 0x1f8c24e839b0ff2 0x1fc43fc896d0bb6 0x12e23b0c7eb0186 0x1ea4241896d95c6) (w 0x2a2448b89211542 0x10ac3f48a530eba 0x8b43fd87e31492 0x1fc42c785d30bb6)))) (q (q (q (w 0x1fac06187e70996 0x132e3b085d90fe6 0x2992571c9791511 0x12cc22f8a658662) (w 0x18741cd849d070a 0x2bae2ec87f30186 0xfb40748a270fc1 0x32406788ed0d96)) (q (w 0x294c1dc87890012 0x1004215843f0fd2 0x1d84265839b15d6 0x33e3f580c305d2) (w 0x15ba265c3530add 0x2bae1a98761844e 0x1fd41c284b9070a 0x2bb62e987fb0c06))) (q (q (w 0x33a577ca490185 0x2802067c0c315da 0x16c2500c385093a 0x33c06182e90ba6) (w 0x120c54d85ee95db 0x1d2448b896d08be 0x1fa452988cb0eba 0x176c3f18aef0856)) (q (w 0x1fc457685a70ff6 0x17643f987eb0186 0x158a2d3c0cf0b22 0xa54297496d91ca) (w 0x1fd424089809537 0x1fe430086070ff6 0x171c49849818186 0x30e06189811492)))))))) (q (q (q (q (q (q (q (w 0x169a4c0c6150ce5 0x1fd2061c0cf0186 0x5c2067c3851586 0x2bb603a85a7825e) (w 0x245c36c836108b6 0x2bbe198875d11da 0x1fd453989f30eb9 0xd9c25d4af18fe6)) (q (w 0x2bd6571845a95e7 0x11fc3d48af78272 0x2be619887e308be 0x4e42f8892508b5) (w 0x5ca57dc2ad08de 0xbb455c4afd8062 0x1ad425f835f15ff 0x2864580c8ed15e2))) (q (q (w 0x2bec3d48ac514fa 0xcc43f187f50a72 0x174c3fd87eb15f2 0x30c3f382eb0bb6) (w 0x2aea53ec5d90fe6 0xbbc4e34b038b52 0x15c0b04b0585ee 0xb22583c14102e2)) (q (w 0x11b453a4b098572 0x5c4097845b08ba 0xbdc177807500f2 0xe441af83610ece) (w 0x1f1c3f784b906ce 0x23b44bc86b51617 0x12dc21187e91512 0x1fcc1988af914fa)))) (q (q (q (w 0x1fec3f382eb0bb2 0x12743f585db0ba6 0x23942af4a7d8fd6 0x2ade25f8ab691cb) (w 0x36a57cc0c90771 0x2c360b78161017e 0xd82587c6170de9 0x120c52e46b38d66)) (q (w 0x13ec0c784f69623 0x29d258ac2ed1627 0x4bc4e74b1785de 0x29d422e83ed1633) (w 0x1d400d807905de 0x1ad4365836106be 0x2a24476833112f2 0x1fbc1b383870ece))) (q (q (w 0x10043f9833b0f8e 0x2c7608483fc9637 0x5ca58fc0090291 0xcc43f94b2180ea) (w 0x14e43a54b238bb2 0x2bd23a5c7f30fea 0x1ea409c845f1646 0x29f42ed87e30906)) (q (w 0xe141988b0095eb 0x1fcc53e80c306ce 0x12e42e987fb0bb2 0xa244984af595ea) (w 0x10ac58d87e89603 0x176453e8af51492 0x2c8e2898a789637 0x1fd429c833115f5))))) (q (q (q (q (w 0x12e424187a91646 0x2bd458d87fb0fe6 0x17642e985db0fc6 0x2b2a53eca7d0186) (w 0x14e44b64acb84e6 0x29f653e87ea92db 0x29f257ac30307fd 0x10d45814a7d95be)) (q (w 0x18043fa87f91637 0x1f9c1758ac10c06 0x1fe2592c0c314fa 0x1fec3fa86011646) (w 0x30c3f389371586 0x12e453e8b25019e 0x30e53e8b25019e 0x844067c2a70591))) (q (q (w 0x1f417c836294fb 0x2c9e1d58a6a9587 0x1162594c2ed06bd 0x24541af4b2b924a) (w 0x245629c83310bd6 0xb1a596c7590bdd 0x1b643914b2f84e6 0x1c8e198855f08ae)) (q (w 0x138422b86d90df9 0x1fcc260833105ea 0x2cc61088aa28dfb 0x1c7c46085650b76) (w 0xab42f787510e9e 0x14e43f985dd0fc6 0x164c3f884fd1566 0x2bfc48a474f8fea)))) (q (q (q (w 0x164c3f387f3099e 0x1d463fa87f70ff2 0xab409c8b2b0bdd 0x1f8c1568b2c922b) (w 0x1d3c3a885dd15ff 0x1fe42c9845f06ce 0x2b7c25d80c30fee 0x1fac23f87a907aa)) (q (w 0x1f9c175847d0ff6 0x117c1b38aee8e9f 0x15ec29185ea8ea3 0x1b44393895908ae) (w 0x148e2c987390e76 0x17743f987510975 0x1fa41d289150fc6 0x11fc3d483d508be))) (q (q (w 0x1fdc3fc85930fd6 0xbac23e87fb0186 0x164c57f47518fce 0x1d4108809895df) (w 0x53c15381710592 0x116c2f7812f029a 0x1abc316897912b2 0xe443b3835f0d6e)) (q (w 0x12ec198845f06ce 0xbb457785dd0fe6 0xf5422f875107ee 0x1fac23f87a9079e) (w 0x30c3fb87f90b26 0x1f9c175847d0ff6 0x298a04ccadf0e9e 0x1d3e3f1814f8272)))))) (q (q (q (q (q (w 0xd9c3914751874a 0x1fcc25d853908be 0x117c3fa87510bba 0x1c8e1d287a90ff6) (w 0x1fc43a785dd0df9 0x1fa41d287231576 0x11fc3d4847d08be 0x13ec06187f70fd6)) (q (w 0xf541ed80990b96 0x116237ec7e705d6 0x1c8e2f78aa10af2 0x2a243a4892112f2) (w 0x1d3e09c82ad1196 0x238c1af47518fc6 0x14e41988af30abe 0x1fd43a885dd0fe6))) (q (q (w 0x13ec3d480c30fee 0x1d461fb82ed0b96 0x1bf43a88abb157d 0x11f43fd83cf08be) (w 0xf6c04c87eb08fe 0x2b7c3f382eb07aa 0x1bf655c87f08133 0xfb23a8cab50fe1)) (q (w 0x13ec3a84aef81d2 0x2bfe01580128ea3 0xbdc595c2ef14d5 0x2cd62c8857a9667) (w 0x16e259bc6a10e09 0x2c7255bc57b156e 0x1a843894b1d85da 0x2c3c2614b398a82)))) (q (q (q (w 0x2cee1ca84b2961f 0x268259ec08902e5 0x2cfe1fd8a9f018a 0x1bf617682f50df9) (w 0x12da529c42314a5 0x11bc48a4b418132 0x15ec25f86fc922b 0x1ce4361872707d6)) (q (w 0x1fe449882730b7a 0x2d0e11382ca8dfb 0xbdc17780e314d5 0xfac1f68b0b168b) (w 0x1ce44b886c30da2 0x1bf45a182730b7a 0xe941de87c70fde 0x1fa421b87890132))) (q (q (w 0x10043f382eb0846 0x30c3fb85931682 0xa9c2f746fd8ff2 0x37c0b94b0b858e) (w 0xfb45a4c075168f 0x1b5448b894506c2 0xaf40b14b4b8dae 0x117409781390f52)) (q (w 0x1fcc3f183311696 0x1bf43fd85d50bae 0x12e41b383d90802 0x108c3f483a50132) (w 0x1fdc3f382eb1682 0x14fc49a46fd8186 0xb2c10885649683 0x1ce42e082730b6e))))) (q (q (q (q (w 0x2d2e39c85b90e32 0x4bc5a6c0df02dd 0x2d4615382c6969f 0x12da37ec6fd0fd5) (w 0x2643f382eb14a6 0xacc16446fd8dfa 0x58a5a9c22714a7 0x14e42af4b55825e)) (q (w 0x2d661cd83fa96af 0x173a5adc54b0ad9 0x12da5aec2730b22 0x1f9c1758b5f886a) (w 0x1c8a04cc6fd0132 0x26237ec46f0272 0x1cac36a47239492 0x1cb6396845696c3))) (q (q (w 0x36a5b1c287058d 0x2d960b381650182 0x1cb42dc84c10ea1 0x1fcc26783310a46) (w 0xe9448a87e30bba 0x1fdc2c987e70fd2 0x1cb601683fe8a47 0x2c2a3a8c4fb0ad5)) (q (w 0x2a2452f895904e6 0xe9455b4b0b8b26 0x100450087e70fd2 0x2643ad88c10e56) (w 0x1ea2500c0c30fee 0x12e422f84830a46 0x164c20080991402 0x2c2a291c0c30fee)))) (q (q (q (w 0x11a449a4a0188be 0x141c16382a70bde 0x2564139828104fe 0x2a244658a5f1696) (w 0x12e41b383850fea 0x148c21687891402 0x1f1c3f287ef0b26 0x1fdc3fc80990676)) (q (w 0x2d2a291c4010186 0xbb455c87f109fa 0x23b446586b506be 0xd9c1c283310fea) (w 0x175425c87f3099e 0x120406187f90fce 0x1fac29187fb0132 0xfda291c7230802))) (q (q (w 0x15142954a018736 0x24ce49983ae956f 0x12a2585c0b30c2d 0x1ba41f5845706b2) (w 0x2a24476894512f2 0x6c17e4b678eb6 0xdd41b088b105fb 0x2dae1ba875496d3)) (q (w 0x23442dc81bb0a19 0x1d6c46084c10aee 0x1a5c3808711156e 0xcc453283a10c9a) (w 0x1d9a286ca890e0e 0xd9c1bb856f0456 0x2d9a55bc4a90e03 0x185c3544b6d874a))))))) (q (q (q (q (q (q (w 0xeac02986a98036 0x116c458836116d2 0x25e41988a650a5e 0x23b435a8a890e0e) (w 0x1343544b6f86ea 0x22c41b08b690756 0x1aa61ba845708b6 0xe6c5b8c0fb07f5)) (q (w 0x1bcc261857b16e7 0x2dbc354832d0d42 0x1fbc2af85b509fa 0x102c20c87c70fca) (w 0x1cac20e87890826 0x1ad454489790eb6 0xdd4465871911da 0x121c24482ea8b6b))) (q (q (w 0x4bc03a816c96df 0x2dce5b98a6496eb 0x1c525bbc5d90fe6 0x29c422e47158c32) (w 0xe841d589c694e3 0x14c429d81c514e2 0x13f426082f10abe 0xbb400d8ab90fe2)) (q (w 0x1fd41ba88b106c2 0x1fe43e387e50fde 0x1a9417e4b798662 0x128c326836106be) (w 0x2d5422e44a38832 0x2de25aac39b07a6 0x1ad43ae871f0a9e 0x2a244bc870711da)))) (q (q (q (w 0x175c3f1875b0e56 0x17543f987e7099e 0x1e225bdc5d30fee 0x4bc4868ab7083a) (w 0xcc4532845b074a 0x23b43748a8912f2 0xbb4380835e956f 0xaf45aa470187ee)) (q (w 0x2d544f783ba96ab 0x1c041cd845d025e 0x1ad454489790662 0x119c3d4845f11da) (w 0x1c063f587f7156e 0x27be22e8b4f07d9 0x2ade3f489ad074a 0x1c7c5bc8b7b0e01))) (q (q (w 0x1c1c47686b50eba 0x2adc3f384cf0e56 0x1d6c4a28a8912f2 0x17543f983310ff2) (w 0x174c3fb85d70fc6 0x4e455647018fd6 0x2cbc4684aad825e 0xf64556845d0aee)) (q (w 0x17d42a6852b05d6 0x1fcc3f385370bee 0x25e42eb87e30baa 0x174c3fb8a890e0e) (w 0xda428645f78802 0x17ea286c4a906de 0x27c42fd4aad857a 0x117c23387a9057a))))) (q (q (q (q (w 0x1c0420085f70a1a 0x1ba438f8b790aaa 0x1cac4bc87070d6a 0x1d6c54488ed0eba) (w 0x1fcc26787e30662 0x174c2ea85d70fee 0x1f943f787e70ff6 0x17de3f587f90fda)) (q (w 0x14242b281b70b75 0x16ec27e84c28e03 0x63412682510afa 0x14fc35086f30e02) (w 0x106420985eb0bde 0x1cac46089590e3e 0x1d6c544875d16d6 0x17aa55bc3750b26))) (q (q (w 0x164c55b8b558a72 0x2ade544895908ca 0x1fe455b84a10bed 0x17de3f787e50f8e) (w 0x150a2dac4010b69 0x150e18487e50fde 0x115c5bcc2ed1401 0xcb45bec8b116f7)) (q (w 0x26b420984010a86 0x1b6435a8b730ff2 0x1fbc3f287c7156e 0x1e2420088ed0bee) (w 0x2dac4d685b5083a 0x17543f945438ff2 0x1f1c55b87fb0b6b 0x2ade3fc87ef0fca)))) (q (q (q (w 0x71c30b83ab14e1 0xbe42608531009e 0xcc445883610946 0x1ad43e3840b156e) (w 0x1c1c3ad872b0db2 0x1a5c32f86a31512 0xc243f287ef08c6 0x1fe41ba88ed0bee)) (q (w 0x632251c54308c2 0x138c2b285970362 0x2da427e84c11192 0x1d6c46086f906ea) (w 0x2c2a32fc75d0e3e 0xe941f6845d009a 0x22c41b0801b0cbe 0x1a942518ab70662))) (q (q (w 0x118432686a10d46 0x17dc184854308c6 0x23b435a86cb0db2 0x1f1c3f287ef06ea) (w 0x3241dd44a38ff2 0x1fea2a1c3fd07ee 0xa9c4c645f78baa 0x17dc2c985ef0c9b)) (q (w 0x1fd43fc8a8912b2 0x1c442a0465f8fe6 0xbfc28a84f08a83 0x1e245b9865e8d4b) (w 0x128c20089ad083a 0x13ec4ff465f8ff2 0x17dc2c985b90bd6 0x2a244ac875b1182)))))) (q (q (q (q (q (w 0x23b437484a906ce 0x9440dd818c956f 0x297c35085b90bde 0x299428683a10b26) (w 0xdbc1b48ab70fe6 0x23044ac865f0952 0x23b43ad8a890dd2 0x1fe43e387e50fde)) (q (w 0xb22286c4a30fea 0x1ea415e865f8456 0x2ade0be81790ece 0x2632585c4c30af9) (w 0x15ba5b4c7fb057a 0x2da43d44b738456 0x1fd4286846508ce 0x3ec1fe44a38946))) (q (q (w 0x2da62ec87f28a1b 0x1fdc4d6840116ed 0x1fe420e87890946 0xc6c18b856a935b) (w 0x15bc190856c96ef 0xd8417e835e96ff 0x2e061ac84e085fb 0x15c25c1c9ad16d5)) (q (w 0x17643fb4b858456 0x17ac2a687fa970f 0x1f9c1de83c305d6 0x10c45b84b898a6e) (w 0x17ac3fd8ab70f12 0xda449983c31712 0x116c25480bb06de 0xe6c4bc89590dd2)))) (q (q (q (w 0x299454488ed14c2 0x14dc5c387f30662 0x2e261f187e50fde 0x16e25c5c4a3170d) (w 0xda449983c30ea2 0x12a405d836706de 0x23044bc86e908b6 0x29943ad8a8911da)) (q (w 0x2e245c587f30662 0x1fe43f287ef07c6 0x2e0c3fa89ad0946 0xfbc00b83648ea3) (w 0xbd42624b8385ee 0x14c5c4c3650a62 0x1bcc5c1860d009a 0xdbc1b486a10ce2))) (q (q (w 0x1ad4374845b0952 0x23b44a289790e0e 0x1fcc198875b1512 0x2d9c1d3839d170e) (w 0x1f943f787510fd2 0x1d464d684a30f8e 0x128c3fb84651581 0x94c2d144a38ea2)) (q (w 0x2d423a8c5b90b82 0xcfc1af49ad84e6 0x5c30b4ac18686 0x2d461b1835f00a2) (w 0x11ea5c3c2ed09e1 0xb1a23dc6970dba 0x2f41d646dd857a 0x130a5c5c57d0af6))))) (q (q (q (q (w 0x8ac1654b8d8de6 0x2bd60858af4971f 0x14aa5c8c2ed07f9 0x1c4219fc347067e) (w 0x128c3f546758cea 0x2e4e2c98b548947 0x2e5627c831b09e5 0xbaa5cbc30307f9)) (q (w 0x32c13643018602 0x2e6e51f84b89733 0x15fc22c82930bdd 0x2a24395897912b2) (w 0x2e6a5cec45f0eb6 0x29e25cfc7e705d2 0x2e745284ba1864a 0x164c3f583a50a46))) (q (q (w 0x128c3f687f90fee 0x2e763f187e90ff6 0x2e8425d4ba38bb2 0x30c17387e7147e) (w 0x2e8625187ed173a 0xcc429c8a9b08b5 0x1fec5d187f30e96 0x1c1c4bc87eb0fc6)) (q (w 0x1d2e5d087f51512 0x30c3a5845f14a1 0x1d2e25187ed173a 0x299254dcb9f0131) (w 0x2a6c22f87eb074a 0x128c3f685dd0fe6 0x1d2a54dc7f70fd2 0x117c5cd4b9d8bba)))) (q (q (q (w 0x1fcc3f583a514ca 0x1f9c54d82e7173a 0x1d2c3f484a30fda 0x176c3a54a9b8fee) (w 0x1fb254dca9b173b 0x1fca5cfc4a30a46 0x294422f8b930bba 0x1d2c25187ed173e)) (q (w 0x2a6c3fa8a8912b2 0x2e743fc87fb0fee 0x176429c87f28e97 0x4ac4ca812c9537) (w 0x14fc2af4995858e 0x12da5cec36b1727 0x2625d0cb9b0846 0x2e8e259838b070a))) (q (q (w 0x2e9617383170a85 0x2e9e17382ff0a85 0x29e25d4cba50975 0x10a45d44bab8a2a) (w 0x1fb43a58b9f1753 0x105c3c44b9f8946 0x4ec4868a6b1696 0x2eb609787c70fde)) (q (w 0x2eb43f18a350591 0x115c56185650422 0x25e435a871f08b2 0x2a24476875d1196) (w 0x28d63f5845f09fa 0x1fc44618a650fe5 0xfdc1cd87eb146a 0xc841c683170ece))))))))) (q (q (q (q (q (q (q (q (w 0x12ec22f87f506ce 0xf8c3fc84b71232 0x10a418482e705ca 0x1fb43a58b9f0186) (w 0x2944291474b8946 0x28d617b8a6a8a47 0x37c1f683f1080a 0x115c097813302de)) (q (w 0x2a244a2897908b2 0x1f1c3f783a50eb6 0x1fa2561c3090ff2 0x1ea43f58ac31752) (w 0x148c22f8937090a 0x128c3f6874b0fce 0x175c3f144a38fee 0x1d2c2e984a28a47))) (q (q (w 0x1d2e09b8a748947 0x1d9a561c107172d 0x2af43c4808502fa 0x1fa40b7890d02e2) (w 0x2af659b850e921b 0xab425689070be1 0x10343c4490788ea 0x268408080f30fd2)) (q (w 0x5bc0b88029010a 0xf4e1e98b0c9343 0x6aa59bc07502e1 0x2e7e27984f10066) (w 0x6a4124c24904e1 0x10042e74ba9820a 0x1d456d4bad84e6 0xe4a56dc17507fa)))) (q (q (q (w 0x2ebe2b6856b0452 0xbaa5d8c51905d5 0x2ad2217c42f084a 0xbaa5d9c4f10632) (w 0xb2a21cc4410872 0xf6c50e44418516 0x2ede2898abb176b 0x22de1ea834d116d)) (q (w 0x2ee617385191439 0x28725ddc5490ad5 0xa2c2e84bbd8a2e 0x2f06382850e977f) (w 0x15f255ec1b91579 0x18640e3859b0466 0x71e3e387ef0cc2 0x1a8c23885990bd5))) (q (q (w 0x14b42af8501038e 0x14e419a832f14fe 0x1fbc3fa8af106ea 0x1d2438c84c10fca) (w 0x1c1c3ad872b1196 0x6aa0e3c7f31512 0xff427a802f04d6 0x67c30a86588cc3)) (q (w 0xb9c1908a1c833f 0x1d6c395857a8cb3 0xdd45a883f094ff 0x2aec53587f505ee) (w 0x15ec2c085910172 0xe943e384d90986 0xcb435086f30d46 0x1cac22c87e50fde))))) (q (q (q (q (w 0x299c35a86cb0db2 0x102420188ed0eb6 0x1fdc25183a516da 0x1fac3fd84650a42) (w 0x152c5d74bc38fda 0x2f162898a1d05d2 0x50422c839b167d 0x1ea4256890d025e)) (q (w 0x23b43a786e10db2 0x1d3e3f484651196 0x1fd41ba87eb0fee 0x2f0c3f48ba7178a) (w 0x1f8c3f687fb0946 0x2d3c1f84b3f8bba 0x1b2c1d282f508b2 0x1fdc3f588ed0db2))) (q (q (w 0x24344d087369787 0x2a5c1cd8459025e 0xddc3fa87671772 0x128c3f3874f06ea) (w 0x1fa43fb88ed0db2 0x1fec23287f11786 0x17743f18b3f0fd6 0x2e8a3a7c5d50fda)) (q (w 0x1b642ee87e315d2 0x1d3c5dc809911da 0x1fac3fb83a50946 0xb9c17480989343) (w 0xfc405a8b5095d3 0x1bcc37a86a105de 0x97c199819e967f 0xd7c05a81b1003a)))) (q (q (q (w 0x130c17a83f109ca 0x178c2bd857f167e 0x11a456385650abe 0x1f1c3f287ef08be) (w 0x1c8a0cfcb9d074a 0x1d3c2518ae9177a 0xbd45a683f08363 0x116409781b10fe2)) (q (w 0x1b6437c872b033e 0x1d6c38c86b50d96 0x1fd427d88cb11da 0x128c29089a1143a) (w 0xe943fd874f15d2 0x1c8a0cfc7eb0fee 0x2ba42a18a1d0636 0x1d3c251819f0fd2))) (q (q (w 0x15dc559419f8baa 0x1fd457883750a72 0x1fac2328a650662 0x271a0d8c7f30fee) (w 0xbe417880530a7a 0x130427085310a56 0x1a440d885130fe2 0xeac36c86f90e0e)) (q (w 0x23b43ad8a890742 0x1f1c3f287ef14ca 0x1fcc19887f70946 0x6c627d87eb08ca) (w 0x14dc29c8baf0fe9 0xb9c17485910bd6 0x232c3a48a1d0b96 0x1fac23287f30946)))))) (q (q (q (q (q (w 0x67c3f687fb0362 0x13409d861684bf 0xe94177845d0d46 0x16ac2a147238036) (w 0x1c8c3f482bf0bf6 0x119c3d485d70fc6 0x1f943f7845f08c2 0xafe17687f70f8e)) (q (w 0x2dac1d2830d0d51 0x14dc29d82bf14ca 0xdd4458855f06c2 0x1f9426c85130fea) (w 0x1fb419884a30f8e 0x232c38c84fb04be 0x1fcc47686d90d6a 0x1aa63fb87eb033e))) (q (q (w 0x29c40e283ab0c2d 0x11842eb86a30fc6 0x1f1c3f287ef08c6 0x280453247238a62) (w 0xbe417887e90e46 0x130427082ed05ea 0x1cac38386a90fe2 0x1d6c54486d90df2)) (q (w 0x1fcc19887f711da 0x97c3f687eb033e 0xc3c55e46a989f6 0xdd445885630abe) (w 0x1fbc29b854f0fea 0x1d3e26c85b30fca 0x15ac27883671651 0x22c415f83609343)))) (q (q (q (w 0x1d3c4d087f506ea 0x2b6215fc46108c6 0x17442c8857d0472 0x13042eb87e30b96) (w 0x1b6439582bf0fe2 0x23b43ad87190d6a 0x1f9c26787f71196 0x1fac0cf87f30662)) (q (w 0x1aa4251825f0fda 0x11864d087f4857f 0xbac19d874f16fa 0xe941d087e9174e) (w 0x299438c86b50db2 0x133c3fb88cb11da 0x67c3f983310fce 0x16ac15f87ed0fd6))) (q (q (w 0x97c25186a90b96 0x15f414b85228e9f 0x116c29885cb0b22 0x2a2436c872b0e0e) (w 0x1fc426088ed0eb6 0x97c35482bf0e9e 0x1fcc19887f70946 0x2b1a12fc7eb033e)) (q (w 0x15dc2f542bf88be 0x1d242af82bf14ca 0x1fdc4658af10e32 0x14e412f87eb0662) (w 0x144c0cf87f30fea 0x2ba42518a1d09f6 0x1fa2291c7fb04be 0x15de17682f50a86))))) (q (q (q (q (w 0x15dc27084fb1439 0x1fc4260875b0df2 0x67c3f987f70a46 0x148e12f8ae90946) (w 0x148c354c937096d 0x128c28b825f0fce 0x2b1c5c3835e8e9f 0x1ad41d28a6508be)) (q (w 0x97c3a787f711da 0x133c3f987eb0662 0x2aa24d0c7e7033e 0x198449b82ed119e) (w 0x1ad44d087e9174e 0xcc43f384cf11da 0x148c3f5819f0fe6 0x128c12f874f0ba2))) (q (q (w 0x144433a85448cc3 0x14ac18983450aae 0x1be4383835f09c2 0x23b43ad8a890d6a) (w 0x19843f884c10aee 0x97c57485230bc2 0x1fbc0cf87f30662 0x1fdc3f584a30b66)) (q (w 0x97e1d08b26833f 0x16042cc80b914d5 0x2e12189c25f0af6 0x1cdc0be87670712) (w 0x144c21784330f12 0x2dac5b687f50fd2 0x10043fb84a30fce 0x14463f58465033e)))) (q (q (q (w 0x2ab43d445238bee 0x157c22f84670a6e 0x1fd438c837516d6 0x13ec2e185131196) (w 0x1fec0cf84010fd6 0x11822bbc4a30a22 0x13c417688b10aa6 0x67c25187e7085e)) (q (w 0x1ad42bb85110ff6 0x2ecc0cf446191da 0x148c3f384cf0aee 0x1f9c29184cf08c2) (w 0x118419885b488c3 0x118628887fb0fd6 0x29aa288c0751631 0x1fb2291c2ef01d6))) (q (q (w 0x15245b9446188c2 0xd9c1bb842f0ece 0x2db425487f50fd2 0x128c3f3846516d6) (w 0x1b843f6819f0802 0x15de3fb87eb1196 0x12ac5b58ab70fe9 0x15de2bb85f68b6b)) (q (w 0x16d2330c3a5155d 0x138417c82f10e46 0x6c419884c10ff6 0x1fb427d85770fe6) (w 0x1be436c88cb0dc2 0x2a24383875b0e56 0x19843f484330f12 0x11843f888ed0d96))))))) (q (q (q (q (q (q (w 0x128c3fb87eb0802 0x8ac2b941b1833e 0x5f41b386758ece 0x11940e387370952) (w 0x1e2446586e10fda 0x1b2c33087e90866 0x67c251840111da 0x130429585370362)) (q (w 0x1fc43fb8a890e0e 0x15dc3f9833108c2 0x16d43f641b18fd6 0x10cc3c488cb0dc2) (w 0x23b436586610fd2 0x1fac20084610fe2 0x6c43fd819f0fee 0xbc439141c78946))) (q (q (w 0x16d6260833105f2 0x139c1b780190e45 0x71c2da835f06ca 0xcc426081b10ff6) (w 0x1cac38385770fe6 0x2a2435a86d90df2 0x11843f888ed0eb6 0x6c63fb87eb0fda)) (q (w 0x15fc26185990d31 0x1f84136822d0b02 0xfac06f80e905de 0x1b2c395866107da) (w 0x1fbc2e488ed0eb6 0x286419d84010fca 0xe9421f87890fce 0x128c0d8842b0fd2)))) (q (q (q (w 0x71e3f587f7033e 0x116407382ef0625 0x1cac1f683eb08ae 0x23b43ad86cb0db2) (w 0x28fc5dd426d874a 0x29ac56a845c8627 0x37c07180e705de 0x1b6423483ed07d6)) (q (w 0x12fc476826d0d96 0x10043e387ef1766 0xe9421f87890fce 0x128c0d8842b0fd2) (w 0x71c3f587f7033e 0x1d7c33041c78a42 0x1186395875a84db 0x9b43f881c70bed))) (q (q (w 0x10040d8842b0fd2 0x128c3fb87eb033e 0x1b2c36c89ee838f 0x71c3f9833111da) (w 0x6c421587e9074a 0x1fdc3f5819f0802 0xc7c5d5419f8946 0x71e0f481668363)) (q (w 0x1b64348812f1219 0x1fcc19888ed0e6e 0x1fb40cf83e30bb2 0x17640cf45778802) (w 0x1343798b888b6b 0xda453a86a100a6 0x12a45c1869106de 0x1ad436586d90e0e))))) (q (q (q (q (w 0x232c4768a890dc2 0xe742da87f30662 0x11942bb87e916ce 0x15d43e387e50fde) (w 0x1fac20087ed033e 0x17de1ba8b568aef 0x67c2e985770ff5 0x17ac1b389fe8aef)) (q (w 0x119437087490952 0x2aec2c888cb0d33 0x128c5b587f50a26 0x1c8e3f684650aee) (w 0x1c642fbc5f716d1 0x13ec28988cb0fea 0x1d3e3f6819f0946 0x24cc1b7830d06bd))) (q (q (w 0x14f434883bf0176 0x17643f9833114ca 0x1b642e585910bd6 0x232c47687490d6a) (w 0x67c2ba87e50fde 0x1fb423285770946 0x2a5a391c74f0e46 0x1d9e3f98a650736)) (q (w 0x1c643f685f70fe9 0x67c27d87fb1196 0x14642ec87668bef 0x128c0cf87e70bee) (w 0x1fa43f684650aee 0x17aa2fbc7fb0e46 0x17dc2e585911536 0x1194251819f0aee)))) (q (q (q (w 0x1fec46587490fda 0xefc18689328e47 0x19d23b3c4a906be 0x2ec3b3836706ee) (w 0xcc4532853d0d22 0x1c8c3fa85b50fe6 0x172c2c885eb0a6e 0x1d2435a86d90bee)) (q (w 0x1fbc46588ed0dc2 0x128c0cf85750fca 0x1fb43fd84650aee 0x13400c89c68bef) (w 0xe741d3836f06d2 0x29943a3869106ca 0x1b6435a84650662 0x13945b482f511da))) (q (q (w 0x1d6c3f886f905ea 0x1f943f784fb0e9e 0x19d63f6819f0f8e 0x15de2bb85cb0945) (w 0x1a642b583e5119d 0x11943a485eb0a6e 0xcc453285390fea 0x16442f585b50fe6)) (q (w 0x23b43a486b50aee 0x19d43f684651196 0x174c3f587fb0bee 0x10ec52a4577833e) (w 0x128c0cf85770186 0x19d615982c48bef 0x17ac29c85b50fe5 0x172c2c888cb0e92)))))) (q (q (q (q (q (w 0x67c061843b0bee 0x16d63fd84a30aee 0x1fd451f851914f1 0x30c57487e70b6a) (w 0x16d62518577033e 0x10ec2da845f096d 0x128c0cf85770186 0x15de32786248947)) (q (w 0x67e0cf85d30945 0x1692251c2ad0df9 0x16d62bd8581049e 0x17ba2fbc40d15dd) (w 0xe6c1ff46998b26 0x1236173848c8dfb 0xb1a391c02b0355 0x1ccc2d0474f8512))) (q (q (w 0xa2c16347678d42 0x1f961a58a0e8f8f 0xb223f7c4fb09ed 0x233e15b88b1844a) (w 0x40e1db810307f5 0xfea134c2690b1d 0x18c0b8490d876e 0x26860f782c880c7)) (q (w 0xeea4f7c6a10e65 0xc9455c49ff879a 0x1ce42dc4a0189e2 0x29c61d283ec943b) (w 0x5b2286c8c50a19 0xe941f548c5827e 0x2aa607f816e9537 0xb1a557c91f0539)))) (q (q (q (w 0x153c3b04ab38576 0x18143fd860b0fea 0x2af615d82c4956f 0x257a563c2270ad9) (w 0x257e2a78ac70ad2 0x2ada563c3db05d5 0x1fec30587f512be 0x1fd23f6c7ed0c0a)) (q (w 0x1d860cf86030ec2 0x1fd43f385511431 0x67c30087f90c06 0x67c3f687610976) (w 0x4e436947618ff6 0x1fa43f1895f81d2 0x1e2455f82b30fc2 0xb2c22082730512))) (q (q (w 0xf3c3d487e70592 0x144c25b845f08fe 0x28fc21a87eb0ad2 0x1fdc30087f90fce) (w 0x1d841c58385164a 0x1fec30187f50fda 0xf842e547a9833e 0x67c30087f9086a)) (q (w 0x1fd43b08a3f0f52 0x1fb43f387fb0c06 0x10ec49b43e1833e 0x1f9c3b0c4bb0972) (w 0x181c3fc83e10fda 0xaec2fd47a9833e 0x1d1a3fdc5c30fc7 0x2ad43f88661129e))))) (q (q (q (q (w 0x1f9c2ea87f3099e 0x1fec3f8c7f70fd2 0x10ac45b80c3069e 0x1f9c200831f1432) (w 0x1f9c35447f386ce 0x1fd430387f90fe6 0x17cc25b47fb833e 0x67c30387f90b96)) (q (w 0x1ea43f987fb0642 0x1fac3fa86070ff2 0x1ea61f0819f0fda 0x1f9c19289370971) (w 0x15ac2fa84b88fe7 0x67c3f684bb0fe6 0x1f8a3f9c7a907c2 0xf5c21187f10ace))) (q (q (w 0x28fc23e83670802 0x30e1c580c30fce 0x12da2b3c6b50e15 0x1fcc51f847d0186) (w 0x1fac3f383e10f52 0x992061c19f0fda 0x15aa0cfc6db0d02 0x1b4a1f0c2eb06a6)) (q (w 0x144c278470b81d2 0x1cce30a87328f53 0x1f8e2e783db0b5d 0xb123f3c5c91261) (w 0xc9428f47eb8422 0x15923f3c7e70fdb 0x16745a047f186ea 0x4e422c47f38b3e)))) (q (q (q (w 0x2ade09f89488ff7 0x2424bac9750951 0x3ec3c54ad983e2 0x12844098955083a) (w 0x2ba610f820c92ab 0x116a577c2ad0be1 0x14245a04af18662 0x50455b4b198a0e)) (q (w 0x2c9605c88f4956f 0x2c9e241847f05d5 0x6aa594c3770ed1 0x82a102c02b040a) (w 0x8741054b3f8446 0xee61e683b8969b 0x25f654d83a512f9 0x2d9e10681df041d))) (q (q (w 0x2da621a83131431 0x5c2111c2230419 0xf3457c4b6d8286 0x2df6198853095f3) (w 0x2e1e0a381451291 0x2c223a8c9ef0ea1 0x9c05449ef844a 0x2b41948a7a9713)) (q (w 0x5cc01683fc9747 0x2eee0f3856e975f 0x2ca25dec3531425 0x20425e1c7e10116) (w 0x26c25e2c80d0bb2 0x27945044bc78272 0x172a5e4c2ad1362 0x8e42be4bb5976a)))))))) (q (q (q (q (q (q (q (w 0x13ec0c789d89797 0x7f24ecc4f109f2 0x7043314bcd8cda 0x6f44f046639416) (w 0x2f3e4ff83fc93c3 0xc1a5e8c1071251 0xffc1fd8bd38632 0x41c080892297ab)) (q (w 0x2f660d584f897af 0x5ca5edc1c110f5 0x2f6c40f4bdd820e 0x27a64f4829a97b7) (w 0x276e0fe89db0531 0x28a25efc10102dd 0x29b25f0c7930202 0x66435f4be3831e))) (q (q (w 0x2f9e0d6824897cb 0x64e0cd81931391 0x15fa0cdc2170ed5 0x1ca42bf4be98472) (w 0x2fb633681fa97d7 0x27225f7c23904c1 0x19d25f8c2d309a2 0xc941fe4675844e)) (q (w 0xff25bbc56b16ee 0x7fa5f9c3250636 0x9cc2e74bf580fe 0xfec0168bd297ef) (w 0xac1244bd387fe 0x10045c84bf997ce 0xac01684f89723 0x2ff61c188a297f7)))) (q (q (q (w 0x2ffe1da83d507f5 0x300608280ff1221 0x300e003800d0219 0xa62602c19910f1) (w 0x248a603c22f0556 0x21d2604c0f301ee 0x17b2605c8710b26 0x1944e44c0d8a72)) (q (w 0x4cc068815080cb 0x3046260857c981f 0x1592609c2f506c5 0x19a41004c1586f2) (w 0x305e0cc894a8cd3 0x1dd2602cc05100d 0xdd41b04c1986f2 0x231e30588c69837))) (q (q (w 0x1dfa4fec9fd0bfd 0x23c0b94c1d843e 0x2b3c1b04c1f81ee 0x75c046820a9843) (w 0x82402d8afe9847 0x51c0094aff8416 0x91e2ed8246984b 0xf3c1dd4c27854a)) (q (w 0xa8e151820e9853 0x8340e6808f0025 0x5ba10ec21d0412 0x2e541824c2b81f2) (w 0x9c40658aa8985b 0x24561d28914985f 0x2052618c0cb02dd 0x119c3e24c338bae))))) (q (q (q (q (w 0x5144944c3588ca 0x26a261bc81f028e 0x2bd45e94c398a96 0x30ee084817295eb) (w 0x30f65e981a50121 0x1e121c9c2e90725 0x1e5261fc7c3083a 0x15c2620c873083a)) (q (w 0x119c3d64c43947e 0x7841644c45903e 0x3126104821b188f 0x25c41b04c4b8436) (w 0x82404781ae989b 0x3945174c4f8416 0x186437a84c498a3 0x3156198835e98a7))) (q (q (w 0x295262bc33106c1 0x2f7a52ac51f0fda 0xd440b34c59827e 0x2f7a62dc4830972) (w 0xbb41b24bdf828a 0x317e08489a298bb 0x3092630c377095d 0x2244d14c2592d2)) (q (w 0x2bd2631c109010a 0x51c4d1802d179e 0xf342ed83ba98cb 0x21d2633c3ff07fa) (w 0x31a661a87b508ea 0x1dfa635c5931139 0x21c2636c7830b26 0x29242494c6f8b26)))) (q (q (q (w 0x31c6134c71896e 0x1b1c5384c73854a 0x31d6260880a8d8f 0x2c5a63bc2f51015) (w 0x1fc3b44c7985ee 0x31f615982c698f7 0x31fe199832d14e9 0xb2a640c14702e1)) (q (w 0x86c5294c838436 0x321e20084ba990b 0x124a644c08f041d 0xb22645c2e505ce) (w 0x31a44d74c8d8406 0x323e6458a50935f 0x324622f8401096d 0x832649c367190d))) (q (q (w 0x1c1c5394c95834e 0xe1c1c682ea992f 0xa4017820c9933 0x14d42ec84cc9937) (w 0x173c192851a993b 0xb9c1c945cd8b9a 0xe5c17283988727 0xe6627e8560872f)) (q (w 0x2eaa64fc043024d 0x2eae17382df147e 0x1ace24e83310d65 0x2bc2650ca3f0965) (w 0xbaa651ca8912f2 0xf6c6384ca5871e 0x241834ca7896e 0x2392654c3bb0a86)))))) (q (q (q (q (q (w 0x1fb2472c6030a72 0x7042964cab8b92 0x32be33581fe995b 0x32c601e803b1269) (w 0x261444186091159 0x2ab65b78aac930b 0x236e26088db0eb9 0x32ce41584110f19)) (q (w 0x32d640984110f15 0xe5265bc2b912a1 0xc8428f4cb98116 0x28a420886f09977) (w 0x32fe0f789a8997b 0x330620584110f2d 0x33043d1840d1101 0x215c20e87929987))) (q (q (w 0x30be07f8c2e998b 0x292425b8321158d 0xbd42724ac78976 0xb9c1748394998f) (w 0x330c66288629993 0x332e19888a09987 0xfea666c9a31221 0xc6c54b4ccf819a)) (q (w 0x10343ce431b87ee 0x103443f4cd190f6 0x86c55e4cd38f42 0x335602e8208957b) (w 0x335e10481a51351 0xff266cc1e103de 0xc8c0224307860e 0x335666a820c99b7)))) (q (q (q (w 0x33761728a771231 0x202a66fc375101d 0x285c25d4ce189fa 0x3cc07b894899c7) (w 0x133e16d84ce99cb 0x2be2673c3e31279 0x3346144af987e6 0x30060848c009853)) (q (w 0x1f92660ccc11989 0x3e467247e585ae 0x282e3018a0a998b 0x282234cc6010d31) (w 0x126c5384a098c06 0x339607b8b3c94e3 0x2e923a3c49d0e8d 0x12743304ba5863e))) (q (q (w 0x33a64da80c28cc3 0x2a025f8c18b17e1 0x2c07e4a818c16 0x24ce168893281fb) (w 0x1d9a5d4c0091751 0x1274136476789ae 0x2f263018bc884db 0x2aaa57ac02915e9)) (q (w 0x1c5164aab8c0e 0x297e3008a5e945b 0x2e0a384c49d0e11 0x182c5b54b83893e) (w 0x1c06303870096d7 0x2c625a0c4d51681 0x13543f94b1989a6 0x64e0c281928fe7))))) (q (q (q (q (w 0x30f2282c4d30a09 0x181c5a54c3d8056 0x2e763018b9c9697 0x2a6a2fbc4970bed) (w 0x126460d4a9b8936 0x2a0624c8a809837 0x29925b5c49916d5 0x18144834a65893a)) (q (w 0x25f624d897c920f 0xd8a331c6030cc5 0x125c17a837700fe 0x1cb6014872c892f) (w 0xb22675c2b9058d 0x175440a4ced93ee 0x33c6601814899df 0x138a679c075139d))) (q (q (w 0x1c58f4cf58982 0xb1267cc17519ef 0x7bc2b74cfb851a 0x1e0a67fc2c919fb) (w 0xddc3b24d0186ee 0x341650c8adc9a07 0xce2683ca190975 0x13ec2b64d098692)) (q (w 0x343614482ca9a17 0x9ba687c2f51131 0x4fc554426f8052 0x344e12182709a23) (w 0x133a68ac06115fd 0x2e5428f45338a66 0x3fc0094d1789e6 0x189c34182829a33)))) (q (q (q (w 0x189e09c845a8507 0x22b2341c45f1589 0x2aa268dc89909fa 0x5c25ccc0ff1732) (w 0x347e0468d1d8282 0x1dca690c08b02e5 0xf3c59d4d2388ce 0x26259dc2e705d2)) (q (w 0x9cc5594099991e 0xdc03e809a9a4b 0x349e2cb861880fb 0x22a2694c2ad0d31) (w 0x227a695c89509fa 0x13e2696c89109fa 0x30044b44c2d985a 0x5ca697c00b1222))) (q (q (w 0x1fcc2f84d31811a 0x1fcc52c4d338bde 0x21842c9886494b3 0x34de1b387469a6b) (w 0x15ea69cc3d107f5 0x120c50b457b874a 0xe061c08b409a77 0x228a69ec3790efd)) (q (w 0x21ca69fc8a70b26 0x21c26a0c7c308de 0x204a6a1c7c108de 0x32d44014d458b26) (w 0x351e27e85ba996b 0x54406880d300c9 0x183c505406582a6 0xc6450740d19412))))))) (q (q (q (q (q (q (w 0x183e1fd83ff12d2 0x29c2507c59f1269 0xac1374d498822 0xc8418f85d084df) (w 0x18043ac86989a97 0x353e17a84e69a9b 0x26d26a8c23904c5 0x41c5f04d538976)) (q (w 0x4145144be187c6 0x1fc3b54d5581fe 0x35662898b9e9aaf 0x219a6adc0e912dd) (w 0x286c54f4d5d8662 0x6644f34a1b8016 0x1ff40e0880c93cf 0x358606f83fa9abf))) (q (q (w 0x358e0bd81790ec5 0x31526b2c60911a9 0x12745734d67893a 0x315e62b880c95cf) (w 0xd8237dc6fb0539 0x17fa335c1fd0cd6 0x66444b4bed97da 0x2ec2c04d699026)) (q (w 0x35b6301875c9ad7 0x7fc0fd804f1391 0x35c61eb85b09adf 0x99a6b9c02902dd) (w 0x94c0c64d75846e 0x2fa26bbc4d70366 0x13745f74be9874a 0x17fc39c86810b76)))) (q (q (q (w 0x2b1c2e84d799196 0x1126bdc43f0b9e 0x49c050c3230142 0x3cc0b9816f0182) (w 0xbd419888909afb 0x22426bfc36306c2 0x23cc4068d818332 0x17cc6534d8383fe)) (q (w 0x14e46564ca7896e 0x361e10f82c89b0b 0x3626301837912d9 0x116a2a3c54716e5) (w 0x23742dd4aaf955e 0x362e23886a096e7 0x36360b881411221 0x12d25c9c37b1725))) (q (q (w 0x1a8a25ac45f0802 0x2a1a6c7c47308e2 0x11cc6c54a878832 0x164c2cf8c529b17) (w 0x13c418b8ab49b23 0x7f400c81a29b27 0x9dc30c41a383f6 0x16dc2f64d9584f6)) (q (w 0x4fc4b045b78ac2 0x189432881a29b2f 0x218469a8bca9b33 0x158c2f484ac9797) (w 0x367604581709b37 0xc126cfc1db0415 0x2e565ca84f917f6 0x2902296c9f30a59))))) (q (q (q (q (w 0x23c4884da18282 0x369621f85ce9b47 0x15026d3c37511a9 0x14b46b645418c92) (w 0xe442b7452d8a72 0x12dc23f8c989b53 0x29dc6d6c4bb1b57 0x3cc4624daf9622)) (q (w 0x17c4293845a918b 0x36c658d8a3e8a4f 0x366a6d9c18f0411 0x23b41c1871f0dd2) (w 0x180c4da88571ada 0x9840f08db29b37 0x36ce16482cb04e6 0x215c1c1847511a5))) (q (q (w 0xbc5b34db5936a 0x36d63018db49b6f 0x29826dcc0df12dd 0x24f42ff4dbb9986) (w 0x28244df4dbd8d02 0x1b4448b874906c2 0x24f4198845b0dae 0x7bc4fb846f00ea)) (q (w 0x217415c87b314ae 0xa9c40d85d910aa 0x24845508854937f 0x2c246d987b30cf2) (w 0xb244df88610472 0x26fe40d88030436 0x15c26d9cc990975 0x2342194c3290646)))) (q (q (q (w 0xa4c4774dbf9986 0x370e23387fa9b83 0x21826e2c3c30b49 0x372611c8dc78ba6) (w 0x36fa6e5cb5f1735 0x4f454a4dbf936a 0x12e421b8c989b9b 0x8e43444dcf896e)) (q (w 0x374e0f585fa9ba3 0xb244df82bb10c9 0x119c46949bf8436 0x260c58d8c429bab) (w 0x2c6e42d883110be 0x2cc37a81bf0c2d 0x27e42618299032e 0x2f2c11c8bef1aa2))) (q (q (w 0x375e3e7882f10c2 0x15bc4d5835305d5 0x2e8e5d185729bb3 0x272a4b5c96b04c1) (w 0x270c0fc49cb9182 0x9ec0c8826083f3 0x376e29c85609387 0x2c6a585cd771615)) (q (w 0x7f410082110332 0x65c0c88a309aef 0x27226efc1bf1bbb 0x20bc42a813d0276) (w 0xa726f0c7cf10b2 0x65c0c88de1019e 0x301c0fe82010422 0x378e20c84a89bc3)))))) (q (q (q (q (q (w 0x64434880511461 0x8440fd8855032e 0xa7c14e82a70592 0x21644178de115da) (w 0x248447686d90f9e 0x26d42ff866d1512 0x21726f0c8570c0a 0x379e0e08de58bb2)) (q (w 0x37844df87e91036 0x206c4df87e91006 0x65c0784de190ca 0x9cc31981fb11de) (w 0xb2416386250422 0x24846038299054e 0x18ce2ff866d1512 0xa546a6846510a9))) (q (q (w 0x1f3c42c80bb0c66 0x26d42ff86811386 0x18ce11c88570c0a 0x9cc3278d790985) (w 0xa9c15582c70c4a 0x18cc54a89f90382 0x2f2c2bf89c3084e 0x248439486810e72)) (q (w 0x8e454485ff1196 0x218c6f088611a6a 0x1fa440187cf10b2 0x18144da881b137e) (w 0x2c22319c86510ae 0x282442f8d79844e 0x28c403b87709bd3 0x7f40cb8191044a)))) (q (q (q (w 0x1ecc584821103f6 0x20bc54a829d055a 0x2a2449087cf10b2 0x17ba6f5c5ff0cda) (w 0x89c4804ded849e 0x17c4504853710be 0x7044fe4def90b6 0x7fc679826693fb)) (q (w 0x65c0c889c899e7 0x1a042f7859b19e6 0x2a242ff893f12b2 0x8446bc885f1ada) (w 0x119409e813b1612 0x2164417885514ae 0x4bc11c86050f9e 0x1a244da885710c2))) (q (q (w 0x8e442b8605136a 0x5f46cd49c990c2 0xa2c3c982250ee2 0xb24163885f0422) (w 0xa9c15687b31af2 0x215c3198de11392 0x26fc3f488031036 0x3774100463390ca)) (q (w 0x176442e81c113fa 0x216441785ff0cda 0x215449e813d0f9e 0x5c403a88630c02) (w 0x2cc413249c9825e 0x5bc03a80df03fe 0x379c14e4cf382e2 0x18044e48a891242))))) (q (q (q (w 0x26fc3f4886510c6 0x98a4e4c81b1006 0x1d40ff4d9b84e6 0x1fca6f0c1731bbb) (w 0x37c4a04de7842a 0x1d410881730596 0x27224a0c20103f6 0x1d40fc49c9927a)) (q (w 0x4bc14a829302e2 0x24fc49e875c83f3 0x28c402885308527 0x37c3278263098a) (w 0x65c0c881730c4a 0x23cc0fd80750332 0x17fc383866d0d02 0x24f46f8c1c11512))) (q (q (w 0xb2410885d910ba 0x272415382ab165e 0x216441788630c02 0x206c43288030f9e) (w 0x27264df87e90aea 0xa7442f8d7914ad 0x199449f89211ada 0x2484097829c9be7)) (q (w 0x250403a867902e2 0x37a24a0c1c10402 0xa7442a8a57089a 0x19946f9892112b2) (w 0x176442e81c11282 0x44d8332 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(16,130868802688602808906743815),(19,13355909257),(49,13624262795),(50,25942769225118331704186684376394212782683042488326),(62,82209907429036953385967623),(76,76170628589384799269945390),(80,114908562792582),(97,11677712430),(103,1441853),(104,37783101309053563100954672),(110,14832328853),(122,118211795427475),(126,968386083359498375),(129,1094493471136735379),(167,38689094629935189986861085),(174,121508719665298),(198,1819509228529057826),(201,255045873673483133110011969546),(205,6862837375892594237487),(207,1562779860714438678),(208,10847144907794660253702),(209,747804643539490373091471999016),(216,132506655072457),(225,2170465435547780508135207559380998),(227,990895283994075284),(228,1342130966160039946),(252,151046518514938769944428724251),(258,100067437764751),(270,1085474174569595026),(273,1085463728604979342),(287,11289920813158069854226),(288,11289920815357093109778),(291,102816552476818),(292,8929061901822569136274),(299,129359342613637189834522644),(303,284756435538809090376894529542),(308,73753441132041179422449815),(310,4722884453457749278807),(311,101167351849095),(321,30225248662413102121500696),(329,20335739008),(337,842269348727054478),(351,123709554401361),(366,14794739153262386675778),(382,827042477460491792596444201032),(384,7933054826979652026503),(386,117661167575174),(387,8486475169636828758150),(393,72846451646454874102145218),(394,127243279833567804797796360),(397,8597218685024632193218),(398,1121528813870252208),(404,132504641470601),(412,13691871370),(415,1630361895557636173),(448,20771479616320842147974504603294384145),(457,123159598211216),(459,131956429430928),(460,111225898316026438285582384),(470,12470404365078758055954),(471,12470512451469814947858),(472,12470512453668838203410),(476,119311374639250),(477,133055135768722),(489,66498705311953524133896332),(496,72846340916443688849703106),(531,13872496542762679066649),(535,1121515618656944322),(540,1121515617918664857),(544,16711549081),(550,4929155409806902335355742027440175),(560,24898437214),(573,2515266406971510306941989988876316),(582,1008927826257715356),(583,138553499295900),(584,282280554242613596177530372114),(587,12322888965331752443921),(593,63145348290971402350547985950191345693),(602,123709017530457),(609,194620672491619),(610,194621209362531),(611,194621209395299),(613,1085489020191482032),(614,16242229475),(615,16242262243),(642,299613227610234533880162320418),(646,968386083359834265),(647,13282196222757367775272),(648,1812127759),(657,16617195862012337758505639367315480582),(659,517286689427102108695301729244003095109658),(662,4612194984015730294826),(665,16242204843),(672,277331515939669825596508405794),(673,1089989871509602502),(674,1639378441600868428),(675,1139543212648169617),(691,2974031),(699,1598832846787903522),(701,13651113095330339184727),(720,13724918087124272185396),(721,13724936101522781667380),(722,13724936103172250435636),(723,1163291),(730,921139219441970303187357958226),(731,63145794043468081231188187460934246448),(742,1121530463741853880),(763,12618009843415447429145),(767,28992077918),(774,14351864145614343323654),(775,995413729243398294),(776,127242025229758921382625287),(777,133056142303399),(778,14942159955973048975366),(779,15089733908562725388294),(780,1842027226665910306),(781,20106865613482366968483541180318138385),(782,9187577558973267247304),(783,2810167),(784,3547451),(785,129204361674891),(786,1747451634491129890),(787,104575551798932479471476765),(790,3547409),(792,3318037),(793,9298167937126372917334),(796,3449113),(797,3514649),(798,3547417),(800,3514653),(801,3547421),(804,1787984031137464354),(805,1805998429646946338),(806,1974333),(807,3187043),(808,3186983),(809,11745312907),(810,3186987),(812,9298280542512233455817),(813,10884029409635961733186),(814,3219795),(815,16174776465),(816,12618090917005437370455),(817,309519165923712734181814820878),(820,4722789847075960176654),(821,28412708573288342992797710),(822,3547439),(823,3186995),(824,14315123807345938333762),(826,16174768312),(827,1914089222441615402),(829,911162558709718156508953706535),(832,3547447),(833,15100256337),(835,3383611),(836,4722789854223926706202),(840,12765709902292852490266),(842,15705358563),(843,14647165200672710262850),(844,14020088512500852293692),(845,3285347),(846,3318087),(847,3318099),(848,14942313105852063088706),(849,15052993570294320398402),(850,1085494518957662409),(851,124804368777350),(852,1139534415280013506),(853,80273610948643),(854,3088719),(857,576519582283071502),(858,3514703),(860,3187027),(861,80273610948709),(863,1035908187906162790),(865,3383639),(867,21269980649851854681295169527417667606),(869,3514711),(870,1544761063621574670),(872,3383643),(873,2332704912893443004169322554933270),(876,3514715),(878,16980050077),(879,1089951383434608754),(884,3514721),(885,1080944184179867760),(887,702641815480746012),(888,1116972981198831736),(891,3383655),(892,3449191),(893,18136064226218758803505166),(894,118210788769875),(896,113652604392412726822567977),(897,1053922586415644778),(899,3416427),(900,3948044635120968810538),(901,2332704912893443004169322554933273),(906,1643868843061608482),(907,657604719695413264),(910,2535600816102068336287974356025400),(911,3481969),(912,576512434316558350),(913,100067236438159),(915,3383667),(916,3416435),(917,3449203),(918,118211594018951),(921,13761568335255637671942),(923,563003285842886688),(926,2454451367624149564049094705676313),(927,122408203798455938494070850),(930,222109000089699),(931,12322906983029065572432),(933,16617195862012035563948715911860674566),(934,4722789854223926640666),(935,16711647415),(936,4192714342501109059612010883309064809450373186),(938,4722803383716721393744),(939,1035927975893524519),(940,25569525854),(941,28186771550),(942,28455207006),(943,23019389022),(944,1139547610023592130),(947,297140974714950986839901093940),(980,1121528813870399686),(995,16711647385),(1009,9298280542512569057464),(1010,121510599155912),(1011,16108036313),(1013,12617973809),(1014,136355549880537),(1015,127006881923177),(1016,13577380161131920498736),(1017,2535600817311215543840439949131810),(1021,104575551798932480008347677),(1111,8264925050529462878257),(1112,1540241),(1113,196819561537603),(1114,196819561537571),(1115,121510599205058),(1116,16926990832651539952484374),(1117,9150621011627119288416),(1118,9150621011629736509529),(1119,9150666047626010296409),(1120,3449209),(1121,1094503917638443206),(1122,86321931640974),(1123,1657386792527921249),(1124,13872496542763753201752),(1125,27717009502),(1126,237),(1127,16980074641),(1128,4722911482202540408888),(1129,4722803383716721328160),(1130,4722803383716452892704),(1131,8855473062466563088465),(1132,3481959),(1133,38689869460746878073749542),(1134,25301090398),(1135,3088695),(1136,71032730808078462130602154),(1137,3023183),(1138,4612194984016132948048),(1139,4722875446808451612720),(1140,11142297321521979711530),(1141,1080949679992873053),(1142,28723642462),(1143,4722789852024635015190),(1144,106389641527148872540037137),(1145,11142315338119512449038),(1146,34458075451054643992657938),(1147,136355079839911),(1148,14020088512500382261301),(1149,13577348635934796931113),(1150,118211527385238),(1151,309521583996834513706558095408),(1152,1121528814205984944),(1153,1121520012542247048),(1154,123709018415257),(1155,309517654397566396361548759069),(1156,14429659278),(1157,14429667481),(1158,1094493471136465043),(1159,84672663699510),(1160,963850593868234838),(1161,9297816617319285096494),(1162,2596457949340327102683570799861789),(1163,3481935),(1164,132506252411081),(1165,3449143),(1166,2892123),(1167,2842939),(1168,3416379),(1169,80273610948698),(1170,3121499),(1171,1134987379708313724),(1172,1008886590141939808),(1173,837749804301860922),(1174,837755852756664378),(1175,1548472),(1176,184),(1177,282280555275775397087943393298),(1178,247613398103517356856889901090),(1179,1139534415615557826),(1180,1941692),(1181,1040432131049119914),(1182,1753183),(1183,3481903),(1184,91277847254384693460983846),(1185,3383607),(1186,3449175),(1187,2596448045819238029366477877346326),(1188,819735405792378934),(1189,4722789847626051534862),(1190,100615582810248),(1191,2810191),(1192,1540271),(1193,2072751),(1194,9150404798711757217846),(1195,316941969755201819257287737366),(1196,3416445),(1197,138550344384558),(1198,851282044666724406),(1199,2332704912893443004169322554957849),(1200,10336018579),(1201,12550611091),(1202,102814740168794),(1203,102816082477195),(1204,14430003350),(1205,18136064262251954405982246),(1206,38690238422652149052342320),(1207,18136064257745605194104854),(1208,3383631),(1209,2892111),(1210,316941969976585270538657120270),(1211,68010231755555856700014646),(1212,3416411),(1213,2842967),(1214,34760011924706101771681818),(1215,1139547611231748312),(1216,11326598117525976858630),(1217,9187528005075795230806),(1218,138555109933185),(1219,136355549806721),(1220,123153624596526),(1221,1400645875545718798),(1222,1974460),(1223,2072817),(1224,1135039057694302232),(1225,1499289),(1226,995414277253963912),(1227,123707340300424),(1228,1035891143059628115),(1229,1089997560506671187),(1230,15503745190),(1231,13208413754460270542886),(1232,1941680),(1233,968356393055764614),(1234,8634085096041432768608),(1235,972895731307430035),(1236,1117025214578606256),(1237,132505715417264),(1238,499769),(1239,138553498763357),(1240,94905289007684416478355482),(1241,3039547),(1242,1835103),(1243,100616455241779),(1244,35063091961344202671177750),(1245,15200693644016407478328),(1246,118210520342666),(1247,963872587053916246),(1248,316950433453554850310979813432),(1249,11437526291494759424041),(1250,1400645325454360590),(1251,2028448957264014187361744988487686),(1252,76171477315274567623032918),(1253,15533207919153485086776),(1254,113643749955256794804297784),(1255,10335928343),(1256,35063091961344752762634262),(1257,11142315338119445266446),(1258,119306676412550),(1259,13651153631026661179442),(1260,4685796227187843842207020426387478),(1261,18136064235226508149735438),(1262,9150422825756194070571),(1263,11437445227251558113302),(1264,11585325457051757240346),(1265,13208332681418425950255),(1266,3121467),(1267,31435871654542306642878486),(1268,18136064262251954405949466),(1269,7895891077217273716791),(1270,13651108582383788974135),(1271,1286289),(1272,136355885498585),(1273,3481963),(1274,32644945174212514352021530),(1275,12685009038),(1276,11585073225236054728730),(1277,13355929156954310008879),(1278,38689574254271261716135983),(1279,133055471313042),(1280,9150666051479267909830),(1281,931003754997875986706373214264),(1282,8006823787225169404044),(1283,1396207697464320022),(1284,14020088508102268911676),(1285,13577366650333239574576),(1286,118211594215559),(1287,20771641895409547803907950531781656610),(1288,995413729243439254),(1289,9150670557827942711496),(1290,1103501219409232066),(1291,1013429227600052418),(1292,1121520016837673154),(1293,8154433776310325674119),(1294,15200693644017212915800),(1295,14161199251),(1296,113643749955257344492765209),(1297,2744635),(1298,136903694680169),(1299,8486326530506415587462),(1300,684627416971264024),(1301,80273610948703),(1302,7674746338161263214731),(1303,3122240455364105195389349438561857214248787978),(1304,2028404386284037923460473700827142),(1305,16643981407),(1306,2028466291749552949036883760136210),(1307,15101198429),(1308,1013428677844312214),(1309,950344742788448351),(1310,136352059801752),(1311,1085491219483205826),(1312,10335953035),(1313,120956816359564),(1314,12214591542),(1315,10201325592),(1316,15101264077),(1317,1117016417008984216),(1318,1204366),(1319,1507505),(1320,15101296841),(1321,1532080),(1322,136355549880545),(1323,963856087936098331),(1324,34712091304462940674445777229089105203582569037853),(1325,119311374540934),(1326,123709823754385),(1327,4612231017210527285304),(1328,4722803383716721393696),(1329,4722789871818260496410),(1330,576519582350270546),(1331,563003285842837578),(1332,693282995252667918627511648273),(1333,247615514018863101733507317766),(1334,127007620407462),(1335,1121520016703504534),(1336,12618090910408166268950),(1337,13356005721448725102666),(1338,2028466291749516060052333485178886),(1339,1013429226861772953),(1340,16175136976),(1341,7674746351355872551052),(1342,499761),(1343,4722888963654916227154),(1344,1585329197751697440),(1345,84672462856331),(1346,1544765462205054998),(1347,106390195037559124553965600),(1348,27918336094),(1349,38690238350587407785787421),(1350,38690238350587407987572768),(1351,4722929496601989464156),(1352,15200693646216236204092),(1353,55919313100224310939861132),(1354,4722789853673566847002),(1355,8486475169637500256450),(1356,38690090763120168722120729),(1357,12618090910408166268998),(1358,38690238400127003955519517),(1359,118761685926023),(1360,11585118278274758623261),(1361,1441849),(1362,1950088878576943126),(1363,75264635363109005894017224),(1364,12282183827),(1365,4464634545523806421080),(1366,9335151509361906958493),(1367,232760536037143348928926007322),(1368,13208413754460270772294),(1369,2072760),(1370,8560329705974331408578),(1371,819741454247182390),(1372,9150666051479267770566),(1373,1121530463808970968),(1374,16980050095),(1375,75264118786712700272050370),(1376,1504253958830006342),(1377,127008090284167),(1378,15101296721),(1379,1103510016911671490),(1380,69521536631065378811347138),(1381,11811659833),(1382,15101239504),(1383,2842959),(1384,12322934004627232448586),(1385,1121528814205984976),(1386,1228827),(1387,1228939),(1388,648596970684858415),(1389,100953275899619970961358928),(1390,136905573990583),(1391,11677720622),(1392,837771247530205330),(1393,23287824478),(1394,1117025214175772872),(1395,1558304301049856026),(1396,96218408689806),(1397,132505983910093),(1398,221199),(1399,114852675792881974466011165),(1400,12765628835850359627802),(1401,15101263953),(1402,968389380887666823),(1403,38689094629935189449990173),(1404,14564352151),(1405,316950432973840415854866948125),(1406,13355827335),(1407,7158129430352400441490),(1408,2039991),(1409,9187573055923462799573),(1410,2028456387322249135360833805762570),(1411,120956816359563),(1412,1441949),(1413,67133519155187911042231414372339867682),(1414,8117522241875204046988),(1415,262474119589653374185372729350),(1416,123708816728209),(1417,127006881423399),(1418,127000640020519),(1419,2028466291749516060051783729364998),(1420,2535600816102142132265419658395682),(1421,616567590109659665876223049814),(1422,118761685704775),(1423,837755303000883335),(1424,1228815),(1425,136905372786896),(1426,34458075451054643992657947),(1427,1013431425616593053),(1428,819734303528853558),(1429,2028466291749552949036331521163270),(1430,4722929496601049923644),(1431,1540153),(1432,466993),(1433,247615514129584100224161562642),(1434,1666466560019808338),(1435,1261583),(1436,277331515939669829996165791810),(1437,8855450584058294853776),(1438,10067517575),(1439,1085463728873414798),(1440,2535581007851665260734022372622370),(1441,1974456),(1442,2028466291749552949036331521220631),(1443,1163287),(1444,188431),(1445,15200662114420969373776),(1446,132502896590990),(1447,221207),(1448,8296332500252484392701897606357010),(1449,1974459),(1450,114852675792886373922201692),(1451,111225898334040836727963728),(1452,118761685434451),(1453,132506923630768),(1454,136903694131257),(1455,136904298954965),(1456,3039579),(1457,12617965721),(1458,8117522258917835604108),(1459,11745411214),(1460,75264524660127665011499202),(1461,62128917282904),(1462,12550643854),(1463,1139532215182966941),(1464,118761685926041),(1465,4722911482203211546680),(1466,10066550799),(1467,8892393611251523592342),(1468,118761684885575),(1469,856719797112265680849350508615),(1470,1630361895557619754),(1471,132506990485680),(1472,13208337187768711651403),(1473,12619077197077225750535),(1474,132506722107537),(1475,842273196279382070),(1476,7674741834561635860620),(1477,916177787583101432530488442964),(1478,222108463186019),(1479,16174743697),(1480,118207567044679),(1481,111225898334040836526579789),(1482,1040455773099180175),(1483,1040450275608019079),(1484,12349530259),(1485,1085491220020101314),(1486,1657393389933232205),(1487,1044962122311057582),(1488,1085491220020125890),(1489,72846488431829688402452620),(1490,133055337078985),(1491,1089998117913944265),(1492,1089998115900416135),(1493,132506655137993),(1494,136905572950073),(1495,118761685434503),(1496,9187564044324886380738),(1497,8560329705974532849858),(1498,9298280542513307295960),(1499,76171514204273961841959128),(1500,9298280542513911234761),(1501,132506990543037),(1502,74962293182699961126068424),(1503,136904768684185),(1504,14905509701243808317480),(1505,6715258910908740976686),(1506,100063209406518),(1507,94905289007702009469853725),(1508,309519165923766777377276010522),(1509,7505115548278825726657081645686839),(1510,1950085030084952078),(1511,8929192521607073153170),(1512,8265109701964690702432),(1513,1035946125889290383),(1514,1035946125889290374),(1515,118207634554970),(1516,8523413684433464967302),(1517,8634085135073625366571),(1518,14429569159),(1519,14429937811),(1520,968357492902936600),(1521,127007620407335),(1522,69518621698681120282239015),(1523,599232499111764944048062873734),(1524,111829918476942290041921591),(1525,1878064824006098994),(1526,4722789847626051567654),(1527,11437499272096421175334),(1528,3652689535766555082758),(1529,128107534688406),(1530,1360113478899384337),(1531,136905573990457),(1532,599232499111764944048062873743),(1533,127008760782983),(1534,8929305058264664907793),(1535,995413729444282515),(1536,100615448510550),(1537,963870386017198219),(1538,8486511180284925698087),(1539,11585118260682304167978),(1540,84122774093914),(1541,1135040155125456986),(1542,114852675792886373922201660),(1543,703177750965524787600633831443),(1544,13651113095330943262770),(1545,12322888963682485272590),(1546,13577380161131920097297),(1547,38689426680315922522431502),(1548,1008885488952279121),(1549,1504264404458881038),(1550,1089968428347703312),(1551,11745304711),(1552,1562800753113382926),(1553,102816149790859),(1554,7932942210047644156038),(1555,6936818044912077586578),(1556,133055739748507),(1557,12282183833),(1558,1040455773099180166),(1559,12282282131),(1560,12013715603),(1561,102816552026166),(1562,1134992874514653275),(1563,1008891537675518010),(1564,1117025214511497392),(1565,14429905038),(1566,532377692250503800826799186058),(1567,9150287705671201398812),(1568,1116976276981891161),(1569,8892375602350840627376),(1570,8264979100320718872634),(1571,1441963),(1572,11812593830),(1573,1433766),(1574,1860038328519835662),(1575,1035927981665935530),(1576,25577393810342749760629556947743772732714110763015),(1577,34458149445222360280268834),(1578,12322906978081263190086),(1579,827014675118119710667733123086),(1580,14429692051),(1581,1013422628717961364),(1582,1504311683257548814),(1583,968374534997622918),(1584,106390194929471083826642961),(1585,968374534997680271),(1586,599227965676834866890716364943),(1587,968382784086392978),(1588,138548934877277),(1589,8929278042715825545322),(1590,9298248963432396005392),(1591,1089939837421527130),(1592,1135030815652741276),(1593,6936818044912077586583),(1594,8486321992267675230262),(1595,1035927975692394550),(1596,247615514129579597174290006026),(1597,819734300642893839),(1598,1532088),(1599,247615514129579596624601300998),(1600,12550520971),(1601,1507503),(1602,1532079),(1603,15101198425),(1604,96218677297287),(1605,138553297805468),(1606,103365838463119),(1607,138553566240924),(1608,15100256345),(1609,15100223569),(1610,1040428282691043463),(1611,15385147569556775780426),(1612,1013426478418247825),(1613,96768768532615),(1614,1062978720112394410),(1615,7969898747490334834833),(1616,8892344074404938547394),(1617,4722848419712995123226),(1618,8892285521561663324305),(1619,134705275666588),(1620,73148498561854702704287944),(1621,131957033476281),(1622,13355929156955920621615),(1623,1508732266602610702),(1624,2028448957263792763382466160500745),(1625,9150422813659485626426),(1626,9150548930945954291766),(1627,1433757),(1628,8855378519866314449039),(1629,136355549880529),(1630,74959009283906837427200087),(1631,1117025214175617200),(1632,1008923974476701785),(1633,1117015867252736089),(1634,84122774093878),(1635,1612345848116207654),(1636,131955691233424),(1637,1135035757280059467),(1638,675620217716523094),(1639,972895727415115923),(1640,8634085116382599127127),(1641,8929233021562488823895),(1642,96768768655499),(1643,74962293209700666021634218),(1644,9150670531986265079983),(1645,114908629901446),(1646,1085491218744885401),(1647,1080963972637270070),(1648,8486321995566612815926),(1649,1013428127618662594),(1650,10268844167),(1651,778327),(1652,15033810990),(1653,1507485),(1654,11812593806),(1655,129204831092790),(1656,529894558580072327507948527762),(1657,11438341497453474603046),(1658,13208386729564038815782),(1659,102265051635847),(1660,837755302665371783),(1661,1116996073896149144),(1662,132505111339184),(1663,16174940336),(1664,1134986279256858705),(1665,702640713217220636),(1666,9187577550725185028279),(1667,1121520016233693378),(1668,14027415690),(1669,132506990280809),(1670,16711606448),(1671,1135033558256771143),(1672,12282208403),(1673,1094475325906272403),(1674,7158129430351393734795),(1675,1117024664487215270),(1676,873798943158386822),(1677,9298276032309361516649),(1678,10537255051),(1679,11745337483),(1680,11745280145),(1681,648571678896660496),(1682,2072633),(1683,123617129694646055857356834),(1684,114852565094406981989916701),(1685,9150675058121249792105),(1686,9150639029324163661929),(1687,878302542450212950),(1688,11745280139),(1689,517250467903359839219810658547481989939234),(1690,9298249001915302977622),(1691,12323366352390885957719),(1692,1103500670391722134),(1693,8302030247998388715677),(1694,1089950282312196177),(1695,9298249016208954138736),(1696,1116978477884440669),(1697,1089956880120168541),(1698,9150404784419448447030),(1699,113643749955257346237980728),(1700,103367622207080622914215958),(1701,136903225057464),(1702,4612231017210527318076),(1703,1612345298024849446),(1704,11437499272096421175318),(1705,14497218655),(1706,824242304827080728),(1707,837748699420811279),(1708,9187564043226314096814),(1709,215419702899913913437641719833),(1710,123152483745867),(1711,8633913996085943459883),(1712,118761685925911),(1713,684626314707345437),(1714,4464548966684519170080),(1715,1504261105521393734),(1716,9150620988537844391975),(1717,13651108582381641228307),(1718,233104854622302),(1719,411077715929208769426107760378294489464838),(1720,138555110105305),(1721,10335936647),(1722,11437247068317056942099),(1723,411102476391045140756998798310193357996046),(1724,1974429),(1725,1121520015294005401),(1726,972892428745990278),(1727,827014676889007141744320053262),(1728,8634112112688173015079),(1729,747786514375139103323181146126),(1730,109412398870107956040917039),(1731,12617900177),(1732,4612194984015461482513),(1733,122408351372412926619615298),(1734,7895913608963064643670),(1735,123315045737123898500644930),(1736,309521584144385946649568280610),(1737,8560329705974331482306),(1738,15089981642828732096546),(1739,10537345171),(1740,50180425894264476946820393908146864162),(1741,1396217593001820182),(1742,11745312913),(1743,1058442681200525451),(1744,10537279627),(1745,7895994673756424454230),(1746,1121530462734844057),(1747,4722875442960160981024),(1748,1085497267669303441),(1749,8302007725600795762833),(1750,1013428676434567313),(1751,1013416579323601041),(1752,75264598474125007858049218),(1753,1013428677642829969),(1754,554661819743394718282082918417),(1755,96217402032263),(1756,45639163565483714431729690),(1757,5030592243526353851597226603413536),(1758,20872609920),(1759,614085967227338116651662868536),(1760,316941062064586814320378339350),(1761,104575662488404121520398365),(1762,13724936103172250427444),(1763,139102583144534),(1764,9335016318900250271795),(1765,1121528813467697346),(1766,38689094625413996025823243),(1767,1013430875457790097),(1768,38689869402176441069002778),(1769,1139544860908814513),(1770,38689205319406831364472861),(1771,2268328391496150371580856751687586150633504296027386470447),(1772,72845935070059668730036400),(1773,111225898334040836727963696),(1774,1360165705768886310),(1775,2028404386284037923464322595741730),(1776,1360169554059583526),(1777,871548477747684348347361656905),(1778,133605024940118),(1779,20771641895413477735140884063891873826),(1781,35559445345189189765202839916832440346),(1782,114852675792873176225456179),(1783,63143380649651840281404783688086634556),(1784,11693284386781009889967448670572247108837731328034),(1785,750256345950399233325103800362)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577046,get4 s2577046 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577046 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27cc29780551461 0x180c6b6853913fa 0x4bc0b880751aee 0x65c3e78859105e) (w 0x7046f989410322 0x2c6a02ac5d910ba 0x37ac301885f044e 0x176442e81c100aa)) (q (w 0x156432893d089a 0x21644178df11bc9 0x24f430185750f9e 0x8441398d7910be) (w 0xaac16482c70f66 0x219402a82a7055a 0x1dc410b8a0a80ab 0xd9c1c2838710be))) (q (q (w 0x117c25b84b91432 0x1a1c38f87491bde 0x11363f488310d1a 0x12e425d84831431) (w 0x200c02a89c89637 0x18cc40d89bf0fd2 0x1a040978cf280ab 0x6644e4c5ff0d12)) (q (w 0x5cc2d38db89aef 0x35de49e8d769b73 0x246c4fc8b4f04cd 0x379633286671242) (w 0x218411c81991aee 0x8e44e44de99006 0x2726432860110c2 0x2ec1e0869f0759)))) (q (q (q (w 0x15fc34c86f308a6 0x26e439489590986 0x5bc67980df0cf2 0x8446ee43c1825e) (w 0x9cc06f82cb02e6 0xf04229c9e912de 0x8e443289c91282 0x2fc21e0cd3510c2)) (q (w 0x15fc0df82770176 0x1a0414c8dd71796 0x17fc34489210e52 0x218411c89fd1512) (w 0x65c69a88650c02 0x366c16540bb8322 0x276c34582111236 0x4ec42a49418532))) (q (q (w 0x9dc26189d09373 0x183430a86250de6 0x37c4a081bf1372 0x4bc0b8816f00ea) (w 0x8e43e78859105e 0x1a6422588549283 0x1a1c39587490afe 0x8e44a089f90d16)) (q (w 0x10dc4f5444b90c2 0x217c2008a3f0b7a 0x117c29c84b70972 0x23043a486990bda) (w 0x70414c868b0d0e 0x1a1e30082391062 0x218411c8de50781 0x64422580ba8783))))) (q (q (q (q (w 0x37a434383c1032e 0x2194300880310c2 0x2fba05dc8631a6a 0x217a1e0c1991b7a) (w 0x186423f8509147e 0x100437a84b70976 0x16f42dd81c10986 0x1ca439c829f1796)) (q (w 0x7e433c89431242 0x20c43e7885917de 0x8441e082ab0472 0x2cbc15687b30592) (w 0x21843008d35054e 0x2d3c54a41f990ca 0x2f2c26181c111de 0x1804430823908c2))) (q (q (w 0x186437a893d10ca 0x2cbc1e081f90322 0x180405d82a70556 0x21943e7885910c6) (w 0x379205dc80310c2 0x295c40d41f98472 0x180c42f84531af2 0x21940cc81f91aee)) (q (w 0x15440188610472 0xf064df881b0fd2 0xb2c52b827313d1 0x1d40ff82111612) (w 0x112e11c81f91b72 0x37c3798b0b11dd 0x4f4395816f0c2a 0x1a243ad812f1372)))) (q (q (q (w 0x65c11c87cf105e 0x112c42a893d08a7 0x206c02a88610782 0x11864df87e91006) (w 0x11840e0844d0531 0x200c430823910ca 0x18cc02a80bb0782 0x113640d89bf0fd2)) (q (w 0x133c5b48bb5096d 0x180c42f898309e6 0x216c225818f089a 0x218443288310782) (w 0x1fa402a80bb1006 0xf064df86331036 0x158a149c29317e9 0x1cac38c857d0bca))) (q (q (w 0x24f4301875b1196 0x20c458d83670986 0x112c29085de8897 0x6640c886250c9e) (w 0x89430187710526 0x1ecc1088d7910be 0xa9c15682ab0592 0x218411c80bb0782)) (q (w 0x2164432863300aa 0x1fa4401881b0f9e 0x4f442a4055937e 0xa4e2e980548177) (w 0xf062be8dc50b01 0x193c225c7350986 0x3732226c6250c32 0x2dc1d68615037e)))))) (q (q (q (q (q (w 0x1ca42be85810b2a 0x15f2230c69f1512 0x1bcc0c684c30b2e 0x18ce13986dc8bcb) (w 0x27f4343c5d510b9 0x206c14988610472 0x26fc3f489b51006 0x1544c7885f0c16)) (q (w 0x1444100469f90ae 0x25062ff866d152a 0x17fc3408b2f17dd 0x260e15388630c12) (w 0xa124dcc60b0fe1 0x192c6b7868501c2 0x7fc00b89b90a02 0x9cc3f582510332))) (q (q (w 0x1a0438c8bef04ce 0x182c2ff88cb0cda 0x260c2d9898f10be 0x66414988610472) (w 0x206c3e78859105e 0x1544df87e91006 0x1a7c1538857136a 0x3c621380f0802f)) (q (w 0x215c34f89831b8d 0x15440d8803136a 0x1a4c09882b0850b 0x189412a80f08563) (w 0x2cc002860d0c6a 0x1f3c42c882f1aa2 0x1d6c46085ff0d02 0x2a5405d89ad0c12)))) (q (q (q (w 0x1643082390c12 0x130c2bf8d270de9 0x1ca42f28461016e 0x2cbc47740b39512) (w 0x6fc2f286150166 0x218411c80050382 0xa140cb81910ba6 0x218c3048a890e52)) (q (w 0x206c3e78859105e 0x1544df87e91006 0x1a7c1538857136a 0x37244014005802e) (w 0xa1637a844a81e3 0x18640db81bb0fe1 0x9444a081c1050a 0x1f3c42c826104ce))) (q (q (w 0x17fc3408a890e52 0x6de30588cb0e32 0x7f4142c2110591 0x216430c444b8a22) (w 0xac45f844618f9e 0x1cd41e080bb0c96 0x112c6e0825108c2 0x200c3e78859152a)) (q (w 0x1ca42d982a70bc2 0x2a2407885ff0cda 0x94405b8d508177 0x15fc26186f50c2e) (w 0x6fc22682550afa 0x65c0c880bb0382 0x3c41498861036e 0x2a242ff87290d02))))) (q (q (q (q (w 0x206c3e78859105e 0x1a7c4da85e11006 0x26fc3f480170b66 0x144c7885f0c16) (w 0x12e2002c85700aa 0x372402a40178722 0x376205dc81b1006 0x89c42f40f187aa)) (q (w 0xac60e08686836f 0x7ee14c8a7d03f5 0x84416482bd14ad 0x4bc0b8807503fe) (w 0x248415881fa8783 0x98433e8679127e 0x114a0fdc7e91006 0x1792158c19913fa))) (q (q (w 0x23cc0df80b30c2a 0x1d40978211152a 0xa9c0b9816f0592 0xac4394866d01be) (w 0x24f454485ff11de 0x1f3c42c882f10aa 0x65c0cc886110c6 0x1fa440181fb0322)) (q (w 0x27a40fc83c08167 0x263c42f41f99006 0x349443180b30c0e 0x26fc40d80bb0526) (w 0xa2c6d240b380aa 0x7ee2e384b68177 0x29b449b42b19ba6 0xaec16482c70562)))) (q (q (q (w 0x7e40c7819910b6 0x200c41887610472 0x262c5f741f990c2 0x66427b885a8783) (w 0x1dc403f83c1031e 0x24dc1128321062e 0xb2416382110562 0x20c43b081f9054e)) (q (w 0xa4c69288611006 0x26fc3f4881b0166 0x30b2002c00500aa 0x7046cc40558992) (w 0x15c42a88bb08167 0xe2465241f98ade 0xa62158c1f90527 0x119454043c18382))) (q (q (w 0x113626085808897 0x15c2229c7150a89 0x16b21c7c515071e 0x239a1efc16707be) (w 0x1b041d7446189fa 0x15c6045820a8aa3 0x12da2bfc33113f5 0x12e41c386859432)) (q (w 0x1a1c1c689368d0f 0x28fc58d46938ec2 0x70437d469f88fe 0x1bee1c689048d83) (w 0x1f1238ac2bb1161 0x7f239ac7c10b26 0xe944eb47cf80fe 0x239e39b88048fe3))))))) (q (q (q (q (q (q (w 0x21ca4a0c9810481 0x13da4c0c8ad08ca 0x2a04452498385da 0xb3416883f09317) (w 0x7d410680c29373 0x7d61088075031e 0x25060c480b91281 0x278a4dfc3a514c5)) (q (w 0x274637c89c985ea 0x27ae0f781e71201 0xbbc204836f12ad 0xddc1ba877c92af) (w 0x29b6301887c93f7 0x2052585c4651659 0x1b0c31b4b2d91ce 0x66417a88da8d87))) (q (q (w 0x2ec603f877e965f 0x2f2e3c184650ee5 0xb444198a651081 0x6646578c12994b) (w 0x27e44d98be8995f 0x135c26985b89367 0x174628985d099e7 0x34962f583451671)) (q (w 0x349e16d82d509e1 0x234c4bc833d08b5 0x227a6b7c4631512 0x2c642b24d7793ba) (w 0x22a423389be9b37 0x2ac26d2c8630f86 0xdbc6f14db985ea 0x116c12f84589b7b)))) (q (q (q (w 0x331e0cc8cc684bf 0x37061ea83dd024d 0x5ae07b808902d5 0x2992541c1411505) (w 0x160262acc5507ca 0x24d26e2c239074a 0x371e43487d11066 0x1f6444488451269)) (q (w 0x280e1b38a029b93 0x202a6e6c1ef0ad9 0x4f430a4dd78e8e 0x37761768bd89bb3) (w 0x29d26ecc13b1bb1 0xe7c4e34de386d2 0x37a60cc8cf49bcb 0x115629884550b01))) (q (q (w 0x37ae450898f1135 0x37be44884970ef5 0x37c641184970ed5 0x208c4138d471055) (w 0x37d627e8cc69be7 0x22b43e18bc710e5 0x340a6fbc82b113e 0x37e646a8d011516)) (q (w 0x37ee3058605114d 0x37f641381c11135 0x1dd460c807f0cc5 0x66e0cd88269bff) (w 0x1dc2356c6ad06c1 0x217c3d988651b6a 0x380615988b09b6b 0x224a701c38311a9))))) (q (q (q (q (w 0x10744154e0585ea 0x1e0420e87629c0f 0x382625584ad06ee 0x382e1bb8d231a05) (w 0x38363c9817d0ee1 0x358c3c2817d0ec9 0x1e9420e88ac9ac7 0x381e703878c9c1f)) (q (w 0x3402708c4750f85 0x340625784ab08ca 0x384e45384750f7d 0x385670484651c1d) (w 0x385e3d2840d10c9 0x3402708ce111159 0xdd445f4d019c2a 0x385625084ab095a))) (q (q (w 0x1e9270cc07f0ee5 0x2f2c0be879508ca 0x330c4fd87551c37 0x5e43df4e1d8942) (w 0x38865b58e1f8f3e 0x388e22d8e1906c1 0x21944318d350bdd 0x5941ee80da9c4b)) (q (w 0x89c4fd4e2782be 0x8941614e29844a 0x38ae58487bc8587 0x31823a8c3cb0ea1) (w 0x38246808bcb1882 0xb0e15c82c29883 0x31861138dcd0589 0xff21ebc3d70b1d)))) (q (q (q (w 0x9e0238027064e 0x1dfa193c2e90891 0x17c29a4d0186ee 0x152c2b684eb014e) (w 0x756115806b03aa 0x23dc17583b507fd 0x152c2b7856d0712 0xe3c01381d50026)) (q (w 0x75611589690352 0x217c42d8d351555 0x228a1c4c8631986 0x22821c7c8a714be) (w 0x33321dac82d0382 0x297a716c2490352 0xbb437e4e2f84e6 0xe3c45246fd81be))) (q (q (w 0x1df463688c8871f 0xe3a464c78111ae 0xddc6264e3186ea 0x232c4dd4c4d8dc2) (w 0xffc18c84489377 0x13f44dd4e3387f6 0x3116622881c9c6b 0x34e64f88d390b59)) (q (w 0x1ce41bd837f0ea1 0x232c6b28a611556 0xfd452d475189fa 0x366c2b14a5b8062) (w 0x226c69f8c109acb 0x14e46354d9b9146 0x22442c98c0c98d7 0x30364498899112a)))))) (q (q (q (q (q (w 0x384a71bc539151d 0x298446a88c90706 0x36d2464c8cb0e72 0x16cc25088c90816) (w 0x12844d78dba9193 0x36ee6f8881a9b6b 0x38247078475187d 0x232c3708d631bf2)) (q (w 0x1e7c206885e9be3 0x1d941c187be9bf3 0x384e504886e9c13 0x217271ccbc7055a) (w 0x387446a4cd199a2 0x103440d4e1d93f6 0x2a2c7044e3b8f1a 0x380c4534a8b91aa))) (q (q (w 0x2daa545ca8b0f06 0x36d470f84a1135e 0xb2a6dac4a11986 0x2140314e03844a) (w 0x38f60828b3c80c7 0x30ea71fc5931555 0x38845304e4198c6 0x249c54689229c43)) (q (w 0x1bc438b841d02fa 0x24c414482871452 0xae47134a8d9a22 0x390e0a0817100ae) (w 0x2fea722cd11050e 0x37bc70645898b12 0x36ec14f8c410382 0x232c48b86210dc2)))) (q (q (q (w 0x17642c4875d0bfe 0x5bc0978289050e 0x5cc0158271045a 0x24c47228a8d020a) (w 0xae40e382c88b13 0x36c172848b038f 0xff439683b30892 0xa2414384a10b12)) (q (w 0x4140b9802d1a22 0x11264988e45151a 0xffc71984ef07ad 0x358c4d78a6087af) (w 0xa242508cc30892 0x13d22c4c931050e 0x3734164458d8b1a 0x16c0484a8d844e))) (q (q (w 0x5cc02d8b1f1b77 0x16240848def82de 0x30ba224c44903e2 0x5220d6c009035a) (w 0x17046fb458980b6 0x1bb437286211182 0x13ec2b783670952 0x27bc4d78a8d03de)) (q (w 0x197c13984a11986 0x23dc54646e58456 0x39041db8c2f07fe 0xa1c2ec86e50212) (w 0x1b9622489310512 0x29c0558323008d 0x27bc1438db48ddb 0x24c414486e50892))))) (q (q (q (q (w 0x40c1eb8c2e91ef 0x4247208243076e 0xa2414384a111ee 0x1baa1ebc4491262) (w 0x23de35f86f11c6a 0x5c402c82250dd9 0x1b9447b8db5810a 0xf5c0d68e411986)) (q (w 0x12840f884491c7a 0x24c4144828704e6 0x1bc452f892687af 0x280c70844498dbe) (w 0x232c53088d50e72 0x22a425188728dcb 0x280e41588ad0f86 0x128466182270dc9))) (q (q (w 0x9cc14382891ac6 0x36ec0b946e59262 0x38ce0848e1182de 0x38cc372cd790dc9) (w 0x39160f883d71752 0x390e6888e430891 0x390c545cd631515 0x2ea47198cc31c8a)) (q (w 0xa1c13984a103e2 0x39161eb89310512 0x6b45fccbf902e5 0x1b9470e4e478212) (w 0x7c47228e471986 0x24c414482870942 0x267400946e587ae 0x21ca70ec0ff04d6)))) (q (q (q (w 0x330c09789bb1b4a 0x7542ef4da58942 0x5bc6d28e41185e 0x13ec37680851c3a) (w 0x9cc6bc8a8d03da 0xf5c4988289050e 0x1b94115865f1c7a 0x2140d684489b4b)) (q (w 0x391c66181ed0dda 0x7c432f822b1b4a 0xa2414382730942 0x1b9471e83d71262) (w 0x390c7208cc29b4b 0x388270ece3d1a22 0x1b946d28e1d135e 0xa1c2508cc304e6))) (q (q (w 0x39161eb89310512 0xbb42008e3112e9 0x26bc06683ff07f6 0x39040b7817300ea) (w 0x369470e8e450212 0xa1c14483d70dca 0xf5e250893104e6 0x1b7c60086c71245)) (q (w 0x1e02363c0ff01be 0xa840ba46e580fe 0xa860d48bfb04e2 0x2f82050c0230141) (w 0x3e46aa497581f6 0x34be0078d2e97c3 0x370a609c49f1825 0xb7c66e4d55892a)))))))) (q (q (q (q (q (q (q (w 0x2e4e3018b9299bb 0xe62543c499150d 0x18246de43998c0e 0x2cee1e68b3a9b4b) (w 0x364259cc4d51671 0x246be4d918316 0x150626a85409afb 0x114a6dec1891bbd)) (q (w 0x126c6bf445389aa 0x28c60c48a308937 0x2cba585c6051615 0x12743904b2f893e) (w 0x127e24f8c548e43 0x19262ac6011ac9 0x44697406582ee 0xc4e17083129a5f))) (q (q (w 0x3692543c609150d 0x127457844998932 0x196618f865895e3 0x25b26b2c4d71b21) (w 0x8a4158496d8c06 0xac624a8b0a8453 0x309212fc49d04bd 0x4245ef816f0542)) (q (w 0x12561bb83608543 0x5ca585cb5307ad 0x30965ef816f18ca 0x224a632c1051a31) (w 0x1b1a68cc8a51b36 0x5bc04280f91986 0x1b1e71e84a102e2 0x1b7c29c8593151d)))) (q (q (q (w 0x1bc438186eb124e 0x38f43638147028a 0x2f840bc86ee8d8f 0x5c40b78aa9010a) (w 0x330c5454be19c7a 0x7a41644a8b8942 0x50c15a8d111c4e 0x2c2c5458d7f850e)) (q (w 0xf5c49882870512 0x1bbc0bc8a289517 0x1b1c5f08147028a 0x1b1e71e84a1135e) (w 0x389c04ec09d0591 0x50c15a8d1102e2 0x2c2c1eb8a8b0d8e 0x177449882870512))) (q (q (w 0x1b1e1eb85db07ae 0x2a2e396802d179d 0x1b1c0848c2507ad 0x348a1ebc3d70bb6) (w 0x23544758e090706 0x2acc1eb46c794c2 0xf7e1ef85fa9617 0xaf416481eb03d2)) (q (w 0x1c54530845f0d8e 0x1e32363c4a11986 0x12a25e7c76b02fa 0x1b841ef845f13f6) (w 0xb240f581e91196 0x1b1c38a8d63057a 0x128458582871986 0x2cdc47943df87ae))))) (q (q (q (q (w 0x263c1ef46c7825e 0xaec3a743df87ae 0xf7e1eb83df1617 0xf7a5f0c21711e5) (w 0x1ef21efc3d70ba6 0x30964fe86890272 0x391c5d487151b75 0x4240b781730bae)) (q (w 0x2e6413789a29a47 0x4240b7817300b6 0xf7c2e98d2284df 0x21ea1ebc1f107ae) (w 0xa041c043df8a72 0x15842b2859f0b3a 0x21ea140c5b90b82 0x176443d43819bfe))) (q (q (w 0x348e03f88f29733 0x1e9248ac9150f29 0x13ec6ed4d918822 0x37f410b877a9b37) (w 0x35fc1634da58382 0x9cc4984dc3856a 0x377e6d089289bb7 0x264c6618e2f1261)) (q (w 0xf5c440887f1106 0x382656684469bff 0x38be1ca8e1d8976 0x24c46bf8e31991e) (w 0x35fe6ff89931496 0x3522717ca4b1c5d 0x1d7e3d288750ebe 0x38ba722ca0b1049)))) (q (q (q (w 0x35fc2ef4e49991e 0x39264c98e489c97 0x389c0a083390a69 0xb240f581e903be) (w 0x392c7248d110572 0x13346ff89931496 0x3926659881a8673 0x38c2224ccbd0891)) (q (w 0xb240f48a4b1c4e 0x32cc48a8784997b 0x164c4a389158822 0x35044df475f8ebe) (w 0x1d7c456894790e6 0x37c13584f705da 0x16c64781730a3e 0x112409782730282))) (q (q (w 0x128a28fc2731752 0x1ecc36c86210e92 0x50447685ff1196 0x219440d88551222) (w 0x2ea44c98cbd0a3e 0x37fc6bf83391262 0x297c2c989148a3f 0x2456108894a8ebf)) (q (w 0x24524a5c46f1a99 0x30bc526818f00ea 0x323a28fc2c90a3e 0x251a48ace2f0572) (w 0x252c3d949478ebe 0x219443188550572 0x147a4dfc2a71297 0x147e6ff8993122a)))))) (q (q (q (q (q (w 0x14243a482ad14b1 0x232c46887c10a0e 0x228c2088e431376 0x218445488291156) (w 0x21c442487db0f42 0x2ea449882730a3e 0xce64c98d7f0672 0x27c165451f9c02)) (q (w 0x3e4143899702e6 0x245609c87c4813f 0x296640e846f0f59 0x25b438f884118a9) (w 0xe940a74cbd9ada 0x53e4398d411056 0x141c1b18a3506c1 0x10443ae89bb122e))) (q (q (w 0x22b43d288a710ea 0xef44a387df111e 0x2bc55482eb025e 0x2141b384490022) (w 0x323c3768a7b00ea 0x292c71e89ef03da 0x9cc45889bf0582 0xce404f851f1262)) (q (w 0x7b437644499bfe 0x167c58c8aee928f 0x232c46889bb0e92 0xbac208846f077a) (w 0x22ac45188710f82 0x1e8443088a91052 0x1124424884b0fb6 0x24c413989ef191e)))) (q (q (q (w 0xce404f8a4b0a3e 0x27c02243399bfe 0x33744cb81730046 0x263419c409f81f2) (w 0x1f0c0a788ac81f3 0x112649780f8829f 0x104428fcd0b1375 0x7bc0a7875f0f4a)) (q (w 0x26ac704475f9af2 0xa9c3af894a9357 0x10440f7851e8ebf 0x1d7c3d088611152) (w 0x2d4c04f82730582 0x112407c8dff0672 0x15cc1928e1c81f3 0x297c68d43398976))) (q (q (w 0x26bc6a644499376 0x147e440887f1106 0x2e6a3afca770975 0x26fe25b894b886e) (w 0xe4411589ab0975 0x3e658080f89357 0xfbc53882f510d5 0x1e6c69b8794946b)) (q (w 0x100420884bb0f3a 0x1b941b38c129a17 0x100468584bb112e 0x2acc07c4d0b946a) (w 0x142427e80b29a6f 0x26ec43d8597127e 0x330c2ea8dbf0eba 0x21dc43f887d103e))))) (q (q (q (q (w 0x208a059c8810fa6 0x13ec27e82ed09e2 0x32cc40e85c11536 0x35fe40d882b104e) (w 0x27c625b89f11ba5 0x6b45fc80df1a15 0x1d6c4a2875d122e 0x2cc0f885d5044a)) (q (w 0x175c12c83d70422 0x9cc14380f90592 0x9ac6f04bf99a6e 0x2bc442e4d0b831e) (w 0x345c5fc885514ae 0x25e4242845f1a16 0x35fc3ae893f1512 0x232c39c875b128a))) (q (q (w 0x2cc4f885d5099e 0x175c12c83d70422 0x9cc14380f90592 0x2ec447940b39a6e) (w 0x24fc0598829113a 0x175c2ea82250eba 0xaec07c82c90422 0x2c2c07c898f01f2)) (q (w 0x17641c040b381f2 0x220c43e881f044a 0xb4c32d40f98422 0x361429781a3067a) (w 0x68e29c81c11416 0x1424283837d1269 0xa044b6859f0b3a 0x32cc3b588251442)))) (q (q (q (w 0x208440b87cb104e 0x206c3c6882b105a 0xe0646587390e32 0x13f4283859d0345) (w 0x23446798d1b0a12 0x232c39c87191376 0x1d7449f8a890e0e 0x1e941b3896c8347)) (q (w 0x68c20084110976 0x14e433d8d848cb7 0x2fb432d88ad112e 0x1c1c46587190382) (w 0x104471a465b9512 0x196c44f879d1122 0x217429c83988cb7 0x196c432886310b6))) (q (q (w 0x314a32dc8cb0e32 0x361447d88f909a2 0x1fc3c1467b8a72 0x232c3a487190cf6) (w 0x23cc26c8a890e0e 0x2fb40c2875d127e 0x23cc3728b0b8382 0x1a825fcc75d127e)) (q (w 0x141c0c68c5506fa 0x26ec2cf859d0a12 0x1e7444384111442 0x21743bd87d71082) (w 0x196c5fc889f1142 0x232c39c871904b2 0x1df4691889a86fb 0x1d7449f838106fa))))))) (q (q (q (q (q (q (w 0xe061bc8c1286fb 0x15d411285d906f9 0xa1c2ed80f90422 0x2cc16482c704e6) (w 0xde433140f987ae 0x2fe633d887a8cc7 0x226a07cc98d01f1 0x3872685c82713fa)) (q (w 0x296464780d106ce 0x79c07c40d1905a 0x34de4dc882e9a47 0xc24528845f1a65) (w 0x207c15380d09a67 0xa1c412882707ae 0x348c16585db0572 0x2822068c0b301f2))) (q (q (w 0x170439d895914b2 0x1a826bfc82d04e6 0x3594504818d067e 0x1d24383859f0b3a) (w 0x141c4658a8911a2 0x34410a8d7f09fa 0x209c4128cb30572 0x20b441088170f96)) (q (w 0x9cc153881b1056 0x348c16585db050e 0x68a068c0b301f2 0x220443d8cc11616) (w 0x23fa0d1c25906fa 0x21e4440887b1982 0x1f4c5fc437d8cb6 0x62433d465b9102)))) (q (q (q (w 0x34cc53d4b0b93fa 0x26ec65e850906ce 0x2884208859f0b3a 0x21743eb88410f3a) (w 0x1d2439c87191616 0x196c54487071196 0x1d2438c837d09b2 0xdf654487071196)) (q (w 0xed432dc6c70539 0xdf46fb46c79142 0x15d41eb82590346 0xae436381ed04e6) (w 0x2a24490875d127e 0xa1c05985db01a2 0x3e41538d230596 0x226c6fe865a8347))) (q (q (w 0x2a2449082a70346 0x176c068875d127e 0x23d20d1c0b301f2 0x361447c80b909a2) (w 0x14e44fe81c1053a 0x196e23c8aee86fb 0x6342838b190d42 0x10442cf859d1376)) (q (w 0x221c715879d1442 0xdf442e87d71082 0x248446587490e72 0x37da1beca890e0e) (w 0x2c92363c5db0572 0x28844fe829d049e 0x219445083b50f4a 0x854363837d111e))))) (q (q (q (q (w 0x9cc153857504b2 0x24844658739050e 0x3e416585db1512 0x6e447a42158166) (w 0x10442cf80b91376 0x342c3cf8a21053a 0x229c42f88891bfa 0x24840d18215114a)) (q (w 0x3444658a890e72 0x9cc153857504b2 0x348c16585db050e 0x26ea068c0b301f2) (w 0x29ea0d1ccc11176 0x1a8210ac4bb140a 0x3421bec18d08f2 0x3e2068c0b30bb2))) (q (q (w 0x1ab42e046c7925e 0x2a3440e84fb0662 0xd9c1c8876b00fe 0xb0465981ef0672) (w 0x20943638273050e 0xf5c40d881f1056 0x3442ed85d901f2 0x32fc06843398166)) (q (w 0x1ab607c86c70582 0x219c6bc8bc70f6d 0x295a497c88310f6 0x23cc3a68e19093e) (w 0x1d7448b893f0382 0x2174208879c893f 0x10441098762940b 0x1d3405c8a5711ea)))) (q (q (q (w 0x27f40e0849f049e 0x135c25b845f140a 0x13ec4dd85bb0802 0xd9c6bc8a8d1bee) (w 0x24bc5d589ab1c3a 0x2a2439c89210d5a 0x15d41eb82591196 0x3442ec85db054e)) (q (w 0xa1c13983390166 0x21b2068c0f90d8e 0x21aa07cc9fd184a 0x34219cc7bb0272) (w 0x345a059c0b30ba6 0x38fc43c40d1834a 0x127e441887f10fa 0x1ab640d840b103d))) (q (q (w 0x1b1e4dd84491a55 0x23d642d84110f35 0x24be44c82ad1819 0x1e924d5cd9110c9) (w 0x295e3c287a11a52 0x1e12194c3290089 0x2c2e6598411055a 0x2c2c3d982ad1035)) (q (w 0x17b423787349037 0x1cd62f68c6f0be2 0x345a585cc8519d1 0x2c2a592c1a5099e) (w 0x358c4644b0b8166 0x127e661808b093e 0x27dc24f814f1151 0xa1c0f0893b0712)))))) (q (q (q (q (q (w 0x32dc10d82c90596 0xe260598ce91616 0xe2452580b30131 0xa1c52740998436) (w 0x2665298dc30132 0x53e454814f10c5 0x127e25d8cdb0259 0x2326059821b0185)) (q (w 0x295a363c6c7071d 0x1d647128cb30822 0x1b1c20084b708be 0xe2415c814f054e) (w 0xa1c13982c90132 0x82204cc8c90596 0x26406881a50a66 0x26605980c31192))) (q (q (w 0x89c1648cd90185 0x282204cc0b30132 0x100440d88e5057e 0x38d427e8a051356) (w 0x220c205886481a3 0x2824341855e829f 0xb244ac871f054e 0x1704108873b0e82)) (q (w 0xafe27e853911fe 0x86c1c4c1a51891 0x29846c5818c8a67 0x142428387d5107a) (w 0x170471a81a30b3e 0x33cc64182731b7e 0x1d6666188cb0e72 0x30c3ac8da71101)))) (q (q (q (w 0x22623acccc30166 0x223c45688830ea2 0x2642ba875910a2 0x1cdc43747519986) (w 0x330c3a888a710fa 0x22c71e89468ea3 0x1d666b1821f0592 0xb2c44082730345)) (q (w 0x22ec29c85610422 0x68e465871910f6 0x30c0d18cb70eb1 0xb0c3e241a38166) (w 0x23c40bc82730f06 0x220c44c87a51c6a 0x1b842ec81a3115a 0x1d4466180991196))) (q (q (w 0x387c4f7877c8347 0x68c3cf887d02fa 0x320c06141a38ea2 0xdf457742c38166) (w 0x20f441187bb0fe6 0x141c2cf859d0faa 0x17042de8e350a12 0x1ce467982c304e6)) (q (w 0x2642ed88cb0e92 0x1d466a08aee86fb 0x20ac44f87c30a72 0x9cc06888f48eb3) (w 0x17643ac82c306fa 0x2642ed88cb0e92 0x9cc068437d8346 0xdf445688990586))))) (q (q (q (q (w 0x176c46587490bb2 0x30c65b81a30132 0x14f432d40d18166 0x17042cf859d0a0a) (w 0x1efc16182731442 0x1f6446587490e72 0x209c44988a7108a 0x2642ed85d91136)) (q (w 0x217c452879f0822 0x2cc0618cb701a2 0x3441438c8281a3 0x34605980c30a66) (w 0x68e11089a11351 0xb0e06880b30186 0x33546328d130439 0x30c11081a5133a))) (q (q (w 0x26406880b30586 0xbaa068c26f0133 0x11fc5d2854305aa 0x87652484bb096e) (w 0x2dca161c8af10f9 0x220444185931176 0xeea1bec87f10fa 0x2f7c6318bd31676)) (q (w 0x264084837d02e6 0x85c3bc465b84e6 0x37c432d47599126 0x2f7c0b78e410286) (w 0x176c04c810904de 0x196c1438c7c8cb7 0x208c49787ba8cb7 0x26410d8e469037)))) (q (q (q (w 0x12ec1be483d8cb6 0x1e842af841d06ce 0x100438c859318d6 0x232c39c85bb0d8e) (w 0x130458e8ab09177 0x13f445d88ab1142 0x1d6c37c82870132 0x34413986c70802)) (q (w 0x22f410e881a9177 0x206e20088cb0e92 0x1efc29e8479151d 0x105c119821d0a0a) (w 0x346441388bf0b76 0x229c69f889b0f3e 0x22ec45187d9108a 0x1ce439484011036))) (q (q (w 0x2644658a890d8e 0x34414382730cb6 0xf2c2cd8934843b 0xab457785ed067e) (w 0x141458487c28a0b 0x21343ee850109fe 0x1d242608539111a 0x14f66b689f31196)) (q (w 0x14ac29e8b8111c9 0x14e426088d913e6 0x225c415889f1ada 0x87445488ad114a) (w 0x21aa10ec65b107a 0x220a29ecaef08de 0x10041b384bb07be 0x13f471a83990aca))))))))) (q (q (q (q (q (q (q (q (w 0x22421ccc8cb0e32 0x1f5444c88230cf6 0x1c643a487070732 0x30c1eb88cb1512) (w 0x8742ba865b0436 0xe66068821104e6 0x26ba134c26907f5 0x12ec1538a090572)) (q (w 0x1d2420083670592 0x9cc4658e3511ca 0x206e27e839901a2 0x2a8441ec22d0b1d) (w 0xae424987bd0766 0x21b41648a49096e 0x10742dd887b0b22 0x38d431087390802))) (q (q (w 0x20943ce85ff1196 0x196c34a80991036 0x3441438273043a 0x9a240dc4fd0732) (w 0x12dc15c84930766 0x220c2c882c91492 0x1ce42008e0f0b76 0x13f440d88cb1c6a)) (q (w 0x9cc10e86950132 0x8761cc80d1050e 0x1d2429e8b090f75 0x208c44885391196) (w 0xe6432d821d1132 0x4e4293874c843b 0x229c156886f08de 0x25e446587491136)))) (q (q (q (w 0x1d461d42699512 0x84410d80c311e6 0x9a43df82b90592 0x226c41385ff0cda) (w 0x87632d8099043a 0x2fb2134c7510f85 0x30c6bb8d8509ba 0xb24108821b0ac2)) (q (w 0x27cc3a482690572 0x20ac6b688cb0e3e 0x22b4452889f0a72 0xe6609c8af084d3) (w 0x196c10e8269112d 0x9a61ca84ba843b 0x20a42c988dd1be5 0x379c2af44dd84e6))) (q (q (w 0x22cc45a85bb0aca 0xab46a6453d89fa 0x107c29e88950f76 0x12dc1b3845f14ae) (w 0xa1c1eb837d0976 0x1ce413986c70802 0x236438f88cb0e92 0x196c06884dd1ada)) (q (w 0xff41958c5c86fb 0x7bc03a826b0a6a 0x73c164820b0412 0x245c1be80c30436) (w 0x1b1c20084cd1ada 0x3441398099043a 0xab422f8d4c84d7 0x22fc45187bf096e))))) (q (q (q (q (w 0x1374363840104d6 0x196c068828704e6 0x21d4195862684d7 0x84416481e10a6a) (w 0xd9c466845f0aca 0x25e444184bb096e 0x2a2438c84011c1e 0x1f1445588cb0892)) (q (w 0x9ac4538d1b105a 0x9cc10e865b099a 0x8742ec80d1050e 0xdf665b8e4684d7) (w 0x176432d826b0132 0x1884501426b843a 0x25e446587490bfe 0xdf4135865b1512))) (q (q (w 0x8742ec865b0132 0x207c156851e843b 0x198a135c8830f6e 0x27fc5cb437d842e) (w 0x5cc7208dbb15ea 0x11260848bdf02de 0x28e226ec099043a 0xe1c4b48c99142e)) (q (w 0x147c0f68a7a8a3f 0x9ac64782251162 0xa1c5d481091c66 0x137406183d701a2) (w 0x2c7a068c099043a 0x35c42c7426b80b6 0x40c12183ff09de 0x9ac66683b7185e)))) (q (q (q (w 0x4240b7817300b6 0x3442ed810387c6 0x874299821d0132 0x2642ed844881a3) (w 0x5046664243843a 0x2ea40848d1102de 0x34410e809907c6 0x163413842438486)) (q (w 0x2e5c0d483031956 0x5040b98ccd0e5a 0x4241378d1102de 0x26412181a987c6) (w 0x822068c0d1043a 0x14cc06842438436 0x2ea471940d1843a 0x6a60d48102843b))) (q (q (w 0x342135c40116b1 0xf5e04c8e4716a6 0xa82224c46f1a51 0x30ba150c5dd099e) (w 0x177c10e8e2d03aa 0x5cc143805b0542 0xf8c084826f02de 0x756068809907ae)) (q (w 0x5bc0b981ad0b11 0x2640ea85db0212 0x40a0d6c0d11af2 0x6b42ed826f9af2) (w 0x266068809903aa 0x2620d6c6d915e1 0x8841c480d10346 0x175c04cc0d10132)))))) (q (q (q (q (q (w 0x30c72380b281a3 0x34604c85d301a2 0x2620d1c4c11b71 0x21f2068c0d112a6) (w 0x756452885f0816 0x2bc2150c6ad1055 0x4e42338a81123a 0x2cc38a821c8713)) (q (w 0x2ce06880990186 0x121415e89f10591 0x2642eb80b2843b 0xf5e198866a8167) (w 0x2ce04c85d30165 0x175405985d31649 0x2644c7809901a2 0x3460438d9e8167))) (q (q (w 0x1baa26ec3751825 0x50c37745339b42 0x1baa2c6c147028a 0x492313c147028a) (w 0x359a32dc12913aa 0x10046b04663959e 0x163c2e98d708ea3 0x21366d086f09037)) (q (w 0xeec17383cd060d 0x6240c58580860f 0x21e0438b3e879b 0x2f52226c3a50899) (w 0x2a543e54307860e 0x2f52459c1870312 0xf5454b48b5819a 0x22f62608b7c9177)))) (q (q (q (w 0xc02464c3a91bc9 0x285c54f83fd0766 0x9c2180c00b136a 0x5cc015872d0b16) (w 0x5ca46ec93d0216 0x21aa47fc93d0216 0x24545491d893a 0x42c46e88ff125f)) (q (w 0x1274437410b927a 0x23fe24e877291bb 0x2a9a49dc49d1815 0x42449e49478b52) (w 0x162c6988a269343 0x26845ea83b7199a 0x26860858ce7127a 0x26ae16c82d507ed))) (q (q (w 0x172a4eac6590729 0x33455445f38be6 0x24f40848bd5060e 0x26d24d0c10b1342) (w 0x127440e4a038972 0x28e624e8874944f 0x26d449b85f516ed 0x12741bc87728beb)) (q (w 0x8540ef8534949f 0x2f7c3098c3d0bbe 0xd541ff89a3185e 0x16c3f2893706a6) (w 0x10b42148a171852 0x26d425d816f02e6 0xf8c69781090216 0x6a23f2ca03127a))))) (q (q (q (q (w 0x16c49b89a317be 0x5bc0b9842b0852 0x42c4da87e50976 0x24f41f18d2f0212) (w 0x28aa0d4ca031342 0x5cc4d1c0cd00b6 0x12743da4a5382de 0xf8c6978ba094af)) (q (w 0x29ee0d489b5127a 0xff42c584ed04e1 0x120c081427187f6 0x29e45918271142e) (w 0x29ec2fa87e50bb6 0x24f41f181091a5e 0x40e0d489a1136a 0x16c0d28c2f1455))) (q (q (w 0x32640b781731c66 0x40c08589b50846 0x26841f18d2f0212 0x42e0858a528353) (w 0x12da138c4b71369 0x6a64da893d0352 0x24f4084810b1421 0x3542081c1030352)) (q (w 0xbaa085c0df04e6 0x6a62158429109e 0x27022c5c8df1aa1 0x1fc1be45f58bfa) (w 0x1fe441588a50fcb 0x1fe6456889f0f02 0x2c00780111455 0x60008c5091bf)))) (q (q (q (w 0x2c324d0c1071679 0x13da4e0c14100da 0x41c18181730056 0x29ee0818a4494a7) (w 0x24bc1818a0d0069 0xfd47084035820e 0x884024803517b2 0xd4c0818a130cbe)) (q (w 0x17bc15382c9142e 0x10042de873b12b2 0x117c2168a4704fa 0x237c49b893b1472) (w 0x280c2fe8a7b1466 0x12744364035936a 0x2374506c5390093 0x25642f580351517))) (q (q (w 0x16f45ef873b0776 0x17f449d84cf0bbe 0x9f422f84230802 0x28e42168a471466) (w 0x29ec4da88df126e 0x205c51740359406 0x17d42f784d5055a 0x1cec4ac87430c7a)) (q (w 0x32922fac5fd0b82 0x135c5174a9f8bfa 0x37c13281850bea 0x18f4003804b1c22) (w 0x17f42e087430d02 0x40470845f584fa 0x41c0b74aa78012 0x2a9c0a48a2b1553))))))) (q (q (q (q (q (q (w 0x8ac27d88ff0bea 0x1004078856b0442 0x29ec2168a4708be 0x120c52b83530676) (w 0x15ae4da88df142e 0x18ec517849d0fa1 0x13dc0c782650cfe 0x28be52b84d309f6)) (q (w 0x1d0c1078681140d 0x9f42fe85c10bea 0x13f4517891c940f 0x37c1fa8a0715eb) (w 0x1004030805b02e6 0x237c50b833b04fa 0x237454f8a57136a 0x17d2503c04b11fe))) (q (q (w 0x194c06f83f515ea 0x10040258a0702de 0x237c50b833b04fa 0x237454f8a57136a) (w 0x28342f545f591fe 0x17f42de873b12b2 0xab44b545eb91ba 0x6340c381890f96)) (q (w 0x167c26b827d0342 0x624001818c8313 0x141c33886a10ca2 0x167c2ce84d70a12) (w 0x293c5ab886c8007 0x17043a0871f093a 0xa0c4c8dd0bfa 0x294c5158aa703e2)))) (q (q (q (w 0x62427d84fd123a 0x237c50b833b0bea 0x237454f8a57136a 0xe200827d0bd6) (w 0x12744368bc91039 0x5bc690812f15be 0x28b44d08a2b0202 0x2a7c2b588dd0006)) (q (w 0x291c22f80350bb6 0x24dc51c8a33085a 0x285c2418a5706aa 0x280c53d89b511be) (w 0x17bc1568a26806b 0x24ec2de873b12b2 0x17f401a85d90bba 0x28cc13e845f0802))) (q (q (w 0x24dc51c842d148e 0x237c50b848314ae 0xd65018a7b136a 0x15ae58c8a090fad) (w 0x348201ac0351aa5 0xd449e45eb81f6 0x140628081c2806b 0x21c22fac1011219)) (q (w 0x10a425d449d893a 0xd649e89b5006a 0xc0617281070601 0x45c08c80d31961) (w 0xecc122858e8ca3 0x26c43fe490d8b52 0x2eca4b5c80d0f56 0x10ac49e4a038a26))))) (q (q (q (q (w 0xd601a89b50976 0x63c277883d12dd 0x177c513820f055a 0x234097814700c2) (w 0x28e40818a450ca6 0xf6c5938a57126e 0x28ac06f83f7152e 0xbac1e78a110202)) (q (w 0x12c449e8a1b11be 0x20f601a834d136a 0xab4503c07f0d81 0x21a451889da941b) (w 0x644506813900fe 0x40c52288b9032e 0x276e0e08a57055a 0x844506c28d0595))) (q (q (w 0x2a7c02489db149f 0x291413e8a3908be 0xe4447f8a330206 0x276e5238035136a) (w 0x24dc4ed8b53144d 0x12c5b880df164e 0xf3c50881011456 0x24f450d88df05d6)) (q (w 0xd41a689b50962 0x289a4edc83d15be 0x290409781471792 0x1244ed839511ba) (w 0x295c49b8a3908be 0x28440808a2b164e 0x286c46f82eb079e 0xd344da84b1127a)))) (q (q (q (w 0x276e41e8adf006a 0x70448e8be31171 0xe2c46e861b042e 0x37c4da838d11fe) (w 0x9f401a893d11fa 0x323a30dc103148a 0x2b7c04685d31a3a 0x289c5158a470c36)) (q (w 0xc042ed85f50a1a 0x24f44ed8ba5062e 0x26d425888df0092 0xc065198035069a) (w 0x256471c8c81144d 0x157c392871b0c42 0xe5446e8a8b010a 0x40455d84fb1456))) (q (q (w 0x284455f85cb15be 0x295c1e783db107a 0x2c9c1758a1b1472 0x1241b385fd126e) (w 0x26d4258845f11be 0x24f41808035069a 0x172c2c183f68a1b 0x2e942c1c321062e)) (q (w 0x26d425883010a1a 0x26d2180c93d006a 0x143646f893d1742 0x95a30dc5071b8d) (w 0x167c069822f0c76 0x7143068dc70002 0x5bc057812f13ea 0x9f449e8bd71456)))))) (q (q (q (q (q (w 0x1f441568103148a 0x28ba12bc8330ce2 0x40c52280df07ea 0x23fc50b833b0802) (w 0x237c49e84231932 0x12c56b89b5006a 0x19c432784c504ae 0x141c284883314a6)) (q (w 0x11bc23b84d309f6 0x2a2c0a580030312 0x247450b833b144e 0xd9c02484010e3a) (w 0x23740818a4504fa 0x12dc2118c9911fe 0xd446f893d0602 0x1fb45294003936a))) (q (q (w 0x2704586813f1456 0xd4448e800314ae 0x10042118a170e3a 0x43c13e85db096e) (w 0x24f401a8367136a 0x28cc0818a4511be 0x124180850d11ba 0x10b425b40038aea)) (q (w 0x26d40018189948e 0xe1808a39127a 0x1c7c2f68a7d1415 0x16f439d874112b2) (w 0x17f413e82710802 0x40c522803506ce 0x5bc49789a284af 0x10b407d8b711212)))) (q (q (q (w 0xc49d8257148e 0x24f44da8a391516 0xc0428688dd1466 0x254c70840038092) (w 0x95e50083f50606 0x354455886fd0b01 0x2d2c4a186f70e4e 0x95c48e84fd0982)) (q (w 0x32642eb8a270472 0x127425b84010846 0xd9c13e85d3099e 0x291446f893d006a) (w 0x143446e8a330206 0x26d400180490602 0xc0449e89b50312 0x4040838a2a8007))) (q (q (w 0xecc55f4049927a 0x12da0c4c42b1606 0x26d400182578856 0x163a001c301127a) (w 0x12da180c3cf07b6 0x4340b943f5964e 0x41c5d7450d949a 0x1bf618b83f68def)) (q (w 0xa38dc0f702e5 0x2d3c4fc471d8bb2 0x1d4c34086211aa2 0x1c74156849d0d32) (w 0x291451c845f14ae 0x1c745d247258206 0x289c13e8725164e 0x24f446f8a451466))))) (q (q (q (q (w 0x291c01a89b50206 0x2484097829a8e4b 0x98c042867902e2 0x2aec06f8049072a) (w 0xf3c1568abf1422 0x2c9c1758bf714ae 0x2ed45d28239158e 0x2914513871d093a)) (q (w 0x40c51c893d11be 0xd41a689b50962 0x4bc4f040498e4a 0x37c25f816f11c2) (w 0x18843938d510afa 0x16f43a187390d02 0x8e413884010846 0x9f438e849d1276))) (q (q (w 0xd44da85fd1466 0x24f452380490006 0x289c0818a4511be 0x1244da893d04ae) (w 0x1260a38a40806b 0xd600185dd0069 0x10b45b8892f1475 0x5bc0b9805b0e3a)) (q (w 0xd44da893d01f6 0x40e1698b0e806b 0xe00185d50069 0x31c40a4810117fd) (w 0x24240848a3c806b 0x23f4175425782e6 0x11fc0ad825702d2 0x2bfa0adc34d006a)))) (q (q (q (w 0x95e030800d0442 0x1b02138c0031195 0x36f224ec89f0dca 0x7041328841110e) (w 0x1d6c3a680f91236 0x281c3b440f98006 0x281c3c145fd901a 0x17f407c86011142)) (q (w 0x154422c46e5893a 0x65c1678e190c2e 0x8dc1328e2303fa 0x25e449f89170522) (w 0x2a243ae88ef1236 0xa4600188b30eb6 0xa44490896b12ed 0x15541b3845f1512))) (q (q (w 0xf5a148c0030722 0x1e0c43a83b500fe 0x1f0a1ebc0031142 0x1b941488601055a) (w 0xa461b3839107ae 0x2074412866315e1 0x30c52782908aa3 0x504025812f04ae)) (q (w 0x7043ce42578006 0xf5c300827d0e9a 0xa9c061849d0bfa 0xb2c16382110442) (w 0x4bc1c8825704e6 0x2bfa12bc00306ce 0x2f243e14291843e 0x127644f88ad114a)))))))) (q (q (q (q (q (q (w 0x20343d58bc9101d 0x180445345fd902a 0x1ebc51846638c0e 0x21d2372c2ad0f72) (w 0x1b9238ec8a115e2 0x3e447782650322 0x3e6001875b1236 0x1e743cf8bc90f09)) (q (w 0xd8c04180f904fa 0x1d744bc89170e3a 0x12742fe86631512 0x95c1ca82910186) (w 0x4241fb82ed0aa2 0x24241de83cf01be 0x16c6458c7102e6 0x34025814100c2))) (q (q (w 0x15d422f83e302b6 0x4bc2ed85d90ba6 0xc25d834d06ce 0x13a4084890c81f3) (w 0x172c0068a1107ee 0xd41e78189128e 0x160c59382eb194e 0x174c25d834d01f2)) (q (w 0x26f40b740358bb6 0x245443a40f9806a 0x626709886c82b7 0x2a3212bc27d0f39) (w 0xfdc122830109d2 0xe5408483cf152e 0x12ec524816f18e2 0x342ed85d31916)))) (q (q (q (w 0xc0601a80f91482 0x14f40c48a651135 0x6244ef88148313 0xb2c1648273054e) (w 0x62633182110eb2 0x7f46c18e451bf9 0x1c7c49f818907ae 0x230448d86f912b2)) (q (w 0x198c3ad8a890eba 0x160c00180c30ff2 0xfdc1cd858709e2 0xe541848321062e) (w 0xd9c06f8109147e 0x12ec0b7865300ea 0xc0423f8d1d0906 0x117c01a80f91482))) (q (q (w 0xd62ed85d90ba6 0x3e6016802907f9 0x62630086031149 0x123a180c0030166) (w 0x174c01a849d9af2 0x1b445bd8d668a7b 0x1546001833112e2 0xdf6061807506f9)) (q (w 0x36843298d1d0eea 0x21f443d89290282 0x14cc4fd45838006 0x1814469853386ea) (w 0x17642fa86f70b06 0x174c247845f0006 0x3ec0be879e8b0f 0x5046d0816f0efa))))) (q (q (q (q (w 0x29f450446e58dd6 0x1c643a485630e3b 0xdf43b947258a72 0x5046d08d1d0ca6) (w 0x1bdc39285511246 0x5f43ce437d8006 0x36840b7877b01f6 0x1b941be87030282)) (q (w 0x1bdc2c186050a66 0x117c2c385d90bea 0xf5a1bec5d3091e 0x34743c18913042e) (w 0x17d437b89271b42 0xdd42ed85d90ba6 0x14f41be8883114e 0xdf62e98035091e))) (q (q (w 0x209c1ba85510e49 0x209441686050a7a 0xd41be881f103a 0x176c2ec85d308be) (w 0xd845768af0806b 0xc19889710da2 0x40408386ee86fb 0x4bc09c816f0ca6)) (q (w 0x14ce0018ae287af 0xab4557453d95e2 0x26ea2a8c0030272 0x1e143d5858784fa) (w 0x1542372c0030f86 0x161c40247278662 0x1b9439388730f2a 0x1c9c3e146e58006)))) (q (q (q (w 0x1b96372860110e6 0x2bc403f8bcd0db5 0x1b9443a815b0f06 0x18042c346e58382) (w 0x228444f879d101a 0x1474061826f0dca 0x13ec108822b0442 0x10a453c80f1164e)) (q (w 0x117c258842b085a 0x10042ed85d90ba6 0x174c24e8003006a 0x14ce0c4853284df) (w 0x2a721ebc3d715e1 0x62443787b50a72 0x19dc6b645878006 0x30c3df81c10a72))) (q (q (w 0xcc457883d70272 0xf5e00185330b0e 0x22b40ad86631945 0xf5e00183d710ea) (w 0x8bc2ce856b0be1 0x1a244dd88d10e92 0x4e4406827d1196 0x1ef40c48301055a)) (q (w 0x21b444d889f0f3a 0xc1eb88411142 0x10ac2168429164e 0x28221ebc40108be) (w 0x1d242978af1052a 0x23b446589f30db2 0xc29c86031ada 0x30c1538d868a67)))))) (q (q (q (w 0x1c942bf8a091832 0x1b5c36889f30e92 0x15ae00185390c06 0x5bc08081070b05) (w 0x21f42b58af1025e 0x123c441886710f6 0x174c22f826f07ae 0x14ca137c0350bb2)) (q (w 0x1cc42d043d78662 0x174c250849c8a67 0x1d544f789fa893b 0x12746fd80030802) (w 0x9bc250848f08be 0x282a137c0350ba6 0x1c7c4ac849d8e3a 0x3c22b5c6e70dc6))) (q (q (w 0x161e45b8583844e 0x1b46301837d0e49 0x2e7c54484bf192d 0x1fb40018603043e) (w 0x1b441bc876b141a 0x1ff413e82bf1046 0x10b441583010f1a 0xcc4200845f0856)) (q (w 0xafe41688270c06 0xafc40f83750da1 0x207422f8587104e 0x176c41285d3105a) (w 0xd601a826f0bb2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,3122240455364105195389350213347628507411390471),(1,95),(2,117660227911766),(11,132506252443793),(16,130868802688602808906743815),(19,968357492835819654),(26,133605495595202),(36,12550545547),(42,8966176092743229816966),(49,13624287371),(50,3166841946425577600608726120151796729356886022),(62,82209907429036953385967623),(67,1085463728873414795),(76,1135043457821179998),(78,103363824967821),(79,132506252140697),(80,14026924169),(89,136351723815006),(93,136905574064281),(97,11677712430),(103,1441853),(104,1058442681200550027),(110,14832328853),(120,8892326058356624605360),(122,118211795427475),(124,118761685377159),(126,968386083359498375),(129,32040297801453765893636102),(133,11437814574651831443511),(167,9298167937122211668057),(173,1134992876326314011),(174,121508719665298),(181,84672664182919),(196,136355549028477),(198,1819509228529057826),(201,255045873673483133110011969546),(205,8855274904080005603375),(207,1562779860714438678),(208,10847144907794660253702),(209,108203325485551235583762519),(212,8302012232500166361208),(214,1932103070188789786),(216,132506655072457),(219,117659623358550),(225,2170465435547780508135207559380998),(227,14765236372),(228,1342130966160039946),(234,9150666047630171045977),(250,51680335159311),(252,9187564032779745771696),(253,1121531012490952889),(258,100067437764751),(266,8301971678659016269964),(270,1139547061408768157),(273,1085463728604979342),(276,1121528812595069073),(287,11289920813158069854226),(288,11289920815357093109778),(289,11745444006),(291,102816552476818),(292,8929061901822569136274),(299,8633760840166997958711),(303,7017998479299053705291418459914246),(308,8855450584057690783888),(309,118207567044691),(310,4722884453457749278807),(312,3383424),(320,34349391988638091717850636670805590691855718359057),(321,30225248662413102121500696),(322,1540145),(328,7158124924002987294865),(329,1085484072456175761),(336,9150593984536695742522),(337,842269348727054478),(344,563013731606028348),(353,8855446057364291846193),(366,14794739153262386675778),(382,827042477460491792596444201032),(386,117661167575174),(387,8929260077797285707910),(393,8892389116998885998797),(394,127243279833567804797796360),(397,8597218685024632193218),(398,1121528813870252208),(403,9150593986187239162008),(404,1085464276884332678),(412,1035913683047768091),(415,1630361895557636173),(446,1860045476150861904),(448,12322934004626560786446),(452,34156102444244243623182365),(455,623996742129952822722942402616),(457,123159598211216),(459,131956429430928),(460,12765628834750780629021),(470,12470404365078758055954),(471,12470512451469814947858),(472,12470512453668838203410),(474,9298212957725321977899),(476,119311374639250),(477,133055135768722),(480,11585037196439035723823),(486,203417369329699),(489,66498705311953524133896332),(491,4612194984015327617083),(495,8634085101539662078048),(496,72846340916443688849703106),(506,1013428676837523613),(531,13872496542762679066649),(535,1121515618656944322),(540,1121515617918664857),(544,16711549081),(548,114852565094406981922807837),(549,12987070839973862924320),(550,111829881547431942942285874),(553,37480832969660159670681634),(554,7505387856700126030734667175772187),(560,38690090848697360352673840),(573,2515266406971510306941989988876316),(582,1008927826257715356),(583,138553499295900),(584,282280554242613596177530372114),(586,12322861942083848118286),(587,12322888965331752443921),(588,1585333595798208585),(589,100953940049925980071526414),(590,114861530230040104836759632),(591,68010047175509187612508294),(593,63145348290971402350547985950191345693),(602,123709017530457),(609,194620672491619),(610,194621209362531),(611,194621209395299),(613,1085489020191482032),(614,16242229475),(615,16242262243),(622,12322934004627232448526),(640,153825410402615862992344288626162146623494),(642,2329664114369027575345126066646164347344324461027418980381),(646,963870386017124486),(647,13282196222757367775272),(648,1812127759),(655,1013428127685329041),(657,16617195862012337758505639367315480582),(659,517286689427102108695301729244003095109658),(662,4612194984015730294826),(665,14757935755252007075892),(670,576519582350270490),(672,33853944816841031007141922),(673,1089989871509602502),(674,1639378441600868428),(675,1139543212648169617),(680,37782326473734976247775261),(691,2974031),(693,13023964328121953124432),(696,96768768688273),(699,1598832846787903522),(701,13651113095330339184727),(703,13355929156955450859567),(705,1085489020795486402),(708,837755303000948879),(709,13909362977973501091862),(710,102814740168732),(720,13724918087124272185396),(721,13724936101522781667380),(722,13724936103172250435636),(723,1163291),(730,921139219441970303187357958226),(731,63145794043468081231188187460934246448),(742,1121530463741853880),(744,1121528813870317752),(754,67133518578307852735244229908847984674),(757,118209245290641),(761,1139547610493460696),(762,133605160050835),(763,12618009843415447429145),(766,41875550224940676663520618621694238746),(767,28992077918),(774,14351864145614343323654),(775,995413729243398294),(776,127242025229758921382625287),(777,133056142303399),(778,14942159955973048975366),(779,15089733908562725388294),(780,1842027226665910306),(781,299615645535687765429831761960),(782,9187577558973267247304),(783,2810167),(784,3547451),(785,129204361674891),(786,1747451634491129890),(787,1080966725309087856),(790,3547409),(792,3318037),(793,16979828793),(796,3449113),(797,3514649),(798,3547417),(800,3514653),(801,3547421),(804,1787984031137464354),(805,1805998429646946338),(806,1974333),(807,3187043),(808,25577393810344079191474197003150556801400622465041),(809,11745312907),(810,3186987),(812,1135044011537080521),(813,6789090952341408055430),(814,3219795),(815,16174776465),(816,12618090917005437370455),(817,138554572284025),(820,4722789847075960176654),(821,28412708573288342992797710),(822,3547439),(823,3186995),(824,14315123807345938333762),(826,16174768312),(827,1914089222441615402),(829,4237642543515028428393852329292736487647207458),(832,3547447),(833,15100256337),(834,1121520017038999746),(835,1121520017038917777),(836,4722789854223926706202),(840,12765709902292852490266),(841,1139547610023477393),(842,15705358563),(843,14647165200672710262850),(844,14020088512500852293692),(845,3285347),(846,3318087),(847,9187564039927443767453),(848,14942313105852063088706),(849,15052993570294320398402),(850,1085494518957662409),(851,124804368777350),(852,1139534415280013506),(853,80273610948643),(854,8265105217604838694970),(857,576519582283071502),(858,3514703),(860,3187027),(861,80273610948709),(863,1035908187906162790),(864,32340979549718945017839630),(865,2810137),(867,41875712504042078660114793304267882552),(869,3514711),(870,1544761063621574670),(873,2332704912893443004169322554933270),(876,3514715),(878,16980050077),(879,1089951383434608754),(884,3514721),(885,1080944184179867760),(886,6493938540813246103686),(887,702641815480746012),(888,1116972981198831736),(891,14497276039),(892,3449191),(893,123708548259985),(894,972895731106586825),(896,113652604392412726822567977),(897,1053922586415644778),(899,3416427),(900,3948044635120968810538),(901,2332704912893443004169322554933273),(906,2072721),(907,657604719695413264),(909,10268819591),(911,3481969),(912,576510785049116686),(913,100067236438159),(914,124524082349801757649633360),(915,37782879880570133010530333),(916,3416435),(917,3449203),(918,118211594018951),(921,13761568335255637671942),(922,7707939644313202640124046998339644),(923,563003285842886688),(926,2454451367624149564049094705676313),(927,122408203798455938494070850),(930,222109000089699),(931,12322906983029065572432),(933,16617195862012035563948715911860674566),(934,4722789854223926640666),(935,16711647415),(936,118211593576471),(939,1035927975893524519),(940,8855473062466562695215),(941,28186771550),(942,28455207006),(943,1013424279059447961),(944,1139547610023592130),(947,297140974714950986839901093940),(980,1121528813870399686),(995,16711647385),(999,1360113478899417105),(1009,9298280542512569057464),(1010,4612194984013112664081),(1011,16108036313),(1013,12617973809),(1014,136355549880537),(1015,127006881923177),(1016,111830250545370408986271794),(1017,2535600817311215543840439949131810),(1021,104575551798932480008347677),(1037,9150679559528766914738),(1062,9150292205975515480184),(1111,8264925050529462878257),(1112,1540241),(1114,8486470633048497086598),(1115,121510599205058),(1117,69521389057112789134934210),(1118,13355960682153648021546),(1119,9150666047626010296409),(1120,3449209),(1121,1094503917638443206),(1122,86321931640974),(1123,1657386792527921249),(1124,19109680895795185690677187267669344262),(1126,237),(1127,16980074641),(1128,4722911482202540408888),(1129,4722803383716721328160),(1130,4722803383716452892704),(1131,8855473062466563088465),(1132,3481959),(1133,38689869460746878073749542),(1137,3023183),(1138,4612194984016132948048),(1139,6715177846115918069792),(1140,11142297321521979711530),(1141,1080949679992873053),(1142,28723642462),(1143,4722789852024635015190),(1144,106389641527148872540037137),(1145,11142315338119512449038),(1146,8486466127797655748697),(1147,41210936217133817416515543696430268472),(1148,14020088512500382261301),(1149,13577348635934796931113),(1152,1121528814205984944),(1153,1121520012542247048),(1154,123709018415257),(1155,309517654397566396361548759069),(1156,14429659278),(1157,14429667481),(1159,84672663699510),(1160,963850593868234838),(1163,3481935),(1164,132506252411081),(1165,3449143),(1167,2842939),(1168,3416379),(1169,80273610948698),(1170,3121499),(1171,1134987379708313724),(1172,1008886590141939808),(1173,837749804301860922),(1174,837755852756664378),(1175,1089989317391147143),(1176,184),(1177,282280555275775397087943393298),(1178,247613398103517356856889901090),(1179,1139534415615557826),(1180,1941692),(1183,3481903),(1184,282270278373146871828672757766),(1186,3449175),(1188,819735405792378934),(1189,8892344074405005508761),(1190,100615582810248),(1191,2810191),(1192,1540271),(1193,2072751),(1194,9150404798711757217846),(1195,4722803379867155169302),(1196,3416445),(1197,138550344384558),(1198,851282044666724406),(1199,2332704912893443004169322554957849),(1200,10336018579),(1201,12550611091),(1202,102814740168794),(1203,102816082477195),(1204,14430003350),(1206,4612194984015461744688),(1207,18136064257745605194104854),(1209,2892111),(1210,118207634554904),(1212,3416411),(1213,2842967),(1214,34760011924706101771681818),(1215,1139547611231748312),(1216,1135043453593067613),(1217,127558852329543),(1218,138555109933185),(1219,136355549806721),(1220,123153624596526),(1221,106394622792077815088644128),(1222,1974460),(1223,2072817),(1224,1135039057694302232),(1225,1499289),(1226,995414277253963912),(1227,123707340300424),(1228,1035891143059628115),(1229,1089997560506671187),(1230,15503745190),(1231,13208413754460270542886),(1232,14429593735),(1234,8634085096041432768608),(1235,972895731307430035),(1236,1117025214578606256),(1237,14497276099),(1238,499769),(1239,138553498763357),(1240,94905289007684416478355482),(1241,287236849089221411937397956634),(1243,100616455241779),(1244,1540282755446235158),(1245,4722911475605470642232),(1247,1085491220019953817),(1249,11437526291494759424041),(1250,1400645325454360590),(1251,2028448957264014187361744988487686),(1252,13208332681419566800943),(1253,15533207919153485086776),(1254,113643749955256794804297784),(1255,10335928343),(1256,15532622434706970304559),(1257,11142315338119445266446),(1258,76171514204273410609610896),(1259,13651153631026661179442),(1260,4685796227187843842207020426387478),(1262,9150422825756194070571),(1265,13208332681418425950255),(1266,3121467),(1267,31435871654542306642878486),(1268,18136064262251954405949466),(1269,136905372786877),(1270,13651108582383788974135),(1271,1286289),(1272,76473708765680674885042353),(1273,3481963),(1275,12685009038),(1276,11585073225236054728730),(1277,131951059804241),(1278,38689574254271261716135983),(1279,133055471313042),(1281,75264524642109967430238402),(1282,8634040080387332194393),(1284,14020088508102268911676),(1285,13577366650333239574576),(1286,136351657099416),(1287,20771641895409547803907950531781656610),(1289,9150670557827942711496),(1290,1103501219409232066),(1291,1013429227600052418),(1292,1121520016837673154),(1293,8154433776310325674119),(1294,15200693644017212915800),(1295,14161199251),(1296,113643749955257344492765209),(1297,2744635),(1298,136903694680169),(1300,684627416971264024),(1302,7674746338161263214731),(1304,247607957310063223078670909446),(1306,103371643597290340931526678),(1307,15101198429),(1310,136352059801752),(1311,1085491219483205826),(1312,10335953035),(1313,120956816359564),(1316,15101264077),(1317,1117016417008984216),(1318,1204366),(1319,136351656902705),(1320,15101296841),(1322,136355549880545),(1324,837755300987248698),(1325,14564253847),(1326,123709823754385),(1327,4612231017210527285304),(1328,4722803383716721393696),(1329,4722789871818260496410),(1330,576519582350270546),(1331,563003285842837578),(1332,693282995252667918627511648273),(1333,247615514018863101733507317766),(1334,1080987064529297504),(1335,1121520016703504534),(1336,12618090910408166268950),(1337,13356005721448725102666),(1338,2028466291749516060052333485178886),(1339,1013429226861772953),(1340,16175136976),(1343,4722888963654916227154),(1344,1585329197751697440),(1345,86321730297995),(1346,1544765462205054998),(1347,1585333595798052896),(1348,27918336094),(1350,1974504),(1351,4722929496601989464156),(1352,15200693646216236204092),(1353,55919313100224310939861132),(1354,4722789853673566847002),(1355,8486475169637500256450),(1356,38690090763120168722120729),(1357,12618090910408166268998),(1360,11585118278274758623261),(1361,1441849),(1362,1950088878576943126),(1364,14429667463),(1365,4464634545523806421080),(1366,9335151509361906958493),(1367,232760536037143348928926007322),(1368,13208413754460270772294),(1369,2072760),(1370,8560329705974331408578),(1371,819741454247182390),(1372,9150666051479267770566),(1373,1121530463808970968),(1374,16980050095),(1376,1504253958830006342),(1377,127008090284167),(1378,15101296721),(1380,69521536631065378811347138),(1381,11811659833),(1382,15101239504),(1383,2842959),(1384,12322934004627232448586),(1385,1121528814205984976),(1386,1228827),(1387,1228939),(1388,648596970684858415),(1389,100953275899619970961358928),(1390,136905573990583),(1392,837771247530205330),(1394,1117025214175772872),(1395,1558304301049856026),(1396,96218408689806),(1397,132505983910093),(1398,221199),(1399,114852675792881974466011165),(1400,1558304301117038618),(1401,15101263953),(1403,38689094629935189449990173),(1404,14564352151),(1405,316950432973840415854866948125),(1406,13355827335),(1407,7158129430352400441490),(1408,2039991),(1409,9187573055923462799573),(1410,2028456387322249135360833805762570),(1411,120956816359563),(1412,1441949),(1414,8117522241875204046988),(1416,123708816728209),(1417,127006881423399),(1418,127000640020519),(1419,2028466291749516060051783729364998),(1420,2535600816102142132265419658395682),(1421,1121520016233611421),(1424,1228815),(1425,136905372786896),(1427,1013431425616593053),(1428,819734303528853558),(1429,2028466291749552949036331521163270),(1430,9297978721614015414304),(1431,38689869460746877603864623),(1432,466993),(1433,247615514129584100224161562642),(1434,1666466560019808338),(1435,1261583),(1436,33853944816845430664527938),(1437,1080987619922960528),(1440,2535581007851665260734022372622370),(1441,1974456),(1442,2028466291749552949036331521220631),(1443,1163287),(1444,188431),(1445,15200662114420969373776),(1446,132502896590990),(1447,221207),(1448,8296332500252484392701897606357010),(1449,1974459),(1450,114852675792886373922201692),(1452,118761685434451),(1453,132506923630768),(1454,136903694131257),(1455,136904298954965),(1456,3039579),(1457,12617965721),(1458,8117522258917835604108),(1459,11745411214),(1460,75264524660127665011499202),(1461,62128917282904),(1462,12550643854),(1463,1139532215182966941),(1464,118761685926041),(1466,10066550799),(1468,118761684885575),(1470,1630361895557619754),(1471,132506990485680),(1473,12619077197077225750535),(1474,132506722107537),(1475,842273196279382070),(1476,7674741834561635860620),(1477,916177787583101432530488442964),(1478,222108463186019),(1479,16174743697),(1480,118207567044679),(1481,13577366650333038387277),(1482,1040455773099180175),(1483,1040450275608019079),(1484,133605696028768),(1485,1085491220020101314),(1486,1657393389933232205),(1487,1044962122311057582),(1488,1085491220020125890),(1489,72846488431829688402452620),(1490,133055337078985),(1491,1089998117913944265),(1493,132506655137993),(1494,136905572950073),(1496,1089950282311655439),(1497,8560329705974532849858),(1498,9298280542513307295960),(1499,76171514204273961841959128),(1500,9298280542513911234761),(1501,132506990543037),(1502,74962293182699961126068424),(1503,136904768684185),(1504,14905509701243808317480),(1505,6715258910908740976686),(1506,100063209406518),(1507,94905289007702009469853725),(1509,1134986277444886544),(1510,1950085030084952078),(1511,6862873421734660751393),(1512,8265109701964690702432),(1515,118207634554970),(1516,8523413684433464967302),(1517,8634085135073625366571),(1518,14429569159),(1519,14429937811),(1520,91278068826982759924899854),(1522,69518621698681120282239015),(1523,599232499111764944048062873734),(1524,111829918476942290041921591),(1525,1878064824006098994),(1526,4722789847626051567654),(1527,11437499272096421175334),(1528,3652689535766555082758),(1529,128107534688406),(1530,1360113478899384337),(1533,127008760782983),(1534,8929305058264664907793),(1536,100615448510550),(1537,963870386017198219),(1538,8486511180284925698087),(1539,11585118260682304167978),(1540,84122774093914),(1543,703177750965524787600633831443),(1544,13651113095330943262770),(1545,1504258906229702670),(1546,13577380161131920097297),(1547,38689426680315922522431502),(1548,1008885488952279121),(1549,1504264404458881038),(1550,1089968428347703312),(1551,11745304711),(1552,1562800753113382926),(1553,102816149790859),(1555,6936818044912077586578),(1556,133055739748507),(1557,12282183833),(1558,1040455773099180166),(1559,12282282131),(1560,12013715603),(1561,102816552026166),(1562,1134992874514653275),(1563,1008891537675518010),(1564,1117025214511497392),(1567,9150287705671201398812),(1568,7140032177224197095782119742619680),(1569,8892375602350840627376),(1570,1008908581582118970),(1571,1441963),(1572,11812593830),(1573,1433766),(1574,13023838216884811079694),(1575,1035927981665935530),(1577,34458149445222360280268834),(1578,61147023406922231373257586619848196130),(1579,827014675118119710667733123086),(1580,14429692051),(1581,1013422628717961364),(1583,968374534997622918),(1584,16175136952),(1587,968382784086392978),(1588,138548934877277),(1590,9298248963432396005392),(1592,1135030815652741276),(1593,6936818044912077586583),(1594,8486321992267675230262),(1595,1035927975692394550),(1596,247615514129579597174290006026),(1597,819734300642893839),(1598,1532088),(1599,247615514129579596624601300998),(1601,1507503),(1603,15101198425),(1604,96218677297287),(1605,138553297805468),(1606,103365838463119),(1607,138553566240924),(1608,15100256345),(1609,15100223569),(1610,1040428282691043463),(1612,1013426478418247825),(1613,96768768532615),(1614,1062978720112394410),(1615,7969898747490334834833),(1616,8892344074404938547394),(1617,4722848419712995123226),(1619,134705275666588),(1620,73148498561854702704287944),(1621,131957033476281),(1622,13355929156955920621615),(1623,255044061059643067450268180494),(1625,9150422813659485626426),(1626,9150548930945954291766),(1627,1433757),(1628,8855378519866314449039),(1629,136355549880529),(1631,1117025214175617200),(1633,1117015867252736089),(1634,84122774093878),(1635,13208337187767973240879),(1636,131955691233424),(1637,1135035757280059467),(1639,972895727415115923),(1640,8634085150470546735193),(1641,8929233021562488823895),(1643,74962293209700666021634218),(1644,9150670531986265079983),(1646,132506252288153),(1647,1080963972637270070),(1648,8486321995566612815926),(1649,1013428127618662594),(1650,10268844167),(1653,1507485),(1654,11812593806),(1655,129204831092790),(1656,529894558580072327507948527762),(1657,1693423836756484184),(1658,13208386729564038815782),(1659,102265051635847),(1660,837755302665371783),(1661,1116996073896149144),(1662,132505111339184),(1663,16174940336),(1664,1089950282312065105),(1665,702640713217220636),(1666,9187577550725185028279),(1667,1121520016233693378),(1668,14027415690),(1670,16711606448),(1671,1135033558256771143),(1672,12282208403),(1674,7158129430351393734795),(1675,1117024664487215270),(1678,10537255051),(1679,11745337483),(1680,11745280145),(1682,4237315833064222388369022851401518292576829506),(1683,15571148995),(1686,9150639029324163661929),(1687,13087727702),(1690,9298249001915302977622),(1691,1540348726613663766),(1692,1117027414004392086),(1693,8302030247998388715677),(1694,1089950282312196177),(1696,1116978477884440669),(1697,1089956880120168541),(1698,9150404784419448447030),(1699,113643749955257346237980728),(1700,103367622207080622914215958),(1701,136903225057464),(1702,4612231017210527318076),(1703,1612345298024849446),(1704,11437499272096421175318),(1706,12765583798204147130397),(1707,837748699420811279),(1708,9187564043226314096814),(1709,215419702899913913437641719833),(1710,123152483745867),(1711,8633913996085943459883),(1713,702645114417979425),(1714,4612231018310575874088),(1715,1504261105521393734),(1716,9150620988537844391975),(1717,13651108582381641228307),(1718,233104854622302),(1719,38689205319406831163146266),(1720,138555110105305),(1721,10335936647),(1722,11437247068317056942099),(1723,9150639005139001606187),(1724,1974429),(1725,1121520015294005401),(1726,118761282805907),(1728,8634112112688173015079),(1729,747786514375139103323181146126),(1730,109412398870107956040917039),(1731,12617900177),(1732,4612194984015461482513),(1733,122408351372412926619615298),(1734,7895913608963064643670),(1735,123315045737123898500644930),(1737,8560329705974331482306),(1738,15089981642828732096546),(1739,10537345171),(1740,50180425894264476946820393908146864162),(1741,111229772163813712088358960),(1742,11745312913),(1744,10537279627),(1745,7895994673756424454230),(1746,594281947880267333963476230187),(1747,4722875442960160981024),(1748,1085497267669303441),(1749,8302007725600795762833),(1750,1013428676434567313),(1751,1013416579323601041),(1752,75264598474125007858049218),(1753,1013428677642829969),(1754,83572615635078),(1755,96217402032263),(1758,247607957310063223079140941863),(1760,995412625906122888),(1762,111829881506892948957519927),(1764,72539681625894416395173928),(1765,1121528813467697346),(1766,132506721951920),(1767,1013430875457790097),(1768,38689869402176441069002778),(1769,1139544860908814513),(1770,38689205319406831364472861),(1771,827013466192358642834184208438),(1772,122407096840672632358789126),(1773,57),(1774,8523413675636834746439),(1775,8264848490437457002592),(1777,16617317566374386972368886743372480518),(1779,20771641895413477735140884063891873826),(1780,108203104088588605979025455),(1781,128651182866538),(1782,114852675792873176225456179),(1783,837765198672740496),(1786,108203325476538537428312111),(1787,777502516148493539412450148399),(1788,8855401009271242760281),(1789,138554572284001),(1790,8855491099955487432747),(1792,1532049),(1793,1507473),(1794,1080990361923018823),(1795,9150422813660022513722),(1797,702640713217318993),(1798,7895891089862395871265),(1800,95667579125894),(1802,7140022271286031101436025530712096),(1803,9298122867041077305433),(1804,79170877382671),(1805,9297843639464321851425),(1806,9150598488137800417432),(1807,8855139800492855271457),(1808,594258372572334214982023217240),(1811,6936682921528885657740),(1812,11879063633),(1815,74962256266689966742110352),(1818,38690090848697360352739384),(1819,38690238436166247341867100),(1821,7896044216647773003834),(1828,9150548933144977547322)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577046 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23da137c27d13b1 0x252413e826f15ca 0x10b430087910212 0x100406f84b10856) (w 0x26ac4b4848b0352 0x3c00882e110a6 0x2c16f82d505c6 0xc2e9803505b6)) (q (w 0x42648c8b26806b 0x122a137c1c10e4d 0x12b215fc2e505ce 0xc1bb807f189a) (w 0xc0cc86688603 0x132e1a684ca8917 0x1da22c3cca310f5 0x161a334c2b90cbe))) (q (q (w 0xd345de45878006 0x1b8e1c684ba8da3 0x2b82372cda10e05 0x249457840c7818e) (w 0x198c45646e79412 0x1cee00188d28e3b 0x1c5a1efc3df10f9 0x14e42bf474180fe)) (q (w 0x1d4e1ba886e8e87 0x29ca3aac9ef0ef1 0xb9424647f98662 0x227c303889a891b) (w 0x21cc303886e907b 0x225c30388929167 0x181c1bc87809173 0x234e21489369197)))) (q (q (q (w 0x2b2246ec4bf0ff1 0x62438e48df879e 0x1de40cc87688313 0x238664d8b968e3b) (w 0x226a47bc1431215 0xd941b1833106ea 0xf7c44148fd8006 0x22ee1e788ba87bf)) (q (w 0x23fe4498199101d 0x24366fd8a6d1105 0x1b823adc0030eb5 0xc531491384e2) (w 0xcc46108456922b 0x22ec654491d8006 0x2a82492c035152e 0x2e9a49dc44913ca))) (q (q (w 0xfaa49ecb271a76 0xc25743eb8006 0x12ae00184aa895f 0x116a478c00311e1) (w 0xc22c445b8006 0x115e001845688b3 0x12a2256c0030959 0xc1f744a98006)) (q (w 0xfc600183f087df 0x11721f6c00307d9 0xc1b0445d8006 0xd8e001836286c3) (w 0xd921afc00306bd 0xc53043658006 0x251e0018a5e9287 0x23ba39ec0030e79))))) (q (q (q (q (w 0xc54c48ef8006 0x234600188d092d7 0x2a222ffc0030bfd 0xc47649718006) (w 0x1d76001875c91db 0x2d4217ec00305f9 0xc54a49778006 0x128e00184a29347)) (q (w 0x2b024dac00315f5 0xc56d49bd8006 0x241e00189069383 0x2352061c0030185) (w 0xc57b48d58006 0x1fee00187fa93b3 0x236a472c00311c9 0xc53f48db8006))) (q (q (w 0x277e0018aaa93b7 0x19aa4f0c00318ad 0xc547466b8006 0x27d60018d4c93cb) (w 0x2aba344c0030d11 0xc6c44a018006 0x28460018d6c940f 0x149a296c0030a59)) (q (w 0xc4fe45278006 0x25b6001896c93fb 0x2fb2513c0031ba9 0xc60b4a2b8006) (w 0x28ce0018cae945f 0x35ba0fac00303e9 0xc3a64a398006 0x26e600189b88e9b)))) (q (q (q (w 0x374251dc0031c29 0xc3634a458006 0x291e0018e348d8f 0x38da1c7c003071d) (w 0xc51a4a538006 0x12560018494946b 0x26ea52bc0031881 0xc71049bb8006)) (q (w 0x29860018d3694bf 0x262059c0030165 0xc6d340998006 0xe001846094c7) (w 0x22aa230c1371281 0x182c30288a3131e 0x29b64bc845a9283 0x212c25d85830971))) (q (q (w 0x29ee10580c28b07 0x6ba53ec07500fe 0x27dc104802b1a1a 0x279a53fc9eb03c2) (w 0x237c43082f501d2 0xa2c40887a1096e 0x13ec16582730512 0xe2c53f87f70ada)) (q (w 0x10d44f5889503de 0x89c4258583147e 0x1b2c1f74583931a 0x279e54283ec91bf) (w 0x287a53fc2891685 0x1a542c783b915f2 0x2e6a1dcc42b0bb2 0x176c1dc82450022)))))) (q (q (q (q (q (w 0x144c54643b994fe 0x280a1dcc3b9143f 0x15423d4c7a905aa 0x170c630455188de) (w 0xfba1dcc3b90b8e 0x170e07481990d9a 0x12da0fcc22703f1 0xee62c18b5f0772)) (q (w 0x192366c1391401 0x1b0434782130c82 0x30c2032c2ad1362 0x1a542c78245018e) (w 0x2b7455d85cf079e 0xee42e98ca718e2 0x35e42c185db0bb2 0x29e42e48b42818f))) (q (q (w 0x31e1dc80c70962 0xee6198849b10b9 0x126e4358c1310a9 0x21ac42a8cc71009) (w 0x1b6c3108aa08b07 0x28062eb88648d1f 0x24c2501c029125d 0x11944384a7f8516)) (q (w 0x2a261768362950b 0x41c545c1010dbd 0x13da547cd1d02e6 0x7043354a959512) (w 0x3c425d4a998662 0x12b41a38562953b 0xd1e1bd86e10e32 0x2a7e1b484630959)))) (q (q (q (w 0x2aea553cbf30a35 0x152c4804aab8b56 0x2afe2eb88aa955f 0x2b060b7813f0dbd) (w 0x1b7a563ca8319ca 0x12a2564c089010a 0x182420589139226 0x2b7653f88a895b7)) (q (w 0x2a144554adf95b6 0x117c0b282bd15c3 0x1e8407d886115be 0x1dfc02b817d1a02) (w 0x2b7e6d08d1d0282 0x2b8e07b80f30dbd 0x1dfc54287151155 0x228a572c7a102fa))) (q (q (w 0x2184669865f16d6 0x2b9415c84a1151e 0x1e840be877f1592 0x57a572cadf15c6) (w 0x3140b882b9013a 0x5f43bf8ae5017e 0x27656f8ae30f42 0x2fe1158a93171d)) (q (w 0x11041b38adb1151 0x16423382250156 0x214430817110e2 0x1e843bf80fb15c6) (w 0x2743e0817902f6 0x2b2549c16f013b 0x244a56fc127116e 0x22ac200860508ca))))) (q (q (q (q (w 0x2252095c6dd0256 0x1c645178c150fde 0x18244518271042e 0xa2c40888a91af2) (w 0x1fdc680812b050e 0x23c016802b0046 0x2b1c36f88710efe 0x5cc02d8075027e)) (q (w 0x7fc6f38b388257 0x36f41e1849915de 0x19b43a4832d0662 0x1d3434482b10dd2) (w 0x9c448a89d91022 0x2cc15688ed0bfe 0x110445589851152 0x212444582250e2a))) (q (q (w 0x119c3fb84a10fb6 0x2b240a2882910e2 0x1f040bd877f1a42 0x4bc0b980750256) (w 0x5ca095c09d1526 0x1f040b7813f1592 0x1e840be81790efe 0x2a204ec09d0256)) (q (w 0xa34675412b82b2 0x155433180b302b3 0x212c58d88a9090a 0x182604e887f0972) (w 0x5040b4892f0dbd 0xd445868913827e 0x21fc5478a170846 0x212c30488b7013a)))) (q (q (q (w 0x274717887e925f 0x27bc304831f0aaa 0xae462d492f925e 0xd44586813f01b6) (w 0x27443f8a19086a 0x24bc4258609116e 0x18246bc88a28c13 0x137c27b88948c13)) (q (w 0x7fc60a8363031e 0x137e3bf82171762 0x137c497ccb70185 0x9c435a866d0e32) (w 0x22ac30188ed0bfe 0x228c04e887f090a 0x4241b383170642 0x182425b84bb164e))) (q (q (w 0x27443f884b13de 0xe4179861089bf 0xebc07681970106 0x195435c860d0392) (w 0x16843b383330e5e 0x1d3405e824f0a7e 0x2a8457785ef08b6 0xe615681390ff6)) (q (w 0xe40e4c5dd1051 0x1c643a4849d113a 0x9c43ad86d90c42 0x341440888ed0bfe) (w 0xd9c3ed88490b66 0xf6c22f83bd070e 0x212c64c84b710e2 0x137c3e081770efe))))))) (q (q (q (q (q (q (w 0xe604e887f0f42 0x31fc39a814d08b5 0x93c17782f71632 0x28841f78b4b07da) (w 0x222c20880e912d6 0x17843e087db1092 0x1b64365827d10e2 0x9c43a4873911da)) (q (w 0x8bc0fa8c54829b 0x98c13283631052 0xfdc06f82ed0bba 0x22740a688610a3e) (w 0x1a0438c8749093a 0x23b42ff82710d6a 0x22a4059881104fa 0x12dc22f83cf0072))) (q (q (w 0xef41b387db1092 0x5dc3bf884b1932 0x21fc3d084df0f82 0x293c2b14039813a) (w 0x1424283859f1682 0x9c44dd88d10e32 0x204413e87db1092 0x10d445487a10166)) (q (w 0x32641de80390802 0x27443f884b06ce 0x137c3e081770efe 0xdac2b140398f42) (w 0xb240c682110d42 0x16745a085f1054e 0x1d2428485070b3e 0x9c44dd88d10e32)))) (q (q (q (w 0x22a4059881104fa 0x5363ed88491116 0x31fc53a813708b5 0xfbc1f682ef05ee) (w 0x3a447686cb0db2 0xcec4388b011022 0x5342158a1910c2 0x12ec25c840108be)) (q (w 0x1f6c445884b0072 0x1e843e0809d10fe 0x4e4230403989be 0xfb417b8c7f08b6) (w 0x1b2c36c824f07de 0x3a44b588ed11a2 0x2184438881104fa 0x234c45480b30612))) (q (q (w 0x1d84200845f126e 0x222c42584bb0972 0x27443f87db1092 0x53626f87c10f42) (w 0x93c2d1864b0e61 0x25ac4dd88d10a12 0x2cc430881104fa 0x100421a84231152)) (q (w 0x32641de847d096e 0x1f6c445884b029a 0x5dc3bf809d10fe 0x22ac3d084df0f82) (w 0x1a4c45540398072 0x212c30386031152 0x1dfc01c809d10fe 0x1e8426f87c102ee))))) (q (q (q (q (w 0x5362fc85728073 0xe4432f81ed0429 0x1dfc01c88a30456 0x1e8426f87c102ee) (w 0x7fa01cc09d10fe 0x1a243a6866d1b7a 0x21244458bb10bfe 0x12e45758a7683eb)) (q (w 0x27443f884b0976 0x3dc24f42f38072 0x2345a644618252 0x1a040f98264893f) (w 0x1fdc0fa85ff0e9a 0x7ce06f8ae3093e 0x7cc0b980a1024d 0xb24156813903c2))) (q (q (w 0x2d4c11386011052 0x1184139828b1152 0x21c4455809f1022 0x2c9c23e83dd0f82) (w 0xe4451f8437096e 0x21fc4258cdd05e6 0x26ea04fc039013a 0x10042f783c31632)) (q (w 0x31c439a846f08b2 0x21fc3ed884910e2 0x22ac3e08273013a 0x9c43a488ed0db2) (w 0x228c14588a90c0e 0x1a241178039013e 0xa1c4088cc903e7 0xe414588a90c0e)))) (q (q (q (w 0x5bc097809f1146 0xacc41482b9054e 0x7cc40841f58576 0xa2c4548607050e) (w 0x2b3404f88a30072 0x2b7a0f9c09d10fe 0x7d46e78c9907ba 0xaec41481f30142)) (q (w 0xae40f382b303da 0x5cc01c884b054e 0x5bc097809d10fe 0x12dc06e812683e7) (w 0x181c27b86c681bb 0xb44f888a31152 0x37420088b71c22 0x9cc4258cbb0142))) (q (q (w 0x814458816f0516 0x21fc0b98039050e 0x7d604f821b013a 0xf0c2848507141d) (w 0x245445589bb11a2 0x117c49b833b10e2 0x241425c840114ee 0x7cc16481f50976)) (q (w 0x222c425816f025e 0x27443f87db1092 0xa2c454860704e6 0x7ce04f88a30072) (w 0x1fc10888f31051 0xb243fb889d0bae 0xaec4a985d50efe 0x28c40e441f58e2a)))))) (q (q (q (q (q (w 0x188c3fb81970322 0x7d4455849d113a 0x1c643a48265031e 0x17fc138866d0d02) (w 0x12ec22f836711de 0x2b8c08f804b096e 0x22a430381f301be 0x9cc143828b1022)) (q (w 0x27443f88491116 0x24c404f88a30072 0x2762ee889c8073 0x28c204fc00d1a29) (w 0x7044d141c9832e 0x7d654483f883e7 0xd82102cacf06c1 0x13e2179ca0b11c6))) (q (q (w 0xa8c0ba4461834a 0x137e2628b7c8547 0x11722b9c3a51229 0x7b405645a3874a) (w 0x71453a45f983ce 0x184611c88268c13 0x2eca325c5131a4d 0x19561758a17064a)) (q (w 0x115a39ac4810971 0x8e44f3490588be 0x170e17a85c293cf 0x27a24f8cc990971) (w 0x175444d49e98472 0x293e24284b6941f 0x1aa2544c1391365 0x26ac4184a8f8dc6)))) (q (q (q (w 0x1aa648c86a89527 0x210a563c04d0c19 0x28fc5694acf8baa 0x2ad66938ab495a7) (w 0x2b9600780110e2d 0x153c55685ab0451 0x153e5558ad28453 0x360c4118a2f0ff9)) (q (w 0x2b4e1d284589557 0x1d72575c3a507e1 0x1b2c1f84af58e3e 0xee61dc836095ef) (w 0x97a57ccbeb12e1 0xcc41794afb883e 0x175c42e886505e7 0x245c3ae4b0b8bba))) (q (q (w 0x2c2e1bc8b0a961f 0x26258ec1451b45 0xb2c14488630c02 0x1438a822b10ca) (w 0x2a7400b40999c02 0x2c040594b1f8722 0x1438a88650c06 0x266700809910be)) (q (w 0x363233bc6770eb9 0x1dc40bd87b3118a 0x2c9604c88571c1a 0x1459ec2b5184d) (w 0x244402d805d1856 0x5ec3d98d97164a 0x26442b8e0d0ee2 0x25340aa8b62964b))))) (q (q (q (q (w 0x5cc0a18023000a 0x1ecc59280f702de 0x1dc442b817b1c1a 0x2c2c42f48578132) (w 0x1dc41648211044e 0x215415980050132 0x1d40118997000a 0x215e42b80f702e6)) (q (w 0x25360a18d7316d9 0x218c0598607036d 0x140dbc2c90e9e 0x1e4c0bb87b3129a) (w 0xae404c877110ae 0x215c3c981770f66 0x2c323a7c0990ee2 0x264c3c948579992))) (q (q (w 0x1dc415c87b302ee 0x28020dbc1b70132 0x5ba4c9c0050c06 0x1ecc0a1899798e6) (w 0xa2c3c981df02ee 0x6dc00280990ee2 0x309a04cc2c9058e 0x1d3c4b18911028e)) (q (w 0x6dc51e81df000a 0x1415980990592 0x2c9c4df4099836e 0x119425541b799ba) (w 0x125619884948e9f 0x1d72500c46f0dcd 0x9c45484b0b93e6 0x12548c5390c06)))) (q (q (q (w 0xdd44b64b258bb6 0x2d0e63e8004967f 0x24da5a8c5d70009 0x2e7a5abcdcf0df6) (w 0x2d8e2ee8b5f899e 0x180c3f482851455 0x28ba5b9cb5110ca 0x8443b88b7780fe)) (q (w 0x1dc63f482c91c02 0x34d43ad89cb16c5 0x200c3b8885b164a 0x2d44432860304e6) (w 0x2d0c1458863000a 0x2d8c6cd885c8ee3 0x1d7438f80050bba 0x272e5a888650c06))) (q (q (w 0x66442d8b25050a 0x2dcc592c7e91006 0x8ec072850096e7 0x98413285610462) (w 0x1a0438f853910b6 0x1d7442e88611396 0x2dcc2ee85db0bfe 0x200c4178859000a)) (q (w 0x180c5a182730fd2 0x1dc43c98b5110ca 0x141598285164a 0xa1617688da84c3) (w 0x5ba280c46708b5 0x37c4b38173163a 0x984401800504ca 0x2d0a3b8c75b1236)))))))) (q (q (q (q (q (q (q (w 0x1dc64c9877104e6 0x1413081cb0485 0x310a121c771031e 0x98649b847d0a2a) (w 0x234228ac221189d 0x2d4c002477184fa 0x19da002c24310be 0x119439d42438662)) (q (w 0x1e4e1d28ae68cef 0x66a3f4c805101a 0x200e0ff82011b4a 0x20be20184090d45) (w 0xb223a3cb0f0e8d 0x4e422d485b83be 0x181423a873a92cf 0x140609c85009327))) (q (q (w 0x23b24e5c1af041d 0x2b9e17a88df91be 0x5ba58ecab702dd 0x23c5ee4b25998a) (w 0x2d462c989e49687 0x217c36a894507dd 0x624437842b08b6 0x100422f8847126e)) (q (w 0x1b1453688b296e7 0x10a421d885f07de 0x10041ae835b16e6 0x12ec06f812f08be) (w 0xd9c0b981710972 0x2c6c0c446c580ea 0x29b625c8847090a 0x211c21588d30311)))) (q (q (q (w 0x224a5b9c4b90976 0x170e200885f0b86 0x228a5b1c5db16c5 0x1b04369889b0992) (w 0x2d8c4138139055a 0x86c3fa85c3173e 0x3a465582730422 0x1a2a2e1c85f101e)) (q (w 0x1944d880010c72 0x63c0cf8af08003 0x226c00087f50412 0x4e436988a30bb2) (w 0x784159877d104e 0x3a42e182c9042a 0x24c41398289101e 0x217c44487d9108a))) (q (q (w 0x1efc200845f16e6 0x1d84453886f14da 0xd5419d843f0f3e 0x12e425d88471432) (w 0x13c426088928003 0x175c6fe84cf0e12 0x117c3fa85d51136 0x12e449b83250632)) (q (w 0x228c1d284bb108e 0x254c437885f0ba6 0xd9c5b980010312 0x1162000c87d0d8a) (w 0x11bc3de406596b2 0x2c2c298419f9142 0xc6655285fe8513 0x331a2e1c8d91391))))) (q (q (q (q (w 0x8e44d1463991b2 0x228c06388a88d83 0x3422362c6030c02 0xdd439e405f80be) (w 0x3c645b80f08da7 0x224c3bc8759140d 0x21e2384c8911132 0x10343b1473d934a)) (q (w 0x2c9c58886848eb3 0x1fd617a8aea8d0b 0x21b24d2caf50ac9 0x266c1f649b19822) (w 0x37e443e4a6d95ce 0x27ec60c887c954b 0x1c03586ec95d7 0x2c2e460875a80d7))) (q (q (w 0x2a925acc21f0595 0x9bc3db4b7386ea 0x207c433887b1106 0x36c4591426f935e) (w 0x2e061bc836296f7 0xfba5d4c64b108d 0x2ece2068baf81d2 0x22aa5e4c7150311)) (q (w 0x261405946c58d8a 0x2f5620584aa97a7 0x6a2189c2e90625 0x3c04f41a98846) (w 0x7360e6849e813f 0x2dea24fc6050e9d 0x11bc393474f8c96 0xd1e30583468e4f)))) (q (q (q (w 0x2a5a2a7c64b0a9d 0x26ac18d4a979356 0x22ee17388ba8637 0x364a368c2e50da1) (w 0x180c5294b7b9a4e 0xe303800294a7 0x2322492c9ab1249 0x180c39248c985a2)) (q (w 0x198e33186c68e4b 0xa02328c1770ca1 0x13ac29a42818c0e 0x2f8e0ec820a8d8f) (w 0x22ea523c607148d 0x18045a848bb85c6 0x298e3058a6296a3 0xfda331c5b30cc5))) (q (q (w 0x4e43db45858b0a 0x2f4c4c7898697d7 0x1fc6094bd38166 0x2fce4c6818897db) (w 0x1df2465c8cb0001 0x21d25fbc7810c0e 0x1e025fcc8730c02 0x126a5ffc7830c02)) (q (w 0x7b405543b98772 0x2f241c8822b0cbe 0x2d3406140ab97a6 0x2ffc5f9807f03c2) (w 0x126e03a80ab131e 0x1fc5a6c9530185 0x2ac24d8bf70312 0x86c67640ab80ea)))))) (q (q (q (q (q (w 0x2ae05580b28937 0x2e8e0f681ef1745 0x8ac32f82cb050e 0x33fa5f9cbd30722) (w 0xcc43664bf7844e 0x1b363e288a1076a 0x1f0c44f89dd0e4d 0x1b360f886cd0c02)) (q (w 0x277641586011059 0x245c6078b3306c5 0x116436d86d70c86 0x13a41fb8863074a) (w 0x22343ee832b0a6a 0x816102845a8daf 0x1f0c0bb81390dae 0x25146a446d78f46))) (q (q (w 0x116412486d501be 0xfdc43283a5185e 0xcac29a84eb09d2 0x18043d2815b040a) (w 0xa1c2ec86c50dae 0x2fcc5ff81e11262 0xef422f89dd17f2 0x12c44d48a8d079e)) (q (w 0xd9c05983850926 0x263c5a982a717ee 0x7bc5e980ab1af2 0x30a36bc2270592) (w 0x117c36b86cd19ae 0x7bc0f082a71af2 0x27745fc82270592 0x1b364c78b530166)))) (q (q (q (w 0x1b5e1138cd90591 0x219432886c31a91 0x223c45687a50f8a 0x1b0c53849a98fbe) (w 0x1e8c3e188630ca2 0x26a430087dd111a 0x1f0a361c2cf065a 0x2fe409c815b0c02)) (q (w 0x16fc6a088ac9353 0x2a3436284fb0af2 0x11740e0819f0bb2 0x25e4460829d0536) (w 0x1adc35786b10c42 0x9cc0558361040a 0x89c16482a71262 0x10045fc8bf706ce))) (q (q (w 0x30c5e986cd096e 0x2d4c4ee89a90dae 0x16fe6bc898f0166 0x1b144be8b450d85) (w 0x28fc2ec8863077a 0x1e8c6a0889f0352 0x180442787dd111a 0xe14498828704e6)) (q (w 0x10045f98bff17ee 0x26a45e986cd096e 0xcc46bc8b5313ba 0x263c0598bf90b7e) (w 0x37c61782488d5f 0x2a3436284eb0d86 0x30e42ec8535077a 0x214c4508a3f1742))))) (q (q (q (q (w 0x16fc19583310d5e 0x2fe436684b70802 0x9cc5f980b317fe 0x2d4c4c78931050e) (w 0xb240f781e11af2 0x9265e98bf7044e 0x2ca143c0571c4d 0x13ae12485d70312)) (q (w 0x16fe3e186070f7d 0x1abe41386071055 0x84454c85d51079 0xaec4a982c90186) (w 0x22cc0c488cb0d5e 0x92427580b31792 0x2c045e984a10156 0x2ce2eb890c8157))) (q (q (w 0x9263e286030f7d 0x343c1c0894f07dd 0x1e0c432889900fe 0x22bc5fa44eb8c06) (w 0x14e448346b78eea 0xf5c5cc46c386ea 0x21f4441881f10ce 0x2c3c1c046cd935e)) (q (w 0x1f7602f8c9c8daf 0x103470b84650f29 0x218e1f184af095a 0x1cea432c1cf189d) (w 0x332c43a48af86ea 0x21ec1ef82429197 0x24ca483c90d10ce 0x306c60c4b01877e)))) (q (q (q (w 0x159c1b04b4586c2 0x1b4e13e86d28acf 0x6325ccc2f507d5 0x10a42594bc984a2) (w 0x187c1f84bd39426 0x350c455461f84ce 0x2efe21c8bbe97e7 0xf861ea88b707c1)) (q (w 0x1e6a5fac0ab0009 0x2e641f6880b01d2 0x303603a83649817 0x224a607c375104d) (w 0xe343424c119466 0x285c6d546859636 0x2eda60bcb1119c6 0x27e21f0c51307c2))) (q (q (w 0x24ea48fc7fb123e 0x10ac492493b8472 0x1fc10b8a329833 0x7ee0fd85fa9843) (w 0x309619085690a35 0x145c25d82250729 0x7ac25b84810a9e 0x153c61284ba8a9f)) (q (w 0x20044af87908a9f 0x25ec1f8495f906a 0x17ca612c3a50ff6 0xd822a7c4b70a9e) (w 0x1ec449b45f38662 0x206449b4c2f890a 0xb242a78a3c9863 0x174261cc0ab0576))))))) (q (q (q (q (q (q (w 0x7043a645d1887e 0x30f626189da9877 0x310605582bd1479 0x14aa621c33b05b9) (w 0x90c3b94c4d93e6 0x11344494c518ef6 0x217c451886f1136 0x21540d1886a98af)) (q (w 0x2e9a62ec87310da 0x6742734c61942e 0x25ec3fd44e785f6 0x23524bdc3a514e2) (w 0x122a631c9431c16 0x35d2632c1bf0102 0xd142954c6b81d6 0x6cc271433d867a))) (q (q (w 0xd3c18e41b38376 0x130441143459202 0x31d440644e3904a 0x31d60e088e898df) (w 0xd92640cb270971 0x14a44e84c858d6a 0x2c3c1b2848b0eb6 0xbe44e3452985ea)) (q (w 0xeac1d08b7d00a6 0x2bc41b2833d0616 0xcc42f98a650982 0x1b643ae89f3122e) (w 0x1f1c3c5405391da 0x36f43a642f98156 0x28fc53c430b8d12 0xcf628c883f05ce)))) (q (q (q (w 0x2b6a1d5c8d70e75 0x23c64a48d788ca 0xddc0be88d493a3 0x222c2bd8858992b) (w 0x15ee26b84d110d2 0x1dcc3c087f10f05 0x216636583ec8fe3 0x313a64bc6051bd5)) (q (w 0x147c25d4c9b83c2 0x12a42ab8b509947 0x1862652c2710dc2 0x1792653c5ed04a2) (w 0x14e458c824b8496 0x141c6c78d8b194e 0x1ee44ef85b90376 0x11c42c987af0f4e))) (q (q (w 0x1cac13887490e72 0x1eaa653c6070eb6 0x363c654c0ab1b2a 0x1e9c3dc8ca70832) (w 0x1ee46544ca78f5e 0x251c3e14ca98f4e 0x98c05b83ac995f 0x2ac12687ab13ae)) (q (w 0x2e2c2618a910c32 0x17fc3ad86810e56 0x1ce42dd8d470a12 0x19c437986b904e2) (w 0x102c20c8d8f1b16 0x11c42398ca7195e 0x1ebc3d387b9186a 0x1f0c2c985e10c0e))))) (q (q (q (q (w 0x9342f244718f6e 0x16ec6a385091632 0x1a8465485930c0e 0x2d44395853f0d46) (w 0x1e9c3dc875b13ea 0x164c52986070f5e 0x1064138873908e7 0x1edc3e186070826)) (q (w 0x329450e45e588e2 0x1edc23885e504e2 0x11c63e185930c0e 0x130c4ed83a10f69) (w 0x94458c86190dea 0x1e9c3dc89f516a2 0x164c52986070f5e 0x181c2de85b90376))) (q (q (w 0x181c585859313be 0x9cc3f543a18f86 0xc442dd85e58aca 0x186615386070a0e) (w 0x130c27e85e51a8d 0xd9c38086250c9e 0x181c3d387b90976 0xefc57c89db049a)) (q (w 0x1ce4153861908e6 0x100413889f50e32 0x164c3038a530742 0x1ed2126c4710f86) (w 0x1ebc3d38b1908d2 0x158c15387ea8743 0x9cc13b83a10bda 0x10041b389470b72)))) (q (q (q (w 0x1c6422f84b70972 0x181c13887490e72 0x11c405587ab0b26 0x279a126c7c3049a) (w 0x11c66ed83a1874a 0x174c3d687c10f6a 0x1e1407484010bae 0x1ecc05587ab087e)) (q (w 0x11ce4c785bf0856 0x16fe1bc807f0be5 0x1c5a2f2c12f1215 0x404083897502fa) (w 0xc5c2c286a48c33 0x2c0c55d8a7905d6 0x144c3258345085e 0x161621584ba868b))) (q (q (w 0x2a5a352c2270881 0xb9e17384250766 0x1dea37ec6fd152d 0x119424e470180fe) (w 0x1ce0398a428f5f 0x30f2035c08500d5 0x185453586f30b32 0xfc22ccc3330662)) (q (w 0x190c4a281510222 0x25f422c86db0daa 0x3dc67c4111874a 0x238c60a4643811e) (w 0x31c41ed85ca8dab 0x27ac62746db896e 0x19da4f3c1e111c7 0x279c42d46778c0a)))))) (q (q (q (q (q (w 0x279e0558513189e 0xf1632883c5022d 0x41c328c1470dbd 0x1b7a50ec17302e2) (w 0x28740b781471406 0x10a45de4a4397be 0x12e44518bd90856 0x34f417684bb19c6)) (q (w 0x1ad42f9836506ce 0x21c4362833111da 0x234267889d0bae 0x290c01486df0bba) (w 0x2f7c50e80751592 0xd92521c0ab1096 0xcc435a88951bba 0x22743fb88ed0a52))) (q (q (w 0x20442ee808d099e 0x29e643880750156 0x2994578874b0f81 0x195422f84830676) (w 0x12ec25c8acd112a 0xd9c17782f505ee 0x1ad436c85f306ca 0x222c3ed833111da)) (q (w 0x227426788711096 0x17742eb86c50cab 0x1d2e521886100ea 0x21c43628bf30a79) (w 0x2aee57a8c549523 0x26846d08c590dbd 0x4cc1e18932959b 0x2fcc5488a6514a6)))) (q (q (q (w 0x222c1f18acd0f82 0x2992499c8ab0d8a 0x2bc257ac469073a 0x4bc53684b5896a) (w 0x1d40b9817101be 0x131426c82f506ca 0x218457a86a10de6 0xdac1b88d3d1266)) (q (w 0x222c42483310ff2 0x1b6436586b506ce 0x1b143ae89f311da 0x69c64449339156) (w 0x23c04686de94db 0x33943288170977b 0x2182328c9631592 0x2b8c07d860114f2))) (q (q (w 0x5bc0b888ab01ee 0x26141804a798bae 0x175c3a58bf310fe 0x5cc2ee889d0662) (w 0x50c0a3887115c6 0xe4328877f14f2 0x31f2180c7f71152 0x1242180c3010516)) (q (w 0x93c28481170162 0x25ac3b889bb0c7a 0x290c43084110bfe 0x9f4147888b0fb6) (w 0x1e8405588111152 0x142449a40b18602 0xf2c1bf837b049e 0x235447787711376))))) (q (q (q (q (w 0x21fc20e827d1286 0x21243ed88a90162 0x1e8405588111116 0x2b2450e40b18602) (w 0x334c531437b97be 0xf2e250837b10c2 0x1594350803b1781 0xf1c1a3809b145e)) (q (w 0x23c410b83830836 0x26c1e5877e8137 0x18b4374871f115e 0x17fc476875d04e2) (w 0x2ac408888b1092 0x27204dc5b30f42 0x12ec4558367093a 0x212c343845f151e))) (q (q (w 0x227449985f2813b 0x286424088710bba 0x1ad438f8959013a 0x1a1c476875d12e2) (w 0x13ec5b1409d9096 0xd9c51789a5112a 0x228c05588110976 0x1f9c27b43478fee)) (q (w 0x225417681ff031e 0x17fc51788df0cda 0x1dfc10b80ab1022 0xd1c20088a30fee) (w 0x218404e877f042e 0x2c404d887f1486 0x2763fb83011146 0xdec0b7814318c5)))) (q (q (q (w 0x21fc04d88a9083a 0x37c07488611486 0x1e840558811013a 0x26e3fb88a30602) (w 0x228c04d8603157d 0x11d455f409b8072 0x2745b687c0813b 0x1d44a08039115e)) (q (w 0x2c62eb8bf2813b 0x90612082af1bd9 0x9e45e485a10bdd 0x904477896b04ea) (w 0x183430a872f0ce6 0x116c1ce83a700a2 0x25c436c895908b2 0x222c42487db11da))) (q (q (w 0x2c42eb88ab0d8a 0x1f044308871002a 0x4bc0a386df01be 0x29340b98b6d1486) (w 0x204404e887f02e2 0xc043d0828f0156 0x2d4c04d80751146 0x21fc4c786c48137)) (q (w 0xaec362409d9282 0x2a62058c94110fe 0x1c545d88d3d0422 0x175444e80b10592) (w 0x21fc362809d1146 0x26c41487f71282 0x28c44d1409d90e2 0x1d403b8171025e))))))))) (q (q (q (q (q (q (q (q (w 0x28ac0fe81970322 0x2ac408888b1092 0x1de2ff866d0382 0x28c40cb807b0401) (w 0xa9c4fe8c3b027a 0x1dc10882130592 0x2ac408888b1092 0x1de2ff866d0382)) (q (w 0x30ec09c89ef0f81 0x1dc3bf82c9054e 0x21c403b877f044a 0x1fcc2de40779052) (w 0x97417788ab1152 0x10042ea843f0322 0x3740ff8b810ac6 0x228c01182171a7a))) (q (q (w 0x4fc0a081b70dbe 0x3a40b781730f42 0x212c42487db01be 0x2c63bf80ab1022) (w 0xc2c120c9ad11dd 0x19b40fe81ff1b7a 0xc2c132425d8bfe 0xb2416582a704e6)) (q (w 0x1a0412e82110603 0x244c430425d8bfe 0x37c058816f02e6 0x2044445884904ba) (w 0x19b447686b50156 0x1c7c3ad88c10bfe 0x1dc44e8bb10eba 0x9d40c640779052)))) (q (q (q (w 0x65c0c888ef1bb2 0x19b40fe81ff052e 0x2c4c44a40b18bfe 0xe042b281ff05da) (w 0x228c10b8d3d1702 0x212c1f18c03036e 0x72413243478efe 0x84c165827311de)) (q (w 0x3ec3d080b10422 0xa4048834710c2 0x169c0b7807501be 0x1c7c03b812f027a) (w 0x1d7435a866d0d02 0x21243ed88ed0bfe 0x21c405588111116 0x26c414809d0efe))) (q (q (w 0x37c6f740778fee 0x1f0409c8bb104ba 0x2044445884900ee 0x27443888290156) (w 0xeba03bc7f70136 0x18a435c860d01da 0x17bc1e1832d00ce 0x2fcc48a89d902a6)) (q (w 0x1d340df82bb1156 0x2bc11282c9054e 0x5bc0b9805b0292 0x204442487db01be) (w 0x23b432080930156 0x1f0409c897112b2 0x19e01c88711052 0x2c62ff86810601))))) (q (q (q (q (w 0x222c4248067044a 0x1f0409c80ab1022 0x1dc4f788711052 0x19e04e809b0fee) (w 0x1f04454828b0db9 0x102c56e40778816 0x54e43f873719a6 0x35544a1836f1601)) (q (w 0x1b644458467144e 0x72647686e9153e 0x2274109c5d51155 0x2ec439d85f308ca) (w 0x23b435a8acd1a02 0x2dc12e43018072 0x289c6aa81c906b6 0x1f0409c846713b2))) (q (q (w 0x222c42480390602 0x23b436c80ab1022 0x4f46f141c990c2 0x23b435a825d06c2) (w 0x255c17b835d18fe 0x3a45d985f711aa 0x21243ed87a119a6 0x1b2c05588111116)) (q (w 0xc0643f81c911da 0x23521a3c7151a01 0xc041a38a2700ee 0x72401c81531156) (w 0x21c404e806710fe 0x19e04d88290fee 0x2b0203bca9d0971 0x19c60f8d1f15c6)))) (q (q (q (w 0x228c111877e8137 0x25040338a63192a 0x41c017886119a6 0x128401c8067011e) (w 0x1dfa04ecae30f42 0x21846698c951b3a 0x27436f81450202 0x12840338ae30f42)) (q (w 0x25b4455409d9282 0x19c61182110bae 0x54e04e88a306ea 0x34042eb8ae10e75) (w 0xe444e8153010e 0x19c04e81d71282 0x194c03340878bba 0x3140b8409d828e))) (q (q (w 0x21820a9c09d0dbe 0x54c03a81010caa 0x21c43f85d70d8a 0x27604e86df0bba) (w 0x175c0a9c12f1521 0xa444e8b6d02e2 0x21c43f809d0bba 0x27603a85f2810f)) (q (w 0x19a0e4c27d04c9 0x2a8c13241d78436 0x20440eb820d031e 0x17fc34080df0156) (w 0x2ac408420d80ce 0xec432e86568447 0xfb42ce81a118fe 0xbbc17b826514d2)))))) (q (q (q (q (q (w 0x9f420883811442 0x21845c083611022 0x34f405780ff0f42 0x2ef457181010efe) (w 0x83403a808b011a 0x18dc39c86cb0d02 0x9c447685ff122e 0x222c3ed88ab1422)) (q (w 0x37c01c806703e2 0x1b1443f40ff9152 0xdd44c941a19282 0xc062088bae841b) (w 0xd1e2f081a10e99 0x19c1a382a712a1 0x19c64d82c8868f 0x254c455435b8156))) (q (q (w 0x2ff21bdc067068e 0xebe0338c1d0442 0x6f40ec83471051 0x4044e041d980ce) (w 0x2ef4669813f10c2 0x1284033820b0136 0x2a1439d43b18802 0x84e10989410072)) (q (w 0xdec09d813d0c2d 0x6c1d886a3037a 0x359c41487c1061a 0x175c23184670be6) (w 0x222c42487db10e2 0x23543ae8917078e 0x22744a080390e76 0xe439d8ae10426)))) (q (q (q (w 0x197a01cc1d71282 0x228c2b78d0103de 0xe41b383af06ea 0x6f41bd88288073) (w 0x84e033820b17c6 0x21fa186c42b0fd9 0x34f21bdc039096e 0x1d7448b8d671a42)) (q (w 0x10ac52d88a90c0e 0xbb417f893706f6 0x21c4267884b09e2 0x175444e88a310c2) (w 0xbfe033803910fe 0x212c5d3893706f5 0x21fc43082ff061a 0x9845d042ff8072))) (q (q (w 0xe443f884b05fe 0x2e82130c1d710c2 0x218401c887f1096 0x184c2a5853485ff) (w 0x764109820900be 0x20a42ef81390976 0x1f041fb83fb010e 0x2e9c1758b27079e)) (q (w 0xbfc26580f110e2 0x19c01c887f1096 0x98445581d710c2 0x344545851e810f) (w 0xd344708ba7072a 0x21fc033884b116e 0x21c0eb88610072 0x8240d28a0c81a3))))) (q (q (q (q (w 0x34ec3e0813903b2 0x212c25d842d0856 0x2184033803910fe 0x34413088ab03ae) (w 0x34643885dd1052 0x1f041568a431051 0x25c44ac8a09127a 0x212c22f80d1113a)) (q (w 0x22ac430803910fe 0x21c45182610342 0x2ac506408786f6 0x10b421581d701a3) (w 0xe443f8861010e 0x93c1ce8b18810f 0x2a8448a8aef0bde 0x2fcc0978b4b055a))) (q (q (w 0x26c0b78d3d0f82 0x9c449089591a42 0x181c45580ff12e2 0x1f6c45485d5088e) (w 0xb9441480671092 0x21c1f1887105d2 0xd9c640409b8802 0x116c0278bf306c2)) (q (w 0x29ac53a813d068e 0xbdc177839d074e 0x1f6c07488df07da 0xe443f884b1116) (w 0x1d6c4a288ab10e2 0x25c44bc875d122e 0x1e8404382230342 0x100404d85d5087e)))) (q (q (q (w 0x21fc19d82e51052 0xe443f8a490072 0x21e02f86c6809f 0x86c0e7849b0412) (w 0x12dc25d8bb5119a 0x21fc42585d51432 0x228c02780670072 0x32dc6478cb88137)) (q (w 0xe443f80670976 0x19c24d88a3009e 0x6966648c7081ff 0x26c1468c8300cd) (w 0x228c02780ff14ee 0x2ac01c887f1096 0x14d2027c5dd0baa 0x21c2b7405f80be))) (q (q (w 0x152c4fb82090ada 0x13c0338221039e 0x13c03382210592 0x21e6248066809f) (w 0x99406f815302dd 0x254c0d085ff0d02 0x9cc043818f0572 0x227403382c90596)) (q (w 0x204401c887f009e 0x75c1ad81d70156 0x13e0f28c4e8073 0x19e172854d1425) (w 0x5c2043c6d51701 0xe8c2c0409b850e 0x1c443068697046a 0x15642a284530e1e))))))) (q (q (q (q (q (q (w 0xc3c028801b0372 0x19b467a82011456 0x1ca43ae88d90bfe 0x1304144834112e2) (w 0x1e942c989de80a3 0x17643d180390baa 0x3fe215879b0802 0x28fc368854917a5)) (q (w 0x285c21580ff0f3e 0x16e207fc4230f22 0x1e942c986011616 0x10042ec80390baa) (w 0xc4c27d842b0f46 0x92a0a9c791142e 0x17b42348b190d42 0x1e3c3c389ad0bde))) (q (q (w 0x9c43a485930f32 0x6ec303875b0e56 0x1ce42dc87950a0e 0xe42c9894704e2) (w 0x1e4450b833b0802 0x181c07f84d90a42 0x54c3cf842b0f46 0x17543d240ff8bb2)) (q (w 0x17743c640ff81fe 0x296c590872082a7 0x16e427d84f105da 0x180419882710e72) (w 0x133c3d287950b26 0x10042ed85d70072 0x3fc3ce842b0f46 0xbb448b8d668343)))) (q (q (q (w 0x181c1bc8ab90eba 0x2e843cf41b98aaa 0x1d8c2e984cf0372 0x10ac3d18a1714ba) (w 0x24dc3ca80ff0f3a 0x2e820e7c4290f22 0xab44fa41d78f22 0xd43c2803903b3)) (q (w 0x1e440eb845f164e 0x1e3421587a30852 0x75e0e787a50342 0x23720f2c4cf0371) (w 0x18043ae81b913e6 0x26d43c28c170ec6 0x18040eb879f0a72 0x1e5419881cf0f4a))) (q (q (w 0x10a43c881a10f1a 0x3fc3ce842b0f46 0x1d8c01a8a5c8343 0x1e4450b88e506f2) (w 0x1e8c27e80ff0f3a 0x6e60d0879b0856 0x1e7c0dc85d30f49 0x2ac417889348373)) (q (w 0x1be412981b30b2a 0x13043ad89bb13be 0x181c27e81b90072 0x1e643c787870f3e) (w 0x1e4450b833b0802 0x6843cd80ff0f3a 0xa0a0dcc42b0f46 0x6cc2be82390466))))) (q (q (q (q (w 0x164c3ad86f90e56 0x19c3d28601128e 0x1e643c380390982 0x2e820d9c7a30f36) (w 0x28fc3c681b3006a 0x1e740d081b90846 0x10ac3c88a1701fe 0x19c50b41b38802)) (q (w 0x6e451f842b0342 0x3132033c7910846 0x1d7429b84c10662 0x176c50980390f2a) (w 0x1e94300879d0f36 0x2ddc3c441cf8f46 0x2ac3c582110442 0x68421481ce83af))) (q (q (w 0x1e4421181b9147e 0x10ac03380ff0366 0x3fe2ed803880cf 0xb2a0d0c7a30b26) (w 0x18045c7876303ae 0x9cc3d1879b0f4a 0x8846e68cfa8367 0xa1401c41b98156)) (q (w 0x99406f85db07fa 0x13ec0dc87890332 0x1a0439c81b30b76 0x2ac3c585ff04e2) (w 0x1e743d1860100ce 0x17743d281a10f36 0xab408487848343 0x19c3c8845f0bde)))) (q (q (q (w 0x19c1388749096e 0x1e343d187a50c02 0xecc37e41a18342 0xe401a84b31942) (w 0x19c3c881a10b26 0x12da0d0c7a30f4a 0xd45dc41b380ce 0x68403381b3124a)) (q (w 0x6e603384ba8343 0x54a0e7cb0f1acd 0x73c3ce89f5055a 0xf3c3c283f705da) (w 0x18045d0845f08fe 0x28fc1b380670f46 0x1e9401c81b90f22 0x54c5db84b682a7))) (q (q (w 0x54e3ca80670342 0x18043ce81cf0f29 0x1e8c1fb82ed0bb2 0x28fc0a98b030766) (w 0x1e940d081b906ce 0x1e4435480670f22 0x17743ce415380ce 0x1e7c01c859314a6)) (q (w 0x117c0a980350f4a 0x175c03387a3096e 0x6e670089d48343 0x19c25d8a49006a) (w 0x12dc2eb81a102a6 0xd425b41a180ce 0x2e941ca41d780ce 0x4e45224213869a)))))) (q (q (q (q (q (w 0x1e543d28603055a 0x1b8c60b89370f0a 0x75c01c81b30426 0x2ac3c580670f22) (w 0x54c3cf81a10f1a 0x1a22033c0670976 0x2be20a9c603055a 0x8e44fa8a45089e)) (q (w 0x31fc1af41a18b26 0x2b9c1f88409094e 0x23b436586b505ea 0x368462c8a288367) (w 0xda425441d79342 0x176401c422388c6 0x182c4c7879e846b 0x1e72125c6050f4a))) (q (q (w 0x2912127c5d90a7a 0x93c01c82390482 0x37c3c680ab0f16 0x5c40b9812f028e) (w 0x119c1258a29010a 0x9064d087970f2a 0xcc452282350f39 0x1e2c32f89d9054e)) (q (w 0x7d2127c1390156 0x23b452f86b50802 0x334127879f06ea 0x1e340b9816f00ea) (w 0x119c1208bdf0202 0x1e543cb824b0f0a 0x203c305880683eb 0x92e12587968483)))) (q (q (q (w 0x93e437860b10cd 0x203a129c0ab1479 0x30b2130c79f01d2 0x182c5ed4283800e) (w 0xa16061898f1bfa 0x1f8a143c60b192d 0xa2c0638575131e 0x12dc143887b087e)) (q (w 0xbc6143887b087e 0x30644b780e90009 0x1ef46478139055a 0x22440cc8dcb0d3e) (w 0xbc44368d590f3a 0x37ac2ba8239099e 0x20340f8898f018e 0xa1c43d88430156))) (q (q (w 0x234c5d042f19136 0x3a41d042ff8d52 0x1aa420082ff000a 0x9f4143887b1086) (w 0xc3643680ab101a 0xc34187c5d30071 0x1aa449b894a861b 0xed4186879d19ba)) (q (w 0x20941788d770c02 0xa1c43d884303e2 0xc3644d8b531136 0xb240f584b103f5) (w 0x1d8449882bb1872 0x22844218555107a 0xa1c43d830d0c06 0xc342aa883d14fe))))) (q (q (q (q (w 0x207c30283b4861b 0xc340e081f1050a 0x25146a4830e850b 0x1fc07485f30d62) (w 0xe4421b876b0f1a 0x1aa425c8b9b06ce 0x207405582ff000a 0xa404843139032)) (q (w 0x2ac0b781711806 0x3844062810c868f 0xd6e055834719ee 0xd6c32f822b0299) (w 0x24dc2588a77064a 0x1aa41898481090a 0x7c46bb86af05fe 0x70440c80ab1abe))) (q (q (w 0xe9448e414d861a 0x150c03f8039000a 0xc8418b876b12fe 0x24dc258881d1932) (w 0xd9c40c845f08fa 0x17cc4a78a708627 0x174c0748039103a 0x10fc03f80050f1a)) (q (w 0x12dc3b584010856 0x1d841b383130d0e 0x2ac6af8819029a 0x5362eb830d0382) (w 0xc4e4298601109d 0x10ac192cb530311 0x2ac5b14369829a 0xe862e1867c86f7)))) (q (q (q (w 0x203c3be807f1821 0x205407487a48747 0x2ac002860309d6 0xebc00083a2875f) (w 0xdec000c0ab000a 0xacc70082c90422 0xc9421f85c916a6 0xda420084a103e2)) (q (w 0xf82192c931029a 0xda65498925006a 0x12ec1a681b90311 0x1e0c301877c8373) (w 0x2054301880e86f7 0x6e425b43a38156 0x5341928b530bb6 0xbec01086fe864b))) (q (q (w 0x1dac03d803709ce 0x9e411d8b8f0386 0x994133827304ea 0x205c41080e90742) (w 0x28ca010c1990382 0x1dac25e807f06ce 0x10fc5c782110fc6 0x843c684410516)) (q (w 0x208c4ee80c70aea 0x24641b440218382 0x84002842b1742 0x15d42678d5909c6) (w 0x27743018827018e 0xc946af8819076a 0x7040f880ab029a 0x2d4c0594021861a)))))))) (q (q (q (q (q (q (w 0x211a010c021050a 0x223a03dc8530c06 0x204a059c8890c06 0x536055880f0c0e) (w 0x9d643c86051131 0x205213cc28710f5 0xa1605588070c0a 0xa1e40a86011025)) (q (w 0x265a17dc6030f49 0x10fc10a430d8156 0xa1a192cdb31932 0x181441642878156) (w 0x27ac4c243a1903e 0x23a45988bee875f 0x1a34345893f1236 0xec60cc82390532))) (q (q (w 0x246c1008b4904c9 0x806346868b127e 0x37c03a89c504c9 0xa74097816f02e2) (w 0x66416582730402 0xa1415382b30742 0x9d2100c1e70042 0x8064c68201075e)) (q (w 0xebe3e286050f6d 0xed626c8441197d 0x20121e5c0ab0519 0xae43d5841b8e4e) (w 0x31c17883b1102a 0x155401080ab0796 0x177a178c2a70402 0x277406383cb8aea)))) (q (q (q (w 0xb2c1da820105e2 0xae43dd42f18566 0x208c448886b0e4e 0x15d42678d591132) (w 0xacc01080ab018e 0xbc60f8820105e2 0xae43e1872717f1 0x227c15989dd0042)) (q (w 0xd821dac2f10c02 0xcc414e807f1446 0x2fdc5fc89a906ce 0xed445082b913ba) (w 0x8415982f117fe 0x7bc6d442f1854e 0x89c164820105e2 0xbc62b3852e8403))) (q (q (w 0x5c2100c98f0401 0x182c40f43b58292 0x182c3db4437904e 0x4d45f844478f7e) (w 0x9cc12886dd088e 0x99c1318191032e 0x80412086671236 0x248414c829f0156)) (q (w 0x94601081fd0cca 0x111e45086031135 0x232c227c60310dd 0xbea229c4470662) (w 0xe8c055826101d2 0x1ca422a829e85f7 0xa7a22ac9210e0e 0x2df438686210b4e))))) (q (q (q (q (w 0x115433281fd00ea 0xe41088021049e 0x8042eb84370ba6 0xe42eb84370472) (w 0x942231c2010ba6 0x5c40b7807501be 0x844097824f0276 0xe42eb84370472)) (q (w 0x98a09dc2010ba6 0xb1c03a8273168e 0xe42eb84370472 0x246c0fe82010ba6) (w 0xa7c346868b127e 0x10dc11c84630276 0x174c01c82110042 0xd6a09dc5d70402))) (q (q (w 0x153c242824f8856 0x9460f881eb0bf6 0x94416385c70a9d 0x4ee09d87c70bae) (w 0x2864002895f1861 0x1214215843b08e6 0x7ec2a7845f0902 0x7ae055827303d6)) (q (w 0x4ee16482250275 0xb2416385d703d5 0x7ae2e980390f8e 0x90209dc13b04f2) (w 0x804055813b03d6 0x844474413b8576 0x115415386650592 0x22e411c84c10762)))) (q (q (q (w 0x175c5cf86af1166 0x53401081f10156 0xc3c2ba84cf107a 0x80409d898714aa) (w 0x536229866a8277 0xb241b3821100fe 0x62401082b91636 0x80409d890d00f6)) (q (w 0x84108814c83d7 0xd6a0a6c2010276 0x1fc0a682c90566 0x12dc25c842b06ce) (w 0x7ac049890d03e2 0x80409d81890516 0x6240f8824e829b 0x7ee100813b121a))) (q (q (w 0x7ec0d2c1a50975 0x62414582b303f7 0x4ec486809303d6 0x7ec48642418402) (w 0x7ac0c4828b0126 0x24320f5c13b0402 0x2d8c00041b98372 0x6e4200842b0b92)) (q (w 0xb2410881eb0bb6 0x2ac145814d0482 0x24346fd818903e2 0x24c404982010276) (w 0x53652482688003 0x21ba0dcca4d0769 0x156c45388270aa2 0x6e403a866b05e2)))))) (q (q (q (q (w 0x1ac10a836708a6 0x894700828b03da 0x111c01089311162 0x41bd86850492) (w 0x804486818900f6 0x180c41640018276 0xe9430f4021904e 0x2a5a09dc0e905ea)) (q (w 0x7ae16c82df0856 0x6640f5813b0009 0x20d401c883f0472 0x17742ec8bd91032) (w 0x2c16a88010f22 0x40f880ab05b6 0x13ec20086da83f7 0x1b2c34f858307de))) (q (q (w 0x19f433f8dcb11b2 0x66417a813b04ce 0x42ec80390baa 0x4ee055800501d2) (w 0x1eec19c868f08b1 0xcf46e58b2708be 0x4ec44c886b1336 0x176401c85d50472)) (q (w 0x4ee05580050002 0xab44be81130221 0x1a7c3d58139184a 0x202c6e582f508be) (w 0x175409d8815100a 0x1400085d90072 0xe445c241118156 0x2364663835b09f6)))) (q (w 0xbd434f83f10d92 0x208c6e580e9074a 0x7c408887fd103a 0x176401c85dd03f6) (w 0x44605580050002 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15704530991),(1,544997684231667760),(2,14362787926),(11,132506252443793),(16,1135039059976003642),(19,968357492835819654),(26,16309264599),(28,1982578),(36,12550545547),(39,1067479567739257007),(40,11693395901397533929811390012770551132068507861026),(41,21269980674613375845249318367881609230),(42,8966176092743229816966),(47,8707921672962181513359),(49,13624287371),(50,104580053358461655569883162),(51,123709487775768),(53,96767224979595),(57,120960037658772),(59,1085491219214647472),(61,138554572824705),(62,82209907429036953385967623),(67,38689795660241639324131342),(76,14362001441),(77,6936682921528885657739),(78,1504280897804525648),(79,96768768565387),(80,14026924169),(85,183),(88,3570021033118331778291167169560598),(89,138554572284005),(93,136905574064281),(95,8892019777293851410572),(97,1425454),(99,136905372737650),(103,1441853),(104,16644440216),(110,8302007695911230292104),(120,1085489020795371696),(122,118211795427475),(124,118761685377159),(126,968386083359498375),(127,1532018),(129,32040297801453765893636102),(132,8892344074954694213789),(133,11437814574651831443511),(136,5050916747929738115383605590351897),(149,66800826086393288456257672),(166,1080987620124197008),(167,9298167937122211668057),(169,4612194957624229470234),(172,136351656943768),(173,1134992876326314011),(174,121508719665298),(181,84672664182919),(196,138555110064257),(198,1819509228529057826),(201,255045873673483133110011969546),(205,8855274904080005603375),(207,9298212941231439978587),(208,316950433453550337362550546487),(209,108203325485551235583762519),(210,9298240000769737851024),(212,1013429227600052344),(214,1932103070188789786),(216,132506655072457),(217,21269737268365157754415542545311514630),(219,1085491218274820249),(220,102265051529354),(225,2170465435547780508135207559380998),(227,14765236372),(228,11437526291493953937430),(230,16174669963),(231,576519582283071558),(234,9150666047630171045977),(235,968360241749172248),(236,4612231017210392829981),(242,41210976791882236995143954759452155921),(245,1121522766153703619),(249,4722848400468722704410),(250,8265109704713872482328),(252,1121528812595183810),(253,9187491965836100378671),(258,3394610781114079592462),(262,563012082338103325),(265,8929305117096456888464),(270,1139547061408768157),(273,12987084341976249335885),(276,76473745654651477036343441),(282,1925234),(287,11289920813158069854226),(289,576520133112717354),(291,102816552476818),(292,1135039057962737692),(293,123155503915032),(294,9150287690829002579996),(297,16644538520),(299,8633760840166997958711),(302,2596396037224723877486126872838158),(303,7017998479299053705291418459914246),(304,8855256894083166822423),(309,118207567044691),(310,4722884453457749278807),(311,76170960720856715658788911),(312,3383424),(314,1135033564968001638),(320,4193041013739506657534169685653457884810518545),(321,1040455773099180171),(322,138553498542134),(323,138555109154870),(324,576519582752784426),(328,7158124924002987294865),(329,1085484072456175761),(336,9150593984536695742522),(337,842269348727013518),(344,563013731606028348),(351,138553499295945),(353,8855446057364291846193),(366,14794739153262386675778),(371,1121529913314828501),(377,37783101309053013345042446),(380,136901814566936),(381,9298239960631724400663),(382,100957333674372041076719688),(383,1139543211977138370),(384,12618117929805699014681),(386,117661167575174),(387,8929260077797285707910),(389,2596396037224760788993072257359898),(390,103366643761306),(391,2072690),(393,138555109695617),(394,127243279833567804797796360),(396,576490992228941846),(397,1049465171511795922),(398,1121528813870252208),(402,75263934260713620866474124),(403,9150593986187239162008),(404,1085464276884332678),(412,1035913683047768091),(415,1630361895557636173),(418,9187573055923462791344),(419,963865988104913040),(431,183623811153990),(432,183623811153934),(433,183623811121166),(434,183623408467982),(436,623997044324428727022622670934),(445,1135039057157431312),(446,1860045476150861904),(448,12322934004626560786446),(452,34156102444244243623182365),(455,76171477310785256679997496),(457,123159598211216),(459,131956429430928),(460,12765628834750780629021),(464,1135030263882981434),(465,138554572283958),(469,594280737404849183191382851616),(470,12470404365078758055954),(471,1135030261869715484),(476,12323479010008984322062),(477,133055135768722),(480,11585037196439035723823),(482,25577393810343913037974723888666443825518087421969),(485,138554170097779),(486,203417369329699),(489,66498705311953524133896332),(491,4612194984015327617083),(495,9298240005718076661856),(496,623997044361412295409329045698),(501,1540279456911474758),(502,1540279456911474710),(503,1540279456911376406),(506,1013428676837523613),(525,55010736960401654182920221),(531,13872496542762679066649),(535,1121515618656944322),(540,1121515617918664857),(544,16711549081),(548,114852565094406981922807837),(549,12987070839973862924320),(550,111829881547431942942285874),(551,131950053400666),(555,1558296054712647754),(556,1558296054712647706),(557,1558296054712582170),(558,1558295504352788506),(560,1040455772025577647),(568,34759975017706603835482134),(573,2515266406971510306941989988876316),(581,4722830383870988599310),(582,123160135016604),(583,138553499295900),(586,12322906979730530115598),(587,12322888965331752443921),(588,1585333595798208585),(589,1433742),(590,114861530230040104836759632),(591,12987070831177367224352),(593,7708172398800220013494626989596701),(596,12987084341976316444752),(597,12987084341976316444704),(598,12987084341976316379168),(599,12987084341976047943712),(602,104580385368306145383096346),(609,194620672491619),(610,194621209362531),(611,194621209395299),(613,132505983885488),(614,16242229475),(615,16242262243),(622,12322934004627232448526),(623,109420847483397314911625258),(625,8634112156672665083962),(640,12765583798203610259485),(642,2329664114369027575345126066646164347344324461027418980381),(646,963870386017124486),(647,13282196222757367775272),(648,1812127759),(650,1085493966248730794),(657,16617195862012337758505639367315480582),(659,63145347830456800377835441619514777626),(660,38689574294818501500985358),(662,563012083009732650),(665,14757935755252007075892),(672,33853944816841031007141922),(673,1089989871509602502),(674,1639378441600868428),(675,1139543212648169617),(693,13023964328121953124432),(696,96768768688273),(697,4722884447410435317786),(699,1598832846787903522),(701,203425893236837),(703,13355929156955450859567),(706,136904298914000),(707,70730425165314363635752986),(708,837755303000948879),(709,13909362977973501091862),(710,102814740168732),(716,11693407051768969978620065752717767249644155453446),(720,13724918087124272185396),(721,12765664862997775466522),(722,13724936103172250435636),(723,1163291),(730,921139219441970303187357958226),(731,63145794043468081231188187460934246448),(735,12322934006825852723217),(742,1121530463741853880),(744,9187564043226247004313),(754,14429659163),(757,118209245290641),(761,1504261105521393678),(762,133605160050835),(763,12618009843415447429145),(764,114361894051976),(766,41875550224940676663520618621694238746),(767,3539072),(772,145657470238023674397888280710453490106374),(774,14351864145614343323654),(775,995413729243398294),(776,8855274888140710928435),(778,14942159955973048975366),(779,15089733908562725388294),(780,7932780074412939157537),(781,299615645535687765429831761960),(782,9187577558973267247304),(784,3547451),(785,129204361674891),(786,1747451634491129890),(787,1080966725309087856),(792,3318037),(793,16979828793),(796,15680200893645053157423),(797,3514649),(801,837765748428578951),(804,1787984031137464354),(805,136905372786883),(806,1974333),(807,3187043),(809,11745312907),(812,1135044011537080521),(813,6789090952341408055430),(815,16174776465),(816,12618090917005437370455),(817,76171255940843675956478008),(820,1085467576290951184),(822,3547439),(823,3186995),(824,14315123807345938333762),(826,16174768312),(827,563003285842821152),(829,4237642543515028428393852329292736487647207458),(832,3547447),(833,15100256337),(834,1121520015293784209),(835,1121520017038917777),(836,576493741612089370),(840,12765709902292852490266),(841,1139547610023477393),(842,15705358563),(844,14020088512500852293692),(845,3285347),(846,3318087),(847,9187564039927443767453),(848,14942313105852063088706),(849,15052993570294320398402),(850,16712081561),(851,124804368777350),(853,80273610948643),(854,8265105217604838694970),(857,576519582283071502),(858,3514703),(859,747783489994383623398969696294),(860,3187027),(861,80273610948709),(863,1035908187906162790),(864,4722884429266077171738),(865,37783101309056310470508573),(869,3514711),(870,76171292834328529203331168),(872,1117025214175879373),(873,36574175471427282517884953),(875,4722875446258225520654),(876,3514715),(878,16980050077),(881,123709555286161),(882,8633783371911648034922),(883,37783101309053563839152154),(884,3514721),(885,1080944184179867760),(886,6493938540813246103686),(887,702641815480746012),(888,1116972981198831736),(891,14497276039),(892,3449191),(893,123708548259985),(894,1035946675981140177),(896,1053921484755820559),(897,1053922586415644778),(899,3416427),(900,76171182126845784897667119),(901,2332704912893443004169322554933273),(906,2072721),(907,657604719695413264),(909,10268819591),(910,8486322008206566809616),(911,3481969),(912,576510785049116686),(913,100067236438159),(914,15200680128819680215120),(916,3416435),(917,3449203),(918,118211594018951),(921,13761568335255637671942),(922,139103322112205),(923,563003285842886688),(925,576514084792041504),(926,8634112177563386011744),(927,122408203798455938494070850),(928,5387097863744825712655),(929,109412398870107955571154991),(930,222109000089699),(931,4722848424660730306640),(934,576493741612023834),(935,1121529914053157089),(936,118211593576471),(937,131947905630289),(938,126454374121488),(939,1035927975893524519),(940,5608458770086332391440),(941,3440768),(942,3473536),(943,1013424279059447961),(944,1139547610023592130),(947,297140974714950986839901093940),(952,4722911482202137485337),(969,12765664871794137030682),(980,9187564043226314383574),(983,940945655644488538823070539856),(995,16711647385),(999,1360113478899417105),(1006,8707921675161204768911),(1009,9298280542512569057464),(1010,4612194984013112664081),(1012,104580717292610279621181466),(1013,12617973809),(1015,127006881923177),(1016,916151800548050767197394845712),(1017,2535600817311215543840439949131810),(1018,12618090917005437362198),(1020,13356005721448725102683),(1021,12765561280206010277917),(1025,747788327911460538984306098190),(1037,9150679559528766914738),(1047,123314123386405015691821122),(1062,9150292205975515480184),(1067,594277717488507509180875276428),(1068,1932092624492707862),(1069,1540267),(1073,871585955591930147659150131232),(1074,1058472368484516015),(1112,1540241),(1114,8486470633048497086598),(1115,121510599205058),(1117,126458670014677),(1118,13355960682153648021546),(1119,9150666047626010296409),(1121,1094503917638443206),(1122,86321931640974),(1123,1657386792527921249),(1124,2332724718724998253256490438705158),(1125,138554169589835),(1126,237),(1127,16980074641),(1128,576527280542253112),(1129,9335065932723790733506),(1130,576514084523606048),(1131,4612231007314721300560),(1132,3481959),(1133,4722884455657577693222),(1137,75264524452934591073083562),(1138,563012083009781840),(1139,6715177846115918069792),(1141,1080949679992873053),(1142,3506304),(1143,576491542320398358),(1145,11142315338119512449038),(1146,8486466127797655748697),(1147,118210050629785),(1148,14020088512500382261301),(1149,13577348635934796931113),(1150,100954161428872561898864654),(1151,8855473083357954695207),(1152,1121528814205984944),(1153,1121520012542247048),(1154,1558366973212639306),(1155,9298240005718076555306),(1156,14429659278),(1157,14429667481),(1158,138554573062273),(1159,84672663699510),(1160,963850593868234838),(1162,576511335945879578),(1164,132506252411081),(1165,3449143),(1167,2332704912893258541233834354253850),(1168,3416379),(1169,80273610948698),(1170,1035949424827359432),(1171,1134987379708313724),(1172,1008886590141939808),(1173,837749804301860922),(1174,837755852756664378),(1175,1286190),(1176,184),(1179,1139534415615557826),(1180,1941692),(1181,37783396492986988307603485),(1182,73148535495878545505796253),(1183,3481903),(1185,576514084792107040),(1186,3449175),(1187,563016481593032760),(1188,819735405792378934),(1190,12550643847),(1192,1540271),(1193,2072751),(1194,9150404798711757217846),(1196,3416445),(1197,138550344384558),(1198,851282044666724406),(1200,10336018579),(1201,12550611091),(1202,102814740168794),(1203,12765561280205473407005),(1204,14430003350),(1205,4722911466257004249113),(1206,563012083009585200),(1208,3408000),(1209,2892111),(1210,118207634554904),(1211,1012735900393173226457181380626),(1212,3416411),(1213,284754017687192385712879280150),(1216,1135043453593067613),(1217,127558852329543),(1218,138555109933185),(1220,123153624596526),(1221,106394622792077815088644128),(1223,2072817),(1224,1135039057694302232),(1226,995414277253963912),(1228,1035891143059628115),(1230,15503745190),(1231,13208413754460270542886),(1232,14429593735),(1234,576522881690370096),(1235,972895731307430035),(1236,9298275991627766390811),(1237,14497276099),(1238,499769),(1239,138553498763357),(1240,111834271913060480337002546),(1241,287236849089221411937397956634),(1243,100616455241779),(1244,188022327369750),(1245,576527279736946744),(1246,183624683593798),(1247,1085491220019953817),(1249,11437526291494759424041),(1251,2028448957264014187361744988487686),(1252,13208332681419566800943),(1253,8486322025257252274310),(1254,113643749955256794804297784),(1255,10335928343),(1256,127005405601927),(1257,11142315338119445266446),(1259,13651153631026661179442),(1260,4722780864068108902429),(1261,576524531696156754),(1262,1135043458022514746),(1263,544999334170386520),(1264,100953939833753197487767566),(1265,13208332681418425950255),(1266,576529479565672540),(1267,1121528814004207791),(1268,34758831188952601950732314),(1270,13651108582383788974135),(1271,1286289),(1272,1013430876666085521),(1273,3481963),(1274,563016481593065532),(1276,11585073225236054728730),(1277,131951059804241),(1278,4722848401019082522671),(1279,133055471313042),(1280,37783101309053012002709530),(1281,133055336538247),(1282,8634040080387332194393),(1283,563012083009323025),(1284,14020088508102268911676),(1285,13577366650333239574576),(1286,136351657099416),(1287,139104327958634),(1288,28455182449),(1290,1103501219409232066),(1291,1013429227600052418),(1292,1121520016837673154),(1293,8154433776310325674119),(1295,16712081639),(1298,136903694680169),(1300,684627416971264024),(1301,576487143736950822),(1302,7674746338161263214731),(1303,4722830383871055749134),(1304,247607957310063223078670909446),(1306,12618608837559453409302),(1307,15101198429),(1308,4722803382066446860314),(1309,871584749912845593437014818848),(1311,1085491219483205826),(1312,10335953035),(1314,4722884429816101527578),(1315,544997684231733304),(1316,15101264077),(1317,1117016417008984216),(1318,1204366),(1319,139103322177693),(1320,15101296841),(1321,563013732679901276),(1322,136355549880545),(1323,871585959133813122043715788832),(1324,837755300987248698),(1326,123709823754385),(1327,72541305245646266477281368),(1328,188030850195478),(1329,62128917250080),(1330,576519582350270546),(1331,563003285842837578),(1332,693282995252667918627511648273),(1333,247615514018863101733507317766),(1334,127005338452103),(1335,1121520016703504534),(1336,12618090910408166268950),(1337,13356005721448725102666),(1338,2028466291749516060052333485178886),(1339,1013429226861772953),(1341,96768432914478),(1342,96768431890447),(1343,2039961),(1344,1585329197751697440),(1345,86321730297995),(1347,1585333595798052896),(1348,287236849089221411937397956637),(1350,1974504),(1351,1139534415279964305),(1353,14497112150),(1354,12323470003356264169486),(1355,1035946675981140168),(1356,32342123342433154566053902),(1357,12618090910408166268998),(1360,11585118278274758623261),(1362,8855446079355061403737),(1363,1080992019110355094),(1364,14429667463),(1365,6125867125761287662362824324538382),(1366,9335151509361906958493),(1367,1121528814138876080),(1368,13208413754460270772294),(1369,2072760),(1370,1044962122311319752),(1371,819741454247182390),(1372,9150666051479267770566),(1373,21270183533374755186143374811437858850),(1374,16980050095),(1377,127008090284167),(1378,15101296721),(1379,117570471080877648846643206),(1381,11811659833),(1383,16980140138),(1384,12322934004627232448586),(1385,12765664863547799822362),(1386,1228827),(1387,1228939),(1388,648596970684858415),(1389,544988887400505424),(1391,4482892896340643333590559902236808),(1394,107212048482320),(1395,576517383058546710),(1396,96218408689806),(1397,131956428898385),(1398,221199),(1399,114852675792881974466011165),(1400,1558304301117038618),(1401,15101263953),(1402,4722929491653046231125),(1403,1932092074401251350),(1404,576524531696025650),(1405,470970902724739800522338860973214102921222),(1406,13355827335),(1407,7158129430352400441490),(1410,2028456387322249135360833805762570),(1411,120956816359563),(1412,1441949),(1414,8117522241875204046988),(1416,123708816728209),(1417,127006881423399),(1418,127000640020519),(1419,2028466291749516060051783729364998),(1420,2535600816102142132265419658395682),(1421,1121520016233611421),(1422,819741453911638070),(1423,1085491218274975889),(1424,1228815),(1425,136905372786896),(1426,84672664125494),(1427,1013431425616593053),(1428,819734303528853558),(1429,2028466291749552949036331521163270),(1430,9297978721614015414304),(1431,38689869460746877603864623),(1433,247615514129584100224161562642),(1434,1666466560019808338),(1435,1261583),(1436,33853944816845430664527938),(1437,1080987619922960528),(1438,6899902032168579448978),(1439,563012083009724464),(1440,2535581007851665260734022372622370),(1441,14429839495),(1442,12323433926726932578318),(1443,1163287),(1445,15200662114420969373776),(1446,2072622),(1447,221207),(1448,563016481593196636),(1449,1974459),(1450,114852675792886373922201692),(1451,1139534413803233425),(1452,12349464721),(1453,132506923630768),(1454,136903694131257),(1455,8929278101547080138926),(1456,3039579),(1457,1044962119693811886),(1458,8117522258917835604108),(1459,11745411214),(1460,75264524660127665011499202),(1461,62128917282904),(1462,12550643854),(1463,1139532215182966941),(1464,118761685926041),(1465,72543814282076662012780625),(1466,10066550799),(1468,118761684885575),(1469,1044962122311319761),(1470,1630361895557619754),(1471,132506990485680),(1472,1504264402646474766),(1473,12619077197077225750535),(1475,842273196279382070),(1476,7674741834561635860620),(1477,916177787583101432530488442964),(1478,222108463186019),(1479,16174743697),(1480,118207567044679),(1481,13577366650333038387277),(1482,1040455773099180175),(1483,1040450275608019079),(1484,1540287703315832914),(1485,1085491220020101314),(1486,1657393389933232205),(1488,1085491220020125890),(1489,8892267496166158172305),(1490,133055337078985),(1492,136904701403248),(1493,132506655137993),(1494,136905572950073),(1497,12618009843414642122777),(1498,9298280542513307295960),(1499,76171514204273961841959128),(1501,132506990543037),(1503,1121523864255873177),(1505,6715258910908740976686),(1506,100063209406518),(1507,94905289007702009469853725),(1509,1134986277444886544),(1510,1950085030084952078),(1511,6862873421734660751393),(1512,8265109701964690702432),(1514,106390195037559124419862560),(1515,118207634554970),(1516,8523413684433464967302),(1518,14429569159),(1519,14429937811),(1520,91278068826982759924899854),(1522,69518621698681120282239015),(1523,599232499111764944048062873734),(1524,111829918476942290041921591),(1525,8264843959346414444571),(1526,12322888959833724542993),(1527,11437499272096421175334),(1530,1753174),(1531,1974480),(1532,138555109154906),(1533,127008760782983),(1535,1135043455203942416),(1536,100615448510550),(1537,963870386017198219),(1538,8486511180284925698087),(1539,11585118260682304167978),(1540,84122774093914),(1541,103371643899063401802555474),(1542,183628039012422),(1543,1080966171660525626),(1545,1504258906229702670),(1546,13577380161131920097297),(1547,1013428126678753425),(1548,9187514500331542864072),(1549,1504264404458881038),(1551,11745304711),(1552,34155954825249610090799121),(1555,6936818044912077586578),(1556,133055739748507),(1557,12282183833),(1558,1040455773099180166),(1559,1139534415615557660),(1560,9335065932722649645114),(1561,102816552026166),(1562,1134992874514653275),(1563,1008891537675518010),(1564,139103322177688),(1565,4722848401019082498074),(1567,9150287705671201398812),(1568,139104865198232),(1569,14795212040019890470978),(1570,1008908581582118970),(1571,1441963),(1572,11812593830),(1573,1433766),(1576,8633724815218403786768),(1577,34458149445222360280268834),(1578,61147023406922231373257586619848196130),(1579,916148777938759212642010529842),(1580,14429692051),(1581,1013422628717961364),(1582,886440030163260555902432714842),(1583,968374534997622918),(1584,73148535495875246232772802),(1586,4722830386070548766731),(1587,968382784086392978),(1588,138548934877277),(1589,11437373171306787553299),(1590,9298248963432396005392),(1591,8634112154473641828406),(1592,1135030815652741276),(1593,6936818044912077586583),(1594,91277847448039477437923375),(1595,1035927975692394550),(1596,247615514129579597174290006026),(1597,819734300642893839),(1598,1532088),(1599,247615514129579596624601300998),(1600,1013424278791012509),(1602,235850210787342),(1603,15101198425),(1605,138553297805468),(1606,103365838463119),(1607,138553566240924),(1608,15100256345),(1609,15100223569),(1610,576514084523155473),(1612,1013426478418247825),(1614,1062978720112394410),(1615,7969898747490334834833),(1617,1013428677843796113),(1621,131957033476281),(1622,13355929156955920621615),(1625,9150422813659485626426),(1626,9150548930945954291766),(1627,1433757),(1633,1117015867252736089),(1634,84122774093878),(1635,13208337187767973240879),(1636,131955691233424),(1639,972895727415115923),(1640,8634085150470546735193),(1646,132506252288153),(1647,1080963972637270070),(1648,8486321995566612815926),(1649,1013428127618662594),(1650,10268844167),(1653,1507485),(1655,129204831092790),(1656,529894558580072327507948527762),(1657,1693423836756484184),(1659,102265051635847),(1662,132505111339184),(1665,702640713217220636),(1667,1121520016233693378),(1671,1135033558256771143),(1672,12282208403),(1675,1117024664487215270),(1678,10537255051),(1679,11745337483),(1680,11745280145),(1682,4237315833064222388369022851401518292576829506),(1686,9150639029324163661929),(1687,13087727702),(1692,1117027414004392086),(1693,8302030247998388715677),(1698,9150404784419448447030),(1701,136903225057464),(1703,1612345298024849446),(1704,11437499272096421175318),(1706,12765583798204147130397),(1707,837748699420811279),(1708,9187564043226314096814),(1709,215419702899913913437641719833),(1710,123152483745867),(1711,8633913996085943459883),(1713,702645114417979425),(1714,4612231018310575874088),(1715,1504261105521393734),(1716,9150620988537844391975),(1717,13651108582381641228307),(1720,138555110105305),(1724,1974429),(1725,1121520015294005401),(1726,118761282805907),(1728,8634112112688173015079),(1729,747786514375139103323181146126),(1730,109412398870107956040917039),(1731,12617900177),(1733,122408351372412926619615298),(1738,15089981642828732096546),(1739,10537345171),(1740,50180425894264476946820393908146864162),(1742,11745312913),(1744,10537279627),(1748,1085497267669303441),(1750,1013428676434567313),(1751,1013416579323601041),(1753,1013428677642829969),(1754,83572615635078),(1755,96217402032263),(1760,995412625906122888),(1762,111829881506892948957519927),(1764,72539681625894416395173928),(1765,1121528813467697346),(1767,1013430875457790097),(1769,1139544860908814513),(1771,827013466192358642834184208438),(1772,122407096840672632358789126),(1773,57),(1775,8264848490437457002592),(1780,108203104088588605979025455),(1781,128651182866538),(1786,108203325476538537428312111),(1787,777502516148493539412450148399),(1788,8855401009271242760281),(1792,1532049),(1793,1507473),(1794,1080990361923018823),(1795,9150422813660022513722),(1800,95667579125894),(1803,9298122867041077305433),(1804,79170877382671),(1805,9297843639464321851425),(1806,9150598488137800417432),(1807,8855139800492855271457),(1811,6936682921528885657740),(1812,11879063633),(1815,74962256266689966742110352),(1821,7896044216647773003834),(1828,9150548933144977547322)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577046 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x144c5b48bb71b95 0x4ee00085d90baa 0x12da088c1fb0222 0x4442158919124a) (w 0x1bb2088c1fb0276 0x7840f684e900be 0x8941e782c907ee 0x146c10982eb1436)) (q (w 0x12ec5da88cd0cb2 0x17e21584b71492 0xa6c0ad8139089d 0x19e41648921054e) (w 0x2c9c13182250492 0x1f8c32c839504e6 0x8e425b8a490976 0x21d209dc0390746))) (q (q (w 0x11c41d14201889e 0xbec100813b0802 0x444010805f000a 0x17742ea85d90072) (w 0x860fd80010156 0x1e1409c82ad123d 0x177422f869f0f1a 0x263c3d2878b1b96)) (q (w 0x19c0028795074a 0x7ec00080c70156 0x17544c8405f8042 0x86000802100be) (w 0x17e055828d1261 0xc4a063c5d50001 0x36a2088c521159e 0x8ac58f413b8456)))) (q (q (q (w 0x42ea818883f7 0x86010805e8403 0x40888201137e 0xfdc6e28004842b) (w 0x1a2c25f84e90e56 0xa9c0f089f90a6a 0x81401c832b0592 0x17641e789a900fe)) (q (w 0x3c41b38a3f164e 0x89c2b7856d16fe 0x2ac5fc821508be 0x4ec5ff82870222) (w 0x8045a989dd0002 0x804000854b018e 0x337428e8a8c818f 0x31e0108201018e))) (q (q (w 0x24012815d0251 0x26540528323008a 0x1f1c22084b70976 0x84063828b087e) (w 0x9631c867c8043 0x31e43a860510cd 0x44641c860510a5 0x240417583d1152d)) (q (w 0x10bc113854b16fe 0x844c781110002 0x21d40ad89b28277 0x1814544886682bb) (w 0xa9c15c83af02ba 0x19d401c82c50742 0x171417585a9044e 0x263c08882850a32))))) (q (q (q (q (w 0x4ec00285910042 0x89c5ad413b8156 0x4ee000813b02bb 0xba44c785d90b5d) (w 0x92a09dc0010276 0x10e409c80051ab6 0x8e42e780c7085e 0x44405585d90072)) (q (w 0xa1413a81990276 0xebc15386750742 0xd244c780210572 0x240416281e1193a) (w 0x89c000854b0ade 0xe40128bee818f 0x6642ee83a10bb2 0x24040ae84fb04ea))) (q (q (w 0x4142854b044e 0x31c1398021131e 0x41c0358012804b 0xff437e83930192) (w 0x1401081110a86 0x236427282ed004a 0xe8401c8bef0cfa 0xa2c2e485dd0bb2)) (q (w 0x9d40cc80c704e6 0x574480856f09f6 0x263c14282270a96 0x9601080010156) (w 0x8401285d51219 0x17544c240258002 0x601080250002 0x4010c9510185)))) (q (q (q (w 0x10ac5388004804b 0x45a640c78802 0x71419a85308193 0x370407980128223) (w 0x132c2498329039a 0x26fc58f81b7183e 0x624189822100be 0x32400080c3130a)) (q (w 0x30c10d84410277 0x86c061415d8002 0x453d41898002 0x372430187de8403) (w 0xf406980d5078a 0x45c1f6833b0076 0x4ec2008a190232 0x324059807b121a))) (q (q (w 0x1b2c4dc863b02ee 0x63c132867f034a 0xdec124890d0746 0x32400080c30116) (w 0x404002803b8412 0x32dc055827301be 0x804047808d0026 0x1ec00080c30596)) (q (w 0x3a401d403d8192 0x5bc0668a6f000a 0x23c0468013007a 0xb2c1398cb70402) (w 0x243403d89910746 0x32400080c30156 0xee0c4815d0276 0x4ec05588e30591)))))) (q (q (q (q (q (w 0x4061803b0312 0x28c2000c02503c2 0xe2012c195033a 0xd1c09785db0ae6) (w 0x2054402822508de 0xee00080ab000a 0x14e40e18a0718a1 0x224447f88991c02)) (q (w 0x65c086803109f2 0x5140c781910332 0xc3453082650af6 0x246c39582310476) (w 0xe426781df0d96 0x177447788ed0eb6 0x9cc06182110bb6 0x405580df0582))) (q (q (w 0x1c0c5fd8890807b 0x7f40c881970386 0x8ec53082650af6 0x246c395893f0462) (w 0x28bc01c84cf0d96 0x23bc476875b0eba 0x51403a85db0bba 0x3a40b78173028e)) (q (w 0x14108803b007a 0x43c139821b0186 0x31ea01dc0010156 0x2b9a01ec0ab044a) (w 0xde4610407b8002 0xee01d8c7c8167 0x444f86b310e5 0x34e01a8dce8193)))) (q (q (q (w 0x385a086c17d1451 0x87c220413b893a 0x62600088ec82bb 0x2d920cec0011349) (w 0x226a0d2c1e903ce 0x164c4ed41df9a5a 0x27920f3c001074a 0x806000846d0a7e)) (q (w 0x1daa102cb3306c1 0x175c15d807f1162 0x66427c8708842b 0x1d04132802f0062) (w 0x5140a380df1236 0x133c0b881730eb6 0xb1c13980750bb6 0xf44588b530002))) (q (q (w 0x8e40fb8318805f 0xba018c0010d82 0xbe159828f042a 0x7ca0fbc07f0e39) (w 0x28ac0c88a310b4e 0x1dec017876b0382 0x20404187770eda 0x89403a821100fe)) (q (w 0x1764017c001007a 0x4bc06f80308103 0x1dac03a817102e6 0x20401c85dd0063) (w 0xbc112803d00fe 0x2ac0188768805f 0x17545af403180fe 0x2062c78038807b))))) (q (q (q (q (w 0x16b210ac4c90071 0x15d426742418aea 0x92e2ba83ba8493 0x12aa127c001095d) (w 0x42de42518002 0x9d600085c084d3 0x16ea13cc0010b71 0xecc01c42858002)) (q (w 0xa6e1db8038850f 0x157a14fc0010ac5 0x42f842c58002 0xbee000856085e3) (w 0x12b2186c0010bd9 0x425443138002 0xca600085ee8633 0x159219ec5a90071))) (q (q (w 0x15d426643498002 0xdee00089cc86b7 0x23ba1c9c0011285 0x44b543a18002) (w 0xebe2ba85428747 0x9c21d8c8c30071 0x446842718002 0xed600085fe8767)) (q (w 0x25c21dbc0010eb5 0x43ae43bb8002 0xf460008a64878b 0x19621f8c0010945) (w 0x15d45d244378aea 0x9b6000826c888f 0x2f9a227c5750fc5 0x446a44538aea)))) (q (q (q (w 0x118e2ba85ae88ab 0x2762238c5751851 0x435944738002 0x124e00088da8923) (w 0x3052251c00113b5 0x15d463644a78002 0x12ae000873a8953 0x1a22256c00113c9)) (q (w 0x439044af8002 0x12ce00085268963 0x28aa25ec00113f9 0x467944c98002) (w 0x13360008a2e8997 0x28e2267c0011a49 0x43a644e58002 0x13ae0008b2e89cf))) (q (q (w 0x2912278c0011475 0x15d433145138002 0xe3e2ba838e8a33 0x34e2282c0010a09) (w 0x452b451b8aea 0x147e00089ba8a3b 0x297a293c00115dd 0x206c01c45378002)) (q (w 0x14fe2ba8a028a7b 0x872183c575060d 0xd401c421d8aea 0x122e000848a806b) (w 0xe22a1c0011229 0x42b945498bea 0x15360008aaa8a97 0xa222a7c0010d81))))))) (q (q (q (q (q (q (w 0x412142898002 0x154600087468487 0x218a2acc00117a9 0x1d3c01c455b8002) (w 0x15862ba89fe8abf 0x2be22b1c6cd0071 0x436b45658002 0x15ce2ba8c568acf)) (q (w 0x7ca2c1c57518c1 0x45aa41f38002 0x165600087708b1f 0xf822d4c00118c9) (w 0x405843e18aea 0x16b60008c3a8163 0x161a185c0010615 0x41d545878002))) (q (q (w 0x14e00080528757 0x2aea294c0010a51 0x15d42bd45af8002 0x166600085988af7) (w 0xe212ec00104b9 0x464a4345868a 0xb9e17380388b73 0x24f22ddc00115e9)) (q (w 0x404345bd8aea 0x15602a8038810f 0x792028c00100a1 0x40e741e58aea) (w 0x16de00085b6839f 0x682109c5750425 0x40d941a18002 0x600082228367)))) (q (q (q (w 0xf201cc0d30071 0x175c441403d8aea 0x52c1f8856281a7 0x25644bc8921103e) (w 0x1edc44188670776 0x158e4d785868447 0x24151803318cd 0x2cec1254033820e)) (q (w 0xce04780328547 0xde435a85f31245 0x1c5c38186eb0312 0x367403a808d17be) (w 0x2d4c2ee803302e2 0x170613887488aeb 0x11bc0d6c1ad0311 0x170c2eb89268b87))) (q (q (w 0x25942c6812f0b8b 0xcc0a385dd0e06 0xeea019c575028a 0x1714381457592f2) (w 0x317c4a445c58bba 0xab4259829c8b93 0x272a14ec13908de 0x76e003808d03b6)) (q (w 0x21ca2e9c2390741 0x1d5a2ecc8670816 0xc3c2ea82491a2e 0x2af406145db831e) (w 0x99c13985db0bbf 0x1a0440282390742 0x175c40e830f076a 0x17b606f80ab0bb7))))) (q (q (q (q (w 0xf9c2c089b70bb5 0xbb41fe8bf507ca 0x13045238ab10802 0x21b41248d1710d6) (w 0x1ca41e288d910de 0x175418788730776 0x20121f2c2730bda 0x63c5f785db8156)) (q (w 0xed4340827307ca 0xf962eb881d061e 0x177c2f7cad503e5 0x21b405588050472) (w 0x175c40e85d5061e 0x17ba1f2c3e50bda 0x84462445df81be 0x1dca2f6c0c3031e))) (q (q (w 0x14440ba808b010e 0x30c17680df025e 0x1ccc2d2408790de 0x16041e18255016e) (w 0x144c29281c50afa 0x17b417d80870a9e 0x13cc27c84fb0bbe 0x2fbc131818f003a)) (q (w 0x1f4441982490bc2 0xf942d9886f10da 0x1c7c1da86810472 0xc3c1dd8729078a) (w 0x762eb881d0baa 0x23ca043c2731579 0xf041538aed0fd6 0x9cc310866d03e6)))) (q (q (q (w 0x21c0614255876a 0x8e4436801d04aa 0x175c40e85d5061e 0x16442e683e4803b) (w 0x8e400e886b1362 0x20742ea83bb0e52 0x2fd2043c30f0bae 0x13ec55384e107d2)) (q (w 0xffc5fa425581be 0x37c1cd82ed07d2 0x10bc62186bc85f7 0x1e521d6cbf5075a) (w 0x13fc1d680e90516 0x9542e582fb09c2 0x21c1398263016e 0x26c42c085910786))) (q (q (w 0x1ca400e886b0982 0xf141dd868111b2 0x20cc1878239076a 0x21bc436883510d2) (w 0xf942eb881d0baa 0x37a43fe401d8bb6 0xe4a043c8251046 0x154c55640b788be)) (q (w 0x26846ef42558f56 0x209c531881e84c7 0x207c622839285f7 0x18414880c2875b) (w 0x404097814903e6 0xa462eb817302e2 0x1bbc06181010bdd 0x8e414880850116)))))) (q (q (q (q (q (w 0x1eb43d587b10f7a 0x358c4d081f502f2 0x12842ea830f0bae 0x340c0e742918156) (w 0x8e40f980c31a42 0xc3c2eb87b50f5a 0x2d321f2c16f025e 0x175c3b5823903e6)) (q (w 0x8e40f943e9861e 0x207419884b089e7 0xfa469080c309e6 0x4bc03a83e502f6) (w 0xf96187816f0bae 0x20143d584670359 0x3341ff82ed07ca 0x5bc097805b0292))) (q (q (w 0x2ac2eb890901f6 0x152c5fa41ad8522 0xc3c3d58467035a 0x14246cc41ad900a) (w 0x1c7c1a480030466 0xe0c6af81f30cda 0x1da406183b5078a 0x89c1128cb7101e)) (q (w 0x175418782f91026 0x175c3fe87c91012 0x1da2148c211057a 0xb24148817d044a) (w 0x2c720d6c1ad057a 0xa466d08ce5198a 0x16e455b89a10ed1 0xe4a1f2c807091a)))) (q (q (q (w 0xf943c543e982f2 0xf9620084290862 0x2bc43b485471019 0x2dac36c817b101e) (w 0x201c24781890726 0x22dc200845f025e 0x12363d588051002 0x20544a389ad13e9)) (q (w 0x1204292c8130a23 0x151e200845f0856 0x1b64374849904bd 0x16e43b4425f8312) (w 0x1e2c1ff853f1712 0x5412f88130866 0x151c403848d156e 0x20241758355100a))) (q (q (w 0x100422f812f0f92 0xfec1ea8801116e 0x11c41fd83e508e2 0x142a5880484bf) (w 0x97e22f812f04be 0x1da4115811f0595 0x5e40bd880f0f16 0xf56200839316d6)) (q (w 0x12044698a7719e1 0x97c06283d5100e 0x205422f88010f56 0x204c3d587fd03b2) (w 0x4e42a543d588be 0x5e4487878a87cb 0x205446988070726 0x200440983d503b2))))) (q (q (q (q (w 0x1eac1f1840108be 0xfa440343d58ffa 0xfa6219842b0f16 0x1eac200845f07aa) (w 0x100422f83e887ab 0x100405b43e98f56 0x2de40088d3100e 0x2dc0bd88cf0ed1)) (q (w 0x144440088d3100e 0x100422f83e91026 0x10041c940b78f56 0xfa423a8c3287d3) (w 0x2e1c48543e98f56 0x5ec3c587691342 0xfa63d583e902f2 0xd9c2ee84911019))) (q (q (w 0x5c425c8075100a 0x14fc0b9448d970e 0x201c2468491820e 0x201205bc0b707d2) (w 0x2dc1ea43e988ce 0x11dc13f8b1887ab 0x7644a3830d04f2 0x1ffc3e482ad1a8a)) (q (w 0x1ce440987ab0802 0x12363fe82710e92 0x745a581e519c1 0x123440a85d5101a) (w 0x2e6c25c880f06ce 0x19c21184290802 0x10ac1388813085a 0xf5452e8769016e)))) (q (q (q (w 0xc9a1eac801142e 0xfa41c9432785ca 0xf5440381790802 0x11d40ec44298f56) (w 0x5ec38a8768891b 0x123440a83e904a2 0x10cc40982710dc2 0xf5440384290f16)) (q (w 0x1eac20080b70ffa 0x4e42ea87e8816f 0x62436c85d70ffa 0x2dc00287ab100a) (w 0x1004538880487ab 0x2dc00281890d96 0x10a656a854a87d3 0xfa406f880508de))) (q (q (w 0x141ea88150f56 0x11bc40240b7816e 0x20140f28dd687d3 0x10b400285d5101a) (w 0x6dc407843f1026 0x32041b38daf0ed2 0x200421e81890d6a 0x11a416e41e5816e)) (q (w 0x3bc2cc863508ae 0x2a6c4eb801f016a 0x1f2440483a514e2 0x10b4002810f0ffe) (w 0x1b643658a770676 0x277c1db872b0312 0x20546a282790a0e 0x1004138873903ca)))))))) (q (q (q (q (q (q (q (w 0x200405b81b7101e 0x2d6402843f1026 0x3be17583511619 0x5860b081ed02c5) (w 0x5840978b2b0b45 0xfac1f6801f01c6 0x6241d286cb0db2 0xef421183d9000a)) (q (w 0x1e2c20087c91012 0x7e05b80b5100a 0x29c40b0c945076d 0x37c083800502c7) (w 0x6743f7880a83cb 0x85c29f800504da 0x23c015802d0186 0x27c43b4836702e6))) (q (q (w 0x12e400f8b9b101e 0x20044028ab703ca 0x7c0778401016e 0x2dc4008a510972) (w 0x2c6c292401f816a 0x7c22f88b7090a 0x7e05b84011002 0x164405ac9390bf5)) (q (w 0xaf416382730766 0xc5c1fe41e58802 0xf6607d8801116e 0xbac6e080a11211) (w 0xd3440080fb07b2 0x1eac0bc880687d7 0x10f64008b6f126e 0x1da43d582bd1161)))) (q (q (q (w 0xc3a24cc17d02f2 0x1da437183d587aa 0x201c24287ab02ee 0x10f63c5843d0932) (w 0x201409c854b061d 0x1422f85d70ffa 0x201c2408ce28933 0x1c543b483eb02f6)) (q (w 0xfae21e88010932 0x3ec2188b97156d 0xc002890f1016 0x844407838315b6) (w 0xa2c1648813131e 0x10f422f86dd057a 0x1214403880116de 0x2522218c3eb0f56))) (q (q (w 0x12665418c9f01b2 0x1264288cda11989 0x327a24cc80116de 0x12640b580f702ae) (w 0x4aa24cc80116de 0x3312095c16b0112 0x1a60b680a900d2 0x2adc03480851649)) (q (w 0x10c24c88b70256 0x10c43b4880116de 0x10e21e83eb0f56 0x3102034cce5156d) (w 0x374c62d85c70242 0xc3a054c2bd096e 0x200417c82550482 0xba417282bd0296))))) (q (q (q (q (w 0x5f405488068257 0x1c543b480430256 0x2a615e82c90dba 0x294425b8a151ba5) (w 0x4bc0d6412b857a 0x17540f4880d02ca 0xb24054812b100e 0x2a60218801057a)) (q (w 0x5ec40383d5096d 0x1c543b480a90f56 0xfa424e40438086 0x1c643a48235101a) (w 0x7c1b3880f04e2 0x200452484b91736 0x1eac1748043102a 0xd5c19585008153))) (q (q (w 0x22c470081ef0ffa 0x1da40c486d900e2 0x2a4402880702f6 0x123411a40718f56) (w 0xb2c164881312ba 0x1e2c02188150882 0x894095c80702f2 0x1c643a4849d101a)) (q (w 0xd9c149880f04e2 0x5ec23a876900e2 0x200417480a9100e 0x1c63d58043102a) (w 0x2a6406854b0469 0x5c44b68005025e 0x8ac051880f1212 0x205440384750422)))) (q (q (q (w 0x28e1b388050086 0x20320b2c6e10631 0x4ac3a486d90966 0x4e4138818909ce) (w 0xb2c16482a712ba 0x201440384750146 0x17f2051c043102a 0x15bc69087e10256)) (q (w 0x17e40f78139023a 0x11d416582c912ba 0x10c40a8805100e 0x373c11287ab0146) (w 0x2c6417840a39002 0x9c428f859f0e92 0xa9c402846f0766 0x1f2416582c904e6))) (q (q (w 0xef402188150ffe 0x204c2008017101e 0x200434384b713e2 0x28c3c58179100e) (w 0x12da00bc2250f56 0x5ec3c5880714ee 0x200400b876902ee 0x123a00bc0710f56)) (q (w 0x240a038c0170086 0x8fa051c441014a 0x12bc3fd859f017a 0x257419489f50272) (w 0x89416582c9054e 0x1d2436c80a31026 0xbac1ee82710312 0x201437d845f0ebe)))))) (q (q (q (q (q (w 0x19bc02188151002 0x24c08781830c8a 0x48c05640a38942 0x292411280a58596) (w 0x5c051834d06aa 0x17f2051c0710f56 0x1f843fe8139046a 0x117c115821f0076)) (q (w 0x7c01a88050f16 0x28c02180171492 0x292c19287ab00e2 0xd54524801f006a) (w 0x1c400b880105d2 0x15430e403b8146 0x328a02ac00507ca 0x20344a480550202))) (q (q (w 0x1b9c04580890e46 0x1ac40281390372 0xacc1ed880f0ffa 0x28641c68c990722) (w 0x10c40a88011a0e 0x28c038801708be 0x1eac16482a70076 0x89405182cb051a)) (q (w 0x114050871a8077 0xa2c25d89950646 0x170c0544045887e 0x4bc484800508be) (w 0x5dc3c58805102a 0x10c0b8803b0ed2 0xfba02ac7ab002e 0x384406f83ed18f2)))) (q (q (q (w 0x2024003804b011a 0x2bc45e2404b8f92 0x33140b7812f08be 0x62436586d90096) (w 0x7c2168805000a 0x1d7c25d833b0802 0x1da40bb878b1002 0x1eac00b80710076)) (q (w 0xbbc59c404b80aa 0xa7423983630682 0x1ad436c86210a4e 0x6241da87fd0e92) (w 0x33242aa8b5304e2 0x20543ff8c71077a 0xd9c03a845f0086 0x200402588b700aa))) (q (q (w 0x5c038803b000a 0x243a051c8050f56 0x28c1f180fb01ba 0x15402588b70142) (w 0xec3b481770f16 0x1c43d580171002 0xee6628124802f 0x12e00b806902e1)) (q (w 0x15604280891291 0x1c6025806981b2 0x1a402580850075 0x59a01dc0170096) (w 0x200411282b915be 0x1bc090811f002e 0x5a01dc03b002e 0x1c409340698a22))))) (q (q (q (q (w 0xee00b803b00d2 0x5c02a8ab712c1 0xee025803b0082 0x2e32020c1c7002d) (w 0x140f382010e7e 0xec42c18d45128e 0xc179880b101a 0x32dc3f0807f042e)) (q (w 0x4b448182731026 0xc8418b8323100a 0x20244078397072a 0x5c02188150ffe) (w 0x22dc1b3803b0ed2 0x35e4020834d1002 0x120c3af404b802e 0x15c15c815e80d3))) (q (q (w 0x1be00b81411a3a 0xa2c12f80350885 0xafc09281271b82 0x25240b781730046) (w 0x1a46cb806f198a 0x10c40080410096 0x2e5c0024041802e 0xc403880b11ae)) (q (w 0x204c25b880f15d6 0xa2c0908211044e 0x252401d82c70592 0x1040ab815501b2) (w 0x2014021881502de 0x33aa01dc017198a 0xec0a0816f0236 0x5a01dc041002e)))) (q (q (q (w 0x3fc3fe40419612 0xec0ac80168097 0x10d459381a480d3 0x200402080690876) (w 0xfd2034c03b002e 0x8d425d806f886e 0x10c00b80691002 0x1c4503880c80e3)) (q (w 0x1da40218211102a 0x1a440080171b5a 0x1c434f880e80e3 0x1a400b8801096e) (w 0x10401d801702b2 0x5f44f787688083 0x1e2c0208807002e 0x13f45a540178076))) (q (q (w 0xee13888131016 0x1fe417684bf1571 0x20344028041839e 0x28444f9803b046a) (w 0xc3c407801f102a 0x32d41b3831f0722 0x7c60b86851b5e 0x116a034c8011b5a)) (q (w 0x39c535836516ea 0x1ec1ce83a701be 0x1f244048c0b05ea 0x1b6436586b50f16) (w 0x203a038c80b0312 0x32d403883d70362 0x205411a880d000a 0x38741848805090a))))))) (q (q (q (q (q (q (w 0x7c03484b908be 0x36bc60b86851b5a 0x36b400f804b1002 0x4f4257404b9002) (w 0x18bc337860d047e 0x45c2cf803701ae 0x1ffc3e483b30232 0xde1388637002e)) (q (w 0x315414085570b6d 0xb2c1088227101e 0x1f2401b827304fe 0x1ce438c814b0ffe) (w 0x45a01bc2710e92 0x634139863101ae 0xdc15382ab058e 0x29a41f6839d074e))) (q (q (w 0x5c3e4880902c6 0x1b2c13886370296 0x7c11a40378312 0x2eac63b800480d3) (w 0x12e4640880f1a76 0x27841b2836706f2 0x203419881890d6a 0x1da4400880500d2)) (q (w 0x36dc55b40698096 0x1fc3f0817302e2 0x12c3b4806900ea 0x1465a803680d3) (w 0x5c406f8ab7020e 0x1d45b687fd02e6 0x2014409804b0ed2 0xde3c58a4f102a)))) (q (q (q (w 0xec41f680e30b31 0xbdc2b3803b18fe 0x1f244048005196a 0xd84365878b0ffe) (w 0xee0c486b506c6 0x278401d84470069 0x12c3b481890d6a 0xc84184831706ce)) (q (w 0x203c5278815100a 0x12dc593847f147e 0xde01b84bb1002 0x27842b383b11015) (w 0x1c646289488077 0x1fc3f08c1f1a3e 0x2e42cc40a180ea 0xbdc1d2854b13ae))) (q (q (w 0xd841b185670076 0x1cac1ec80050142 0x6241db80370d6a 0xc241908805101e) (w 0x11fc1b38317147e 0x12ec40a845f164e 0x1f244048a4f096e 0x12c3b488010ffe)) (q (w 0x8d44f040379026 0xde03480368077 0x37c1f68b1707dd 0xec03a807902e6) (w 0x20240c486b50d96 0x1455b80150f92 0x22dc19d8351161a 0x10fc2158a19086a))))) (q (q (q (q (w 0xd9c02587690802 0x200440280371636 0x163c1be87488077 0x117c1b38235101a) (w 0x203c4028a4f102a 0xc842e585910d3e 0x200458d84b7164e 0x1ba01dc0370076)) (q (w 0x2c6c01d801f149e 0xd2201bc801006e 0x3114255403b944a 0xd9c18c404b903e) (w 0x1be63a887880d3 0xeb2050c3a50ac9 0x219a051c82b0d5a 0x4e443940a997d6))) (q (q (w 0x2ac0d540ad8f86 0x152c5a783a08173 0x9cc3c682390f2a 0x35e04a88f2817b) (w 0x2ac36e80bd0085 0x8e440e40bd8bae 0x207a06cc3a102c6 0x103440f40e3979e)) (q (w 0x1a0431980d91aa2 0x175c02180e9076a 0x121404c80bd0156 0x4540b140bd88be) (w 0xe8406f860e81cf 0x26842eb892b0472 0x316412584891b42 0x43e36e8273090e)))) (q (q (q (w 0x5cc08bc6191251 0x1cb408b411997ba 0x122424281190c1e 0x43c2438c590496) (w 0x43e05e80ab0086 0x316408781410135 0x2f4205ec2bd017a 0x2d3c0b1410f8202)) (q (w 0x100450b80990a96 0x45e240845f151e 0x3a4385811512f5 0x9f41d041158272) (w 0x25a41d780df0352 0x454618411b85aa 0x10c22f80990bae 0x175c618411f8156))) (q (q (w 0x120423e811b0472 0x1ec43c8811f05be 0x10c05e811705be 0x3a406c41178156) (w 0x21cc04c85d704fa 0x2a3c3498401142e 0x10c08b88350f2a 0x1e5206cc4810156)) (q (w 0x45e3b987b502ee 0x2642eb81150ed5 0x4560bb80ab0086 0x45408dc44719c5) (w 0x117c0bb876f126e 0x45605e81170902 0x2f43d884810235 0xe8208dc115185e)))))) (q (q (q (q (q (w 0x1eb411c80e901ce 0x45408d80990bae 0x36408b80ab0086 0xf943c640e7817a) (w 0x19c3c280990bae 0x117c06c811701ce 0x5dc3db40d9817a 0x1c546b187750f2e)) (q (w 0x219a05ec0bd01b2 0x2642eb881f07ca 0x30da06cc7b708be 0x3ec0b789090e5a) (w 0x1754279887a81cf 0x11c407385e11312 0x36407d816f025e 0x3660558043017a))) (q (q (w 0x20940c881970385 0x7f4118823b1042 0xe846a8826514c2 0x5c406f80fb00ea) (w 0xed4340866d02de 0x1daa073c1890d96 0x1dea08ac7ad02f6 0x8e40f987bd02f6)) (q (w 0x844073812f022a 0x17542eb82c90186 0x2acc13982bb12a6 0x2f4055804301b2) (w 0x19b4018854c8087 0x175c10883b5007a 0x175452a82c90186 0x2ac4c782bb12a6)))) (q (q (q (w 0xf62168b708063 0x10c05e80450061 0x2a0420a84ce8063 0x1b843a4831304a2) (w 0x100400b88e68087 0x11ea06cc01f100e 0x202c6058661073e 0x9243d487ff1012)) (q (w 0xdd41b7880f0baa 0x201c05b814b0802 0x1421c8343003e 0x36440a8801085e) (w 0x100400b84550726 0xedc4a2801f100e 0x117c0f280b681cf 0x205407388130726))) (q (q (w 0x201400f88070e6e 0x2da073c0170802 0x39c00f83270522 0x5c20084551652) (w 0x278208dc01f100e 0xddc03f824f12e6 0x20542ea87e1002e 0xdd4114880e823f)) (q (w 0xb9400f88071002 0x47c3b480e7016e 0x2054402811b0802 0x100422a801f100e) (w 0x36400f8807002e 0x46e1bb845481b3 0x172208fcb4301b1 0x2dc08f8d1f18b2))))) (q (q (q (q (w 0x2f0c038411f81b2 0x111422a8d1f183e 0x2dc00b8401023e 0xba4172801f100e) (w 0x7e06c81f101ce 0x592038c5c30e05 0x9f44a340d986ce 0x58c43a887301cf)) (q (w 0x96c2b2411f81d2 0xe940b18593128e 0x1e2c3ca87a50f46 0x49639583b68247) (w 0xbea093c4fb094d 0x1dd2095c81f1c76 0xe942fb412d8eb2 0x5664c0888082af))) (q (q (w 0x2b4a0afc5dd0491 0x179c2b2416788de 0x8e41d285130a96 0x5b62e08a0882d7) (w 0x6220c1c0751211 0x53c45641ad95ee 0x6c611c89d6829f 0x70e11a86950101)) (q (w 0x2f320e3c0ab18e5 0x79626483b503ee 0x47c00b8b2d100d 0xa74433411f8246) (w 0x1b643a486210247 0x21ec0c48271076a 0x19b43e741f78f6e 0x30c3ba81c1076a)))) (q (q (q (w 0x21ec10882210456 0xaa43124229903e 0x4d409884bd0c1a 0x6440cb84f30472) (w 0x1f4c0918883061e 0x2ac4038877106e 0xc3c44141238186 0x722098c867178e)) (q (w 0x4c443d413581d2 0xa9c09785ac8263 0x2fbc56584bc8393 0x21ec09181310472) (w 0x246c0c486d90186 0x18841388749076e 0x48e0558807076a 0x48e0918d790f6d))) (q (q (w 0x48c0f881f71311 0x48e114881f1af2 0x22c098cd5d1689 0x21ec0c486b500ea) (w 0x50c2b1886683ef 0x21f2114c12f0bae 0x48c24d81f783ee 0x48c0fb42298452)) (q (w 0x21f435a813083ef 0x22c0fb8b530312 0x8a40b8887b00ea 0x84415385b68263) (w 0x7de13982cb058e 0x31fc1ac80ed07dd 0x12941b7854308b6 0x8a60c486d90d96))))))))) (q (q (q (q (q (q (q (q (w 0xa22102c20506c5 0xb4c16780c30382 0x30341054231902e 0x62414486b5037a) (w 0xb345a982310442 0x2aba118c2d3059e 0xb4c4f6423f8442 0x8d4420424185a2)) (q (w 0x494120424b8462 0x205a120c24b024b 0x2104120824b8bba 0x49411a42318462) (w 0x175c42842418496 0x27cc169884114e6 0x21140928817078a 0x205c2ee82cf0462))) (q (q (w 0xc3c4284125824a 0x21041e289f314e6 0xb4c16781250482 0x1ffa092c231108a) (w 0x2eb2092c1250156 0x15941d081630b22 0x57e0af80fe8463 0x9060838101124d)) (q (w 0x92e62c89a11099 0x1d4a12aca5d142d 0x97e1c9845508ce 0x30a13fce3b103d) (w 0x26f44e342818066 0x12c422b845d009a 0xe94207840514d6 0x2b1c367404d824a)))) (q (q (q (w 0x29ac210836508ba 0x353c3ea4289824a 0x2c12148c1850316 0x2a942dc42a9824a) (w 0x5c215fc79f10fa 0x2d5c04842cd8122 0xb3e00680110012 0xb460c486b50409)) (q (w 0x10b41b3885f1642 0x11ac43e84b70972 0x1f64057845f11d6 0x1efc079886f1112) (w 0x226a169c961027e 0x62436c8af1046a 0x21bc01e885f07ca 0x189c41380cd025e))) (q (q (w 0x258409f87bf0012 0xa2c09442e585a6 0x592094c40103aa 0x97c0eac2710452) (w 0x22243ec83e30252 0x21f43df812f10de 0xbb435a88fc8253 0x21bc1ff82350312)) (q (w 0x283c4534229819a 0x144c36c82ad15e2 0x4a442f82290312 0x3cc437817300ea) (w 0x189c41380c1025e 0x258409f87bf0012 0x21f416980ab101e 0x387c12840c185ca))))) (q (q (q (q (w 0x21f4552812991d6 0x1c4c34885448453 0x1a84535813d0afe 0xbbc17b82a91136) (w 0x29c40008235073a 0x21f455285f71766 0x1b843cf88890fb2 0x62436c86cb04e2)) (q (w 0x217c13083c513e6 0x3812000c12504b2 0x9d409a82ed1626 0x2294208827d0602) (w 0x367406180010d0a 0x4fc3cf80af0022 0xed434082710e72 0x217c43781890d96))) (q (q (w 0x137a000c0c118b2 0xaa433881c50c9e 0x8d4168889b06da 0xfb403d82ef073a) (w 0x22243ec8a7107de 0xf144f981890d96 0x2c6a0e2c12510de 0x101c45282d106ce)) (q (w 0x5c403a81c50822 0x984000877d057e 0x2bc0088c5910be 0x3043cf88890fb2) (w 0x612c813f10de 0x60008d11101d 0x8a4094826b1aa9 0x4a63df886f10fa)))) (q (q (q (w 0x12e401a8481071d 0x22941b1827d06ce 0x29bc2008a1705da 0x33403a83fb07fe) (w 0x62435a816f0372 0x1e7c00680110202 0x203c000828f0182 0xd9c168426b8156)) (q (w 0x71420084070976 0x974061808b0efa 0x217c13081b900ea 0x1f64057800d04d6) (w 0xa3c060879f1112 0x21bc00087bf0272 0x71609280ab101e 0x97e43e8aa504bd))) (q (q (w 0x62437086d90251 0x387c12f810104e2 0x43df81c510fa 0x2f7c41340018182) (w 0x58c07f41298002 0x217c55280ab04c2 0x209c060886f0252 0x66409a41298002)) (q (w 0x407f8826838b 0x12ec1b3820484bf 0x97c5388401080e 0x217c0c486b50d96) (w 0x5bc03a8bdf01be 0x22243ec80af02e2 0x514060879f10de 0x60948001104e)))))) (q (q (q (q (q (w 0x338a060c035096d 0x32641ca41298e6a 0x12ec5248d4b067a 0x97e21f828b0176) (w 0x1852130c1250e7d 0x49430b426b824a 0xb4609282dc857f 0x19c2169c1250d41)) (q (w 0x49435142dd824a 0xba6092860c85cb 0x1d9a178c12512ed 0x4945a042f3824a) (w 0xc7e0928b1885f3 0x64a190c1250fe5 0x49459c4193824a 0xc9e0928d8a8647))) (q (q (w 0x133a195c1251461 0x4946ec433b824a 0xd060928504867b 0x20ba1a1c12518a9) (w 0x494058434d824a 0xc2e092830a8163 0x16ba029c12500a5 0x49412e4355824a)) (q (w 0x146092805084bb 0x10a012c1250049 0x10b40604043824a 0xd5e0558244824b) (w 0x14321acc0ab0cd1 0x1a7c6e5437d8156 0x26e006809a871b 0x207a1c7ca0b1159)))) (q (q (q (w 0xf7c44187b70a4e 0x1c742498778872f 0x298c45343a78ef6 0xbc44de834c875b) (w 0x1c121a6c0eb07ce 0x6ec29d850f05a6 0x21620ddc349053e 0x16541d081890af2)) (q (w 0x256a1d7c27d01d2 0x214c57f43b183e2 0x361d88061001a 0xec63bc817d0f35) (w 0x2b6a086c10d0e2d 0xba431243d586ee 0x1d8c1158a0c87b3 0x624374831906ee))) (q (q (w 0x1e542328b6b0f3e 0x88450643dd8f4a 0x2ea429c824287bf 0x248c12280810b62) (w 0xc3c11a89270e06 0xb8c16c86a7037a 0x273c13342438026 0x153c1db812f1236)) (q (w 0x63c4958239037a 0x4c16a84f9040e 0x1a9c12c8bd90d4e 0x389a103c01305aa) (w 0x2ac40042459856 0x81e009820707cf 0x90c230823503b9 0x4c16a86a7040e))))) (q (q (q (q (w 0x249c23783d0840f 0x90e49186ef0bae 0xe9412181430489 0x7843818d2f1246) (w 0x81c07f81d303c6 0x72c5ec41d38026 0x81c00986a705aa 0x22f449141cb83a6)) (q (w 0x1fd20e9c5dd0e06 0x78e697845301be 0x81e06188b10e81 0x81c24581e31001) (w 0x27cc0e981e11246 0x6f40c483c50d96 0x72c35f80c30026 0x8d407f81dc83a7))) (q (q (w 0x100c53541d383a6 0x9640d78b6683bb 0x4c1f381cb03a6 0x32140c441af80ea) (w 0xcc48841e385ea 0x72c35f833103c6 0x74c2ee8703035e 0x8d442141af9246)) (q (w 0x80c06784e68397 0x24ac37781b90272 0x6f40e98923035e 0x5c41538c8c819f) (w 0x153c11c812f0532 0x32dc06741af837a 0x184440740cf83a6 0x80e00880ce83c7)))) (q (q (q (w 0x342103c2a70a25 0x35e46b182438456 0x30fc4d78536848b 0x2dac37543e78942) (w 0xc644fd8da11342 0x119449143e998b2 0x2f2c6d089a1124e 0x92c3c043eb98b2)) (q (w 0xf9c1f583e9083a 0x1b840bc817d048a 0x1652122c30f04e2 0xf9e3c084a9083a) (w 0x92c493841d01cd 0x31041f389a11b42 0x5f4055801718b2 0x6fc1ec424b848a))) (q (q (w 0x22c09780c30a9e 0x3840da817302de 0x35445f780df01ca 0x1a042cb85d70f5a) (w 0xed41d9851f0f8a 0x1ee43e1827d128e 0x92c6b18c3f0f4e 0x2ac00b8179048a)) (q (w 0x144c4d683a0836b 0x38043d642458472 0xcaa125c17913de 0x4f413281970322) (w 0xed41d0825d0d02 0x44c03485f8827b 0x30c080813d004e 0x9cc03a808b0dde))))))) (q (q (q (q (q (q (w 0xb2c376806b135e 0x22c40f682250e2a 0x2ac00b82710dc2 0x1ee412589a10942) (w 0x9e4f781790f6a 0x1a60b98d1d0c31 0xa1c212816907f5 0xb240f481a51c4e)) (q (w 0x44e01a8c590572 0x43402d82b90135 0x44c0d2c53f027b 0x9c6b1806918b2) (w 0x7d46b14027836a 0x31640d241138942 0x9c08981d700d2 0x316407c813c834b))) (q (q (w 0x9c08981d700d2 0x10bc06d8072827b 0xd43c8813d084a 0x9c0898c59034a) (w 0x2c1c1e983f681b7 0x434176805700b6 0x100435a80f906c6 0x36c18783dd0312)) (q (w 0x1d40d2803506ee 0x31640eb876300d2 0x9e05580270226 0x98a034c0670f2d) (w 0x26c08740db98b2 0xc3a086c2bd02de 0x1f9443e41138a7e 0x4f640f887b0246)))) (q (q (q (w 0x220c09e853f0469 0x46404780c30226 0x31640a181411252 0x44e01380db0eea) (w 0x8d408ccddb0ba5 0x2ac00b881f027a 0x220c06f80db0eea 0x43c68f80c3021a)) (q (w 0x2cf4013811302de 0x5bc0b8810f00ba 0x9c0558c590226 0x30dc520892881b7) (w 0x4364d0828f17be 0x5dc3ba89a11b69 0x9c03480db0f6e 0x8d4187826e8227))) (q (q (w 0xab42ea8882827b 0x4f4279851310f6 0x43c0b9808b0186 0x43440f80a90226) (w 0x36c3db81770eea 0x9c03480ab002e 0x2a3c469825481b7 0xba426b86248227)) (q (w 0x61c11c81bf0afa 0x20ac073882c827b 0x29bc11280d081cf 0x6e40a48169019a) (w 0x39407082e8834b 0x6d62a78245037e 0x164420085950351 0x6d401a8081096e))))) (q (q (q (q (w 0x1a9c1ab82d90c8a 0x2c4449681810d56 0x6940a58c59182e 0x1a40558017025e) (w 0x268404980db004e 0xfcc215853c8127 0x1bba0c0c035096e 0x604122813913de)) (q (w 0x24ac35380df17ae 0x5bc08083571342 0x36c05580170126 0x2f7c05582468127) (w 0x1bac6ac86f0834b 0x14c0b686990d7e 0x9c4381846f0e92 0xa9c15a85dd0dde))) (q (q (w 0x249c0d282a50302 0x5bc0b885d700ea 0x1a9c35586bb0156 0x2f7c0f881d31246) (w 0x177403840539342 0x2f7c2e2892280e3 0x2684029858d025e 0x2bea029c0db0126)) (q (w 0xd8c073882b0106 0x22ec27482ed0b96 0x1274412853507ee 0x1c643a486b50db2) (w 0x20b440e88210f96 0x9141388189104e 0x117c01a847107b6 0x233464c8a17096e)))) (q (q (q (w 0x28b41b38391070e 0x18402c8c8f01be 0x44c0b9812f028e 0x18c0428da11482) (w 0x2ac00b8053001e 0x14e06d802700d2 0x1863b581770f59 0x1d94031c07f04b9)) (q (w 0x24e0b980df0f72 0x94c05882c11261 0x1ddc06f84b70856 0x24c0bb80350303) (w 0x5cc06f8061048a 0x5c097814100b6 0x14c01380690156 0x4e40c0409381b6))) (q (q (w 0x2ac00b8035022e 0x5dc04980db02de 0x1a4029814b00c2 0x4e43b94181804e) (w 0x5dc0308181048a 0x1a405580170296 0x5bc06f8053004e 0x9cc67541818126)) (q (w 0x12dc2118b0c834b 0x1d940d285d3006a 0x6960b780df0ed6 0x85c54c82350f79) (w 0x3bc03087b50f7e 0x12e45d0842306ce 0x1a401a84b714a2 0x69403a800f004e)))))) (q (q (q (q (q (w 0x24c0b880570302 0x2ac00b80db00a6 0x6066ed83a081df 0x2ac00b811900c1) (w 0x108c69d8b0c8233 0x6d62238b26834b 0x4640d284b70976 0x14c013806901de)) (q (w 0x36c0b780df001e 0x15e049817100ae 0x24e3be81770f7d 0x2aa2077c27d148d) (w 0x7c40dc809119ee 0x1ec202bc05700a6 0x214a08cc76f02ee 0x16c20e9cc41128e))) (q (q (w 0x9f40e98081061e 0x26ac200842b0352 0xb6c16c82e305c2 0x9c03480ab002e) (w 0x74e06d8c5906ae 0x84a02fc42b00bd 0x12ec23f8035147e 0x15c0e9805f096e)) (q (w 0x1f1202bc05301b6 0x93202fc78302ee 0x75e2d989f508de 0x85c2ca859f06a9) (w 0x12dc3d387650802 0x7a622f846908de 0x1e9c3b282170685 0x5dc11a877a83eb)))) (q (q (q (w 0xca42cf859d03ea 0x1d2438c81e902da 0x75c055801704e2 0xd9c01a84b883d3) (w 0xa9c08b81d703d2 0xad415b805f0126 0x15c2d980db04a6 0x75e013806900a6)) (q (w 0xa9c15a89f500bd 0x1741d0822d054a 0xd40b880df08be 0x51c70882ff1742) (w 0x9f40f88007001e 0xb320f4c0ab002e 0x10044a341f59552 0x5a401683f9045b))) (q (q (w 0x16320b4c1f10122 0x5cc083871702ee 0x50c238805f02d2 0x9f45ef81f103ea) (w 0x2e8401a80ab002e 0x7d40a1811905fe 0x9c03481d703d2 0x36c02b805303e2)) (q (w 0x1f0c0bb878082d3 0x322c1b4839483af 0x12dc52484bb0bae 0x1a41f181d70856) (w 0x36c02b8053004e 0x26c048416982d2 0x2db40a182b5129a 0x15c02981f102d2))))) (q (q (q (q (w 0xf8c0d48a9280a7 0x74c08c405785c2 0x33c10f85708233 0x5a600780110016) (w 0xcc01380690232 0xd208cc0530186 0xda410941a9836a 0x9320dac3e3086e)) (q (w 0x344110809303b2 0x2f402f81b503ae 0xcc65b8061006a 0x9c03480530186) (w 0x36c25b845f0976 0x45c49d824c817b 0x17c0498035022f 0x18409484b907be))) (q (q (w 0x32dc21581d70066 0x9c03480ab002e 0x14c0618119017a 0x81c2fd41b581b6) (w 0x74e2ca8591061e 0x5bc18780df1aa1 0x74c1da812f0d02 0x1ef20e9c27d0802)) (q (w 0x8d20bbc77b02ee 0x8444b68177022e 0x24c0e9805f01a2 0xd9c1c288b7069e) (w 0x10ac50b81d7036a 0x5c65b8061017a 0x36c01380690156 0x46402980c30066)))) (q (q (q (w 0x22c0f0820a804f 0x30c0138d87043e 0x13b4104402780a6 0xf6c1e785cb07ee) (w 0xc9434386e3124a 0x3440f081ed0856 0x2492019cd87043e 0x12da029c4b70dc6)) (q (w 0x9343df405f84aa 0x1d446a840618f8a 0xc9c0c64093928e 0xb2428d8dd2817b) (w 0x36e07d82bb14fe 0x11c401884890c1d 0x9c07d890b01b6 0x9ba018c715061e))) (q (q (w 0x9c420080a501b2 0x4c2a48235135e 0x89470081ed13de 0x242c02d80391162) (w 0x30c48489a112d2 0x1ada06cc0fb1a42 0xc6443340db980a 0x48403989af0a86)) (q (w 0x1b842008aeb1262 0x2d4c0a4407384e2 0x49409780731af2 0xd401680fd0012) (w 0xe6c485805b01b2 0x2648480f90e5a 0x1ce16381550cb5 0x70c2778c4b0121)))))))) (q (q (q (q (q (q (w 0xffc2198d710a7a 0x4c14d80cb0a92 0x242402d80d90012 0x3ec4b480311216) (w 0x9c40b240cb804e 0x2941b382930446 0x29620089af0122 0x63c4f48115186d)) (q (w 0x7b405285eb0412 0x16c15382c103c2 0x2f7c139812f1212 0x2ac00b80cb1262) (w 0x3ec4b480f507f6 0x365c48580cd007a 0x242052c031004e 0x29416488b10436))) (q (q (w 0x9c485890900b6 0x248c03881488123 0xa8a038c6ef025e 0x25a460b803d036e) (w 0x2d844eb40a581f6 0x8b41fd40d988b2 0x24a423280d90736 0x248c4958239014a)) (q (w 0x9cc097807111ee 0x24c414586f1124e 0x2ac00b80310196 0x242c484805b0122) (w 0x32a018c02701f6 0x9c48480310a7e 0xc60f0885a804f 0x1c61fe856107fd)))) (q (q (q (w 0x12da048c47102dd 0x692052ca170352 0x1b6216814100da 0x32e4858ba110ad) (w 0x16c0a480cd0079 0xf607d890902de 0x269a048c09107f5 0x437540d98202)) (q (w 0x3f6097820681eb 0xd8a052c0a519c5 0xb4c0c641179722 0xb1208cc59d1726) (w 0x4641bf8adb0bc6 0x1ce413d827704f2 0x102c138851f0e32 0x5bc07986e48233))) (q (q (w 0x50409f87028243 0x226a090cce50242 0x1fbc28f412596d6 0x167c05e413f831e) (w 0x2f405a88a0817b 0x141c284831908be 0x35e42c8889b0706 0x102c134851f0572)) (q (w 0x33ac139828b113e 0x9c43ce86e90e72 0x27bc3bd817d0312 0x9c04c88870fae) (w 0x21b42338124816b 0x16405f80b50f7a 0x1dec042817102e6 0x1ef40bc879d02f6))))) (q (q (q (q (w 0x4bc0ea40bd816a 0x2f438180f302de 0x26444387d719ca 0x119c01380ab101a) (w 0x1dec0bc879d10da 0x2f605a87bd02f6 0x102c44f82250881 0x5e43bd879d017a)) (q (w 0x26405a87bd02f6 0x119c25580b5804e 0x12438140bd90da 0x149a024cce512c6) (w 0x1c5445083750646 0x21b4024882508ce 0x1b646aa84e5077e 0xc4413881890e92))) (q (q (w 0x209409c80b5017a 0x4843de886d0092 0x4843de84670726 0x46a024c0b510da) (w 0x126024877b016a 0xa2c22082110075 0x16c06687028077 0x24245b8890b01f2)) (q (w 0x29fc44f840b10ba 0x12aa024c0490802 0x574061405b86ea 0x2d439b8dea817f) (w 0x361c3bd838310da 0x228423387bd057a 0x2d439b839308aa 0x13c2b6411b90da)))) (q (q (q (w 0x2d4c1e589e7068a 0x227c0558221131e 0x228415e8950809f 0xdd405e86770f7a) (w 0x13c44d886d016a 0x124668879d083a 0xc72027c4a10236 0x1dec44d8367044a)) (q (w 0x16e453184551122 0x217466880e900f6 0x2ac40680b50942 0x1dea08dc0490f3a) (w 0x50404d412180d6 0x38a4090409b8572 0x26c3de80bd06ee 0x2e8c45841218092))) (q (q (w 0xddc44d877b044e 0x119c05e8a8106ce 0x12443682710dc2 0x41c08b40bd816a) (w 0x1c0c03f83770b72 0x1ef44f78c590ef6 0x62435a8121017a 0x30c024879d0236)) (q (w 0x1cdc450404f809e 0x227c20e80b51882 0x1ef4024879d009e 0x119c1c940bd90da) (w 0x227c20e80b510da 0x1243ce80bd009e 0x6400d84928093 0x2014136880a8033)))))) (q (w 0x13e13886e08037 0xedc07489451469 0x86c432401b8036 0x298c44940b58156) (w 0x1ca40f18572817b 0x1178776 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16107331696),(1,544997684231667760),(2,14362787926),(4,1135025313866113138),(6,1135003323767808124),(11,12214255649),(12,517972787932028935),(13,8486321992266400063513),(14,16980508762),(15,119309226369078),(16,1540142),(18,31133529469634061166501898),(19,1761313),(23,11878653967),(24,171),(25,8302003213753556074641),(26,14832820338),(27,123707273224246),(28,8302003213752079622258),(29,13577925153314969624656),(30,1013428126141874329),(32,60152597441130190565488326749253754960),(33,68457777371357753251562782948707270681),(34,1121520017105690768),(36,15704342625),(37,8264979100319846187040),(38,3858483556694910338239653052797115670122872838),(39,353),(40,168799163856272483143475468774585410043938),(41,1035951623850614929),(42,819735406262214710),(43,123709488128120),(45,62128917282848),(47,1013430876867412113),(48,9298276037809067155484),(49,30225322453890246868385809),(50,104580053358461655569883162),(51,123709487775768),(52,118207701319704),(53,96767224979595),(54,68010084208637513869533323),(55,6125857220424669676987534625079343),(56,968382781603332211),(57,55616380678054151785152646),(59,1085491219214647472),(61,56630755123222),(62,82209907429036953385967623),(64,1099002567986659442),(67,7261682063565781206096727329161263),(72,995414279334314099),(73,6288079354822128305727094372368439),(76,14362001441),(77,10537336971),(78,1504280897804525648),(79,96768768565387),(80,522480784801194034),(81,74961665921324616019034144),(82,1013428127350145181),(84,1008892084880891931),(85,183),(86,1116978477548396571),(88,53196425677601043336347670),(89,4169428079252425007121),(90,15772467375),(91,977381185167450166),(92,11678310534),(93,136905574064281),(94,8855473039376483287072),(95,136899466502190),(96,123709555400818),(97,1425454),(99,846826250805483333048840445974),(100,1117021358502051854),(101,4564086919426385829802865595646092),(103,94018043199622),(104,16644440216),(105,123157852684384),(107,747748125482682656079890096145),(108,118761685950611),(109,6125857220427437039926095129608239),(110,8302007695911230292104),(113,8264979098125117898785),(115,623996740063354523317495586841),(119,4464621029226359218201),(120,1085489020795371696),(122,131950657454192),(124,118761685377159),(126,851265549442179127),(127,1532018),(129,32040297801453765893636102),(132,8892344074954694213789),(133,11437814574651831443511),(134,1008924526581522528),(135,1008924524165546080),(136,1630361895557357579),(137,1139534415212855441),(138,6862891436133170233377),(139,594281949503896134251747106928),(140,2535600816101957642313832660918306),(143,623996741465608849282652897367),(145,1085496168090648672),(147,1657452763560673297),(148,1139534415212970178),(149,72543814282095357401186336),(150,8264825971336050040848),(152,128657894269024),(154,11437526309087280939033),(157,517290347319329674994868659468484341342288),(158,503637012683250568798615480422418822086662),(159,8523287541306391724071),(166,1080987620124197008),(167,9298276029016866521177),(169,4612194957624229470234),(171,103367400765086945107173401),(172,1135043460572577885),(173,1134992876326314011),(175,1859771),(176,343),(177,517963990832963606),(179,104576695600647841765367834),(180,13087662225),(181,37783175023969513712836634),(182,563012083009683516),(187,8633778867209890963481),(192,3691397142),(193,14429659151),(196,428),(201,31133529438104464922918922),(205,8855274904080005603375),(206,62129386946608),(207,9298212941231439978587),(208,37783396492986988374745143),(209,108203325485551235583762519),(214,47834259308566),(215,11585343502240350429239),(216,111830250545370408382062647),(217,2089335806503787954629580826001414),(219,1085491218274820249),(220,102265051529354),(221,500915584819735427168524935864474682204208),(226,93696215596118192817561625),(227,846779545692618903),(228,851265548905308207),(229,13087162474),(230,16174669963),(231,58829979648070),(233,626468994619304422296019984409),(236,4612231017210392829981),(237,1058472368484507787),(238,16617317566374991582825625049872089094),(239,9150666053128802877545),(242,8486322008206633984042),(243,4612231017210795745367),(245,1121522766153703619),(249,481917599077490714),(250,968369587732217994),(251,114861530230044503286054969),(252,1121528812595183810),(253,132506252230801),(256,563013732679770189),(257,107213860454534),(258,6774572423133787505701352387002382),(262,563012082338103325),(265,8855432569109760573555),(266,129208120270962),(270,1139547060267360371),(273,9298240000217968771168),(276,106394327572166722704310384),(280,616528899539132577154924429334),(282,1925234),(287,1121528814138876079),(288,1135025313731919996),(289,136355616325777),(290,517946396431826966),(292,15705333875),(295,1585320401054597152),(296,1585320401323098144),(297,16644538520),(299,8633760840166997958711),(302,30225322453890246868385806),(303,9187559536326004121714),(304,14942407690241203429452),(309,1823976541990764550),(310,517970588104065111),(311,76170960720856715658788911),(312,413),(314,1693419987324829752),(319,8265105217606919069754),(320,14429937710),(321,1040455773099180171),(322,1693419988130267192),(324,2121223767992764310939437550431490912765405526086788464646),(328,196828017123363),(334,940939013525403961419945697309),(335,1657386792527724592),(336,9150593984536695742522),(340,247614305093047990154204168202),(344,563013731606028348),(351,1841990940500246534),(353,8855446057364291846193),(359,9335065906880971956367),(360,1805998431794724936),(361,1824012830304206920),(366,1747451636638908488),(370,1837523629186318408),(371,1121522765482598514),(376,123624987840963526472687634),(377,36272091640008665385730100),(380,309519165997517732022256468002),(381,8855446063957603205152),(382,100957333674372041076719688),(384,12618117929805699014681),(386,117661167575174),(387,8486470630299449475187),(389,30225359365397192252907546),(390,1711436585663037500),(391,2072690),(393,1585320401323032608),(394,127243279833567804797796360),(396,1585320401323098192),(397,1049465171511795922),(399,309521583996843522005055995938),(400,309521584144435491191459741730),(401,4132561623150076985416),(404,1711436585662906428),(405,30225322453892446831067142),(412,1035913683047768091),(413,63140865388219903370051416335550390344),(414,14942272559708702466054),(415,1630361895557636173),(416,34714700491650171653799959228928220673556055605277),(419,963865988104913040),(420,1657386792259289136),(422,55497297305169081291358455222612803607),(427,12483715218),(428,132501687681040),(429,15436898419),(431,183623811153990),(432,183623811153934),(433,183623811121166),(434,183623408467982),(445,13872496542212319518776),(446,117657945882758),(448,12322934004626560786446),(452,34156102444244243623182365),(454,1121528813467484317),(455,911200040390801158608572252208),(457,53332488683552),(459,7707939643711617854771332781965404),(460,12765628834750780629021),(464,30790016974870),(465,544983387359035417),(467,579425458335449234233570484240),(469,72544035327726084820795424),(470,9298239945236414136352),(471,4464630028179209642009),(472,8486186900221437157409),(474,432),(475,420),(476,12323479010008984322062),(477,416),(480,11585037196439035723823),(482,424),(485,138554170097779),(486,203417369329699),(488,58830046847058),(490,544988887400505361),(491,4612194984015327617083),(494,76171477040520899519512600),(496,623997044324473765766668763251),(498,4243165518152532975645),(501,9298127373387671773200),(502,1540279456911474710),(504,940939013525403965817992208413),(525,55010736960401654182920221),(531,13872496542762679066649),(532,675603172198932567),(540,1121515617918664857),(544,16711549081),(547,118211527385203),(548,114852565094406981922807837),(549,12987070839973862924320),(550,111829881547431942942285874),(551,9298280530967361159283),(554,53332220182560),(555,1558296054712647754),(557,1558296054712582170),(558,1558295504352788506),(561,138554908508275),(568,121510196109427),(569,414381198463688733),(581,463901001343385614),(582,4612231017210728374301),(584,14429511795),(586,12322906979730530115598),(587,12322888965331752443921),(589,1433742),(590,114861530230040104836759632),(591,12987070831177367224352),(593,63779392733266),(595,1657386792259026961),(597,53332488618016),(598,68727262249052),(600,50032745693198),(602,104580385368306145383096346),(606,481918149437308975),(609,194620672491619),(610,194621209362531),(611,194621209395299),(612,26391433527334),(613,206716307021912),(614,463901001410535438),(622,12322934004627232448526),(625,8634112156672665083962),(627,32989308600346),(629,4243233078744013266991),(632,106394622792095407274688544),(633,4243233054552609906714),(650,1085493966248730794),(652,76171182108771461058199608),(654,106394770402076797124223008),(655,66527433523256),(657,16617195862012337758505639367315480582),(659,14020088505352482938909),(660,3948067150367910387726),(662,563012083009732650),(665,14757935755252007075892),(672,33853944816841031007141922),(673,50583642456090),(676,118761685409906),(677,517964540790104090),(678,747786514375157185341655736334),(679,517946396431958042),(680,481941791085092944),(684,12987052816778924843040),(685,106394769969700992501547040),(687,1121528813870391410),(691,508963388580306958),(693,13023964328121953124432),(698,347),(699,1598832846787903522),(701,203424013377637),(706,136904298914000),(707,8634085085595334041626),(708,837755303000948879),(709,13909362977973501091862),(710,102814740168732),(711,14020088509751939129436),(714,544999332492271641),(720,13724918087124272185396),(721,12765664862997775466522),(723,1163291),(724,463903200903553035),(726,481918149437284378),(730,921139219441970303187357958226),(733,563008783401017429),(734,69823768112991732306780275),(735,12322934006825852723217),(737,563008783400542234),(740,968354193495605302),(744,9187564043226247004313),(748,1117015858930720855),(754,14429659163),(757,118209245290641),(761,1504261105521393678),(763,12618009843415447429145),(764,114361894051976),(772,145657470238023674397888280710453490106374),(781,299615645535687765429831761960),(782,9187577558973267247304),(784,3547451),(785,129204361674891),(786,1747451634491129890),(801,837765748428578951),(804,1787984031137464354),(805,136905372786883),(806,1974333),(807,3187043),(809,11745312907),(815,16174776465),(822,3547439),(827,563003285842821152),(829,4237642543515028428393852329292736487647207458),(832,3547447),(833,15100256337),(834,1121520015293784209),(835,1121520017038917777),(840,12765709902292852490266),(841,1139547610023477393),(845,3285347),(846,3318087),(850,16712081561),(851,124804368777350),(858,3514703),(860,3187027),(861,80273610948709),(863,1035908187906162790),(865,37783101309056310470508573),(869,3514711),(872,1117025214175879373),(873,36574175471427282517884953),(876,3514715),(878,16980050077),(884,3514721),(885,1080944184179867760),(887,702641815480746012),(888,1116972981198831736),(891,14497276039),(892,3449191),(893,123708548259985),(896,1053921484755820559),(897,1053922586415644778),(899,3416427),(900,76171182126845784897667119),(907,657604719695413264),(911,3481969),(914,15200680128819680215120),(917,3449203),(923,563003285842886688),(926,8634112177563386011744),(928,5387097863744825712655),(929,109412398870107955571154991),(930,222109000089699),(937,131947905630289),(938,126454374121488),(939,1035927975893524519),(943,1013424279059447961),(944,1139547610023592130),(969,12765664871794137030682),(983,940945655644488538823070539856),(1006,8707921675161204768911),(1010,4612194984013112664081),(1016,916151800548050767197394845712),(1018,12618090917005437362198),(1020,13356005721448725102683),(1021,12765561280206010277917),(1025,747788327911460538984306098190),(1112,1540241),(1114,8486470633048497086598),(1119,9150666047626010296409),(1123,1657386792527921249),(1124,2332724718724998253256490438705158),(1125,138554169589835),(1126,237),(1131,4612231007314721300560),(1138,563012083009781840),(1145,11142315338119512449038),(1146,8486466127797655748697),(1148,14020088512500382261301),(1149,13577348635934796931113),(1151,8855473083357954695207),(1154,1558366973212639306),(1155,9298240005718076555306),(1156,14429659278),(1157,14429667481),(1169,80273610948698),(1170,1035949424827359432),(1171,1134987379708313724),(1172,1008886590141939808),(1173,837749804301860922),(1174,837755852756664378),(1175,1286190),(1176,184),(1179,1139534415615557826),(1186,3449175),(1187,563016481593032760),(1188,819735405792378934),(1193,2072751),(1194,9150404798711757217846),(1197,138550344384558),(1201,12550611091),(1202,102814740168794),(1203,12765561280205473407005),(1206,563012083009585200),(1210,118207634554904),(1212,3416411),(1217,127558852329543),(1221,106394622792077815088644128),(1223,2072817),(1228,1035891143059628115),(1230,15503745190),(1231,13208413754460270542886),(1232,14429593735),(1239,138553498763357),(1246,183624683593798),(1247,1085491220019953817),(1249,11437526291494759424041),(1252,13208332681419566800943),(1256,127005405601927),(1257,11142315338119445266446),(1259,13651153631026661179442),(1264,100953939833753197487767566),(1265,13208332681418425950255),(1271,1286289),(1274,563016481593065532),(1276,11585073225236054728730),(1277,131951059804241),(1280,37783101309053012002709530),(1282,8634040080387332194393),(1283,563012083009323025),(1284,14020088508102268911676),(1285,13577366650333239574576),(1291,1013429227600052418),(1295,16712081639),(1306,12618608837559453409302),(1307,15101198429),(1312,10335953035),(1315,544997684231733304),(1316,15101264077),(1317,1117016417008984216),(1318,1204366),(1319,139103322177693),(1320,15101296841),(1321,563013732679901276),(1322,136355549880545),(1324,837755300987248698),(1329,62128917250080),(1331,563003285842837578),(1333,247615514018863101733507317766),(1334,127005338452103),(1336,12618090910408166268950),(1338,2028466291749516060052333485178886),(1341,96768432914478),(1342,96768431890447),(1343,2039961),(1344,1585329197751697440),(1347,1585333595798052896),(1354,12323470003356264169486),(1355,1035946675981140168),(1357,12618090910408166268998),(1360,11585118278274758623261),(1368,13208413754460270772294),(1370,1044962122311319752),(1371,819741454247182390),(1372,9150666051479267770566),(1377,127008090284167),(1378,15101296721),(1384,12322934004627232448586),(1386,1228827),(1387,1228939),(1388,648596970684858415),(1389,544988887400505424),(1394,107212048482320),(1396,96218408689806),(1397,131956428898385),(1398,221199),(1400,1558304301117038618),(1401,15101263953),(1406,13355827335),(1412,1441949),(1418,127000640020519),(1424,1228815),(1425,136905372786896),(1429,2028466291749552949036331521163270),(1434,1666466560019808338),(1435,1261583),(1439,563012083009724464),(1441,14429839495),(1443,1163287),(1445,15200662114420969373776),(1446,2072622),(1447,221207),(1448,563016481593196636),(1449,1974459),(1451,1139534413803233425),(1452,12349464721),(1454,136903694131257),(1457,1044962119693811886),(1459,11745411214),(1461,62128917282904),(1464,118761685926041),(1465,72543814282076662012780625),(1468,118761684885575),(1469,1044962122311319761),(1470,1630361895557619754),(1472,1504264402646474766),(1473,12619077197077225750535),(1477,916177787583101432530488442964),(1478,222108463186019),(1479,16174743697),(1482,1040455773099180175),(1484,1540287703315832914),(1486,1657393389933232205),(1488,1085491220020125890),(1493,132506655137993),(1501,132506990543037),(1503,1121523864255873177),(1507,94905289007702009469853725),(1515,118207634554970),(1516,8523413684433464967302),(1519,14429937811),(1520,91278068826982759924899854),(1522,69518621698681120282239015),(1524,111829918476942290041921591),(1526,12322888959833724542993),(1527,11437499272096421175334),(1530,1753174),(1531,1974480),(1536,100615448510550),(1537,963870386017198219),(1538,8486511180284925698087),(1539,11585118260682304167978),(1540,84122774093914),(1541,103371643899063401802555474),(1543,1080966171660525626),(1545,1504258906229702670),(1547,1013428126678753425),(1548,9187514500331542864072),(1549,1504264404458881038),(1551,11745304711),(1555,6936818044912077586578),(1558,1040455773099180166),(1559,1139534415615557660),(1562,1134992874514653275),(1564,139103322177688),(1570,1008908581582118970),(1571,1441963),(1572,11812593830),(1577,34458149445222360280268834),(1580,14429692051),(1582,886440030163260555902432714842),(1588,138548934877277),(1589,11437373171306787553299),(1591,8634112154473641828406),(1592,1135030815652741276),(1599,247615514129579596624601300998),(1603,15101198425),(1605,138553297805468),(1607,138553566240924),(1608,15100256345),(1609,15100223569),(1621,131957033476281),(1622,13355929156955920621615),(1625,9150422813659485626426),(1627,1433757),(1633,1117015867252736089),(1635,13208337187767973240879),(1639,972895727415115923),(1647,1080963972637270070),(1649,1013428127618662594),(1650,10268844167),(1653,1507485),(1655,129204831092790),(1659,102265051635847),(1662,132505111339184),(1667,1121520016233693378),(1671,1135033558256771143),(1675,1117024664487215270),(1679,11745337483),(1680,11745280145),(1693,8302030247998388715677),(1704,11437499272096421175318),(1706,12765583798204147130397),(1707,837748699420811279),(1708,9187564043226314096814),(1710,123152483745867),(1713,702645114417979425),(1714,4612231018310575874088),(1715,1504261105521393734),(1716,9150620988537844391975),(1717,13651108582381641228307),(1724,1974429),(1725,1121520015294005401),(1726,118761282805907),(1728,8634112112688173015079),(1729,747786514375139103323181146126),(1730,109412398870107956040917039),(1731,12617900177),(1738,15089981642828732096546),(1739,10537345171),(1742,11745312913),(1750,1013428676434567313),(1751,1013416579323601041),(1753,1013428677642829969),(1762,111829881506892948957519927),(1765,1121528813467697346),(1767,1013430875457790097),(1786,108203325476538537428312111),(1787,777502516148493539412450148399),(1788,8855401009271242760281),(1792,1532049),(1793,1507473),(1795,9150422813660022513722),(1800,95667579125894),(1803,9298122867041077305433),(1804,79170877382671),(1805,9297843639464321851425),(1806,9150598488137800417432),(1815,74962256266689966742110352),(1821,7896044216647773003834),(1828,9150548933144977547322)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577046 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcbc17884ff05c9 0xdd427083a9073e 0xbd45cc8a3515a2 0x62436586b50522) (w 0x46e26083b70df2 0x6b2090c2a105f5 0x13f408c41259192 0x227c1ba85508233)) (q (w 0x55643988a5112e 0x1eac40686c3101d 0xafc37a415d8ffa 0x132c4464165898e) (w 0x69603a820e831b 0x262a0d4cb791acd 0x135446341b58ab2 0xa5c13341c389a6))) (q (q (w 0x22946c288ac83ab 0x161c43341d7913e 0x2a1c209833a83c7 0x164c23286770e6e) (w 0x2084415882d103a 0x7a613887490dc2 0x1cdc20984190675 0x9c43a484650cee)) (q (w 0x1eec0db879a83db 0x77c1a4889a840f 0x944188833a8417 0x81c43c421b8626) (w 0x89e2008a46840f 0xc32116c2610e89 0xbaa123c4d709aa 0x19dc416424b8b56)))) (q (q (q (w 0xc6c2e5424d903a 0x18741cd8b3484ab 0x14b43ef4263952e 0x61e0c3818b0fae) (w 0x93e127849f0ea5 0x97a134c1310185 0x227a12fc28b0ba2 0x164c439425784ae)) (q (w 0x109a13bc57d10ea 0x21d42c9827d0b16 0x2ae213cc8730f2a 0x9ee16d82df05aa) (w 0x1e32143c40f0645 0x13ec4c1428f875e 0x12e452883948527 0x126024887a852f))) (q (q (w 0x122a0b2c18b02c9 0x2620eac19903aa 0x12f208cc0270232 0x20b2119c2330556) (w 0x9f413a429b8232 0x208c3fa881c84eb 0x20aa0b0c1610547 0xa960cc878d026a)) (q (w 0x2ce41180b30ed5 0x20aa155c22101a1 0x208c413878d01de 0x3b40818dc481df) (w 0xad60df854e8207 0x207c09182c300dd 0x5bc08582c680df 0x13cc1e0812f054e))))) (q (q (q (q (w 0x1444f142bb8472 0x7b62c981ec80a3 0x5ba15ecccf02dd 0x9cc06f82c701fa) (w 0x3f611c8bef04ce 0x5ac6e2833d1719 0xa1e202828684cf 0x1be061806f0091)) (q (w 0xeac15fcd790f75 0x22644358465053a 0x1a9471d42c19046 0xb1640e882d093e) (w 0x8440b881c90591 0x19b44e984c900ea 0x1eaa0e4c1c1076a 0x188440a83f11af2))) (q (q (w 0xed43a485d50db2 0x20143fe82710312 0x66407e42cd8156 0xba635f892b05cb) (w 0xba408088b502dd 0xbc61da86810922 0x248a17fce0705f5 0x31641bb89270cee)) (q (w 0x2ba2186cc6907d6 0xbc4061431b8116 0xc76607824c85e3 0x2ac40e875701f9) (w 0x31a2192c3b50d02 0xc6c57584ab196e 0xed434080fd031e 0x2262193c5d5063a)))) (q (q (q (w 0xc940cc88ff0896 0x1a040c486e901fa 0xd0e055831d076a 0x17541a183270185) (w 0x76c5a18928864f 0x36c06143438156 0x1edc4f78c590686 0x2ac2ea888307e2)) (q (w 0x188433681890db2 0x219c1388749076a 0xa241888c1281b7 0x3ac0b9804d00ea) (w 0xf2406f80ed01d2 0x2fa43fa82f504da 0x21e406d8bf5074a 0x207c3e9886710fa))) (q (q (w 0x1b64395832710ee 0x6241db86b50d96 0x27bc0cc8338809b 0x7a428e80fd048a) (w 0xed434081890dd2 0x2d7413240db8186 0x1cdc0cc80430802 0x208c3c6836f08ca)) (q (w 0x9c4410824d105a 0xce2021c3b50d02 0x3f412281990136 0x37c07d80db0086) (w 0x30c178832515ae 0x14841da8681016a 0x30a021c5d50aaa 0x1edc6028c590686)))))) (q (q (q (q (q (w 0x1a0431083f101fa 0x6241da87490db2 0x207c433888304e2 0x10e2ea80ab0086) (w 0x299c07680eb03b9 0x20b4151836f0e6e 0xf340c486cb049a 0x36e1db872b074a)) (q (w 0x22643aa83770ced 0x3f46aa81990f76 0x15ec19283a501b6 0x1b64340872b0186) (w 0x6241da83b7016a 0x36e2ea804317ea 0xbd40b58b4f0359 0x219c43c8883074a))) (q (q (w 0x10c5fa80db103e 0x30d2021c04d0baa 0x147413c84f113de 0x1d4a026c0df01f6) (w 0xe4c255840100ca 0x5bc56b812f061a 0x62436c86e9009a 0x1362ea8491063a)) (q (w 0x564205824f0759 0x2fd402780db836a 0x1bba026c5d5009a 0x13e49386eb041a) (w 0x27bc0278a810001 0x1ba418684ab15d6 0x37c0c0404f8312 0xc7411c804f15ae)))) (q (q (q (w 0xa2c675404f8922 0x2a042ad815998d2 0x5ca0c0c75310de 0x12fc06f81b5972a) (w 0x6041d28dc50462 0x1a0439580fd031e 0xed41db82390dd2 0x13c5fa831d0312)) (q (w 0x13602185d5009a 0x130c37a8d950125 0x2842be839b17ea 0x8e426c859313ae) (w 0xedc39583b50d02 0xbc1498b80809f 0x2bac3ba82c3033a 0xae44f780c30592))) (q (q (w 0x1edc07e818f196e 0x1ad434086211542 0x220c11c8189076a 0x13440f886710fa) (w 0x86a026c0430baa 0x21cc43a85930826 0x7b4493409390d2 0x1920c0c6f10d76)) (q (w 0x604080816f025e 0xc341c984010126 0x1d240c486e90db2 0x9cc5c7406584e2) (w 0x37c07d83a10a3a 0x1ba4248806515ae 0x15540f482390312 0x9da032c5d50a42))))) (q (q (q (q (w 0x13e2049c2391b8a 0x6065ca8c2d15fa 0x1945fa8093097e 0x1a0439580fd031e) (w 0x14841da83b703d2 0x2742032c5d50aaa 0x19402641e98442 0x13c44040658086)) (q (w 0x207c3e988671106 0x175450f806510ee 0x10e0218521009a 0x303c17f81830be5) (w 0x1b4c4ba404d903a 0x19618386bf0de2 0x100403281010579 0x2d0c07a8b4314c6))) (q (q (w 0x37c097824480cb 0x1940c1cad70ca6 0x1ad402682bb0186 0xed431086810312) (w 0x46c05e40658092 0x45c2bd81550816 0x124055806517ea 0x19602183b70e56)) (q (w 0x16d205ec2bb0185 0x172c1cd84fb11ca 0x2e2a08dc5b304aa 0x46c2c884a30352) (w 0xb7416886b90e62 0xf1c19f82630612 0xbec6078a810802 0x1ad4410882709c6)))) (q (q (q (w 0xedc39581890dd2 0x46e1f183bb0e0e 0x254c6348d1f0619 0x2d0c0c486e91502) (w 0x40c186ea8353 0xaec0618b430352 0xed431086810236 0x46e021804900ca)) (q (w 0x26f419a80190249 0x13745408409069a 0xbec60782f515a2 0x1ad44108823104e) (w 0x1be414881890dd2 0x304c0dd4019876e 0xb2c0b8821100ea 0x35441228273025e))) (q (q (w 0x2a041e38409069a 0x1ad453183750386 0xed434081890dd2 0x6408b82710e32) (w 0x16cc08d8bf50522 0x1be402480ab00ca 0x32b200cc043076e 0x30140e08d8500a2)) (q (w 0x4c443c873d0186 0x21dc40f87d310fa 0xedc37c80490156 0x10c00c83bb0e0e) (w 0x13602681208033 0x92407e818f1a2d 0x6402683b50d02 0x10c02481890d6a))))))) (q (q (q (q (q (q (w 0x17cc4968b36809b 0x1ad4561881d0096 0xec095404b8312 0xbec60784010096) (w 0x9c438c8049104e 0xd8c03a8b668077 0x13e418d82ed15d6 0xaec07e80c3031e)) (q (w 0x62435a82490092 0x12e1da86210d02 0x64021804d0076 0x207c09880bc8033) (w 0xed434086210032 0x145200cc0430092 0x884623803b8156 0xf2a028c0c3009b))) (q (q (w 0x8846244065931e 0xaec07e80c3031e 0x640218064817b 0x792021c2350033) (w 0x6418740658422 0x50407c830c8237 0x27bc28e890b1212 0x298c5408401135e)) (q (w 0x1a4207cc1890dd2 0x1cdc19888bf0bca 0x2fd407c88a710de 0x62436c86e901b6) (w 0x2403940f98092 0x26145890b01f6 0x2404d86f70619 0x2bac22a84ab0802)))) (q (q (q (w 0xa743df400993de 0x303c3a98073914e 0x1b6463484ab1502 0xed431081890dd2) (w 0x2baa04dc2710e92 0x2fd453f855b13de 0x624374809b0012 0x1aa004c0f90092)) (q (w 0x64004406b844a 0x241a004c11b0086 0x207c09880c30382 0x10c024811b0012) (w 0x26e0cc81c88013 0x162448440f98186 0x90c28e411b9216 0xe4c20085490236))) (q (q (w 0x6243748d7918d2 0x176414e87c28243 0x18843a4814f0816 0x9c405183930db2) (w 0x31a45fa8189076a 0xc3c02481211af2 0xb9c0fc40a38246 0x31a425583671646)) (q (w 0x27bc3dd41219af2 0xb0444c8125978e 0x1d240e481990eae 0x1ba406182c50c42) (w 0x4841da82710db2 0x28c50f8189009a 0x1240048123061e 0x10e00c80ab0086))))) (q (q (q (q (w 0x28e40a86771009 0x2ac4038cdf0baa 0xb3411a41218086 0x2fd2090c0430242) (w 0x4bc55b85a3020e 0x1eac03a817102e6 0x20141c4833113c2 0x1ff40c486b50db2)) (q (w 0x201c66f880f0092 0x10c090898f0156 0x2cfc1088b088257 0x5740558807101e) (w 0x20540908049100e 0x4c605580430256 0x64c11e8d6b03e5 0x30c08881c90466))) (q (q (w 0x287c026880b18de 0xedc39580ab1012 0x2b520a0c3bb0e0e 0xcc439b869112aa) (w 0x62436c8141100a 0x4ac40a81310156 0x48402488070ffa 0x2a02095c0ab0086)) (q (w 0x205440284650ad6 0x201c4078cdf061e 0x1eaa098c0490156 0x19dc14e837706b2) (w 0x1b643108749100a 0x1ff40c483b504e2 0x20540988049100e 0x10c090812b061e)))) (q (q (q (w 0x35e43d840438156 0x18843a48835053a 0x6241da82710db2 0x8d4024830f10a6) (w 0x10c40c80090032 0x85c0cc81fe8013 0x1efc3b287bb00fe 0x1e3413a882a8033)) (q (w 0x1e940ab88748243 0x1d9414e87728257 0xec06141318f06 0x53e0de81c10283) (w 0x20644138b570165 0x57620883ae82af 0x1a0415d8d8101f9 0xb3a0c1c3b50c42))) (q (q (w 0x46e484811b12a6 0x55a0c9c1830165 0x2fd44a980c30306 0x24da0abc21d0236) (w 0x227a0d4c129088e 0x74c0c7820f013a 0x3bc00e80fd035e 0x12dc14b8401069e)) (q (w 0x188434081890d6a 0x12840ab8069076a 0x7609483670226 0x21ac19c8af11121) (w 0x760d4801c813b 0x208c41584fd010d 0x1be40558183104e 0x259c6174087876e)))))) (q (q (q (q (q (w 0x5a414b833108be 0xb8440c88351086 0xf443de412985be 0x12dc527845f07ca) (w 0xe9460584011c92 0x745fa811718ba 0x55c04380c30252 0x1be40c486d90d96)) (q (w 0x154200ec0ab076e 0x1c04401415786f2 0x6a61da866d0392 0x1e720ddce4901dd) (w 0xc3a0e1c89f0602 0x2400ec5d5003a 0x12dc109830e83a7 0x7ac2c2842b0226))) (q (q (w 0x10fc02284b683cb 0xc94097854a83d7 0x3a415141ed868e 0x6941dc41f98f1a) (w 0x7e407e81af031e 0x2fd408b81930186 0x1d840f581e506ce 0x1b2c35a80ab0d26)) (q (w 0xed431086810312 0x2fd20c9c5d5061e 0x15c4218239089a 0x64c40c883f106a) (w 0x17541db872b061e 0x69600481d30b66 0x209c4118df51055 0x836224889883a7)))) (q (q (q (w 0xca10dc59317d1 0xc5c1ca421d8bd6 0x10b452484bb07fa 0x324c28f423381f6) (w 0x13f413e8349047b 0x21ca126c2710e32 0x95641588ad07e2 0x934411820d10d5)) (q (w 0x184068821104aa 0x8741198069196e 0x2ac0ed8b4301ea 0x18840c486d90942) (w 0x8361388749076a 0x20aa131c8cd0a69 0x9d607e826504fa 0x35a441181a11131))) (q (q (w 0x94c15382750332 0x2b5c06f80fb00d2 0x83406182f1064a 0xed434084a10156) (w 0x26640d8889881f7 0x74a0d0c823112e 0x68405a80c305ca 0xed434080fb17ea)) (q (w 0x8d41db872b0df2 0x6c600481a501f7 0x4416b80cf04c5 0x83616d800b001e) (w 0xde447241b18362 0x6a213bc4fd04c7 0x87c06142798332 0xe42388b708513))))) (q (q (q (q (w 0x8cc216890b00be 0x52402c80a68073 0x36bc10f80f3023a 0x34845ac8d9d0116) (w 0x228410d886c80b3 0x20aa053c825113e 0x29c26081a30126 0x29e5fa80ab022e)) (q (w 0xbd45a5822d1561 0x77c3bd8b9d06f2 0x221c44f889b1142 0x98c3b5411d8e32) (w 0xde40e741a3905a 0x73e3c18d0f10ea 0x7dc1b38c87148d 0x13f40e7853911ca))) (q (q (w 0x86e13887490e32 0x1bac14e8d1f0f7d 0x4413886f114e 0x21cc0ab8780843f) (w 0x16408e821f0436 0x18840c486d9183e 0x1be41388749076a 0x16601c8bf5076e)) (q (w 0x6640e481df198d 0x29c02c80c303a6 0x2fd41db872b0df2 0x24bc3dd40598072) (w 0x224444c829d0e86 0x476411889310d6 0x18840c486d900b2 0x1c1c1388749076a)))) (q (q (q (w 0x10040a640598776 0x18412a827d0a32 0x1a410e8cb7191e 0x18840c486d90942) (w 0x55e1388749076a 0x55c5fa80a70341 0x1cac37c80870186 0xe3a053c059076e)) (q (w 0x844105821f049a 0x62436c8b4301a2 0x1d2438c83b50c42 0x128402c806904e2) (w 0x29c01a84b906ce 0x55c13c80c282af 0x12dc20080ef00be 0x3be02c80a7006a))) (q (q (w 0x16543fc85091ac9 0x21ac44888991696 0xd9c0778893112e 0xd425b84b90802) (w 0x1c1c13884a100d2 0x29e05380590776 0x3be055828d16b1 0x3bc7178cb7191d)) (q (w 0x70c07c80a700b2 0x6ec0c486cb05ea 0x3be02c80a717ea 0x14bc5c182ef0c11) (w 0x14e41808c0b08da 0x1e6c47a83d70662 0x225c43588911132 0xa440778893110a)))))))) (q (q (q (q (q (q (q (w 0x1640538bf50376 0x1be40c486cb0d6a 0x2ac1dd8707076e 0x23940fb823c80b3) (w 0x214c42184fd0a72 0x164423884f107e 0x6c413887190e92 0x18a053c1a50012)) (q (w 0x22c0dc4063825e 0x84c25b40ef8d0a 0x1f7207cc42b0b0a 0xd2c29a4157919a) (w 0x55c68384b906a6 0x3f40d7818f041e 0x7ac07c8bf503f2 0x1b2c05581db01de))) (q (q (w 0xed431086810312 0x10ac029415786b6 0x1b2c53f81f917ea 0x2cc5fa40538312) (w 0x3f4413805301f2 0x1a040ab80c30332 0x10ac06040b3876a 0x2ce05982348183)) (q (w 0xd1c0d7c12f02d5 0x1a140f580f917ea 0x1b640ab83f10f76 0x1d241da86210312) (w 0x2264435882304e2 0x2ce10682350166 0xdc41b582af05e5 0xf4424e816d0786)))) (q (q (q (w 0x209402987ad14a6 0x16cc413882d103a 0x1a1413887490e32 0x14e343845f0166) (w 0x3bc69080331805 0x3a405840338156 0x21b45fa8139044a 0x304443879d0f7a)) (q (w 0x30c0cc81830392 0x1a1453f80530066 0xde41af40538166 0x1dac19887f909b6) (w 0x20b440e88250346 0x2a8443640b1904e 0xd02077c8a10f7a 0x13843da853909fe))) (q (q (w 0x3bc260844d039e 0x6140ca82f5196e 0x2fd408b857b0186 0x3e40c1823901fa) (w 0xed431086810156 0x1cac37c82710e92 0x1c1c02980b1076e 0x2cc0c486b50776)) (q (w 0x3a40128264822f 0x1e74077856700f2 0x96443889b0ef6 0xdf203cc1cf114d) (w 0x87a0abc17119ee 0x55c03a808f0702 0x24c413980250262 0x2fd413c80c3196e))))) (q (q (q (q (w 0x7ac05881170182 0x62436c86b500a6 0x1d241da86210d02 0x2cc1dd870704e2) (w 0x18840c486d9023a 0x1c1c1388749076a 0x1272012c0b30776 0xa5c3b7845f06f2)) (q (w 0x26c061816900a7 0x211c41f88531086 0x1d2401282e11032 0x29c05982710e32) (w 0x1e72053c009034a 0x29a058c89f038a 0xe2c4924117931e 0x2e843688ce3142e))) (q (q (w 0x65607e8234823b 0x6960618199054a 0xd9c0ca8bed0ed5 0x6944df86d10ebe) (w 0x47435a868117ea 0x6640fd8189076a 0x8d20cac04d0186 0x1cac08e8bf50342)) (q (w 0x29c0048195076e 0x2bb4294411d822e 0x68640e882515e2 0x149c196839d0645) (w 0x1ef443684730ff6 0x140c0d081c91142 0x66401e8bf5198e 0x117c02680c31bee)))) (q (q (q (w 0x1b642aa89bf036e 0x1d241da86210312 0x6961db86f904e2 0x4265d08d3b0211) (w 0x8440c18d570a99 0xaac06882430186 0xed43368ba1006a 0x72405841b18156)) (q (w 0xed43408199054a 0x6940d88bf500a2 0x21ac14e82be8163 0x2c441188911132) (w 0x9c436c86210e92 0x2408e8189076a 0x72a08bc117014e 0x30c34082e90136))) (q (q (w 0x20fc067803b076a 0x2c00780111032 0x33e05381170077 0x322c60c81ed17e9) (w 0x8d4061845f008a 0x1341c68dcb03f6 0x6844114045931e 0xca41ce8532822f)) (q (w 0xab43fd822f0d36 0x1ef443680ef098e 0x26c0c189c91142 0x1d2437c8117013a) (w 0x1b640618bf50c42 0x30641da8271076e 0x117c6458189009a 0x16cc022838d1b96)))))) (q (q (q (q (q (w 0x33c01d8045931e 0x20aa01dc009014e 0x1365fa8e49051e 0xca403082af05f1) (w 0x142422f85bd095a 0x105c20f8285096e 0x39c2c9827d0802 0x1f2c413882d1056)) (q (w 0x9c43a487390baa 0x128401c8069046a 0x12dc0368012813b 0x29e2de8c59014a) (w 0x12c4067c50714d5 0x1004176837b0a3e 0xfec1ff888f10ea 0x4c07a80cd02a6))) (q (q (w 0x5bc56b8075025e 0x37c07280e102e6 0x18412a827d1aa2 0x8e407e8185014e) (w 0xe42488069013a 0x62436c85d50942 0x1ce41da86210d02 0x18611a82710e92)) (q (w 0x9844a3825b14e1 0x80405084c30de6 0x20ac40e859303ce 0x6243658827105a) (w 0x249c07b81b480d3 0xa0c60481b4813b 0x1bc400a833c814f 0x274053804f02d6)))) (q (q (q (w 0x130c379818b0af6 0x63c14184d90a42 0x12fc1da868101fa 0xedc3958bf50126) (w 0x63c0c0409d846a 0x1a404980fd097e 0x1cac0308bf50af6 0x13641da83b70d02)) (q (w 0x1862ea82350a42 0x30a034c1f10355 0x23c06140a7834e 0x33610480c2811f) (w 0x30a070c2210185 0x22c061408d811a 0x39631180c28117 0x30a08bc1f117b1))) (q (q (w 0x3484061411d983e 0x6060f88d5882a7 0x30a0c1c1f11c21 0x361c061418b8ca6) (w 0x69e6ce80c2834b 0x30a04fc09f0185 0x7c45b141ab839a 0x6d624d80c28363)) (q (w 0x30a0dcc6430185 0x7c41a341bb9a3e 0x2e60f880b88387 0x30a0e2ca6d0185) (w 0x8fc06141cb96ce 0x3600680c2839b 0x7d20e7c1f10585 0x2d406141d383e2))))) (q (q (q (q (w 0x5a60b480c2816b 0x30a0edc2ab0185 0x7c403741df9686 0x79e0f480c280df) (w 0x30a094c1290185 0xcc06141e9843e 0x2c00782028067 0x26601380988187)) (q (w 0x7b604b809503fd 0x207c415829b104d 0x9720f8c8210f96 0x594076808303aa) (w 0x1be42d489c909a2 0x1a040cc8c6b076e 0xdd446b4165876a 0x225c449886b1132))) (q (q (w 0x235c49341d590f2 0x2b6c4d78d971246 0x7e60bd87c283eb 0x2404c8165103d) (w 0x7b60f688d682cb 0x30240ffc3a50461 0x27e4097816f01be 0x188414582c7054e)) (q (w 0x5aa101c239076a 0x130c44c86f3067a 0x3f46e28199032e 0x37c232842882d7) (w 0xf340b58161105a 0xed43408325074a 0x58611a83b70e56 0x21e460280fd02c9)))) (q (q (q (w 0x1a0429080ab103e 0x2d40b080b5076a 0x2404c85210baa 0xa240458a7a82c3) (w 0x21ba0b2c1a503c2 0x235c3e8886b0232 0x6340b2807915d6 0x9a402481550816)) (q (w 0x14404c82710e72 0x4660048161169a 0x31460189ef0291 0x2fc0d3808b02e6) (w 0x7a2045c0270156 0x47410880bf9416 0x24bc6b140c58882 0x1e457580c50293))) (q (q (w 0x12402881190116 0x9c43a4871904d2 0xeec4bc83b50c42 0x2d34004809902c2) (w 0x13ac15d882280f3 0xc3c1da86210d02 0x2404d81f08117 0x4660b0804900f2)) (q (w 0x1ad424b809b0ed5 0x263c04341558312 0x21e0b08079061e 0x2404c811903a9) (w 0x11940d04119810e 0x25e404d881d105a 0x35945be41a18776 0x7240e082b10322))))))) (q (q (q (q (q (q (w 0x208c44b889910d6 0x48c32f82a70342 0x1e41dd87070232 0x2404c81610092) (w 0x7b43b54119810e 0x26c415881d105a 0x2641da866d0332 0x25c04a8d82834b)) (q (w 0x2264435877911ae 0x1bc0d28823112e 0xed433680870232 0x1e400480990156) (w 0x21aa043c1610092 0x2564118899024a 0x25404d81a1103d 0x1e404583b50c42))) (q (q (w 0x2404c81610092 0x70403284408117 0x2ac0aa88230762 0x19b4045806f0132) (w 0x1e40048087076a 0x24aa032c1610092 0x45408e8d970376 0x30b2037c81f01c6)) (q (w 0x330c1ee4079823a 0x24c0be84bf00f2 0x9c05585d50fe2 0x63c1db872b0472) (w 0x2641da868101fa 0x1940b2806f046a 0x59c44140798012 0x175443380a90f6e)))) (q (q (q (w 0x1e5c08e89291b2e 0x39403c88810746 0x1a044bc80fd031e 0x8e404c83b50776) (w 0x8d4004816500de 0x394101814880f3 0xed434080fd031e 0x21e0b282350132)) (q (w 0x1754043892f0445 0x5940378079039a 0x7e203cc0650012 0x358c09881b903ea) (w 0x9c43a489fb125e 0xeec4bc83b50c42 0x5940378b4d0132 0x2403c804904d2))) (q (q (w 0xddc0fa80c8810f 0x6d46b1813100ea 0x1d240438d7903ce 0x25e41da862104e2) (w 0x1bc5a680990776 0x1e4024826902ca 0x2fa043c00900ca 0x3410880e106ee)) (q (w 0x6ec0c5809f0262 0x1245a68087000e 0x188413887490e32 0x1bc1dd8979076a) (w 0x2403c826902ca 0x1e4025830e801b 0x3450f816500de 0x1f12025c00900ca))))) (q (q (q (q (w 0x358c09880c502f6 0x287c02589fb125e 0x1d243108979001a 0x9c41da83bb0e32) (w 0x124134816500de 0x36032800900f2 0x10e428b824b0b9d 0xf52025c28b177e)) (q (w 0x5fc2628cad0bd2 0x192431286470c9e 0x1a0425e83a31386 0x188460383bb0e0e) (w 0x1be0e08099076a 0x35a03cc46715e1 0x96c0504087812e 0x20742c9894714e2))) (q (q (w 0x2514150882b105a 0x4bc15a408b876e 0x37c075816f04d6 0x25e6bc8d16812b) (w 0x21d404b848d0f69 0x91419e887310ce 0x12fc26186f3012a 0x24c0c78185032e)) (q (w 0x1cac2ea808b01fa 0x9c1da83b70d02 0x2400684d90132 0x22e03282350a42) (w 0xe942fb8a7f0f19 0x251411a881f103a 0x22c0048099076e 0x5bc0d78794812b)))) (q (q (q (w 0x354409580df01d2 0x251449882730516 0x25e1da8681076e 0x25c43382671105) (w 0x25407e8185032e 0xed41db86810e56 0x148400684d90132 0x22c11a85d50012)) (q (w 0x4bc3c9408b80ca 0x20740b180df02de 0xaec15080958132 0xeec340862112f2) (w 0x22c0248027076a 0x23ca04bc009001a 0x25c187402f805e 0x35e4607881e813f))) (q (q (w 0x26404f882d11ae 0x20ac40e881f0012 0x2eec50488268143 0x45445881ef054e) (w 0x119446b83670142 0x207c415881d105a 0x12404f82710e92 0x28600480990116)) (q (w 0x1354465832b00dd 0x75c65681110a62 0x1be0e083bb0e0e 0x136403784bf1a2d) (w 0x6140c7809700ca 0x2840e48191032e 0x240458049013e 0x704483814b001a)))))) (q (q (q (q (q (w 0x22c024809f0142 0x1efa037cd79001a 0x1d4c5b58af10272 0x1d241cb840b15b6) (w 0x2841dd897904e2 0x1241da86211bee 0x3400480990116 0x25e04f806f135e)) (q (w 0x4c432f822b19f9 0x48c56d8367010e 0x1bc6fb89af012e 0x19b431089790142) (w 0x9c41da83bb0e92 0x22c0248099013e 0x9fa037c009001a 0x1b7415d80950516))) (q (q (w 0x1a040248027061e 0xeec4bc83b50c42 0x24006808b00de 0x209c60787ae810f) (w 0x25640f881d105a 0xa9c4798aed0b59 0xa2c22082c70422 0x37e204bc3b50cda)) (q (w 0xc640968e170fca 0x27bc57580971c36 0x21c04a81c1120e 0x19450f8049004e) (w 0x9c43a487190dc2 0x264006808b00de 0xa2c71d40878012 0x4546228e0316d6)))) (q (q (q (w 0x287c013881f104e 0x21c004806f00ca 0xdd409d8b6a812b 0xc3c114826f135e) (w 0x21c04a82bb012e 0x1c643a486810c42 0x287c13883b50dc2 0x34045804900de)) (q (w 0x260328009004e 0x3625f8dc50429 0x19625f80930429 0x2440080170085) (w 0x2c5409a40098156 0x1e3465981210602 0xbb409f40179056 0x7cc19b832a8087))) (q (q (w 0x223c43a815b08b6 0x1e72037c1890db2 0x3ec004408782ee 0x5ac11a408b8baa) (w 0xed41db86810e56 0x65441187d510d6 0x26404585d500a2 0x22e00485210076)) (q (w 0x20b4415864d13e9 0x63c5ca8a4c8127 0x24c07e8065013a 0x26fc22f803d000a) (w 0xed434080ab036e 0x1842ea83b70e56 0x24e0458009046a 0xcec27d80691529))))) (q (q (q (q (w 0x105c20f828500fe 0x39c13e845f03b6 0x1dac2c98ba10922 0x20b4415804d0f1a) (w 0x155429080ab1042 0x9c43a4873903f6 0x1842ea81890d6a 0x24c0458009046a)) (q (w 0x25e07080cc812b 0x9146a8827d0159 0x19c248818301be 0x912033c0090212) (w 0x1940978b95168e 0x25c03380050386 0x25401880fd031e 0xedc340872b0126))) (q (q (w 0x8d42ea81fb076a 0x24055808b00c2 0x1140c980b280c3 0xa2c6bd40658012) (w 0x364035892a80cf 0x10ac07c89a11b66 0x2cac482406b8012 0xbdc203823b096e)) (q (w 0x6b41f681ff018e 0x1ac00283a501d2 0x1f2c410881d0f1a 0x1b6436580090156) (w 0x42c227406b8312 0x22e21584b70122 0xc143b9812709ed 0x3d41088c8f001a)))) (q (q (q (w 0x394066892f185a 0x287c2ea8165038a 0xa62048c0ab000a 0x2bc2cd82ad027a) (w 0x1a9c2be88750f6a 0x2145ca84bf001a 0x175434281570112 0x19411a823900ce)) (q (w 0x3605580050012 0x3ac0df81030f29 0x4bc6a8854f01d2 0x3449881c304e6) (w 0x1404881970322 0x3f40c781850116 0x1cac033806b0062 0xedc38c86810c42))) (q (q (w 0x8d450f8271076a 0x18403284d90baa 0x3629080090156 0x2c05a82e90469) (w 0xed43408011001e 0x63c07e4061801a 0x1a040308235133a 0x360068819076a)) (q (w 0x97200ec01d0011 0x263c00e406180ea 0x10446b28594803b 0xa745be8191040e) (w 0x21ac44c81c10392 0x14441188971122 0x1d2425080590162 0x18840c486d904e2))))))))) (q (q (q (q (q (q (q (q (w 0x341dd8707076a 0x7401d80990012 0x2b9413b88468077 0x214c04d81690282) (w 0x2064421884f107e 0x7401d800b0186 0x46c3c6401d801a 0x168c13a892d000a)) (q (w 0x4bc06f818f014e 0x1d40b881730396 0x5943b583790be6 0x1a040c486d90d6a) (w 0x2400e80ab076a 0x34412881d0662 0x2d5c089804c8077 0x1ad401d85bf0ed6))) (q (q (w 0x3441280090312 0xee413830f103a 0x341248d170039 0xed434080fd031e) (w 0x1dca01dc03b009b 0x1464378e1917c2 0xee4c7803b061d 0x210c18782bb1699)) (q (w 0x1884340803b1032 0x251a01dc00d076a 0x281a02ccb511922 0x196413876b0336) (w 0x24bc52a8c8f1569 0x117c25640678012 0x23ec0328dcf1aca 0x1c6426c803900ce)))) (q (q (q (w 0x12fc29c882b04e2 0xeec383881d0ff2 0x209441688270012 0xde428382fc80cf) (w 0x5943b581a3002e 0x62436586b50e72 0x9c426c83b50d02 0xec415800d104a)) (q (w 0x107c169408b803a 0x35942ca8201082e 0x19c3c6808b11f6 0x1fe426286f30d3a) (w 0x7dc02c881d0662 0x209441588270a72 0x1d2438c8821105a 0x13641dd870704e2))) (q (q (w 0x24006801d0076 0xcaa026c04d00b3 0x84453e4067866a 0xc7c10281bd0692) (w 0x4e4156839d09ce 0x8dc11787fb0a4e 0x24bc077819f0f7a 0x1d2438c8039000a)) (q (w 0x62436c86b504e2 0x16405583b50c42 0x21b444f87d7110e 0x1dec1bc803b1142) (w 0x3444d800902ca 0x116c06a80ce8117 0xab40a8807d094e 0x21c11b82110272))))) (q (q (q (q (w 0x3bc0cf80d10f7a 0x1dec1bc808b0f3a 0x227c44d886d1142 0x18fc31588870fae) (w 0x62436c82710e32 0x16401d83b50c42 0x1f6006892f02ca 0xbbc17b853b14e9)) (q (w 0x56c6b3852b08ba 0x44444788751196 0x21cc47c861a810f 0x8643da847908ee) (w 0x14e4020849d11ca 0xde425f808712da 0x29540f48ab5030e 0x1c6401c811d000a))) (q (q (w 0x4c464787070d6a 0xed431082710e92 0xeec0b281890db2 0x256a020c0090156) (w 0x8440ef81e9140e 0x4c402080d11c5e 0x5944978c8f00fa 0x62436c82710e92)) (q (w 0x3401d83b50c42 0x10600e80590012 0x1d242a182950651 0x1144185407d84e2) (w 0x31fc190807d0bd2 0x7f41b0829f0a0e 0x85c03f8379033a 0x6a43bd81970322)))) (q (q (q (w 0x62435a82710e32 0x1f5c44383b50cda 0x13da03ec00d1136 0x1bec1828a5500d2) (w 0xe4002807d19ca 0x7402c80090156 0x2284436889f0082 0x4d203ec03b001a)) (q (w 0x1450283010086 0xed434081890d96 0x4bc18540438f3a 0x6a412980cb054e) (w 0x1640528c1706a2 0xd425c88870082 0x227c03e82570086 0x3400e804d0156))) (q (q (w 0xc8429340878012 0x141c28487bd033e 0x100428f8595010e 0x95c0218035096e) (w 0x21b4450807d0f3a 0x1d243eb889f1136 0xec00480ab04e2 0x13402c800d003a)) (q (w 0x14425f8b7c80fb 0x240e08daf1a2e 0x36145be886e810f 0x117c27a806f097e) (w 0x33946e7830514aa 0xe40c881970382 0x7240c78087191e 0x7402c804100fa)))))) (q (q (q (q (q (w 0xeec1da866d0e0e 0x1ca01cc03b0012 0xe402881310b7e 0x1ad41388749010e) (w 0x188433681890db2 0xec1dd8707076a 0x7403e81c9031e 0x15da01cc0590082)) (q (w 0x2df41d184c5045e 0x70445688750f4a 0x21bc33d887280a3 0x1cc6298b7c80e7) (w 0x10040c68051180e 0x1c6460b8dad000a 0x188413887490e72 0x7041dd8707076a))) (q (q (w 0x29403684b680a3 0x4bc0e181d3006a 0x14412982a70b5a 0x7240c881850156) (w 0x4c401a805e80a3 0x23cc03a807f02ae 0xe402880d10422 0x164026804100fa)) (q (w 0x62436c82710e92 0x241da86210cda 0xe601d801d09b2 0x17cc1b2836d0551) (w 0x4dc099817100ea 0xcc42dd85c3025e 0xf440e87ad000a 0x62435a80ab036e)))) (q (q (q (w 0x10600488210f96 0x1401ac0351741 0x1dac02083cb002e 0x1ce4416882503f6) (w 0x1a040c486cb04e2 0x2401c80ab076a 0x5e00e800d0076 0x142c1b9803f0629)) (q (w 0x15041548323050e 0x116c1ce8333065a 0x8bc09c87fb0a4e 0x3bc3de877b046e) (w 0x1f5c44f886d1142 0x1a0405e403f910e 0x4a020c3b50c42 0x2fdc0d580f11afa))) (q (q (w 0x244df81e701c2 0x12f41238066809b 0xb241b382a706c2 0x644108806f00ee) (w 0x72403f81fd032e 0xfc098804d0382 0x7ec22f803d000a 0x1d241db81b7137e)) (q (w 0x62436c86b504e2 0x2ac1da86210cda 0xec00480390aaa 0xf600b801d001a) (w 0x95c02780350085 0x1f5c44f886d1142 0x7400b803d110e 0x34055803b0072))))) (q (q (q (q (w 0x2bf4182403f8012 0x15a447984f700ea 0x16b415382c90422 0x7240e1818f025e) (w 0x10401a8e1d03b6 0x5c01e81fb007e 0xed433680391756 0x20200bc01d0012)) (q (w 0xd5c13d80410b62 0xb8c00888191086 0xec00b82db05b2 0x292200bc00d003a) (w 0x1aa00ec04b087e 0x5c349830f03d6 0x3a40ff40358012 0x30b201cc86d0f3a))) (q (q (w 0xe415d803b838a 0x8e407e8031031e 0x143408621006a 0xc3c12480f9076a) (w 0x34349819303d6 0xd600b80090156 0x13ec24e8b7b146d 0x9c447287190e92)) (q (w 0x2400b824901f2 0x1dac1bc800d104a 0xf6c2314039904e 0xe403586870176) (w 0x20b40048017004a 0xabc2d04039806a 0x117c3d6816d0b1e 0x16cc00486870d0a)))) (q (q (q (w 0x24bc52c849c807b 0xf43b5806506f2 0x1fe4262869b0e62 0xeec38c87490e0e) (w 0x30400285bb04e2 0x2094413881d0072 0x1364055800d105a 0x2400b8035004a)) (q (w 0xc40c7803a8073 0x1a0431080fd0576 0x3412480f9076a 0xf2a01dc009002e) (w 0x18201ec00d006a 0x1a143de81570272 0x21b444380390066 0x9412f879d01d2))) (q (q (w 0x304002800d006a 0x2ac0048017007a 0x1d41ce82048067 0x3bc0ab87fb046e) (w 0x1f5c44387bd033e 0x1b6435a800510da 0x341da86210312 0x18c0e1403f8156)) (q (w 0x1dec1bc803f125e 0x1e7400280e90066 0x226c01e825f0182 0x94055800d110e) (w 0xe40048017006a 0x1a0431082ba8067 0x1274000403d876a 0x16b4009836702b6))))))) (q (q (q (q (q (q (w 0x84416482a70bf2 0x1c643a4866d11e6 0x21413883b5008e 0x3040ab80750112) (w 0x117c645803d04be 0x94343868502ca 0xe40048017006a 0x11dc15440018066)) (q (w 0xcbc19a8725015e 0x21a443a87b51246 0xde45c085f306c2 0x23c04681e9030e) (w 0x24bc0ab813100ea 0x9c43a4800503d6 0x18840c486d90d6a 0xfe00480ab076a))) (q (q (w 0xa9c1648211005d 0x7040e1812f09ce 0x3041da866d007e 0xcc00081eb0076) (w 0x3401a80250072 0x372a000c0170012 0x263c5d5855f07c2 0x5c0048001008a)) (q (w 0xc3c01e81288003 0x62436c88431032 0x96004800d0002 0xbe42382e100a5) (w 0xbc0b487431069 0x2064423802510a6 0x9c43a487191086 0x3400083bb0e0e)))) (q (q (q (w 0x26c0a040258012 0x210c012864b107e 0x5c00080c31032 0x7646774001801a) (w 0x1eac05b84b708be 0x1ff411a80ab006e 0x2ac00088130012 0x117c1cc8804801b)) (q (w 0xdc3d580b7096e 0xc3c00bc0ab101a 0x2ac3fe81890db2 0x9600680090002) (w 0xab447286831411 0x203c27e8025102a 0x2401b87ab0ffa 0x1d2440688131016))) (q (q (w 0x4055800d04e2 0x205414e8804804b 0x1b643108025131e 0x9c40c483b50e92) (w 0x1eac3fe800d101a 0x2ac0008009006e 0x18841f88804804b 0x6241da87490db2)) (q (w 0xdc3d587fd04e2 0x42ea88150012 0x2012017c2350156 0x7941b380050aa2) (w 0x202c00488010ec2 0x2ac017880d004a 0x4e450040258002 0x1ff4019c2ad100a))))) (q (q (q (q (w 0x9440a80370f56 0x4017880d101e 0x106a012c0090156 0x944c78815029e) (w 0x1eac3fe802f101a 0x240558001006e 0x5e2ba8016804b 0x170a019c0331029)) (q (w 0xc3c40a88050272 0x1ff4006880d002e 0x2ac00080370f56 0x7461c400d8012) (w 0x5b200bc0ab1002 0x117c00b8815055a 0xdc3d580b7096e 0x2ac4068a1f101e))) (q (q (w 0x5c1878032802f 0x287c407802f101a 0xdc3d58025001a 0x2ac00480010ffa) (w 0x263fa89228003 0x363ca87f50f35 0x200bc5d70001 0x51c000401d8bba)) (q (w 0xbe0a18000804b 0x2019c1450001 0xadc000403581fe 0xe61598000806f) (w 0x201dc1d10001 0x2594000403d92c6 0x1065a98000807f 0x2021cc270001)))) (q (q (q (w 0x3804000404597be 0x12e2c68000808f 0x2026c1b10001 0xa04000404f838e) (w 0x14e069800080a3 0x202cc15f0001 0x337c0514001821a 0x12c2e1803e80bf)) (q (w 0x1e43d9404b825e 0x6a030c85d10aa 0x2435f4063881a 0x36031800c80cb) (w 0xddc3ca8ce50ee5 0x10e01c804280cf 0x3002010c0390041 0x1ae06f810500ca))) (q (q (w 0x5c40b7802915b1 0x1be181807080db 0x2f5a034c0691859 0x5d408782410cee) (w 0x24a2039c02115b2 0x248c49386eb0896 0x156c5b9824e80ef 0x1ba4365805f0256)) (q (w 0x13ac43d405f800a 0x1f6044817080f3 0x115a040c1810041 0x9b41d2846503ba) (w 0x1e543d280ed06de 0x156c3c3878b0f36 0x1b643658063001a 0x21e2006c1890dd2)))))) (q (q (q (q (q (w 0x47a031c80700f2 0x1ba03cc0051986 0x19a037c1070066 0x944030854b081a) (w 0x1ba436c81e30626 0x73c50540618312 0x21402d86ea80cf 0x27bc0008171135e)) (q (w 0x5bc01c804e8003 0x10e0558042809f 0x457580730076 0x1fc1b24001802e) (w 0x90c28e87751aba 0xbb40c486b50dd2 0x408b8081002e 0x12401082490156))) (q (q (w 0x13a01dc90b003a 0x992027c17100ba 0x37c02a808517ca 0xb2c0b7817104e6) (w 0x2f5a02ac0ab0456 0x24a43a08717092a 0x1ad40248307009e 0x1a0400080550312)) (q (w 0x8401d801d076a 0x290403b4001808a 0xee13886e1002e 0x11643e806700a5) (w 0x17c06d81590955 0x5c01d8aeb008a 0x9c438c86e10312 0xee02480ab000a)))) (q (q (q (w 0x1a04124806900a9 0x11601080ab076a 0x92405580690041 0x1d0429486be80a7) (w 0x114029804f1292 0x2ac00080050076 0xee00e80490042 0x14124806900c5)) (q (w 0x32022c0210156 0x15ec022805f0102 0xec057803d00f2 0x140c483b70e56) (w 0x741248001002e 0x1f403640018156 0x60108001000e 0x401980250025))) (q (q (w 0xbb41bb83a6800f 0x26bc0f184ab00e2 0x41c4d0801d002e 0x4bc055802100de) (w 0x1c0008033005e 0x26bc00e8060801b 0xbc003800d002e 0x1b2000c001025e)) (q (w 0x9c0558c03008e 0xa405c400782de 0x192006c16f02e2 0x3cc0068b95009e) (w 0x9240c486cb000e 0x2640138021003a 0x5bc0b8802901be 0x5ec3b940078002))))) (q (q (q (q (w 0x3604c854b0f6a 0x340bc8ce50f29 0x152c01f88670f6a 0x1c097802f135e) (w 0x60008099002e 0x20143ca815d10e5 0x2b6402e8042800f 0x5bc0808029001b)) (q (w 0x70c023802102e2 0x32009c021008e 0xa4009803d008e 0x36010816f02e2) (w 0x94381804b124d 0x59c3d240138066 0x7c00d80190f2a 0x3e40a680050802))) (q (q (w 0x62436c8c8f0156 0x13200cc3b50cda 0x53400c89311956 0xbc647812f0042) (w 0x3400b80ab008e 0x2a6a00cc0410002 0x100400f81630a46 0x152c1e6845f096e)) (q (w 0x15ec00383a50b46 0xedc36586d90e56 0xef405580050312 0x323c0978a4b05d6) (w 0x5400c802f0002 0x3400b801d0026 0x5c00e80130922 0x13d43844005801a)))) (q (q (q (w 0xb2452a8211099a 0x37400f80390082 0x1d401680230056 0x3dc672817303d6) (w 0x5c00e82490026 0x401080ab000a 0x2c000c035001a 0x1e16a8000800b)) (q (w 0x2005c2e30001 0x44000400d801e 0x463e68000801f 0x45a009c83b0001) (w 0x164003800504b2 0x17cc5628838800f 0xf4435a845f1836 0x20c401a83a50312))) (q (q (w 0xcc437580070b92 0x441a801d1086 0x56006800f000a 0x624374801700ed) (w 0x660078005001a 0x62436c85a70b45 0x1c2e48831006a 0x210c198801500ea)) (q (w 0x140008835003a 0x214a003c00d001e 0x29f41088a0b002e 0x59457283790be6) (w 0x6241e286b50e3e 0x20d400e8843000e 0x1401880010dd6 0x6ca003c00f001a)))))))) (q (q (q (q (w 0x1d4041817301be 0x1ad400c809909ba 0x20fc37588390312 0x4c0088835000e) (w 0x3c002800d0002 0x9cc1138c708023 0xb241658b09006e 0xd74001400b8016)) (q (w 0x267c0058211099a 0x44375883100ae 0x20fc0cc83b70df2 0x340028001000e) (w 0x15742664003801e 0x2401a400b9826 0x2c03a817301be 0x1ad43758003198e))) (q (q (w 0xedc37c81890d96 0x340078007107e 0x304a001c001000a 0x9b42008b2115e6) (w 0x2004418803500d6 0x1ad436580030b92 0x1c41f80110312 0x3c002800d106a)) (q (w 0x12d403d40038002 0x54c0d380df025e 0xd9c1bc883915ca 0x154435a86d915a2) (w 0x210c41881890662 0x20d4001801d00a2 0x143758007107e 0x104006800f0002)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h31 h39 h55 h59 h61 h79 h80 h84 h86 h95 h96 h109 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577046 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4037,(R u1 Z8 1),(R u1 Z8 1)⟩,(R (R Z1155 u31 31) u55 55),Z2223,(R u63 Z3265 63)⟩,⟨⟨(R u39 Z316 39),Z4139,(R u39 Z316 39),(R u39 Z316 39)⟩,Z1414,Z2369,Z3579⟩,⟨(R u79 Z551 79),Z1781,Z2654,Z3794⟩,⟨(R (R Z801 u15 15) u32 32),Z2030,(R (R Z2938 u59 59) u61 61),Z3916⟩⟩,⟨⟨⟨Z113,Z4057,Z113,Z113⟩,(R u96 Z1217 96),Z2249,Z3339⟩,⟨⟨Z386,Z4161,Z386,Z386⟩,(R u125 Z1492 125),Z2435,Z3639⟩,⟨Z607,(R u98 Z1837 98),Z2700,Z3830⟩,⟨Z940,Z2070,Z2989,Z3937⟩⟩,⟨⟨⟨Z172,Z4093,Z172,Z172⟩,Z1260,Z2269,Z3456⟩,⟨(R u65 Z437 65),(R u96 Z1643 96),Z2499,Z3706⟩,⟨(R u79 Z646 79),(R u34 Z1911 34),(R Z2776 u22 22),Z3862⟩,⟨Z1038,(R u34 Z2122 34),(R Z3096 u59 59),Z3958⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4121,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1363 u31 31) u59 59),Z2330,Z3525⟩,⟨Z515,(R u98 Z1731 98),(R (R Z2615 u55 55) u59 59),Z3758⟩,⟨(R Z719 u80 80),(R (R u39 Z1982 39) u55 55),(R Z2881 u55 55),Z3886⟩,⟨(R u86 (R u82 Z1107 82) 86),Z2166,Z3177,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4042,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1177 u95 95) u119 119),Z2228,(R u63 Z3270 63)⟩,⟨⟨(R u79 Z331 79),Z4145,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u96 Z1427 96),Z2375,Z3591⟩,⟨(R u79 Z557 79),Z1799,Z2665,Z3806⟩,⟨(R u18 (R u1 Z838 1) 18),Z2053,(R u125 Z2956 125),Z3922⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4062,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u86 Z1224 86),Z2254,Z3372⟩,⟨⟨(R Z401 u80 80),Z4165,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1506,Z2456,Z3651⟩,⟨(R Z614 u80 80),(R u98 Z1841 98),Z2719,Z3835⟩,⟨Z963,Z2080,Z2994,Z3943⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u84 84),Z4097,(R (R Z193 u66 66) u84 84),(R (R Z193 u66 66) u84 84)⟩,(R (R Z1286 u81 81) u90 90),Z2275,Z3488⟩,⟨(R u65 Z447 65),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),Z2525,Z3721⟩,⟨(R Z669 u109 109),(R u98 Z1932 98),Z2782,Z3873⟩,⟨(R Z1046 u22 22),(R u34 Z2131 34),Z3117,Z3983⟩⟩,⟨⟨⟨Z275,(R Z4125 u109 109),Z275,Z275⟩,Z1370,Z2335,Z3540⟩,⟨Z522,(R u98 Z1739 98),Z2623,Z3762⟩,⟨(R u79 Z761 79),(R u39 Z2013 39),Z2904,Z3901⟩,⟨(R u86 (R u82 Z1114 82) 86),Z2185,Z3197,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4047,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1182,Z2233,Z3323⟩,⟨⟨(R Z349 u103 103),Z4153,(R Z349 u103 103),(R Z349 u103 103)⟩,Z1452,(R Z2379 u109 109),Z3596⟩,⟨Z569,(R u34 Z1810 34),Z2673,Z3813⟩,⟨Z922,Z2057,Z2965,Z3927⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4082,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1239,Z2258,Z3418⟩,⟨(R u1 Z414 1),(R (R Z1526 u22 22) u32 32),Z2472,Z3683⟩,⟨Z624,(R u39 Z1866 39),(R (R Z2726 u55 55) u61 61),Z3847⟩,⟨(R u18 Z971 18),Z2089,(R (R Z3017 u90 90) u114 114),Z3948⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4101,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1299 18),Z2285,Z3495⟩,⟨Z460,(R u34 (R u1 Z1668 1) 34),(R u34 (R u18 Z2551 18) 34),Z3733⟩,⟨Z694,(R u98 Z1944 98),(R u86 Z2795 86),Z3877⟩,⟨(R u86 Z1057 86),(R u98 Z2151 98),(R (R Z3122 u123 123) u128 128),(R Z3997 u109 109)⟩⟩,⟨⟨⟨(R u86 Z289 86),(R Z4130 u109 109),(R u86 Z289 86),(R u86 Z289 86)⟩,(R (R Z1393 u95 95) u123 123),Z2341,Z3559⟩,⟨(R Z534 u15 15),(R u39 Z1752 39),(R (R Z2641 u119 119) u123 123),Z3771⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u39 Z2017 39),(R (R Z2910 u119 119) u128 128),Z3907⟩,⟨Z1129,(R Z2196 u59 59),(R Z3201 u61 61),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4052,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1201,Z2240,Z3328⟩,⟨⟨Z377,Z4157,Z377,Z377⟩,(R (R Z1469 u31 31) u61 61),(R u63 (R u39 Z2390 39) 63),Z3632⟩,⟨Z590,(R u98 Z1827 98),Z2690,Z3826⟩,⟨Z935,(R Z2062 u103 103),Z2971,Z3932⟩⟩,⟨⟨⟨Z150,Z4086,Z150,Z150⟩,Z1248,Z2265,Z3434⟩,⟨(R u1 Z423 1),(R u96 (R u86 Z1540 86) 96),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3697⟩,⟨Z628,(R (R Z1900 u103 103) u109 109),Z2755,Z3858⟩,⟨(R u18 Z983 18),(R Z2112 u109 109),(R Z3092 u59 59),Z3953⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4116,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1341,(R Z2299 u61 61),Z3505⟩,⟨Z486,(R u98 (R u65 Z1694 65) 98),Z2594,Z3739⟩,⟨Z706,(R u39 Z1959 39),Z2872,Z3882⟩,⟨Z1064,(R u98 Z2158 98),(R u127 (R u125 Z3161 125) 127),Z4009⟩⟩,⟨⟨⟨(R u39 Z304 39),Z4135,(R u39 Z304 39),(R u39 Z304 39)⟩,Z1402,Z2349,Z3574⟩,⟨(R u79 Z544 79),(R u39 Z1765 39),(R (R Z2646 u119 119) u123 123),Z3787⟩,⟨Z790,(R u39 Z2021 39),Z2922,Z3912⟩,⟨(R Z1150 u31 31),(R Z2218 u111 111),Z3223,Z4032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4039,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1158,Z2224,(R u63 Z3266 63)⟩,⟨⟨(R u39 Z319 39),Z4140,(R u39 Z319 39),(R u39 Z319 39)⟩,(R Z1415 u32 32),Z2370,Z3582⟩,⟨Z554,Z1792,Z2655,Z3795⟩,⟨(R (R Z802 u15 15) u32 32),Z2031,(R u125 Z2944 125),Z3917⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4059,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1218,Z2250,Z3341⟩,⟨⟨Z389,Z4162,Z389,Z389⟩,(R u125 Z1493 125),Z2446,Z3641⟩,⟨Z611,(R u98 Z1838 98),Z2706,Z3831⟩,⟨Z941,Z2074,Z2990,Z3938⟩⟩,⟨⟨⟨Z185,Z4094,Z185,Z185⟩,Z1277,Z2270,Z3458⟩,⟨(R u65 Z440 65),(R u96 (R (R Z1653 u80 80) u95 95) 96),Z2511,Z3716⟩,⟨(R u79 Z647 79),(R u34 Z1916 34),(R Z2778 u22 22),Z3864⟩,⟨Z1039,(R u34 Z2125 34),Z3111,Z3959⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4122,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1364 u31 31) u59 59),Z2331,Z3536⟩,⟨Z516,(R u98 Z1732 98),(R (R Z2616 u55 55) u59 59),Z3759⟩,⟨(R Z720 u80 80),(R (R u39 Z1983 39) u55 55),(R Z2883 u55 55),Z3895⟩,⟨(R u86 (R u82 Z1108 82) 86),Z2170,Z3194,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4044,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1179 u95 95) u119 119),Z2229,(R u63 Z3272 63)⟩,⟨⟨(R u79 Z334 79),Z4147,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u96 Z1439 96),(R Z2376 u109 109),Z3593⟩,⟨Z558,(R u34 Z1800 34),Z2667,Z3808⟩,⟨(R u18 (R u1 Z840 1) 18),Z2054,(R u125 Z2957 125),Z3923⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4063,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u96 Z1228 96),Z2255,Z3392⟩,⟨⟨(R Z403 u80 80),Z4166,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1507,Z2458,Z3654⟩,⟨(R Z616 u80 80),Z1852,(R (R Z2721 u55 55) u61 61),Z3837⟩,⟨(R (R Z964 u81 81) u84 84),Z2083,Z3003,Z3944⟩⟩,⟨⟨⟨Z194,Z4098,Z194,Z194⟩,(R u18 Z1290 18),Z2277,Z3489⟩,⟨(R u65 Z449 65),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R (R Z2537 u81 81) u114 114),Z3722⟩,⟨Z671,(R u98 Z1936 98),(R u86 Z2783 86),Z3874⟩,⟨(R u86 Z1051 86),(R u34 Z2134 34),(R (R Z3118 u123 123) u128 128),Z3985⟩⟩,⟨⟨⟨(R u86 Z276 86),(R Z4127 u109 109),(R u86 Z276 86),(R u86 Z276 86)⟩,Z1375,Z2336,Z3542⟩,⟨Z528,(R (R u98 (R Z1745 u66 66) 98) u114 114),Z2624,Z3763⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R u39 Z2014 39),(R (R Z2906 u119 119) u128 128),Z3902⟩,⟨(R u86 (R u82 Z1115 82) 86),(R Z2191 u59 59),(R Z3198 u61 61),(R Z4024 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z4048,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,Z1188,Z2235,Z3324⟩,⟨⟨Z353,Z4154,Z353,Z353⟩,Z1453,(R Z2380 u109 109),Z3602⟩,⟨Z572,(R u34 Z1811 34),Z2678,Z3816⟩,⟨Z924,(R Z2059 u103 103),Z2966,Z3929⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4083 u109 109),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1242,Z2259,Z3422⟩,⟨(R u1 Z417 1),(R u96 (R u86 Z1528 86) 96),(R (R Z2482 u111 111) u128 128),Z3684⟩,⟨Z625,(R u39 Z1867 39),(R u125 Z2744 125),Z3848⟩,⟨(R u18 Z972 18),Z2093,Z3071,Z3950⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4102,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1303 18),Z2289,Z3496⟩,⟨Z471,(R u34 (R u1 Z1669 1) 34),(R u34 (R u18 Z2557 18) 34),Z3735⟩,⟨Z695,(R u98 Z1948 98),(R u86 Z2799 86),Z3879⟩,⟨(R u86 Z1058 86),(R u98 Z2152 98),(R u127 (R u125 Z3151 125) 127),Z3999⟩⟩,⟨⟨⟨(R u86 Z293 86),(R Z4131 u109 109),(R u86 Z293 86),(R u86 Z293 86)⟩,Z1394,Z2343,Z3560⟩,⟨(R u79 Z539 79),(R u39 Z1753 39),(R (R Z2642 u119 119) u123 123),Z3773⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u39 Z2018 39),(R Z2911 u128 128),(R Z3908 u109 109)⟩,⟨Z1130,Z2200,(R u125 Z3209 125),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4054,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u96 (R u86 Z1210 86) 96),Z2241,Z3333⟩,⟨⟨Z378,Z4158,Z378,Z378⟩,(R (R Z1470 u31 31) u61 61),(R u63 Z2394 63),Z3633⟩,⟨Z594,(R u98 Z1828 98),(R (R Z2696 u84 84) u114 114),Z3827⟩,⟨Z936,Z2064,Z2972,Z3934⟩⟩,⟨⟨⟨Z158,Z4089,Z158,Z158⟩,Z1251,Z2266,Z3437⟩,⟨(R u1 Z424 1),(R u96 (R u86 Z1541 86) 96),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3699⟩,⟨Z637,Z1905,Z2756,Z3859⟩,⟨(R u18 Z985 18),(R Z2115 u109 109),(R Z3093 u59 59),Z3955⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4118,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1344,(R Z2300 u61 61),Z3506⟩,⟨(R (R Z509 u66 66) u90 90),(R u98 (R u65 Z1695 65) 98),Z2597,Z3741⟩,⟨Z707,(R u39 Z1962 39),Z2874,Z3883⟩,⟨Z1065,(R u98 Z2160 98),(R u127 (R u125 Z3163 125) 127),Z4011⟩⟩,⟨⟨⟨Z306,Z4136,Z306,Z306⟩,Z1403,Z2354,Z3575⟩,⟨(R u79 Z545 79),Z1766,Z2647,Z3789⟩,⟨Z792,Z2025,(R (R Z2933 u59 59) u61 61),Z3913⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2219 u111 111) u123 123),(R Z3229 u128 128),Z4033⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4040 u109 109),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1161,Z2226,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z328 79),Z4141,(R u79 Z328 79),(R u79 Z328 79)⟩,(R Z1420 u32 32),Z2371,Z3585⟩,⟨(R u79 Z555 79),(R Z1794 u103 103),Z2656,Z3799⟩,⟨(R u18 (R u1 Z833 1) 18),Z2051,Z2946,Z3918⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4060,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u96 (R u86 Z1222 86) 96),Z2252,Z3343⟩,⟨⟨Z398,Z4163,Z398,Z398⟩,(R Z1494 u95 95),Z2450,Z3644⟩,⟨(R Z612 u80 80),(R u98 Z1839 98),Z2707,Z3832⟩,⟨Z961,Z2076,Z2991,Z3939⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4095,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,(R (R Z1282 u81 81) u90 90),Z2271,Z3469⟩,⟨(R u65 Z443 65),(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2512,Z3718⟩,⟨(R u79 Z656 79),(R u34 Z1917 34),(R Z2779 u22 22),Z3866⟩,⟨Z1043,(R u34 Z2126 34),Z3112,Z3960⟩⟩,⟨⟨⟨Z249,Z4123,Z249,Z249⟩,(R (R Z1366 u31 31) u59 59),Z2332,Z3538⟩,⟨Z520,(R u98 Z1735 98),(R (R Z2619 u55 55) u59 59),Z3760⟩,⟨(R Z721 u80 80),(R (R u39 Z1984 39) u55 55),(R Z2884 u55 55),Z3896⟩,⟨(R u86 (R u82 Z1109 82) 86),Z2172,Z3195,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4045,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1180 u95 95) u119 119),Z2230,Z3317⟩,⟨⟨(R u79 Z340 79),Z4149,(R u79 Z340 79),(R u79 Z340 79)⟩,(R (R Z1444 u84 84) u90 90),(R Z2377 u109 109),Z3594⟩,⟨Z562,(R u34 Z1801 34),Z2670,Z3809⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),Z2055,Z2958,Z3924⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4064,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1235,Z2256,Z3399⟩,⟨⟨(R Z405 u80 80),Z4167,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1510,Z2459,Z3680⟩,⟨(R Z617 u80 80),(R u39 Z1854 39),(R (R Z2722 u55 55) u61 61),Z3840⟩,⟨(R (R Z966 u81 81) u84 84),Z2086,(R (R Z3015 u90 90) u114 114),Z3945⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4099,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1293 18),Z2280,Z3491⟩,⟨(R u65 Z450 65),(R u34 (R u1 Z1663 1) 34),(R (R Z2538 u81 81) u114 114),Z3724⟩,⟨Z674,(R u98 Z1942 98),Z2793,Z3875⟩,⟨(R u86 Z1052 86),(R u98 Z2145 98),(R (R Z3119 u123 123) u128 128),Z3990⟩⟩,⟨⟨⟨Z282,(R Z4128 u109 109),Z282,Z282⟩,(R (R Z1390 u95 95) u123 123),Z2337,Z3543⟩,⟨Z532,Z1746,Z2630,Z3764⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R u39 Z2015 39),(R (R Z2907 u119 119) u128 128),Z3904⟩,⟨(R u86 (R u82 Z1119 82) 86),(R Z2193 u59 59),(R Z3199 u61 61),Z4025⟩⟩⟩,⟨⟨⟨⟨Z88,Z4049,Z88,Z88⟩,Z1189,Z2236,Z3325⟩,⟨⟨Z362,Z4155,Z362,Z362⟩,Z1455,(R u63 Z2385 63),Z3613⟩,⟨Z584,Z1824,Z2679,Z3817⟩,⟨Z926,(R Z2060 u103 103),Z2968,(R Z3930 u109 109)⟩⟩,⟨⟨⟨Z139,(R Z4084 u109 109),Z139,Z139⟩,Z1245,Z2261,Z3427⟩,⟨(R u1 Z420 1),(R u96 Z1529 96),(R (R Z2483 u80 80) u111 111),Z3686⟩,⟨Z626,(R u39 Z1868 39),(R Z2749 u119 119),Z3849⟩,⟨(R u18 Z974 18),Z2094,Z3085,(R Z3951 u109 109)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4114 u109 109),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1306 18),Z2294,Z3498⟩,⟨Z472,(R u98 (R u65 Z1689 65) 98),(R u34 (R u18 Z2560 18) 34),Z3737⟩,⟨Z703,(R u98 Z1949 98),Z2859,Z3880⟩,⟨(R u86 Z1059 86),(R u98 Z2154 98),(R u127 (R u125 Z3152 125) 127),Z4005⟩⟩,⟨⟨⟨Z300,(R Z4132 u109 109),Z300,Z300⟩,Z1397,Z2345,Z3569⟩,⟨Z542,(R u39 Z1763 39),(R Z2644 u123 123),Z3774⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u39 Z2019 39),Z2912,Z3909⟩,⟨Z1135,Z2205,(R u125 Z3211 125),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4055 u109 109),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u86 Z1212 86),Z2242,Z3335⟩,⟨⟨Z382,Z4159,Z382,Z382⟩,(R (R Z1471 u31 31) u61 61),(R u63 (R u39 Z2396 39) 63),Z3635⟩,⟨Z599,(R u98 Z1829 98),(R (R Z2697 u84 84) u114 114),Z3828⟩,⟨Z937,Z2065,Z2977,Z3935⟩⟩,⟨⟨⟨Z159,Z4091,Z159,Z159⟩,Z1254,Z2267,Z3439⟩,⟨(R u1 Z426 1),(R u96 Z1542 96),(R (R Z2487 u80 80) u128 128),Z3703⟩,⟨Z638,(R u34 Z1906 34),Z2761,Z3860⟩,⟨Z1023,Z2117,(R Z3094 u59 59),Z3956⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4119,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1349,(R Z2302 u61 61),Z3517⟩,⟨(R (R Z510 u66 66) u90 90),(R u34 (R Z1729 u2 2) 34),Z2598,Z3745⟩,⟨Z716,(R u39 Z1965 39),Z2878,Z3884⟩,⟨(R Z1075 u81 81),(R u98 Z2161 98),(R u127 (R u125 Z3165 125) 127),Z4013⟩⟩,⟨⟨⟨(R u39 Z307 39),Z4137,(R u39 Z307 39),(R u39 Z307 39)⟩,Z1404,Z2367,Z3577⟩,⟨Z547,Z1770,Z2652,Z3791⟩,⟨Z795,Z2027,(R (R Z2934 u59 59) u61 61),Z3914⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2221 u111 111) u123 123),(R u63 Z3235 63),Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4041,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1167,Z2227,(R u63 Z3269 63)⟩,⟨⟨Z329,Z4143,Z329,Z329⟩,(R u96 Z1426 96),Z2374,Z3589⟩,⟨(R u79 Z556 79),(R Z1795 u103 103),Z2664,Z3803⟩,⟨(R u18 (R u1 Z836 1) 18),Z2052,(R u125 Z2955 125),Z3920⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4061,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u96 (R u86 Z1223 86) 96),Z2253,Z3349⟩,⟨⟨(R Z400 u80 80),Z4164,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1500,Z2453,Z3649⟩,⟨(R Z613 u80 80),(R u98 Z1840 98),Z2710,Z3833⟩,⟨Z962,Z2077,Z2992,Z3941⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z4096,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,(R (R Z1285 u81 81) u90 90),Z2273,Z3471⟩,⟨(R u65 Z446 65),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z2513,Z3719⟩,⟨(R u79 Z658 79),(R u34 Z1922 34),Z2781,Z3868⟩,⟨(R Z1044 u22 22),(R u34 Z2128 34),Z3113,Z3981⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u22 22),(R Z4124 u109 109),(R (R Z270 u2 2) u22 22),(R (R Z270 u2 2) u22 22)⟩,(R (R Z1367 u31 31) u59 59),Z2333,Z3539⟩,⟨Z521,(R u98 Z1736 98),(R (R Z2620 u55 55) u59 59),Z3761⟩,⟨(R Z723 u80 80),Z2011,Z2897,Z3900⟩,⟨(R u86 (R u82 Z1113 82) 86),Z2179,Z3196,Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4046,(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R Z1181 u95 95) u119 119),Z2231,Z3318⟩,⟨⟨(R u79 Z343 79),Z4151,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1447,(R Z2378 u109 109),Z3595⟩,⟨Z565,(R u34 Z1802 34),Z2671,Z3810⟩,⟨Z917,Z2056,(R Z2962 u123 123),Z3926⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4081,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1236,Z2257,Z3412⟩,⟨Z406,Z1519,Z2460,Z3682⟩,⟨Z618,(R u39 Z1855 39),(R (R Z2724 u55 55) u61 61),Z3842⟩,⟨(R (R Z967 u81 81) u84 84),Z2088,(R (R Z3016 u90 90) u114 114),Z3947⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4100,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1297 18),Z2283,Z3493⟩,⟨(R u65 Z452 65),(R u34 (R u1 Z1666 1) 34),(R (R Z2539 u81 81) u114 114),Z3725⟩,⟨Z679,(R u98 Z1943 98),(R u86 Z2794 86),Z3876⟩,⟨(R u86 Z1053 86),(R u98 Z2148 98),(R (R Z3120 u123 123) u128 128),Z3995⟩⟩,⟨⟨⟨(R u86 Z287 86),(R Z4129 u109 109),(R u86 Z287 86),(R u86 Z287 86)⟩,(R (R Z1392 u95 95) u123 123),Z2339,Z3553⟩,⟨(R Z533 u15 15),(R u39 Z1751 39),Z2636,Z3765⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u39 Z2016 39),(R (R Z2909 u119 119) u128 128),Z3905⟩,⟨(R u86 (R u82 Z1120 82) 86),(R Z2195 u59 59),(R Z3200 u61 61),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4051,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1192,Z2239,Z3327⟩,⟨⟨Z373,Z4156,Z373,Z373⟩,Z1464,(R u63 Z2388 63),Z3620⟩,⟨Z588,(R u98 Z1826 98),Z2681,Z3823⟩,⟨Z934,(R Z2061 u103 103),Z2969,Z3931⟩⟩,⟨⟨⟨Z146,Z4085,Z146,Z146⟩,Z1247,Z2262,Z3432⟩,⟨(R u1 Z421 1),(R u96 Z1530 96),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3688⟩,⟨Z627,Z1872,Z2753,Z3854⟩,⟨(R u18 Z981 18),Z2106,Z3086,Z3952⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4115,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1311,(R Z2297 u61 61),Z3500⟩,⟨(R Z484 u2 2),(R u98 (R u65 Z1692 65) 98),(R u34 (R u18 Z2561 18) 34),Z3738⟩,⟨Z704,Z1955,Z2871,Z3881⟩,⟨Z1063,(R u98 Z2157 98),(R u127 (R u125 Z3154 125) 127),Z4007⟩⟩,⟨⟨⟨Z303,Z4133,Z303,Z303⟩,Z1398,Z2348,Z3572⟩,⟨(R u79 Z543 79),(R u39 Z1764 39),(R (R Z2645 u119 119) u123 123),Z3784⟩,⟨Z788,(R u39 Z2020 39),Z2920,Z3910⟩,⟨Z1141,(R (R Z2217 u111 111) u123 123),(R u125 Z3212 125),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4056,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u96 Z1216 96),Z2243,Z3337⟩,⟨⟨Z385,Z4160,Z385,Z385⟩,(R (R Z1473 u31 31) u61 61),(R u63 (R u39 Z2399 39) 63),Z3637⟩,⟨Z601,(R u98 Z1836 98),(R (R Z2699 u84 84) u114 114),Z3829⟩,⟨Z938,Z2067,Z2978,Z3936⟩⟩,⟨⟨⟨Z160,Z4092,Z160,Z160⟩,Z1259,Z2268,Z3451⟩,⟨(R u65 Z434 65),(R u86 Z1546 86),Z2488,Z3704⟩,⟨(R u79 Z645 79),(R u34 Z1910 34),Z2767,Z3861⟩,⟨Z1037,(R u34 Z2119 34),(R Z3095 u59 59),Z3957⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4120,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1355,Z2329,Z3521⟩,⟨Z512,(R u98 Z1730 98),Z2604,Z3756⟩,⟨(R Z718 u80 80),(R (R u39 Z1979 39) u55 55),(R Z2880 u55 55),Z3885⟩,⟨(R u86 (R u82 Z1103 82) 86),(R u98 Z2163 98),(R u125 (R Z3175 u109 109) 125),Z4015⟩⟩,⟨⟨⟨(R u39 Z310 39),Z4138,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1410,Z2368,Z3578⟩,⟨(R u79 Z550 79),Z1780,Z2653,Z3792⟩,⟨(R (R Z798 u15 15) u32 32),Z2028,(R (R Z2935 u59 59) u61 61),Z3915⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2222 u111 111) u123 123),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4036⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
