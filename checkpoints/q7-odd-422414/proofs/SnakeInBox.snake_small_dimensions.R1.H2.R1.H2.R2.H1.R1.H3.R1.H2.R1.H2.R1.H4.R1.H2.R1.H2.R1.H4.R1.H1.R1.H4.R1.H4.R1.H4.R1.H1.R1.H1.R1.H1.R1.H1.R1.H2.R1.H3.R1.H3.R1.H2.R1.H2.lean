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
private def s1864070 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 14295916693) (lf 123155772080156) (lf 9518817198302440800262)) (node (lf 14429659287) (lf 133056343859394) (lf 131955757547606) (lf 14429659287)) (node (lf 1941693) (lf 2039929) (lf 1941693) (lf 1941693)) (node (lf 614467) (lf 3490145) (lf 614467) (lf 614467))) (node (node (lf 7305658333200028598407) (lf 118211594469526) (lf 123156980039726) (lf 7305658333200028598407)) (node (lf 1269787) (lf 127558852591782) (lf 128658296356966) (lf 1269787)) (node (lf 16174686383) (lf 138554707361978) (lf 16174686383) (lf 16174686383)) (node (lf 5839069255) (lf 3359091) (lf 5839069255) (lf 5839069255))) (node (node (lf 9731956875) (lf 1558296054712647706) (lf 131953610063926) (lf 9731956875)) (node (lf 121508719730837) (lf 68727060930667) (lf 121508719730837) (lf 121508719730837)) (node (lf 66524279136281) (lf 3522841) (lf 66524279136281) (lf 66524279136281)) (node (lf 6107537483) (lf 83572547584016) (lf 6107537483) (lf 6107537483))) (node (node (lf 10403111059) (lf 1585320401323098192) (lf 14362001475) (lf 10403111059)) (node (lf 1315106070263562274) (lf 1990771) (lf 1315106070263562274) (lf 1315106070263562274)) (node (lf 68723570810909) (lf 3539279) (lf 68723570810909) (lf 68723570810909)) (node (lf 132506252353741) (lf 95667712540696) (lf 132506252353741) (lf 132506252353741)))) (node (node (node (lf 1597587) (lf 16443482325) (lf 138548935098396) (lf 1597587)) (node (lf 12282159239) (lf 958565) (lf 15435874394) (lf 12282159239)) (node (lf 97318524477583) (lf 1693419988130136120) (lf 97318524477583) (lf 97318524477583)) (node (lf 1663171) (lf 3359079) (lf 1663171) (lf 1663171))) (node (node (lf 109961364447366) (lf 66526426882073) (lf 131953073193006) (lf 109961364447366)) (node (lf 10537361547) (lf 66527500755017) (lf 136355146301546) (lf 10537361547)) (node (lf 92484965266054652776169490) (lf 1711436585662906428) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 963880284776317062) (lf 3424633) (lf 963880284776317062) (lf 963880284776317062))) (node (node (lf 11745222791) (lf 68725987057755) (lf 12482797626) (lf 11745222791)) (node (lf 990895282651873420) (lf 16980517101) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 136351858475160) (lf 3162419) (lf 136351858475160) (lf 136351858475160)) (node (lf 1679437) (lf 100065222246416) (lf 1679437) (lf 1679437))) (node (node (lf 14161240211) (lf 1585320401054597152) (lf 15033983072) (lf 14161240211)) (node (lf 127005875298439) (lf 134706483585203) (lf 127005875298439) (lf 127005875298439)) (node (lf 1548445) (lf 3539287) (lf 1548445) (lf 1548445)) (node (lf 132506252353681) (lf 117657945423896) (lf 132506252353681) (lf 132506252353681)))) (node (node (node (lf 11208302727) (lf 1540279456911474710) (lf 737315) (lf 11208302727)) (node (lf 7896026202252887867526) (lf 1612345848116297766) (lf 16643981402) (lf 7896026202252887867526)) (node (lf 96768768688270) (lf 136905573990584) (lf 96768768688270) (lf 96768768688270)) (node (lf 1646787) (lf 3506539) (lf 1646787) (lf 1646787))) (node (node (lf 10403029131) (lf 136904298930391) (lf 102266795671606) (lf 10403029131)) (node (lf 837755303000948874) (lf 136905372803303) (lf 138554572243056) (lf 837755303000948874)) (node (lf 4094107701) (lf 1139544861982818492) (lf 4094107701) (lf 4094107701)) (node (lf 15638012103) (lf 3187075) (lf 15638012103) (lf 15638012103))) (node (node (lf 97316511015053) (lf 68725718605853) (lf 123157785346106) (lf 97316511015053)) (node (lf 1261710) (lf 1657386792527724592) (lf 1261710) (lf 1261710)) (node (lf 103916399583387) (lf 3178821) (lf 103916399583387) (lf 103916399583387)) (node (lf 183623811153934) (lf 123154966773776) (lf 183623811153934) (lf 183623811153934))) (node (node (lf 116558434312338) (lf 15101296848) (lf 16241279043) (lf 116558434312338)) (node (lf 11745452171) (lf 2007157) (lf 11745452171) (lf 11745452171)) (node (lf 483375) (lf 3473755) (lf 483375) (lf 483375)) (node (lf 63228026216531) (lf 131951596797976) (lf 63228026216531) (lf 63228026216531)))) (node (node (node (lf 13355835527) (lf 118761685926086) (lf 11677491246) (lf 13355835527)) (node (lf 828746454143238280) (lf 128108608413863) (lf 131956428636256) (lf 828746454143238280)) (node (lf 62125695688721) (lf 2072763) (lf 62125695688721) (lf 62125695688721)) (node (lf 1745097) (lf 3457393) (lf 1745097) (lf 1745097))) (node (node (lf 13758505101) (lf 123709622395033) (lf 123157516910646) (lf 13758505101)) (node (lf 85837127663781805736280084) (lf 1630362445917470762) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 101167352135830) (lf 3449251) (lf 101167352135830) (lf 101167352135830)) (node (lf 14027399305) (lf 3441021) (lf 14027399305) (lf 14027399305))) (node (node (lf 936845489248239752) (lf 123709890863261) (lf 131953878499386) (lf 936845489248239752)) (node (lf 53328528777233) (lf 132506990739632) (lf 53328528777233) (lf 53328528777233)) (node (lf 846779546229620890) (lf 3408207) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 7584096337) (lf 133050571571216) (lf 7584096337) (lf 7584096337))) (node (node (lf 47832447000599) (lf 106993846205060452603936802) (lf 14362034262) (lf 47832447000599)) (node (lf 1548465) (lf 68727329415253) (lf 1548465) (lf 1548465)) (node (lf 1540280) (lf 3375457) (lf 1540280) (lf 1540280)) (node (lf 1089987672217763986) (lf 102265050841116) (lf 1089987672217763986) (lf 1089987672217763986))))) (node (node (node (node (lf 1138823) (lf 14832836821) (lf 126454307012636) (lf 1138823)) (node (lf 12282159251) (lf 133056612294850) (lf 136353804124246) (lf 12282159251)) (node (lf 1433647) (lf 66528306077753) (lf 1433647) (lf 1433647)) (node (lf 680003) (lf 3514795) (lf 680003) (lf 680003))) (node (node (lf 13745036271623) (lf 1777753) (lf 11677769774) (lf 13745036271623)) (node (lf 50029725442059) (lf 127008761233574) (lf 131956831289446) (lf 50029725442059)) (node (lf 1450129) (lf 2072701) (lf 1450129) (lf 1450129)) (node (lf 6912925767) (lf 3424627) (lf 6912925767) (lf 6912925767))) (node (node (lf 9731956871) (lf 1558296054712582170) (lf 133053121708086) (lf 9731956871)) (node (lf 846763051944411276) (lf 62129722712141) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12416639129) (lf 3522845) (lf 12416639129) (lf 12416639129)) (node (lf 7181393995) (lf 85771570872336) (lf 7181393995) (lf 7181393995))) (node (node (lf 12013723795) (lf 12986944727638820388896) (lf 14362894422) (lf 12013723795)) (node (lf 1368103) (lf 1666395641519816786) (lf 1368103) (lf 1368103)) (node (lf 1548475) (lf 3359063) (lf 1548475) (lf 1548475)) (node (lf 123709085556881) (lf 100065759117336) (lf 123709085556881) (lf 123709085556881)))) (node (node (node (lf 106662426919046) (lf 14832803989) (lf 11677319203) (lf 106662426919046)) (node (lf 14429642887) (lf 1892455) (lf 15704342618) (lf 14429642887)) (node (lf 96218744414351) (lf 1693419987324829752) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728707) (lf 3506535) (lf 1728707) (lf 1728707))) (node (node (lf 1006739467) (lf 66526963769369) (lf 133052584837166) (lf 1006739467)) (node (lf 12550643867) (lf 66527500754985) (lf 138554169589866) (lf 12550643867)) (node (lf 133602945163411) (lf 1711436585126035516) (lf 133602945163411) (lf 133602945163411)) (node (lf 1035937878814244998) (lf 3449251) (lf 1035937878814244998) (lf 1035937878814244998))) (node (node (lf 783705509597364358) (lf 53332555816989) (lf 13087752250) (lf 783705509597364358)) (node (lf 990895282651824268) (lf 1974385) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1531963) (lf 3309887) (lf 1531963) (lf 1531963)) (node (lf 14832771277) (lf 102264245534736) (lf 14832771277) (lf 14832771277))) (node (node (lf 14161436819) (lf 12986944727638820388896) (lf 15436636262) (lf 14161436819)) (node (lf 100067236438150) (lf 16309313715) (lf 100067236438150) (lf 100067236438150)) (node (lf 2072765) (lf 3359067) (lf 2072765) (lf 2072765)) (node (lf 1080978823225868432) (lf 10201284632) (lf 1080978823225868432) (lf 1080978823225868432)))) (node (node (node (lf 13355786375) (lf 1540279456911376406) (lf 16241279011) (lf 13355786375)) (node (lf 84628054252200188107210772) (lf 1612345848116068390) (lf 16912449626) (lf 84628054252200188107210772)) (node (lf 96768768655502) (lf 136904768684216) (lf 96768768655502) (lf 96768768655502)) (node (lf 1679555) (lf 3375473) (lf 1679555) (lf 1679555))) (node (node (lf 10403045515) (lf 136904298930389) (lf 13087719478) (lf 10403045515)) (node (lf 33537319477275) (lf 136355080093896) (lf 138555109113976) (lf 33537319477275)) (node (lf 3825655859) (lf 3162371) (lf 3825655859) (lf 3825655859)) (node (lf 13490512009) (lf 3375485) (lf 13490512009) (lf 13490512009))) (node (node (lf 97316511015049) (lf 68725987057693) (lf 12483076154) (lf 97316511015049)) (node (lf 1228942) (lf 1657386792259289136) (lf 1228942) (lf 1228942)) (node (lf 12685107371) (lf 3293509) (lf 12685107371) (lf 12685107371)) (node (lf 183623811121166) (lf 9664503824) (lf 183623811121166) (lf 183623811121166))) (node (node (lf 116558702747794) (lf 15101264080) (lf 16241942642) (lf 116558702747794)) (node (lf 15772016811) (lf 68727597867123) (lf 15772016811) (lf 15772016811)) (node (lf 450607) (lf 3490139) (lf 450607) (lf 450607)) (node (lf 50033618214931) (lf 136349643374616) (lf 50033618214931) (lf 50033618214931)))) (node (node (node (lf 11208417415) (lf 972895731106496662) (lf 13087653934) (lf 11208417415)) (node (lf 972861642219094152) (lf 127008828350631) (lf 133055940280416) (lf 972861642219094152)) (node (lf 1450159) (lf 1990891) (lf 1450159) (lf 1450159)) (node (lf 1745101) (lf 3482023) (lf 1745101) (lf 1745101))) (node (node (lf 1171471) (lf 9150562459341049888920) (lf 12214640694) (lf 1171471)) (node (lf 85837127663781805736280076) (lf 15906726115) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 101167352037526) (lf 3482023) (lf 101167352037526) (lf 101167352037526)) (node (lf 15638143177) (lf 3473789) (lf 15638143177) (lf 15638143177))) (node (node (lf 1204243) (lf 139103322218653) (lf 133053390143546) (lf 1204243)) (node (lf 53328528744465) (lf 132506990543024) (lf 53328528744465) (lf 53328528744465)) (node (lf 1548349) (lf 3440975) (lf 1548349) (lf 1548349)) (node (lf 6510223377) (lf 136349106503696) (lf 6510223377) (lf 6510223377))) (node (node (lf 10268893331) (lf 106994141352965631956762658) (lf 123159664394326) (lf 10268893331)) (node (lf 1450125) (lf 68727597867093) (lf 1450125) (lf 1450125)) (node (lf 1540272) (lf 3408225) (lf 1540272) (lf 1540272)) (node (lf 1744981) (lf 13087506460) (lf 1744981) (lf 1744981))))) (node (node (node (node (lf 1204359) (lf 16443449557) (lf 131951865233436) (lf 1204359)) (node (lf 14429642899) (lf 827491) (lf 15033172058) (lf 14429642899)) (node (lf 3154436111) (lf 1693419988130267224) (lf 3154436111) (lf 3154436111)) (node (lf 811075) (lf 3162467) (lf 811075) (lf 811075))) (node (node (lf 40133852274697) (lf 66526963769431) (lf 126455514972206) (lf 40133852274697)) (node (lf 50031738724379) (lf 1908841) (lf 133056342933606) (lf 50031738724379)) (node (lf 1974449) (lf 1711436585663037532) (lf 1974449) (lf 1974449)) (node (lf 5839052807) (lf 3375481) (lf 5839052807) (lf 5839052807))) (node (node (lf 11745239183) (lf 1558295504352788506) (lf 136351656640566) (lf 11745239183)) (node (lf 990878240020267148) (lf 68726792478797) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 16711622839) (lf 3178789) (lf 16711622839) (lf 16711622839)) (node (lf 6107521035) (lf 9663963152) (lf 6107521035) (lf 6107521035))) (node (node (lf 14161207443) (lf 1585320401323098144) (lf 737347) (lf 14161207443)) (node (lf 100617059360903) (lf 1666395641519816754) (lf 100617059360903) (lf 100617059360903)) (node (lf 12685107357) (lf 3408215) (lf 12685107357) (lf 12685107357)) (node (lf 132506252353737) (lf 102264782405656) (lf 132506252353737) (lf 132506252353737)))) (node (node (node (lf 1543626759) (lf 16443416725) (lf 12214255651) (lf 1543626759)) (node (lf 14429905047) (lf 57731273252903) (lf 16107044954) (lf 14429905047)) (node (lf 792729753094504590) (lf 136904835801273) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1859779) (lf 3359083) (lf 1859779) (lf 1859779))) (node (node (lf 5033287691) (lf 123709622509781) (lf 136351119769646) (lf 5033287691)) (node (lf 12550627475) (lf 66528037642313) (lf 133057014022256) (lf 12550627475)) (node (lf 133053122240658) (lf 16980353213) (lf 133053122240658) (lf 133053122240658)) (node (lf 14027399367) (lf 3473785) (lf 14027399367) (lf 14027399367))) (node (node (lf 1187857) (lf 51133398294557) (lf 117660227125306) (lf 1187857)) (node (lf 10403111055) (lf 1657386792527921232) (lf 10403111055) (lf 10403111055)) (node (lf 4094124083) (lf 3350935) (lf 4094124083) (lf 4094124083)) (node (lf 15906611405) (lf 13087408144) (lf 15906611405) (lf 15906611405))) (node (node (lf 15944596496403) (lf 123709823844560) (lf 15705071722) (lf 15944596496403)) (node (lf 126455515504774) (lf 16309182643) (lf 126455515504774) (lf 126455515504774)) (node (lf 16980091037) (lf 3391835) (lf 16980091037) (lf 16980091037)) (node (lf 50033618231379) (lf 123155503644696) (lf 50033618231379) (lf 50033618231379)))) (node (node (node (lf 10134610055) (lf 1540278906820018198) (lf 100067235512366) (lf 10134610055)) (node (lf 84628054252200188107210760) (lf 1612345298024710182) (lf 126458870415456) (lf 84628054252200188107210760)) (node (lf 1450033) (lf 2072819) (lf 1450033) (lf 1450033)) (node (lf 1745091) (lf 3408241) (lf 1745091) (lf 1745091))) (node (node (lf 11476787339) (lf 123709622493337) (lf 117659958689846) (lf 11476787339)) (node (lf 33537051025421) (lf 136355549880520) (lf 33537051025421) (lf 33537051025421)) (node (lf 101717107859607) (lf 3326211) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564335817) (lf 3391869) (lf 14564335817) (lf 14564335817))) (node (node (lf 792713258540826760) (lf 139103322218709) (lf 126456320278586) (lf 792713258540826760)) (node (lf 18143888220177) (lf 132506789224625) (lf 18143888220177) (lf 18143888220177)) (node (lf 12685107355) (lf 3342661) (lf 12685107355) (lf 12685107355)) (node (lf 183623408467982) (lf 126453501706256) (lf 183623408467982) (lf 183623408467982))) (node (node (lf 1237015) (lf 1859683) (lf 16644595832) (lf 1237015)) (node (lf 1450155) (lf 66528306159701) (lf 1450155) (lf 1450155)) (node (lf 174826241572910) (lf 3539291) (lf 174826241572910) (lf 174826241572910)) (node (lf 133605092909203) (lf 95667980976156) (lf 133605092909203) (lf 133605092909203)))) (node (node (node (lf 13355901063) (lf 118761685926038) (lf 117659421818926) (lf 13355901063)) (node (lf 972878684850667656) (lf 127558852821190) (lf 136354475212896) (lf 972878684850667656)) (node (lf 16174686383) (lf 1990843) (lf 16174686383) (lf 16174686383)) (node (lf 116561924391106) (lf 3506545) (lf 116561924391106) (lf 116561924391106))) (node (node (lf 1140973579) (lf 9150593986187708924056) (lf 126456051843126) (lf 1140973579)) (node (lf 103914386186389) (lf 1062978719843958954) (lf 103914386186389) (lf 103914386186389)) (node (lf 100617260679318) (lf 3383707) (lf 100617260679318) (lf 100617260679318)) (node (lf 14564270217) (lf 3539325) (lf 14564270217) (lf 14564270217))) (node (node (lf 10134659219) (lf 1135028616360984732) (lf 136351925076026) (lf 10134659219)) (node (lf 417827) (lf 132506722107568) (lf 417827) (lf 417827)) (node (lf 68723570860085) (lf 3457359) (lf 68723570860085) (lf 68723570860085)) (node (lf 7583965201) (lf 138548129792016) (lf 7583965201) (lf 7583965201))) (node (node (lf 10268893319) (lf 106994141370980030466244642) (lf 126458199326806) (lf 10268893319)) (node (lf 1941681) (lf 68727597867061) (lf 1941681) (lf 1941681)) (node (lf 1507504) (lf 3440993) (lf 1507504) (lf 1507504)) (node (lf 14564368595) (lf 117658213859356) (lf 14564368595) (lf 14564368595))))) (node (node (node (node (lf 1204363) (lf 14564368533) (lf 136349911810076) (lf 1204363)) (node (lf 118209782145171) (lf 893029) (lf 827482) (lf 118209782145171)) (node (lf 97318524510351) (lf 1693419988130267192) (lf 97318524510351) (lf 97318524510351)) (node (lf 1630403) (lf 3342691) (lf 1630403) (lf 1630403))) (node (node (lf 109960827576454) (lf 53332287348761) (lf 128654538260526) (lf 109960827576454)) (node (lf 10537361555) (lf 66528037642343) (lf 138553901154406) (lf 10537361555)) (node (lf 16174686353) (lf 1711436585663037500) (lf 16174686353) (lf 16174686353)) (node (lf 127008023044231) (lf 3408249) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 11745222795) (lf 1810525) (lf 138550679928886) (lf 11745222795)) (node (lf 990895282651873428) (lf 68727060930637) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 16711622809) (lf 3326245) (lf 16711622809) (lf 16711622809)) (node (lf 112163810721930) (lf 95667175669776) (lf 112163810721930) (lf 112163810721930))) (node (node (lf 12013756563) (lf 1585320401323032608) (lf 1597530) (lf 12013756563)) (node (lf 127005875364007) (lf 1666395641519685682) (lf 127005875364007) (lf 127005875364007)) (node (lf 16980091067) (lf 3424599) (lf 16980091067) (lf 16980091067)) (node (lf 123709085524113) (lf 13087473688) (lf 123709085524113) (lf 123709085524113)))) (node (node (node (lf 9597689991) (lf 1540279456911474758) (lf 12482723875) (lf 9597689991)) (node (lf 118209782145159) (lf 1612345848116297798) (lf 16241279066) (lf 118209782145159)) (node (lf 96768768688294) (lf 136905574121688) (lf 96768768688294) (lf 96768768688294)) (node (lf 11953940565911115726914) (lf 3391851) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 9597722763) (lf 123709622509769) (lf 138550143057966) (lf 9597722763)) (node (lf 12550627467) (lf 66528037642281) (lf 136355548954736) (lf 12550627467)) (node (lf 133053390676114) (lf 139104664395965) (lf 133053390676114) (lf 133053390676114)) (node (lf 14564270279) (lf 3506553) (lf 14564270279) (lf 14564270279))) (node (node (lf 82209907429036952849072140) (lf 68725718605901) (lf 12482986042) (lf 82209907429036952849072140)) (node (lf 1261718) (lf 1657386792527921200) (lf 1261718) (lf 1261718)) (node (lf 4094124075) (lf 3547567) (lf 4094124075) (lf 4094124075)) (node (lf 183623811153990) (lf 9664413712) (lf 183623811153990) (lf 183623811153990))) (node (node (lf 46731190542357) (lf 15101296856) (lf 16107724912) (lf 46731190542357)) (node (lf 126456052375686) (lf 1099011914909499570) (lf 126456052375686) (lf 126456052375686)) (node (lf 483383) (lf 3440987) (lf 483383) (lf 483383)) (node (lf 63227623530515) (lf 126454038577176) (lf 63227623530515) (lf 63227623530515)))) (node (node (node (lf 11208351879) (lf 119311441748119) (lf 102266258800686) (lf 11208351879)) (node (lf 119309428007061) (lf 128108608643239) (lf 128657893703776) (lf 119309428007061)) (node (lf 62125695688745) (lf 2072811) (lf 62125695688745) (lf 62125695688745)) (node (lf 1679561) (lf 3441009) (lf 1679561) (lf 1679561))) (node (node (lf 11476885643) (lf 136904298930377) (lf 12214550582) (lf 11476885643)) (node (lf 51131384569869) (lf 1630362445917470794) (lf 51131384569869) (lf 51131384569869)) (node (lf 101167352135846) (lf 3350935) (lf 101167352135846) (lf 101167352135846)) (node (lf 15638077641) (lf 3416479) (lf 15638077641) (lf 15638077641))) (node (node (lf 936845489248256140) (lf 123709890928797) (lf 128655343566906) (lf 936845489248256140)) (node (lf 53328528777241) (lf 132506990739664) (lf 53328528777241) (lf 53328528777241)) (node (lf 12550758555) (lf 3359055) (lf 12550758555) (lf 12550758555)) (node (lf 1712209) (lf 131951059927056) (lf 1712209) (lf 1712209))) (node (node (lf 47830433718291) (lf 63229100089443) (lf 16913031292) (lf 47830433718291)) (node (lf 1548459) (lf 66528306159669) (lf 1548459) (lf 1548459)) (node (lf 12685090993) (lf 3318163) (lf 12685090993) (lf 12685090993)) (node (lf 963886882651390098) (lf 100066027552796) (lf 963886882651390098) (lf 963886882651390098)))) (node (node (node (lf 13356032135) (lf 118761685827734) (lf 11677679662) (lf 13356032135)) (node (lf 972878684850651272) (lf 127558852821158) (lf 138553498501216) (lf 972878684850651272)) (node (lf 11879702673) (lf 1925307) (lf 11879702673) (lf 11879702673)) (node (lf 1630279) (lf 3539313) (lf 1630279) (lf 1630279))) (node (node (lf 3154255887) (lf 1558296054712647754) (lf 128655075131446) (lf 3154255887)) (node (lf 121508719730843) (lf 1941613) (lf 121508719730843) (lf 121508719730843)) (node (lf 1515577) (lf 3522833) (lf 1515577) (lf 1515577)) (node (lf 1663051) (lf 3383707) (lf 1663051) (lf 1663051))) (node (node (lf 10403094675) (lf 1843297) (lf 138550948364346) (lf 10403094675)) (node (lf 811043) (lf 1085497268139327664) (lf 811043) (lf 811043)) (node (lf 68723570860061) (lf 3490127) (lf 68723570860061) (lf 68723570860061)) (node (lf 62128917192721) (lf 85772107743256) (lf 62128917192721) (lf 62128917192721))) (node (node (lf 12282175639) (lf 128658297348290) (lf 128657222615126) (lf 12282175639)) (node (lf 1548429) (lf 138554908754132) (lf 1548429) (lf 1548429)) (node (lf 581699) (lf 3473761) (lf 581699) (lf 581699)) (node (lf 14832804051) (lf 10469720092) (lf 14832804051) (lf 14832804051))))))
set_option maxRecDepth 65536 in
private def p1864070 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12d61e881190841 0xe2225bc1b50339 0xa9c24e4389877e 0xeac1d444b9892a) (w 0xea41d583968977 0x12f61d5837c872f 0x130613484bf8752 0xa9c18244c38612)) (q (w 0x131e1df83a4898b 0xf52264c3890749 0xe4a251c4a303be 0x36c13444cb877e) (w 0xec41a444cd83be 0x6c414c82b28693 0xbf40ae83268533 0x6b40da821e82bb))) (q (q (w 0xc2c1cb82ce899f 0xb62167c2c1054e 0xedc1bd43978562 0x20406744d1876a) (w 0x118c00544d3883a 0x10cc023800a89ab 0xcf41d944d7882a 0x13661c18380867b)) (q (w 0x9ca1aec39b06b9 0xe0c1af439b83ca 0xdae1df836a86bf 0x119c00544db86f2) (w 0x13761b583b288cf 0x2a23bc4770015 0x112c00544df88d2 0x138e07c817c89c3)))) (q (q (q (w 0xcdc1aa44e582f2 0x5ea1aac347031e 0xeac1b344e781fa 0xd8e1df836289d3) (w 0xc2410984eb874a 0x13be219800a89db 0x2660a1807f0131 0x5ea278c0f10221)) (q (w 0x13d60b584f38236 0xed227bc36306f1 0x46c21744f9876e 0x13f60b1843089f7) (w 0x10c40b9811b082d 0x14060b5817a89ff 0x13ea281c4ff08be 0xd1a282c44702e6))) (q (q (w 0x33a19bc0e1066e 0x119a1a3c0ad00f6 0x882283c0af015a 0xd5a284c1870316) (w 0xefc1ab433d867a 0x74c286c3790a17 0xdb61db836c8a1f 0x1446120836586ca)) (q (w 0x5ea289c1f10481 0x145e0b58515824a 0x1ca28cc14309c9 0x9bc02e820b0182) (w 0x1ca02ec09f013a 0x33c103805f017a 0x5e403f809900ba 0x7c4244405d8286))))) (q (q (q (q (w 0x6341514099894a 0x106c005409d830e 0x2f6284800a813f 0xb6c16c81b70565) (w 0xcee19d83988183 0xe6620e82250859 0x100424f82510909 0xe361df838c894b)) (q (w 0xe821d1c3ab0745 0xce41dc43a1877e 0xcca19cc3a90652 0xe841d243338762) (w 0xeae27c83948753 0x4421dfc4cb06ad 0xe3a265c0f701f2 0xa94185438f876e))) (q (q (w 0x6f60de80588a37 0xb4228ec2c10655 0x80c0ce451f8582 0xd5e26383568a43) (w 0x672263c2b305ad 0x672117c22d045e 0xea41734237846e 0xbfe17f830e8753)) (q (w 0xc22291c069019d 0xbc418745258452 0x4042734527854a 0xf9e1f3800a89cf) (w 0x63c000833306a1 0x1b401280230667 0x354049809500de 0x960ff826e8047)))) (q (q (q (w 0x342037c1e50339 0x72c13740938082 0x66c11d809584e6 0xd540704351832e) (w 0x14a607c817886ab 0x6d613881b504dd 0xff623c80a507f9 0x9a2295c1af0351)) (q (w 0xe0c1ce452d83be 0x14c614d82808a5f 0xcca299c1e304e1 0x10d20e0c1c1038a) (w 0xb0415b41c583e2 0x4c0d98028856f 0x7cc0f683328027 0x8e411a819c8367))) (q (q (w 0x8de119823683e7 0xb5a037c1e100dd 0xc2a11cc2dd01fa 0xb5e153822b0982) (w 0x16402b800f0051 0x90426d82648983 0xe0629783808a6b 0x10a2297c1d905a1)) (q (w 0x12f4132453785ba 0x6ac10c436786ce 0x86400e821c897b 0xb341c082608a73) (w 0x14f609f817c8a77 0x99a25ec5390979 0x68c10744db89b6 0xdf427482108a73)))))) (q (q (q (q (q (w 0x15060ec82608a7f 0xed61da83b706f6 0xede16683ab0649 0xa7414f801f0351) (w 0x6a615a829c803f 0x12f22a1c2b1061d 0x75c13845458462 0x84c27b82608a8f)) (q (w 0x63e1a9818e89ef 0xd4e0e8850d04cd 0xdca287c50f04d1 0x5bc20b43738706) (w 0x152611684bc8707 0x9ca2a5c1d705a5 0x73a2a6c2710406 0xcc069454f8346))) (q (q (w 0x154e0a284148aa3 0xc422aac4eb041d 0x6341404557828a 0x14c60c385308503) (w 0x7e20fbc18b03ed 0x6240e3418b8316 0x6ae0c381aa8313 0x4a20c3c1870a55)) (q (w 0x37c13d40dd81ba 0x71e06f82788253 0x13f20fcc0df04f9 0x50c27f42798286) (w 0x9f612b826e84f7 0x70227ec1430a05 0x60c0d941818302 0x619a80008367)))) (q (q (q (w 0x5d2070c34501c1 0xd3c19f41758696 0xcd61a783408383 0xe1219fc34f0685) (w 0xddc0c743418762 0x61a68000831f 0x71a094c1850251 0x6140fc41c7830a)) (q (w 0x4a61428128830b 0x6120e3c285038d 0x6340054185850a 0xa16235800a83f3) (w 0x2a1a1c4730015 0xfec005434588de 0xd3623a800a8697 0x2a1a7c46d0015))) (q (q (w 0x15542624377879a 0xec60e1854e870b 0x90c1e6c36d06b1 0x109c0eb81c30762) (w 0xfd405282730636 0xfee123820304ae 0xbf415482ab06a9 0x4ec09f83090616)) (q (w 0x90c005824f002e 0x34c06780a10066 0x13a425d821300ea 0xec41ac835b06da) (w 0x75c09581c30346 0x9bc13884150446 0x1064211841b02de 0x10bc18d84270816))))) (q (q (q (q (w 0x75c1d84213882e 0x10b41fd82128553 0x107c20d819d03f6 0x84e212841d082e) (w 0xc44155c16f0aa5 0x106c0ce82130466 0x23420a4213882e 0x152410943fb82de)) (q (w 0xc7418a82ef033a 0x84e18d841b04fe 0x84c102820904dd 0x92109c41b033a) (w 0x106c0ce821303fa 0x4ec00880ec804b 0x460a1807f00ba 0x34c11080190355))) (q (q (w 0x1054008823b07f6 0xc7404a841702de 0x148a008c0250336 0x5c09e406580ca) (w 0x33c0198415013e 0xbb420b80d302de 0x1940fb8217063a 0x9404a819b0022)) (q (w 0x105c15584e48023 0x46008831d004b 0x19618484eb0421 0x1fc108822907c1) (w 0xf406981b300ea 0xf1c0d281a10076 0x75c0f481cf03a2 0x10740b78273082a)))) (q (q (q (w 0x10b420b840b0846 0x84e0eb827283ef 0x7dc10c819f039e 0xb0416284290a86) (w 0xd7427483b30656 0x90c1b8836f06d6 0x8241fa815f014a 0x91c101825703fe)) (q (w 0x90a0fbc1c3082e 0x944052832b09ba 0x4d40be421782be 0xa9408a80d30542) (w 0xb34168819f0076 0xd7c1ca81cf03a2 0x34a13fc391071e 0x6a40c38019003a))) (q (q (w 0x105413f82b704ea 0x10a4160841702de 0x9fe0cf81a8830f 0x9f41168237030d) (w 0xb0410b83f50a8e 0x7dc0e184170852 0xc7418a842f083e 0x109c008841b033a)) (q (w 0x68419941878636 0x744036802b034a 0xd7405c80bb039e 0x90c1ba8371067e) (w 0x57c12880a501aa 0x29c074800a8057 0x34c067813d0066 0x34401780c480db))))))) (q (q (q (q (q (q (w 0x20c0fc40b98152 0x1b6175806d0112 0xb5405dc16902f5 0x9c405c806d003e) (w 0x85c162802a8173 0x7a41e380b907ea 0x5bc138841503ae 0x102c20c84230836)) (q (w 0x105c18a842f0022 0x109c20f81c3063a 0x6ca015c41d0636 0x2841218245049e) (w 0x68401d803d01a2 0x73c0e883c7034a 0x108c13881d703d2 0xac1f0403d8816))) (q (q (w 0x9bc1168207046a 0xc6c21381f7030e 0x106c0ce81fb0022 0x107c18e8315085e) (w 0xb441d583268057 0x31600280b08173 0x61e18d81c3084d 0x6ce046807f06a1)) (q (w 0x12ec09f851b0471 0xb041b781390852 0x2c410b82430256 0x9640e5818707ea) (w 0x10bc18d8427048e 0x254111842d062a 0x33c05080d30066 0x105c0b784150366)))) (q (q (q (w 0x6a20c3c31d0056 0x1400c80b100da 0x9c429981e10096 0x34c0678033030e) (w 0x106c0b784150366 0xc7420b802b0022 0xae0a284e48023 0x107c18e80250021)) (q (w 0x960d382208023 0x8fa036c4bd0839 0x7c41548187879a 0x137412041a78386) (w 0x9041b282108367 0xc9419e81ce83c3 0x8520fbc2c10386 0x6a4067819f00ea))) (q (q (w 0x90417180a104ea 0x1e403241f983e2 0x8fc1b9839c80cb 0xe2a10ac1c3059a) (w 0x68c147823f06e6 0x85e21382770386 0xb4c18381150a79 0xeec1dc833b0976)) (q (w 0xc7c20b815f0652 0xa9c1db82c1084e 0x8e621482f3084a 0x109c141827f03ed) (w 0x10ac21682f30836 0x6cc19441f78852 0x7e20d9c15f014a 0xecc1b1836b0742))))) (q (q (q (q (w 0xc7c21382c1064a 0xbcc0f881b3082e 0x105a0fcc429085a 0x7dc18f824f87f6) (w 0x8e40fc841d043a 0x10ac216824703ae 0x7fc10182730022 0x10bc20f825707ea)) (q (w 0x7de20d819d04aa 0xe8c15f83b90649 0x9dc0d382e3098e 0x6cc20b831f084e) (w 0x10ac21682f303e2 0x91c03684250022 0x95c1fa81ff0406 0x67412a842f083e))) (q (q (w 0x5d2036c1f70836 0x68409982c5031e 0x73c1738307064a 0xd741d184bb0766) (w 0x8fc1b8836f06d6 0x75c00f81c3054a 0x6cc20c84230836 0x91c179841d03e2)) (q (w 0xa0c13980110856 0x6cc20b831f084e 0x91c0fd841d03e2 0x107c12b83f50406) (w 0x44215842d05e6 0x106c0ce8255085e 0x454027401f80da 0x56c068817b0076)))) (q (q (q (w 0xca405080b3016a 0x7041b684f90486 0xf1c0e7836106b2 0x70c12381d703d2) (w 0x93c18f842704e6 0x7c10c821d033e 0x95c1fa81ff0406 0x10ac21682f3083e)) (q (w 0x67412a842f0022 0x105a00fc1f70836 0x75c10a406d8556 0x109c13982c1048e) (w 0x10bc214806d063e 0xc7c10b40b383e2 0x2cc2a1842500da 0x954123841d03e2))) (q (q (w 0xc44008842b083e 0x82400f830f054a 0x2ce20d819d0406 0x84c16683bf039d) (w 0xc7c21382c10386 0xa94188842900da 0x2d610c819f061e 0x2cc05a85430a89)) (q (w 0x107c12a842f03fe 0x6741018209003e 0x6a4212401f8836 0x1960a080648167) (w 0xb8a05ac3390611 0x10c069414185e2 0x67c0d180b282eb 0x63e00f826e8167)))))) (q (q (q (q (q (w 0x2ca0d3c2510365 0xe8410782e304ea 0x4fc18483a506c6 0x5f2059c42d09ca) (w 0x1dc0c041a9824a 0x84401e81a50342 0x142c1b1836b041e 0x6a409f8309074a)) (q (w 0x7ec20584230166 0x8d41f0801f03e2 0x106c0ce822d083a 0x10ac179818f0446) (w 0x34a01ec42d0022 0x744108803b00ea 0xdc41b7835d09d2 0xfd40b680c680ef))) (q (q (w 0x1dc12280a1014a 0xc6421384170386 0x88c01e842f062e 0x7c13881d7040e) (w 0x63c116841d03e2 0x44215841b033a 0xf616383548023 0xc0c0be811505a5)) (q (w 0xe4c1d2830b027e 0x107a03bc3a5060a 0x58c0bd40118022 0x9ba063c1250167) (w 0x7c20d819d0466 0x68c1c240118022 0x8e19a8022803f 0x5ea0c7c2c10649)))) (q (q (q (w 0x6dc16c41a9824e 0xc6c21541b385b6 0xb4006800083ef 0x5e2000c1d3039e) (w 0x23c012400d82da 0xb6179818e804b 0x23e15181b1053d 0x4e20b6c53f04c9)) (q (w 0x1bc138418f80ce 0x6c618f842680df 0xcaa0fcc3410251 0x57c13381fb89a2) (w 0x4bc09e41ff84a6 0x84e04480e9040f 0xbfa10ac14702f9 0x72c25b42178412))) (q (q (w 0x149c16642198406 0x13e41bf833b064a 0x66c008422d86f6 0xe3415b42358332) (w 0x8fe0f885388473 0x9160ec82c10a75 0xca2127c38105a1 0x12fc132425585e6)) (q (w 0x9f60a2817884b3 0x5ea13fc2a50541 0x21c10e428f8246 0x4040bd408783ea) (w 0xb341c082688553 0xb160fe818a8557 0x77c296838105a5 0xb560f88210858f))))) (q (q (q (q (w 0x33a107c1f1041d 0x7c403242e78106 0x5ac0bc406585e6 0x94c0fd826485d7) (w 0xbc60dd82b483f7 0x93e0ef824f0a59 0x93c0d8c2c10361 0x48c183c3c701b6)) (q (w 0x58c1f0817b022a 0x10a4272806d028e 0xc461118421085e 0x372193c33b0a5d) (w 0xb8c17281ef0266 0x3841c38349038e 0x32a06ec03d066e 0x9841f08247012e))) (q (q (w 0x3ec1e381df099a 0x5ec11180978246 0xfd412985408267 0xebc26c82230266) (w 0x4fc11182f30612 0xb04193837e8267 0xc6c213809703df 0x10ac0bd81150446)) (q (w 0x48c1e340978266 0x7bc13280d905c7 0xfd4129831b084e 0x454099842b012e) (w 0x2d204bc22302f6 0xed4195413385e6 0x10ac18d84270582 0xfd412981ef8266)))) (q (q (q (w 0x88c04b815b02d2 0xf42974097827e 0xabc15682fd05f6 0xcec25d830b0612) (w 0x1064211837f06fa 0x25c27243278816 0x10bc2148311085a 0xbec01e40978842)) (q (w 0xab406e403d85fa 0x13140b0815f055e 0xb41928309060a 0xde41d082f30652) (w 0xdf425d837b09f2 0x57e124841e81bb 0xf820b0c0a50481 0x1b40a38123060e))) (q (q (w 0xc9c2a042fb822a 0x5ec08a82fb085a 0x58c03642fb827e 0xc140f7842c860b) (w 0x57c09f82fb02b6 0x6c411641ef8852 0xf1c0ef80db04ce 0x1b40a3812307c2)) (q (w 0x26c10080728363 0x27c00c800f0436 0xd1c06980ab015e 0x5bc20b808109a6) (w 0x8941f08143082a 0x1ce21683990456 0xc140bd815f0361 0x139421481ef00e6)))))))) (q (q (q (q (q (q (q (w 0x1ce04b8421085e 0x20601980a709dd 0x3aa04bc1c30485 0xa7204dc0170212) (w 0x7c428840eb84ea 0x9441fb415f841e 0x2bc05684ee8363 0x80628681d083df)) (q (w 0xa4a10dc1230175 0x32a116c30b0992 0xf2202fc0c900be 0x502133c44103ba) (w 0x85c18741418746 0x18c00a800a842f 0xb16162821e84eb 0x6aa031c0630015))) (q (q (w 0x21423341ab835e 0x21406742fb8116 0xc460768206860f 0x9ae28f838104d5) (w 0x88410e80190355 0xc4400b82068357 0xbd417b83548623 0x5c00c82a2864b)) (q (w 0xcce16d8458864f 0xcd6044808309a9 0xe00180070121 0x4ec09b808900c5) (w 0x18e0d181d2800f 0xaaa09bc1dd05a5 0x7741e842ab83b2 0x74c08282928673)))) (q (q (q (w 0x4160d1850b0712 0xcf612584db0485 0xd74169828d039d 0x5bc27041cf8676) (w 0x1f402480d2851b 0xa3614684ee867f 0xd26227816f086d 0x10521aec1730705)) (q (w 0x50c1ae827902e2 0x77416d844086bf 0xf340e8436183ae 0x8840e242438486) (w 0x110c29882f3034e 0x70c21f831b057a 0x4041b08243037e 0x29407b81110076))) (q (q (w 0x33c034810f04a2 0x111c26b83c900f6 0x51c13c844507ee 0x114081816b02d2) (w 0x50c07b833f0222 0x7160bd816306be 0x9e60e181dd0485 0xcce0eb81dd0665)) (q (w 0xecc226836b0a25 0x116c29882550442 0x70c22b831b057a 0x43c1998243037e) (w 0x33c12880a100d2 0x13f422e83f90796 0x714146816f00f6 0x44401d8047008a))))) (q (q (q (q (w 0x4041af8349067e 0x50c0b1816901ee 0x1ee0bd815b028e 0x10520dfc2250a69) (w 0x7160b781710236 0x2bc00542558286 0xcfe08d807a8667 0x4b60ac831d0259)) (q (w 0x109c01d825104f1 0xc6418f80d309f6 0x107c04f83f500fa 0x4b405080af0156) (w 0xf1c1a385150852 0xa4213cc0f50246 0xe241538277039e 0xeec21e81dd0386))) (q (q (w 0x94401683270766 0x141421f84430506 0xc6418f831d01a6 0xfdc03e8433022a) (w 0x4b405581ef086e 0x48c22083c9068e 0x5cc22280f5018e 0x95413d833f04f2)) (q (w 0x51c0a1807b02ee 0x147c1df81d080f7 0xcf203ec1dd0386 0x2a0a3c1c303b6) (w 0x43c08980f10092 0x2940a3411d823a 0x95612c8308839f 0x9660ed81c306a5)))) (q (q (q (w 0x9e609e806705cd 0x6fa13dc1f1034d 0x92c20441bf83e2 0x51c22742918492) (w 0xc9e22b83cb07f2 0xc9a19ec0a1015e 0x141a193c0a1015a 0xd3c1a584e1028e)) (q (w 0x28419e832706ee 0x2bc05684de828f 0x940d5432788a2 0xcf600b80d2804b) (w 0xcfe2108171064d 0x34a1a3c119049d 0x39c0254353811a 0xb7422c435f8356))) (q (q (w 0x142c0e981d703b2 0x113c125826506f2 0x14da16ec03b07f2 0x142c0e981d703b2) (w 0xfd4125826506f2 0xec16e8171083e 0xfd406b83e085bb 0xf9406b83f886c3)) (q (w 0xb741b0817106cb 0x16216ec2230246 0x8bc09181e30072 0x51414c82dd067e) (w 0x67c10e80a70a12 0x39c1af807b0026 0x19c09e83530356 0x23405e80690442)))))) (q (q (q (q (q (w 0xb5a009c08d0aa2 0x76c287403983ba 0x4c0674059833e 0x36c01c4013811a) (w 0x34c17680248073 0x4c002813d040e 0x4c046833d011a 0x124023828c8027)) (q (w 0x81e07b817a8357 0x46c117c10f0236 0x884111805885bb 0x8c421c8059843a) (w 0x1a41fb821d01aa 0x1141e480cf0102 0x1404281110076 0x6ac088408182de))) (q (q (w 0x46c03d83e30102 0x46c103801302de 0x16411883268103 0xfe403480d5043a) (w 0xf2c0428169019e 0x26c02281ab02f6 0x13c202cc03b0092 0x21400d828d0236)) (q (w 0x2041f2805901a6 0x166009807b05ba 0xd7403681710861 0x52202cc01300b2) (w 0x4c02c806980f6 0x43c02480ee80b3 0xe1c09440818222 0x5440bd409b866e)))) (q (q (q (w 0x2bc1bb811f0222 0x34c06880850116 0x2b4183408580b2 0x114023837681df) (w 0x3bc04281298092 0x92412c408580b2 0x81e04680bc82a3 0x41e083815302f5)) (q (w 0x164083815701a1 0x9c418c825c820f 0x6440ca819303d6 0x2c18f814709be) (w 0x4441a5812101aa 0x22c05780ab07ce 0x52c03d80d301a2 0x3bc0838085009a))) (q (q (w 0x1424199404d80b2 0x3bc0268049019a 0x1f41a240cd80b2 0xbec05981150242) (w 0xc6418f8477069e 0x11c024803b010a 0x33c02c80ef009a 0x10c05e404d819a)) (q (w 0x92021c08d0082 0x2bc05e8019058a 0x7f418e818a804b 0x34c00c8221043e) (w 0x27a042c0ef0116 0x2bc04281ef02e6 0x3bc0bd80f5025a 0x1640268163028a))))) (q (q (q (q (w 0x3360c381d48117 0x41e20f8173086d 0x27e04f817309dd 0x44621081730871) (w 0xa441ff82530925 0xf7417983d8825b 0x27e103809e828f 0x10b421582510265)) (q (w 0x1620a9c3f5085e 0x25412e4085810a 0x22c0a4415784de 0x2bc067808d00f6) (w 0x1640778085013e 0x8a4032404d809a 0x11040b9842880cb 0x10d40b9841c810b))) (q (q (w 0x94411181e08117 0x28405583f502ae 0x56204fc235085e 0x27c0acc0d104ea) (w 0x7c406380f500e6 0xc6418e817b0856 0x4420c3c41b00ea 0x2840f08227013e)) (q (w 0x2ac1fa842f04a2 0xc0c3808a813f 0x61e083807b009a 0xcec152854b04e5) (w 0x89c1b8830f0222 0x4460f082410446 0xdba03ec03f00f9 0x90408882770282)))) (q (q (q (w 0x94415181f1087a 0x111c141843f0886 0x6c18c831f063a 0x2ac0f783f7003a) (w 0x21408381590142 0x4540a480c701ea 0x5cc21983e302f6 0xc03a808b030e)) (q (w 0xb52001c04d00f6 0x68c066401d86ce 0x70c0f88251087a 0x10fc22184470546) (w 0xc7c18e83190506 0x34c01d80170032 0x10cc026808b0006 0x10dc05583f703de))) (q (q (w 0x58c001401982aa 0x27a00cc019019e 0xc7418c842b03e2 0x1ec0b983e100f2) (w 0x64083804d0116 0x8a418e8152810b 0xc140b28167085a 0x4fc067800302b6)) (q (w 0x5cc1f0804d0116 0x107c042807b0032 0x972001c01902e6 0x58c0bc40198406) (w 0x46c0be40038006 0x22e08d80b2810b 0x66412e40038006 0x4b4252409f832e))))))) (q (q (q (q (q (q (w 0x41e04f81b4819b 0x4460f181e70339 0x4b615e831b0501 0xf920a0c30d05e1) (w 0xf8a0a9c45d0452 0x5820aac4450452 0xc6c1b6844303e2 0x10fc0d281d306b2)) (q (w 0x29412181c30302 0x5660b7843b081a 0x27a0b3c16909e5 0xc3c08d817b065e) (w 0x9cc1378167036e 0x61e02281ea813f 0x3dc04084cb0562 0x824187811b02f6))) (q (q (w 0x9cc137809f033a 0x139204fc433012a 0x89c02cc43500b2 0x1054111809f0872) (w 0x62e0b7814b02e2 0xf8c0c5815500b1 0x5f202cc16f0296 0x4c069813b0212)) (q (w 0x139c0964013811a 0x4f423f80e70216 0xb9c12180670386 0x11c26a83350312) (w 0x11e40eb803b0092 0x4d4086410b8026 0x47c0f5410d82fa 0xdc086812d8242)))) (q (q (q (w 0x34c0688335006f 0x67412b83fd0216 0x52c009824708c6 0xdc05f80b08217) (w 0x9cc06980d10106 0xde111826f012a 0x2c61f382290699 0x4f407381010181)) (q (w 0x2c404182e700ce 0x7ac090817d028a 0xdc0248047008a 0xde111809504e6) (w 0x42c01b812d02f5 0x25413980590296 0x43201bc22304de 0x514189406781e2))) (q (q (w 0x2240728020817f 0x140408340218092 0x12617380a70236 0x11c069811b00cd) (w 0x19c05884d480cf 0x4c05f80210092 0xdc0db81ad0372 0x1640a5822304e6)) (q (w 0x89411483ec8043 0xfcc113849c806f 0x4c2414037806e 0x11ec11583e880cf) (w 0xdc03380130163 0x1640a580210056 0x8604182788027 0x1ae174806b025d))))) (q (q (q (q (w 0x3c61c481a30525 0x7aa085c33b026d 0xbfc13681990336 0x2c4241410d842e) (w 0x1ac09c4037806e 0xd4087406b843a 0x43c07380c0806b 0x133a058c0f70202)) (q (w 0x10b4114841d011a 0x9cc0ce81b7017e 0x106c1118235012a 0x155c046806a817f) (w 0x89c216841d00da 0xf8405f84210456 0x52c11180590026 0x1ec272401382e2))) (q (q (w 0x44a009c01300b3 0x7cc1cd4035806a 0x634141406b832e 0x4b60468334817f) (w 0x73a097c0050425 0xa1c01e413781b2 0x13a41078348807b 0x5f209cc1d306b6)) (q (w 0x1054090815580d2 0x62e180816f02e2 0x454084827f05a5 0x69c17c81588213) (w 0x111c21b81f104a2 0x5ec0b483f702d6 0x67c02d83930212 0x4e40d1843d0342)))) (q (q (q (w 0x1054009803b0356 0x5660b7814b02e2 0xb6414e82bb017d 0x56422081210562) (w 0x4e40cf81a3087a 0x5c420a803b0026 0x5660a582e102de 0x56421a8231013d)) (q (w 0x5660b78171082a 0x5520c6c04d0109 0x10f40c584410212 0x10d409c819f0346) (w 0x4c0ac8445031a 0x10540a5803b0726 0x5e2084c16f02e2 0xfdc03d813982d2))) (q (q (w 0x9a406d80d907c6 0x105402283c90026 0x111a0aac16f02e2 0xc6c18a843f0582) (w 0x454090844105a2 0x14740b481b082b3 0xc5421b843f088e 0xb620c5c15b0636)) (q (w 0x52404f8101061a 0x5ec03d818b0882 0x424221815902fa 0x5c420a81550872) (w 0xde41d9839302de 0x426265817a813f 0x44c03d801b0121 0x1840be804d02fa)))))) (q (q (q (q (q (w 0x46c00dc0d301a2 0x1860b78171082a 0x7b40c04091813e 0x1d41088349013f) (w 0xd8c21d840d0026 0x6ac02d81a50342 0x142c01d81d303a2 0x13421a801b0122)) (q (w 0x10540a581c502fa 0x582089c16f02e2 0x10dc0c0809f049a 0x44c06780a707ee) (w 0x7440d081a500b6 0xec0d5843503a6 0x7140be801b009a 0x10ec2068171082a))) (q (q (w 0xdac285816f0296 0xb0c1aa401b8122 0x47c09082668123 0x44e08082da813f) (w 0x774220814982f6 0x184022809f0792 0x5c420a801b03ae 0x75c0a4401b82de)) (q (w 0xa541c3818480c3 0xd8c1c48001047e 0x98427b83790a16 0x100c09b84888003) (w 0x27e250849507aa 0x68c20980010935 0x60c1809903e2 0x125424d84e9047d)))) (q (q (q (w 0x4120853506de 0x514185842c8003 0x7fc2174099827e 0xb620a4c2bf0592) (w 0xdf425d830b054a 0xd8421682690292 0x4c09f807b028a 0x5c41fa80610036)) (q (w 0x5260a2817c80c3 0xb640d980e70566 0x6c07b8101021e 0x1840be415582f6) (w 0x42030c1550176 0x514089835103ca 0x5f40bd807b009a 0x44e0aa801b02e2))) (q (q (w 0x55408980610841 0x5409d406182e2 0x44e05382e6802b 0x6a09dc12b0279) (w 0x23c15a413d8292 0x20c005408f853e 0x55612385468293 0x56625382a70965)) (q (w 0x586041818f05cd 0xa141a6803907cd 0x34c0198129068a 0x8ec1394129819e) (w 0xd440c8819503d6 0xcc02284df0016 0x4a609480cf01a6 0x9c4139832d0031))))) (q (q (q (q (w 0x66024835103d6 0x127423d80f100ed 0x6424c84b9092a 0x29c071801302f6) (w 0x1ec0268129019e 0x4f407280e7027e 0x4d4069804500c2 0x6600d822f02fa)) (q (w 0x11e40b581690521 0x136414982610346 0xc2c03b83af0712 0x1202078c17b054e) (w 0x18c033416f80c6 0x4c0a5816f01e2 0x4fc026801901c6 0x34c01d8061027a))) (q (q (w 0x8bc00d817d026a 0x9840b580cc80c7 0x4c031850b06f2 0x33c053801904be) (w 0x4fc03d804d0252 0x18409e80e501ce 0x8bc00d817d026a 0xc6c000406382f6)) (q (w 0xf5406b824b026e 0x11f42448403013e 0x38c009806307de 0x28400c825f00b6) (w 0x13409480cf014e 0x394073813f00f6 0x34c0228061027a 0x6c117817d026a)))) (q (q (q (w 0xf6c02280d28003 0x9ca00cc4af03ba 0x1241a882710a42 0x3fc0bd40098012) (w 0x76c1eb804500ae 0x1260eb80090932 0x7640d1800908f5 0x4a402482a7045a)) (q (w 0x75c07280e30026 0x39c00c804d027e 0x6c117817d026a 0x66030813d0002) (w 0x12400481d90929 0x13403d81290032 0x75c0be813f026a 0x39409e80610002))) (q (q (w 0x600d822f01ce 0xd44004c1070021 0x5f405d807b009a 0x5c409e80010646) (w 0x5c4000806100e6 0x140421740198646 0x60b880010032 0xd040e382e503ed)) (q (w 0x109c0a6813101c2 0x108c205851f0652 0x408a828b02e2 0x10bc09f82ea8033) (w 0xe8427c801902e2 0xdfc19d82af0606 0x4c130837b06f2 0xbd417b80908033))))))))) (q (q (q (q (q (q (q (w 0xc5418b842b084e 0x64184803d085e 0x108c20582af055a 0xdf425d81710832) (w 0x9841bf833b05a2 0x6600081150026 0x10b403682eb00e5 0xb2c0b8814b0032)) (q (w 0x77c171401984be 0x1ec1068070807b 0xfd400680cb00be 0x91c198841f0496) (w 0x3e407d80fd00e6 0x412f803d0032 0xae2006c2cb02e2 0xb40a780e103f2))) (q (q (w 0xe3427c832b02ba 0xb0428f8393072a 0x108c2058001022a 0x7c41d4401982e2) (w 0x4cc20f8309029a 0x4c18d842b05e6 0x91c20e842d027e 0x1341a88011036a)) (q (w 0x5c400d814500f6 0x109c0ee8018807b 0x91c216828b007a 0x1341a88011036a) (w 0x5c400d814500f6 0xc5c05f829c8033 0xc54215815f033e 0x96c1fa841f014a)))) (q (q (q (w 0x6d41238019085e 0x10741a882af0022 0x1ec0a2804d085a 0x3e40918179078e) (w 0xa9400d80010026 0x360b8800d0842 0x400681250851 0x14a4000400d82e2)) (q (w 0x6c00980988023 0x42c214401382e2 0x48c09283ad078e 0x408a80110026) (w 0x2006c171001a 0x42c1d64019824a 0x48c15383c70026 0x6c0088145085a))) (q (q (w 0x342128001022a 0x360b880190852 0x6006811b0001 0x952006c2c1049d) (w 0x12b2008c22b04a6 0x147a009c4b105e6 0x130a00cc51d0756 0x5200dc22b03be)) (q (w 0x2241f34015802e 0x80413140178106 0x105a01ec03f0386 0x92c01e40498002) (w 0xfe4228844f0796 0x5cc218403d88ae 0x35c1e0405b8002 0x76c01e405f81b2))))) (q (q (q (q (w 0xfe41e580d904be 0xbcc17e809a807b 0x18e054809280c3 0x1132033c2c10555) (w 0x49405d406d8002 0x24e0b5828e8123 0xe5a04cc1df0961 0xf3a04dc10101f2)) (q (w 0xb6204fc3dd0492 0x92424540a58202 0x5c422e40a78956 0xc02d80488177) (w 0x32e1ab81d080b7 0xf0a06cc163051d 0x17e02f83df01b6 0x386257826b0951))) (q (q (w 0x104424680dd091d 0x119424883ff0926 0x324105807081c7 0x46400640718186) (w 0x92404f80a7091a 0x814177400d8646 0x27c0068098814f 0x1312006c26904ca)) (q (w 0xf6c25183d7028e 0x8840d7823c8133 0xe41e5409f843a 0xe622e845508b2) (w 0x1132061c119058d 0x12c2064c3e5044e 0x12c40ac83dd0186 0x2c07480068187)))) (q (q (q (w 0x2e0448174800f 0x1382021c04306a5 0x3c608980e58002 0x344017816900e1) (w 0x44c0a1802f8152 0x115c06d81508217 0xf9422f83cb089e 0xec0a1831b0002)) (q (w 0x42c078808901a6 0xe41f2403b89ca 0xf6000803c8073 0x88404f829b014d) (w 0xc6c01d803c813f 0x50c0a2825f006e 0xb5c201403d89ca 0x29e1ef8405080e))) (q (q (w 0x29609280a502f5 0x314025c0330095 0x23406780d30066 0xee01d8103007a) (w 0x1600280ed0041 0xdf425d830b0175 0xa9416d81d704c2 0x86c06680a50202)) (q (w 0x6a409f825f006e 0xa64052403d824e 0x10c0fa80210442 0x5140a1803d011a) (w 0xa201ec03b09ca 0xa602a80570372 0x35c160815b03f5 0x11641fc8457051e)))))) (q (q (q (q (q (w 0xdc00083e508be 0xec10d814304be 0x13940a2803d0636 0x21c04f8020807b) (w 0x234021812b03ea 0x5140a1825f007a 0xa2010c03b09ca 0x10406880310246)) (q (w 0x2c010800501ca 0x13940a181030076 0xfe417980108043 0xf9422f845b08ba) (w 0xc602f80118002 0x4fc0a181450042 0x12c069403b89ca 0x10e046803d819e))) (q (q (w 0x39201dc0910075 0xc4017c113005e 0x5140a1813f025e 0x34a018c02109ca) (w 0x1604680050622 0xc401d80010071 0x13940a28143027e 0x41b280108063)) (q (w 0x44005802e8023 0x50c0a280210062 0x119a010c4e5027e 0x1d41a1812d003a) (w 0x1fc00b401d8106 0xbe0c8806a802f 0x6a018c0df00c1 0x121c071401b81b6)))) (q (q (q (w 0xc614480308073 0xee0e681cb05bd 0x34a02ac0c70041 0x9607780cf004a) (w 0x38202bc0890291 0x262030c3db03be 0xa9c250406b83be 0x184035851f05a6)) (q (w 0xf6c1e280dc80c3 0x46405383d907a6 0xdfc19d806b00c2 0x186061837d0976) (w 0x5fc238820f08c1 0x1204009852480d7 0x72009c3f1095e 0x33c020807f006e))) (q (q (w 0x76005825f01a2 0xd3426a81bf0685 0x28405780ad0a0e 0x76005801d0107) (w 0x10400b80d70695 0x2c06880cf05ce 0x3a404180ce802f 0x4c030808f026a)) (q (w 0xdf41b184bb00d6 0x334006803906f2 0x97c01b813f00be 0x3ec0bd400d817e) (w 0x2ac0b2811300e2 0x15400680138286 0x842728143028a 0xd2c06b83e6801b))))) (q (q (q (q (w 0x7400b80af015a 0x5e005825f019a 0x344038805102f5 0x5c05581650226) (w 0x50c0a28021001a 0xc74010831f09ca 0x94010400d8042 0x8418e800d011a)) (q (w 0xc9200bc319001b 0x6c16182ad055e 0xf9408c8347058e 0x103c229845d0796) (w 0x115c22c844908b6 0xbac006401b8002 0xdc049801a803b 0x36c1f2401b84be))) (q (q (w 0x24c00080218796 0x7409f81430036 0x3418b8017001a 0x9f200bc00d0a2e) (w 0x3400b801b82d6 0x7628c8036802f 0x5e0068315002d 0x1409780930095)) (q (w 0x23406780d30632 0x58400a80bc804b 0x23406780d30066 0x5c18a8024802b) (w 0xb2006c103001a 0x70427c804f016e 0xb4405c839f072a 0x12d41e88339007e)))) (q (q (q (w 0x125c16082f30206 0x127424f8401063e 0x9613d83ea802f 0x11ec24281f1003d) (w 0x126424e801d0936 0x127424d849f05e6 0x100406a8016803b 0x4c0bc401787a2)) (q (w 0x126400b801f82ca 0x5840034017801a 0x3400b83ec800f 0x33c0578006802f) (w 0x11a400b807f0286 0x3400e84950936 0x5e0008450800f 0x137a003c00d000e))) (q (q (w 0x2c06882e70082 0x44c03184de803b 0x12140f881a70802 0x76005801d064e) (w 0x7400380c7002d 0x11ec24d849f05e6 0x8ea003c00d093a 0x7ac00bc2730a9a)) (q (w 0x4c016c107003b 0x1c28c835109ca 0x761a8801c8027 0x7201bc00108bd) (w 0x4c1904039820e 0xe628c80388097 0x2a4027c1890579 0x3f407d80f500e2))))))) (q (q (q (q (q (q (w 0xe4089816902f6 0x1c28c83510096 0x54c22640398502 0x14600081330097) (w 0x3ec1a880710059 0x941ef402d82f6 0x13b4012c22902a6 0x117202ac03705e6)) (q (w 0x67c02a805f8002 0xad403a81350542 0x2a4019810701a6 0x1b409780e5027e) (w 0xe42728519005a 0x144a016c0070026 0xfe4227836b04a2 0xbcc1848001074a))) (q (q (w 0xcc17980248067 0xdc036802580be 0xb417381130142 0x4c272813f0a32) (w 0x740b48106805b 0x760038519005a 0x74016c00108b5 0x7606c80138026)) (q (w 0x174069805302f9 0xfe2019c07f0286 0xda01cc44f04a2 0x39417380a1004a) (w 0x86c07f80290082 0xa3c03681770016 0xcc00e84e5027e 0x7401680070026)))) (q (q (q (w 0x3c01980268017 0x1fc017805d01a6 0x4e28a800a801f 0x401c401d89c6) (w 0x17c01b802580a2 0x4fc016815b0122 0x1c00580c7001e 0x5a003c01d0026)) (q (w 0x2e13982df0376 0x1da003c02b000d 0x3e15381dd020a 0x1172009c2eb000d) (w 0xf2007c001001e 0x1154047812f026a 0x11640a983cb001e 0xc640a18001089a))) (q (q (w 0xc5c0918103017e 0x5ac003801302f6 0x6c0038517000e 0x1f42274007800e) (w 0xf2c22c800108ae 0x422f831b0002 0x5ec18e81150246 0x5a007c515000e)) (q (w 0xe4083801903ae 0x3e4007401388be 0x4e0ad8012802f 0x115c22c800d08a2) (w 0x5f418e81690286 0x66003800f002e 0xe9c27c80390a39 0x6e22f813f0616))))) (q (q (q (q (w 0xecc01881c30471 0x113c01c851d016a 0x6c153845f027e 0x54c0b48019022e) (w 0x113422e845908ae 0x5f418e814302b6 0x4003800f002e 0x9cc0de84c0802f)) (q (w 0x1c18d80168033 0x6e271800e802f 0xa940e180cb0615 0xf2c01f80a5089e) (w 0x40400581d703d2 0x4fc0a1817702a6 0x114422e84570036 0xc6c007800d089a))) (q (q (w 0x40038017063a 0x1142003c007062a 0x1ca005c0010022 0x2fc047400d8116) (w 0x1c006400f81ce 0x4fc0a1800a801b 0x340b3811b02fa 0x22005c00700e6)) (q (w 0x46c0058351000e 0x240a185288013 0x122004c0b3003e 0x2e00380090236) (w 0x422f802508b5 0x240b4805f02b6 0x5f40a1813f02f6 0x2c402440098016)))) (q (q (q (w 0x2409280c702f6 0x19c22b4009800e 0x454009400b8636 0xc6c22b817d02f2) (w 0x14740aa82cc801b 0x5ec27c833b02b6 0xc2c08a83a7075a 0x4615382c1059e)) (q (w 0x4409f81390019 0x12c22c845f08ba 0x422a831b08ae 0x5ec0b483f8801b) (w 0x2c01080d7023e 0x1154153800d08a2 0x116422f845d0092 0xc74000804b07ca))) (q (q (w 0x8ba005c0070012 0x124005811b01ce 0x2e0038009063a 0x12400581430109) (w 0x2e0048007063a 0x12409082a90181 0x240058007063a 0x15c09d811c801b)) (q (w 0x484073809d006a 0x1c006831d0092 0x54004c0090016 0x10a004c009009a) (w 0xc64004400b825e 0x1240028006801b 0x160048315001a 0x1600284f50011)))))) (q (q (q (q (q (w 0x12400380930015 0x2418c80050012 0x3a003c009062a 0x1418b8007062a) (w 0x1600485170012 0x1e28e84dd012d 0x12004c11104e1 0xc03640058056)) (q (w 0xec428682608017 0x3e08d8108801b 0xf2a008c0050005 0x16a008c0110002) (w 0x1e40b64013800a 0xf9200ac0d7044e 0x116c0f8801500b2 0x92400280010862))) (q (q (w 0x139200ac31b063e 0x1400a800b009a 0xfe40b38012802b 0x5600a8001063e) (w 0xf9200bc00f0025 0x13403d800b00ca 0x1418d845b0862 0x1174042831f0002)) (q (w 0x6e009831f0002 0x50414b8095009d 0x28c0118368803b 0x8dc0f082d50392) (w 0x7408681f10446 0x1e4040810f0136 0x40407983f90072 0x1340b483e50016)))) (q (q (q (w 0x5f40bd8215027e 0xc6c22d801b0236 0x5c02280470796 0x1124225843108a2) (w 0x5418f840f08a6 0x4c00283230002 0x55c104830e802b 0x8c1de401784de)) (q (w 0x44003851d0146 0xec00c800788b2 0x1124229840f0432 0x1e409f801508ae) (w 0x1ec1f2804d0016 0x56c01c83f90862 0x8dc0e4822301fe 0x59c08d817b002e))) (q (q (w 0x112c1918013000a 0x1bc00340118002 0x8dc0e480110012 0x103c00b82230466) (w 0x115c225844908a6 0x2c03c813f002a 0x10c403d83e5009a 0x40b3803907f2)) (q (w 0x46c191817b02b6 0x202003c0050026 0x3a004c0f70136 0x2541398009030e) (w 0x5ec0838007061a 0x1408d832302ce 0x240bd40078026 0x115c152824508b2))))) (q (q (w 0x4c002811b002a 0x1c22880c90492 0x26026800100f6 0x11541c680eb056d) (w 0x984006819f06f2 0x29422c81d909ee 0x114412480c90012 0x2c1f28079000e)) (q (w 0x14218804d00f6 0x400a84570386 0x1a4272400789ca 0xd2422f8005000e) (w 0x13d402d40018002 0x140004007800a 0x28003000e 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1864070 : (runProg 5 (evenMask 217) (s1864070,get4 s1864070 0) p1864070).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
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
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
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
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h39 h55 h59 h61 h79 h80 h84 h86 h95 h96 h109 h123 h125 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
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
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1864070 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u98 Z2152 98),Z3952,(R (R u1 Z18 1) u2 2)⟩,⟨(R u79 Z545 79),(R (R Z2538 u81 81) u114 114),Z4120,(R u79 Z545 79)⟩,⟨(R u86 (R u82 Z1120 82) 86),Z3071,(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3762,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨Z139,(R (R Z2222 u111 111) u123 123),Z4025,Z139⟩,⟨Z618,(R (R Z2645 u119 119) u123 123),Z4153,Z618⟩,⟨(R u96 Z1217 96),(R u125 (R Z3175 u109 109) 125),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u39 Z1751 39),Z3833,(R u39 Z1751 39),(R u39 Z1751 39)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z2299 u47 47) u61 61),Z4046,(R u79 Z328 79)⟩,⟨Z716,Z2755,Z716,Z716⟩,⟨Z1404,Z3439,Z1404,Z1404⟩,⟨(R u39 Z1854 39),Z3895,(R u39 Z1854 39),(R u39 Z1854 39)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z2456 u47 47) u64 64),Z4081,(R u65 Z443 65)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),Z2912,(R (R u18 (R Z900 u2 2) 18) u22 22),(R (R u18 (R Z900 u2 2) 18) u22 22)⟩,⟨Z1519,Z3688,Z1519,Z1519⟩,⟨Z2051,Z3922,Z2051,Z2051⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u98 Z2160 98),Z3960,(R u65 Z32 65)⟩,⟨(R u79 Z555 79),(R u34 (R u18 Z2561 18) 34),(R Z4127 u109 109),(R u79 Z555 79)⟩,⟨Z1161,(R (R Z3094 u59 59) u64 64),Z1161,Z1161⟩,⟨(R u98 (R u65 Z1692 65) 98),Z3784,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z2233,Z4030,(R (R Z191 u66 66) u84 84)⟩,⟨(R u79 Z646 79),Z2655,Z4160,(R u79 Z646 79)⟩,⟨Z1256,(R (R Z3200 u61 61) u64 64),Z1256,Z1256⟩,⟨(R Z1794 u103 103),Z3860,(R Z1794 u103 103),(R Z1794 u103 103)⟩⟩,⟨⟨(R u79 Z343 79),Z2332,Z4051,(R u79 Z343 79)⟩,⟨(R Z721 u80 80),(R u86 Z2794 86),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1444 u84 84) u90 90),Z3553,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z1905,Z3901,Z1905,Z1905⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z2460 u47 47) u64 64),Z4086,(R u65 Z450 65)⟩,⟨Z963,Z2948,Z963,Z963⟩,⟨(R u96 (R u86 Z1540 86) 96),Z3724,(R u96 (R u86 Z1540 86) 96),(R u96 (R u86 Z1540 86) 96)⟩,⟨Z2057,Z3929,Z2057,Z2057⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z2193 u47 47) u59 59),(R Z3997 u109 109),(R u65 Z117 65)⟩,⟨Z562,(R (R Z2616 u55 55) u59 59),(R Z4131 u109 109),Z562⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z3120 u123 123) u128 128),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u98 Z1730 98),Z3808,(R u98 Z1730 98),(R u98 Z1730 98)⟩⟩,⟨⟨(R u65 Z225 65),Z2255,Z4034,(R u65 Z225 65)⟩,⟨(R Z669 u109 109),Z2678,Z4164,(R Z669 u109 109)⟩,⟨(R u18 Z1299 18),(R Z3229 u128 128),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R u98 Z1828 98),Z3866,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨Z382,Z2339,Z4056,Z382⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R (R Z2883 u55 55) u64 64),(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨Z1481,Z3632,Z1481,Z1481⟩,⟨(R (R (R u39 Z1982 39) u47 47) u55 55),Z3909,(R (R (R u39 Z1982 39) u47 47) u55 55),(R (R (R u39 Z1982 39) u47 47) u55 55)⟩⟩,⟨⟨(R (R Z509 u66 66) u90 90),(R (R (R Z2485 u80 80) u111 111) u128 128),Z4097,(R (R Z509 u66 66) u90 90)⟩,⟨(R u86 Z1052 86),Z2965,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u63 (R u31 Z1568 31) 63),Z3738,(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩,⟨Z2076,Z3936,Z2076,Z2076⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z2217 u111 111) u123 123),Z4020,(R u65 Z127 65)⟩,⟨(R Z612 u80 80),Z2630,Z4137,(R Z612 u80 80)⟩,⟨Z1192,(R u127 (R u125 Z3154 125) 127),Z1192,Z1192⟩,⟨(R u98 Z1736 98),Z3829,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R u86 Z289 86),Z2267,Z4041,(R u86 Z289 86)⟩,⟨Z694,(R (R Z2722 u55 55) u61 61),Z694,Z694⟩,⟨(R (R Z1390 u95 95) u123 123),Z3333,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u98 Z1838 98),Z3876,(R u98 Z1838 98),(R u98 Z1838 98)⟩⟩,⟨⟨(R Z405 u80 80),Z2370,Z4061,(R Z405 u80 80)⟩,⟨Z792,(R (R Z2907 u119 119) u128 128),Z792,Z792⟩,⟨(R Z1494 u95 95),Z3682,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u39 Z2019 39),Z3915,(R u39 Z2019 39),(R u39 Z2019 39)⟩⟩,⟨⟨Z522,Z2511,(R Z4114 u109 109),Z522⟩,⟨(R u86 (R u82 Z1113 82) 86),Z2971,(R u86 (R u82 Z1113 82) 86),(R u86 (R u82 Z1113 82) 86)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z3758,(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128)⟩,⟨(R Z2115 u109 109),Z3945,(R Z2115 u109 109),(R Z2115 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z2154 98),Z3955,(R u65 Z24 65)⟩,⟨(R u79 Z550 79),(R (R Z2539 u81 81) u114 114),Z4122,(R u79 Z550 79)⟩,⟨Z1129,Z3086,Z1129,Z1129⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3763,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨Z146,Z2223,Z4026,Z146⟩,⟨Z627,(R (R Z2646 u119 119) u123 123),Z4154,Z627⟩,⟨(R u96 (R u86 Z1222 86) 96),Z3177,(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨(R u39 Z1763 39),Z3837,(R u39 Z1763 39),(R u39 Z1763 39)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z2300 u47 47) u61 61),Z4047,(R u79 Z331 79)⟩,⟨(R Z718 u80 80),Z2756,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u96 Z1426 96),Z3458,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u39 Z1866 39),Z3896,(R u39 Z1866 39),(R u39 Z1866 39)⟩⟩,⟨⟨(R u65 Z446 65),(R Z2457 u47 47),Z4082,(R u65 Z446 65)⟩,⟨Z917,(R (R Z2933 u59 59) u61 61),Z917,Z917⟩,⟨(R u96 (R u86 Z1528 86) 96),Z3716,(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨Z2052,Z3923,Z2052,Z2052⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R u98 Z2161 98),Z3981,(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u79 Z556 79),Z2594,(R Z4128 u109 109),(R u79 Z556 79)⟩,⟨Z1167,(R (R Z3096 u59 59) u64 64),Z1167,Z1167⟩,⟨(R u98 (R u65 Z1694 65) 98),Z3791,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩⟩,⟨⟨(R u1 Z195 1),Z2242,Z4031,(R u1 Z195 1)⟩,⟨(R u79 Z647 79),Z2656,Z4161,(R u79 Z647 79)⟩,⟨Z1277,(R (R Z3201 u61 61) u64 64),Z1277,Z1277⟩,⟨(R Z1795 u103 103),Z3861,(R Z1795 u103 103),(R Z1795 u103 103)⟩⟩,⟨⟨(R Z349 u103 103),Z2333,Z4052,(R Z349 u103 103)⟩,⟨(R Z723 u80 80),Z2859,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1447,Z3611,Z1447,Z1447⟩,⟨(R u98 Z1942 98),Z3902,(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩,⟨⟨(R u65 Z452 65),(R Z2461 u64 64),Z4092,(R u65 Z452 65)⟩,⟨(R (R Z964 u81 81) u84 84),(R u125 Z2956 125),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u96 (R u86 Z1541 86) 96),Z3733,(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨(R Z2060 u103 103),(R Z3930 u109 109),(R Z2060 u103 103),(R Z2060 u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z2195 u47 47) u59 59),Z4011,(R u65 Z118 65)⟩,⟨Z588,(R (R Z2619 u55 55) u59 59),(R Z4132 u109 109),Z588⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z3122 u123 123) u128 128),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u98 Z1731 98),Z3826,(R u98 Z1731 98),(R u98 Z1731 98)⟩⟩,⟨⟨(R u65 Z231 65),Z2261,Z4037,(R u65 Z231 65)⟩,⟨Z674,(R (R Z2697 u84 84) u114 114),Z4167,Z674⟩,⟨(R u31 Z1342 31),Z3317,(R u31 Z1342 31),(R u31 Z1342 31)⟩,⟨(R u98 Z1829 98),Z3873,(R u98 Z1829 98),(R u98 Z1829 98)⟩⟩,⟨⟨Z385,Z2345,Z4057,Z385⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R (R Z2884 u55 55) u64 64),(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨(R u125 Z1482 125),Z3639,(R u125 Z1482 125),(R u125 Z1482 125)⟩,⟨(R (R (R u39 Z1983 39) u47 47) u55 55),Z3910,(R (R (R u39 Z1983 39) u47 47) u55 55),(R (R (R u39 Z1983 39) u47 47) u55 55)⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R (R (R Z2486 u80 80) u111 111) u128 128),Z4098,(R (R Z510 u66 66) u90 90)⟩,⟨(R u86 Z1053 86),Z2966,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u63 (R u31 Z1571 31) 63),Z3739,(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,⟨Z2077,Z3938,Z2077,Z2077⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z2218 u111 111),Z4021,(R u65 Z128 65)⟩,⟨(R Z613 u80 80),Z2636,Z4138,(R Z613 u80 80)⟩,⟨(R u96 (R u86 Z1210 86) 96),(R u127 (R u125 Z3161 125) 127),(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨(R u98 Z1739 98),Z3830,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨Z300,Z2273,Z4042,Z300⟩,⟨Z695,(R u125 Z2731 125),Z695,Z695⟩,⟨(R (R Z1392 u95 95) u123 123),Z3335,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u98 Z1839 98),Z3877,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨Z406,Z2371,Z4062,Z406⟩,⟨Z795,(R (R Z2909 u119 119) u128 128),Z795,Z795⟩,⟨Z1500,Z3683,Z1500,Z1500⟩,⟨(R u39 Z2020 39),Z3916,(R u39 Z2020 39),(R u39 Z2020 39)⟩⟩,⟨⟨(R u79 Z539 79),Z2512,Z4115,(R u79 Z539 79)⟩,⟨(R u86 (R u82 Z1114 82) 86),Z2977,(R u86 (R u82 Z1114 82) 86),(R u86 (R u82 Z1114 82) 86)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),Z3759,(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128)⟩,⟨Z2117,Z3948,Z2117,Z2117⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z2157 98),Z3957,(R u65 Z25 65)⟩,⟨(R u79 Z551 79),(R u34 (R u18 Z2551 18) 34),(R Z4124 u109 109),(R u79 Z551 79)⟩,⟨(R u31 Z1146 31),(R (R Z3092 u59 59) u64 64),(R u31 Z1146 31),(R u31 Z1146 31)⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3765,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨Z159,Z2229,Z4028,Z159⟩,⟨Z628,Z2647,Z4155,Z628⟩,⟨(R u96 (R u86 Z1223 86) 96),(R (R Z3198 u61 61) u64 64),(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨(R u39 Z1764 39),Z3858,(R u39 Z1764 39),(R u39 Z1764 39)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z2302 u47 47) u61 61),Z4048,(R u79 Z334 79)⟩,⟨(R Z719 u80 80),Z2761,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u96 Z1427 96),Z3488,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u39 Z1867 39),Z3898,(R u39 Z1867 39),(R u39 Z1867 39)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z2458 u47 47) u64 64),(R Z4083 u109 109),(R u65 Z447 65)⟩,⟨Z960,(R (R Z2934 u59 59) u61 61),Z960,Z960⟩,⟨(R u96 Z1529 96),Z3718,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨Z2054,Z3924,Z2054,Z2054⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u98 Z2163 98),Z3983,(R u1 Z99 1)⟩,⟨(R u79 Z557 79),Z2604,(R Z4129 u109 109),(R u79 Z557 79)⟩,⟨(R Z1176 u95 95),Z3117,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z3801,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩⟩,⟨⟨(R u1 Z207 1),Z2250,Z4032,(R u1 Z207 1)⟩,⟨(R u79 Z656 79),Z2664,Z4162,(R u79 Z656 79)⟩,⟨(R (R Z1285 u81 81) u90 90),(R u125 Z3213 125),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u98 Z1826 98),Z3862,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨Z353,Z2336,Z4054,Z353⟩,⟨(R u79 Z761 79),(R (R Z2880 u55 55) u64 64),(R u79 Z761 79),(R u79 Z761 79)⟩,⟨(R u31 Z1448 31),Z3613,(R u31 Z1448 31),(R u31 Z1448 31)⟩,⟨(R u98 Z1948 98),Z3905,(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩,⟨⟨Z460,(R (R Z2482 u111 111) u128 128),Z4094,Z460⟩,⟨(R (R Z966 u81 81) u84 84),(R u125 Z2957 125),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u96 Z1542 96),Z3735,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨Z2065,Z3931,Z2065,Z2065⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z2196 u47 47) u59 59),Z4017,(R u65 Z125 65)⟩,⟨Z590,(R (R Z2620 u55 55) u59 59),Z4135,Z590⟩,⟨Z1182,(R u127 (R u125 Z3151 125) 127),Z1182,Z1182⟩,⟨(R u98 Z1732 98),Z3827,(R u98 Z1732 98),(R u98 Z1732 98)⟩⟩,⟨⟨(R u65 Z232 65),Z2262,Z4039,(R u65 Z232 65)⟩,⟨Z679,(R (R Z2699 u84 84) u114 114),Z679,Z679⟩,⟨Z1375,Z3327,Z1375,Z1375⟩,⟨(R u98 Z1836 98),Z3874,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨(R Z400 u80 80),Z2367,Z4059,(R Z400 u80 80)⟩,⟨Z788,Z2904,Z788,Z788⟩,⟨(R u125 Z1483 125),Z3641,(R u125 Z1483 125),(R u125 Z1483 125)⟩,⟨(R (R (R u39 Z1984 39) u47 47) u55 55),Z3912,(R (R (R u39 Z1984 39) u47 47) u55 55),(R (R (R u39 Z1984 39) u47 47) u55 55)⟩⟩,⟨⟨Z512,Z2488,Z4100,Z512⟩,⟨(R u86 (R u82 Z1103 82) 86),Z2968,(R u86 (R u82 Z1103 82) 86),(R u86 (R u82 Z1103 82) 86)⟩,⟨(R (R u31 (R Z1574 u15 15) 31) u32 32),Z3741,(R (R u31 (R Z1574 u15 15) 31) u32 32),(R (R u31 (R Z1574 u15 15) 31) u32 32)⟩,⟨Z2106,Z3943,Z2106,Z2106⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z2219 u111 111) u123 123),Z4023,(R u65 Z129 65)⟩,⟨(R Z616 u80 80),(R (R Z2641 u119 119) u123 123),Z4139,(R Z616 u80 80)⟩,⟨(R u86 Z1212 86),(R u127 (R u125 Z3163 125) 127),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R (R u98 (R Z1745 u66 66) 98) u114 114),Z3831,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R u98 (R Z1745 u66 66) 98) u114 114)⟩⟩,⟨⟨(R u39 Z304 39),Z2275,Z4044,(R u39 Z304 39)⟩,⟨Z703,(R Z2749 u119 119),Z703,Z703⟩,⟨(R (R Z1393 u95 95) u123 123),Z3341,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u98 Z1840 98),Z3879,(R u98 Z1840 98),(R u98 Z1840 98)⟩⟩,⟨⟨(R u65 Z434 65),(R Z2380 u109 109),Z4063,(R u65 Z434 65)⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2910 u119 119) u128 128),(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1507,Z3684,Z1507,Z1507⟩,⟨(R u39 Z2021 39),Z3917,(R u39 Z2021 39),(R u39 Z2021 39)⟩⟩,⟨⟨(R u79 Z543 79),Z2513,Z4118,(R u79 Z543 79)⟩,⟨(R u86 (R u82 Z1115 82) 86),Z2978,(R u86 (R u82 Z1115 82) 86),(R u86 (R u82 Z1115 82) 86)⟩,⟨(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z3760,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128)⟩,⟨(R u98 Z2145 98),Z3950,(R u98 Z2145 98),(R u98 Z2145 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u98 Z2158 98),Z3959,(R u65 Z28 65)⟩,⟨Z554,(R u34 (R u18 Z2560 18) 34),(R Z4125 u109 109),Z554⟩,⟨Z1158,(R (R Z3093 u59 59) u64 64),Z1158,Z1158⟩,⟨(R u98 (R u65 Z1689 65) 98),Z3774,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z2230,Z4029,(R (R Z190 u66 66) u84 84)⟩,⟨(R u79 Z645 79),Z2652,Z4157,(R u79 Z645 79)⟩,⟨(R u96 Z1228 96),(R (R Z3199 u61 61) u64 64),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z1792,Z3859,Z1792,Z1792⟩⟩,⟨⟨(R u79 Z340 79),Z2329,Z4049,(R u79 Z340 79)⟩,⟨(R Z720 u80 80),Z2767,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u96 Z1439 96),Z3496,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R (R Z1900 u103 103) u109 109),Z3900,(R (R Z1900 u103 103) u109 109),(R (R Z1900 u103 103) u109 109)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z2459 u47 47) u64 64),(R Z4084 u109 109),(R u65 Z449 65)⟩,⟨Z961,(R (R Z2935 u59 59) u61 61),Z961,Z961⟩,⟨(R u96 Z1530 96),Z3719,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2055,Z3927,Z2055,Z2055⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z2191 u47 47) u59 59),Z3985,(R u65 Z115 65)⟩,⟨Z558,(R (R Z2615 u55 55) u59 59),(R Z4130 u109 109),Z558⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z3118 u123 123) u128 128),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3803,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨(R u65 Z221 65),Z2254,Z4033,(R u65 Z221 65)⟩,⟨(R u79 Z658 79),Z2665,Z4163,(R u79 Z658 79)⟩,⟨(R (R Z1286 u81 81) u90 90),Z3222,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u98 Z1827 98),Z3863,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨Z377,Z2337,(R Z4055 u109 109),Z377⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R (R Z2881 u55 55) u64 64),(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨(R u31 Z1449 31),Z3620,(R u31 Z1449 31),(R u31 Z1449 31)⟩,⟨(R (R (R u39 Z1979 39) u47 47) u55 55),(R Z3908 u109 109),(R (R (R u39 Z1979 39) u47 47) u55 55),(R (R (R u39 Z1979 39) u47 47) u55 55)⟩⟩,⟨⟨Z472,(R (R (R Z2484 u80 80) u111 111) u128 128),Z4096,Z472⟩,⟨(R (R Z967 u81 81) u84 84),(R Z2962 u123 123),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u63 (R u31 Z1566 31) 63),Z3737,(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨Z2074,Z3934,Z2074,Z2074⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2200,Z4018,(R u65 Z126 65)⟩,⟨Z607,Z2624,Z4136,Z607⟩,⟨Z1189,(R u127 (R u125 Z3152 125) 127),Z1189,Z1189⟩,⟨(R u98 Z1735 98),Z3828,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R u65 Z237 65),Z2266,(R Z4040 u109 109),(R u65 Z237 65)⟩,⟨Z691,(R (R Z2721 u55 55) u61 61),Z691,Z691⟩,⟨(R (R Z1389 u95 95) u123 123),Z3328,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u98 Z1837 98),Z3875,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩,⟨⟨(R Z403 u80 80),Z2368,Z4060,(R Z403 u80 80)⟩,⟨Z790,(R (R Z2906 u119 119) u128 128),Z790,Z790⟩,⟨(R u125 Z1493 125),Z3680,(R u125 Z1493 125),(R u125 Z1493 125)⟩,⟨Z2011,Z3914,Z2011,Z2011⟩⟩,⟨⟨Z516,Z2499,Z4102,Z516⟩,⟨(R u86 (R u82 Z1107 82) 86),Z2969,(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨(R u96 Z1643 96),Z3756,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2112 u109 109),Z3944,(R Z2112 u109 109),(R Z2112 u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z2221 u111 111) u123 123),(R Z4024 u109 109),(R u65 Z130 65)⟩,⟨(R Z617 u80 80),(R (R Z2642 u119 119) u123 123),Z4140,(R Z617 u80 80)⟩,⟨(R u96 Z1216 96),(R u127 (R u125 Z3165 125) 127),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z1746,Z3832,Z1746,Z1746⟩⟩,⟨⟨(R u39 Z310 39),(R (R Z2297 u47 47) u61 61),Z4045,(R u39 Z310 39)⟩,⟨Z707,Z2753,Z707,Z707⟩,⟨Z1394,Z3399,Z1394,Z1394⟩,⟨Z1852,Z3881,Z1852,Z1852⟩⟩,⟨⟨(R u65 Z437 65),Z2435,Z4064,(R u65 Z437 65)⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z2911 u128 128),(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1510,Z3686,Z1510,Z1510⟩,⟨Z2031,Z3918,Z2031,Z2031⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z2537 u81 81) u114 114),Z4119,(R u79 Z544 79)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R (R Z3016 u90 90) u114 114),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨(R u34 (R u1 Z1663 1) 34),Z3761,(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩,⟨(R u98 Z2148 98),(R Z3951 u109 109),(R u98 Z2148 98),(R u98 Z2148 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1864070 ok1864070)
