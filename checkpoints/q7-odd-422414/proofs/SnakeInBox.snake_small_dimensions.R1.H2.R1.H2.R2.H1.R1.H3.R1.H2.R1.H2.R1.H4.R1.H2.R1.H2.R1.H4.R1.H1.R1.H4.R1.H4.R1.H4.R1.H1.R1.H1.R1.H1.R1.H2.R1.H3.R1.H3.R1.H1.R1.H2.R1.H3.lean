import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s2573448 : Store4 := (node (node (node (node (node (lf 2113554) (lf 16443416787) (lf 3441009) (lf 2113554)) (node (lf 102814874558603) (lf 15101305037) (lf 102814874558603) (lf 102814874558603)) (node (lf 1396146674501828630) (lf 1639378441399271468) (lf 1396146674501828630) (lf 1396146674501828630)) (node (lf 1679561) (lf 3326211) (lf 1679561) (lf 1679561))) (node (node (lf 11476885643) (lf 1777753) (lf 100065759117336) (lf 11476885643)) (node (lf 12953329817) (lf 1827031) (lf 12953329817) (lf 12953329817)) (node (lf 35737953542169) (lf 134706483585203) (lf 35737953542169) (lf 35737953542169)) (node (lf 15638012103) (lf 3359031) (lf 15638012103) (lf 15638012103))) (node (node (lf 10403111059) (lf 136903762043081) (lf 2064508) (lf 10403111059)) (node (lf 1450121) (lf 16242229475) (lf 1450121) (lf 1450121)) (node (lf 103916399583387) (lf 1693419988130267192) (lf 103916399583387) (lf 103916399583387)) (node (lf 15906480331) (lf 3342661) (lf 15906480331) (lf 15906480331))) (node (node (lf 100615582834823) (lf 14832787611) (lf 126458199326806) (lf 100615582834823)) (node (lf 1450033) (lf 16040960171) (lf 1450033) (lf 1450033)) (node (lf 139100906021021) (lf 8389566525) (lf 139100906021021) (lf 139100906021021)) (node (lf 1728595) (lf 3408225) (lf 1728595) (lf 1728595)))) (node (node (node (lf 9799024774) (lf 16443482325) (lf 3539313) (lf 9799024774)) (node (lf 12550627467) (lf 16980353229) (lf 12550627467) (lf 12550627467)) (node (lf 100617327796375) (lf 7315726385) (lf 100617327796375) (lf 100617327796375)) (node (lf 1630279) (lf 3547567) (lf 1630279) (lf 1630279))) (node (node (lf 13758603405) (lf 53332287348761) (lf 126454038577176) (lf 13758603405)) (node (lf 1008911880453062808) (lf 193520556802128) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 136902151184567) (lf 1099011914909499570) (lf 136902151184567) (lf 136902151184567)) (node (lf 15638143177) (lf 3522871) (lf 15638143177) (lf 15638143177))) (node (node (lf 14161240211) (lf 123709622493337) (lf 126456051843126) (lf 14161240211)) (node (lf 1908873) (lf 1071984270166999238) (lf 1908873) (lf 1908873)) (node (lf 103366643761306) (lf 136904835801273) (lf 103366643761306) (lf 103366643761306)) (node (lf 15906611405) (lf 3457359) (lf 15906611405) (lf 15906611405))) (node (node (lf 118209782145159) (lf 14966939803) (lf 138553901154406) (lf 118209782145159)) (node (lf 1466419) (lf 16040878283) (lf 1466419) (lf 1466419)) (node (lf 138551351550108) (lf 139104664527069) (lf 138551351550108) (lf 138551351550108)) (node (lf 14430150867) (lf 3514795) (lf 14430150867) (lf 14430150867)))) (node (node (node (lf 11208417415) (lf 1540279456911376406) (lf 3449251) (lf 11208417415)) (node (lf 103914386186381) (lf 123709890928797) (lf 103914386186381) (lf 103914386186381)) (node (lf 101167352037526) (lf 202317119488048) (lf 101167352037526) (lf 101167352037526)) (node (lf 127007083520135) (lf 3326245) (lf 127007083520135) (lf 127007083520135))) (node (node (lf 114359947853960) (lf 66526963769417) (lf 1490998) (lf 114359947853960)) (node (lf 12282290311) (lf 123709890961617) (lf 12282290311) (lf 12282290311)) (node (lf 12953526425) (lf 136905641320661) (lf 12953526425) (lf 12953526425)) (node (lf 22146547787) (lf 3440961) (lf 22146547787) (lf 22146547787))) (node (node (lf 86321931657363) (lf 136904298930329) (lf 126456320278586) (lf 86321931657363)) (node (lf 12550758539) (lf 1071983720075411622) (lf 12550758539) (lf 12550758539)) (node (lf 35738222026781) (lf 136904768684216) (lf 35738222026781) (lf 35738222026781)) (node (lf 1712209) (lf 3391829) (lf 1712209) (lf 1712209))) (node (node (lf 119307280507029) (lf 120960373571738) (lf 119307280507029) (lf 119307280507029)) (node (lf 133602945163411) (lf 130857723248842) (lf 133602945163411) (lf 133602945163411)) (node (lf 175926223011888) (lf 139104597410012) (lf 175926223011888) (lf 175926223011888)) (node (lf 14430134419) (lf 3309923) (lf 14430134419) (lf 14430134419)))) (node (node (node (lf 10268778631) (lf 999917878962176198) (lf 3391869) (lf 10268778631)) (node (lf 8117414155484147122316) (lf 139103053652125) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 31339772813337) (lf 7718330419) (lf 31339772813337) (lf 31339772813337)) (node (lf 126457260597382) (lf 3440943) (lf 126457260597382) (lf 126457260597382))) (node (node (lf 936845490254872712) (lf 136903762043093) (lf 1835104) (lf 936845490254872712)) (node (lf 1515687) (lf 1013431976446263456) (lf 1515687) (lf 1515687)) (node (lf 1531963) (lf 136355885498580) (lf 1531963) (lf 1531963)) (node (lf 6241755211) (lf 3547567) (lf 6241755211) (lf 6241755211))) (node (node (lf 47832447000599) (lf 9150593986187708924056) (lf 126456722931776) (lf 47832447000599)) (node (lf 7315267629) (lf 16712016103) (lf 7315267629) (lf 7315267629)) (node (lf 68723839311917) (lf 207816020082746) (lf 68723839311917) (lf 68723839311917)) (node (lf 794705) (lf 3490135) (lf 794705) (lf 794705))) (node (node (lf 7969822186296669536392) (lf 68725987057741) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 133053390676114) (lf 130857051963562) (lf 133053390676114) (lf 133053390676114)) (node (lf 106115489988768) (lf 1139544861982818492) (lf 106115489988768) (lf 106115489988768)) (node (lf 6241820755) (lf 3506535) (lf 6241820755) (lf 6241820755))))) (node (node (node (node (lf 1138823) (lf 14832836821) (lf 3457393) (lf 1138823)) (node (lf 10537361547) (lf 16980386013) (lf 10537361547) (lf 10537361547)) (node (lf 1396146674501730326) (lf 16980484301) (lf 1396146674501730326) (lf 1396146674501730326)) (node (lf 1745097) (lf 3350935) (lf 1745097) (lf 1745097))) (node (node (lf 13624369291) (lf 53332287348821) (lf 105563317338136) (lf 13624369291)) (node (lf 15100813465) (lf 1843297) (lf 15100813465) (lf 15100813465)) (node (lf 66524816023577) (lf 134156727894226) (lf 66524816023577) (lf 66524816023577)) (node (lf 13490512009) (lf 3424567) (lf 13490512009) (lf 13490512009))) (node (node (lf 12013723795) (lf 119311441666201) (lf 105565330604086) (lf 12013723795)) (node (lf 1908913) (lf 1612345848116297766) (lf 1908913) (lf 1908913)) (node (lf 102816351084699) (lf 1693419988130136120) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832771277) (lf 3162443) (lf 14832771277) (lf 14832771277))) (node (node (lf 118207768879239) (lf 14832722075) (lf 136353804124246) (lf 118207768879239)) (node (lf 4362477613) (lf 15906660555) (lf 4362477613) (lf 4362477613)) (node (lf 139101174472861) (lf 8389501021) (lf 139101174472861) (lf 139101174472861)) (node (lf 47834460741651) (lf 3440993) (lf 47834460741651) (lf 47834460741651)))) (node (node (node (lf 10134560903) (lf 16443416725) (lf 3252619) (lf 10134560903)) (node (lf 837755303000948874) (lf 14832738461) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 828762948696850582) (lf 202317388120144) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 5839069255) (lf 3522845) (lf 5839069255) (lf 5839069255))) (node (node (lf 112160656171146) (lf 66526426882073) (lf 136349643374616) (lf 112160656171146)) (node (lf 19596214316) (lf 193520556769360) (lf 19596214316) (lf 19596214316)) (node (lf 12416639129) (lf 133605831098546) (lf 12416639129) (lf 12416639129)) (node (lf 14564270217) (lf 3522875) (lf 14564270217) (lf 14564270217))) (node (node (lf 14161436819) (lf 136903762026649) (lf 136351656640566) (lf 14161436819)) (node (lf 1044936280432230536) (lf 1071984270166999206) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 846779546229620890) (lf 136905574121688) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14832738445) (lf 3490127) (lf 14832738445) (lf 14832738445))) (node (node (lf 819738705199775878) (lf 122060556353738) (lf 138554706460786) (lf 819738705199775878)) (node (lf 30240126951443) (lf 16040878251) (lf 30240126951443) (lf 30240126951443)) (node (lf 1581121) (lf 139104664527037) (lf 1581121) (lf 1581121)) (node (lf 133605092925651) (lf 3539297) (lf 133605092925651) (lf 133605092925651)))) (node (node (node (lf 13355901063) (lf 122610110882003) (lf 3506553) (lf 13355901063)) (node (lf 121508719763613) (lf 139103322218701) (lf 121508719763613) (lf 121508719763613)) (node (lf 100617260679318) (lf 1990771) (lf 100617260679318) (lf 100617260679318)) (node (lf 127008023044231) (lf 3162411) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 114361021595784) (lf 53332287234073) (lf 1523770) (lf 114361021595784)) (node (lf 15503646887) (lf 1013431976714764496) (lf 15503646887) (lf 15503646887)) (node (lf 16711688377) (lf 139104664576213) (lf 16711688377) (lf 16711688377)) (node (lf 1679563) (lf 3473729) (lf 1679563) (lf 1679563))) (node (node (lf 116558434312338) (lf 136903761928345) (lf 133053390143546) (lf 116558434312338)) (node (lf 12483649674) (lf 1908841) (lf 12483649674) (lf 12483649674)) (node (lf 68723839311931) (lf 1024115) (lf 68723839311931) (lf 68723839311931)) (node (lf 6510223437) (lf 3359063) (lf 6510223437) (lf 6510223437))) (node (node (lf 88520954929289) (lf 122059885199514) (lf 88520954929289) (lf 88520954929289)) (node (lf 133603213598867) (lf 130857723248810) (lf 133603213598867) (lf 133603213598867)) (node (lf 175926222979120) (lf 139104597409980) (lf 175926222979120) (lf 175926222979120)) (node (lf 133605092909203) (lf 3342691) (lf 133605092909203) (lf 133605092909203)))) (node (node (node (lf 13490004103) (lf 999917878962176150) (lf 3416479) (lf 13490004103)) (node (lf 10805813401) (lf 9298167940976408625308) (lf 10805813401) (lf 10805813401)) (node (lf 35737953558553) (lf 7718199347) (lf 35737953558553) (lf 35737953558553)) (node (lf 1646665) (lf 3506479) (lf 1646665) (lf 1646665))) (node (node (lf 5570224147) (lf 119311441764505) (lf 1884262) (lf 5570224147)) (node (lf 1368201) (lf 1859683) (lf 1368201) (lf 1368201)) (node (lf 11584825526706189451290) (lf 138554908754132) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 7315628109) (lf 3178821) (lf 7315628109) (lf 7315628109))) (node (node (lf 47832446984211) (lf 14967087315) (lf 136352327729216) (lf 47832446984211)) (node (lf 3288686631) (lf 16712016073) (lf 3288686631) (lf 3288686631)) (node (lf 68723839311901) (lf 2072701) (lf 68723839311901) (lf 68723839311901)) (node (lf 15101206733) (lf 3539287) (lf 15101206733) (lf 15101206733))) (node (node (lf 7969822190145161576584) (lf 53332555702301) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 93091568025198314593337364) (lf 1941613) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 106115221553312) (lf 1958111) (lf 106115221553312) (lf 106115221553312)) (node (lf 102762974726248130400632852) (lf 3539303) (lf 102762974726248130400632852) (lf 102762974726248130400632852))))) (node (node (node (node (lf 1204359) (lf 16443449557) (lf 3482023) (lf 1204359)) (node (lf 12550643867) (lf 16980353237) (lf 12550643867) (lf 12550643867)) (node (lf 1396146124410372118) (lf 16913375436) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 1745101) (lf 3482023) (lf 1745101) (lf 1745101))) (node (node (lf 13624500363) (lf 53332287348809) (lf 117657945423896) (lf 13624500363)) (node (lf 123708011454617) (lf 1585320401323098192) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953526455) (lf 134156727894194) (lf 12953526455) (lf 12953526455)) (node (lf 14564335817) (lf 3473719) (lf 14564335817) (lf 14564335817))) (node (node (lf 14161207443) (lf 136903762043033) (lf 117659958689846) (lf 14161207443)) (node (lf 1515657) (lf 1612345848116068390) (lf 1515657) (lf 1515657)) (node (lf 103366643826858) (lf 1693419987324829752) (lf 103366643826858) (lf 103366643826858)) (node (lf 15906513101) (lf 3342667) (lf 15906513101) (lf 15906513101))) (node (node (lf 118209782161559) (lf 14967005387) (lf 126458870415456) (lf 118209782161559)) (node (lf 532529) (lf 15906660523) (lf 532529) (lf 532529)) (node (lf 105565801365660) (lf 8389500989) (lf 105565801365660) (lf 105565801365660)) (node (lf 1522279351851835410) (lf 3473761) (lf 1522279351851835410) (lf 1522279351851835410)))) (node (node (node (lf 11208302727) (lf 1540279456911474758) (lf 3375481) (lf 11208302727)) (node (lf 10478164998020038606868) (lf 16980353181) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 101167352135846) (lf 202317388120112) (lf 101167352135846) (lf 101167352135846)) (node (lf 6912925767) (lf 3178789) (lf 6912925767) (lf 6912925767))) (node (node (lf 11879587981) (lf 66526963769429) (lf 1277980) (lf 11879587981)) (node (lf 1368103) (lf 123710025179345) (lf 1368103) (lf 1368103)) (node (lf 16711622839) (lf 2007157) (lf 16711622839) (lf 16711622839)) (node (lf 8560262142083443769480) (lf 3350935) (lf 8560262142083443769480) (lf 8560262142083443769480))) (node (node (lf 29139004497941) (lf 136904298930377) (lf 138550679928886) (lf 29139004497941)) (node (lf 1400875) (lf 8781695141208057757862) (lf 1400875) (lf 1400875)) (node (lf 102816283967642) (lf 136905574121656) (lf 102816283967642) (lf 102816283967642)) (node (lf 15906480269) (lf 3293523) (lf 15906480269) (lf 15906480269))) (node (node (lf 963853893275631750) (lf 122060556353690) (lf 138555109113976) (lf 963853893275631750)) (node (lf 102816619585683) (lf 16040681643) (lf 102816619585683) (lf 102816619585683)) (node (lf 1441187618913452080) (lf 139104664395965) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 16309199059) (lf 3162467) (lf 16309199059) (lf 16309199059)))) (node (node (node (lf 13356032135) (lf 119311441748119) (lf 3187075) (lf 13356032135)) (node (lf 8117288054694580748428) (lf 123709890863261) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1515577) (lf 7852679251) (lf 1515577) (lf 1515577)) (node (lf 126458200129735) (lf 3244331) (lf 126458200129735) (lf 126458200129735))) (node (node (lf 114361021759628) (lf 66526963769369) (lf 1572928) (lf 114361021759628)) (node (lf 127005875298439) (lf 1013431976714764448) (lf 127005875298439) (lf 127005875298439)) (node (lf 136902151184537) (lf 139104933028053) (lf 136902151184537) (lf 136902151184537)) (node (lf 13758980235) (lf 3506497) (lf 13758980235) (lf 13758980235))) (node (node (lf 116558702747794) (lf 8265118743802991411352) (lf 138550948364346) (lf 116558702747794)) (node (lf 4094009387) (lf 8121032807) (lf 4094009387) (lf 4094009387)) (node (lf 68723839311925) (lf 1024059) (lf 68723839311925) (lf 68723839311925)) (node (lf 663629) (lf 3424599) (lf 663629) (lf 663629))) (node (node (lf 119307817394327) (lf 1810525) (lf 119307817394327) (lf 119307817394327)) (node (lf 102266796662930) (lf 130857723052202) (lf 102266796662930) (lf 102266796662930)) (node (lf 106115490054320) (lf 139104597278908) (lf 106115490054320) (lf 106115490054320)) (node (lf 16309182611) (lf 3359079) (lf 16309182611) (lf 16309182611)))) (node (node (node (lf 1253513) (lf 999917878962077846) (lf 3383707) (lf 1253513)) (node (lf 15100813469) (lf 1843423) (lf 15100813469) (lf 15100813469)) (node (lf 66524816023607) (lf 134706483716307) (lf 66524816023607) (lf 66524816023607)) (node (lf 14027399367) (lf 3522863) (lf 14027399367) (lf 14027399367))) (node (node (lf 5570256915) (lf 123709622509769) (lf 1982578) (lf 5570256915)) (node (lf 1908903) (lf 23757471843) (lf 1908903) (lf 1908903)) (node (lf 103916399648939) (lf 138555110105300) (lf 103916399648939) (lf 103916399648939)) (node (lf 14027432139) (lf 3227973) (lf 14027432139) (lf 14027432139))) (node (node (lf 100615582834835) (lf 14967087259) (lf 138551351017536) (lf 100615582834835)) (node (lf 401447) (lf 16040960227) (lf 401447) (lf 401447)) (node (lf 106115557187741) (lf 8389566573) (lf 106115557187741) (lf 106115557187741)) (node (lf 15101206729) (lf 3318163) (lf 15101206729) (lf 15101206729))) (node (node (lf 1269787) (lf 68725987057693) (lf 1269787) (lf 1269787)) (node (lf 1499191) (lf 8389501005) (lf 1499191) (lf 1499191)) (node (lf 696397) (lf 1949918) (lf 696397) (lf 696397)) (node (lf 14564368595) (lf 3244397) (lf 14564368595) (lf 14564368595))))) (node (node (node (node (lf 1204363) (lf 14564368533) (lf 3506545) (lf 1204363)) (node (lf 12550627475) (lf 14832803997) (lf 12550627475) (lf 12550627475)) (node (lf 101717107957911) (lf 1958119) (lf 101717107957911) (lf 101717107957911)) (node (lf 14228750536) (lf 3514795) (lf 14228750536) (lf 14228750536))) (node (node (lf 112710479093899) (lf 66526963769431) (lf 123155503644696) (lf 112710479093899)) (node (lf 15101075617) (lf 193520556802136) (lf 15101075617) (lf 15101075617)) (node (lf 106115288719513) (lf 134156727763122) (lf 106115288719513) (lf 106115288719513)) (node (lf 15638077641) (lf 3506487) (lf 15638077641) (lf 15638077641))) (node (node (lf 12013756563) (lf 136904298930389) (lf 123157516910646) (lf 12013756563)) (node (lf 1908921) (lf 1612345298024710182) (lf 1908921) (lf 1908921)) (node (lf 103366643826842) (lf 136905641107641) (lf 103366643826842) (lf 103366643826842)) (node (lf 14027432077) (lf 3359055) (lf 14027432077) (lf 14027432077))) (node (node (lf 118209782145171) (lf 14967005339) (lf 136354475212896) (lf 118209782145171)) (node (lf 1581233) (lf 15906463915) (lf 1581233) (lf 1581233)) (node (lf 138551150198940) (lf 14020088509751603462204) (lf 138551150198940) (lf 138551150198940)) (node (lf 1522279351986053138) (lf 3490145) (lf 1522279351986053138) (lf 1522279351986053138)))) (node (node (node (lf 13355786375) (lf 1540279456911474710) (lf 3424633) (lf 13355786375)) (node (lf 121506840682651) (lf 139103322218709) (lf 121506840682651) (lf 121506840682651)) (node (lf 101167352135830) (lf 202317387923504) (lf 101167352135830) (lf 101167352135830)) (node (lf 118210990497927) (lf 3227941) (lf 118210990497927) (lf 118210990497927))) (node (node (lf 96767761809544) (lf 53332287332377) (lf 138548935098396) (lf 96767761809544)) (node (lf 6912663591) (lf 123710025179297) (lf 6912663591) (lf 6912663591)) (node (lf 136901614297241) (lf 139104933028083) (lf 136901614297241) (lf 136901614297241)) (node (lf 1663051) (lf 3375425) (lf 1663051) (lf 1663051))) (node (node (lf 46731190542357) (lf 123709622395033) (lf 105565599039546) (lf 46731190542357)) (node (lf 163831125213227) (lf 1071984270166769830) (lf 163831125213227) (lf 163831125213227)) (node (lf 1548349) (lf 136905573990584) (lf 1548349) (lf 1548349)) (node (lf 183623811153990) (lf 3342675) (lf 183623811153990) (lf 183623811153990))) (node (node (lf 963870386017198226) (lf 122060556288154) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 133603213631667) (lf 15235375275) (lf 133603213631667) (lf 133603213631667)) (node (lf 175926223011896) (lf 139104127525053) (lf 175926223011896) (lf 175926223011896)) (node (lf 16309215443) (lf 3228003) (lf 16309215443) (lf 16309215443)))) (node (node (node (lf 891803995751907463) (lf 122610110881943) (lf 3244411) (lf 891803995751907463)) (node (lf 8117414157133615939732) (lf 139103322218653) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35737953558581) (lf 7852679219) (lf 35737953558581) (lf 35737953558581)) (node (lf 117661167575174) (lf 3359023) (lf 117661167575174) (lf 117661167575174))) (node (node (lf 114361021759624) (lf 123709622509781) (lf 1753174) (lf 114361021759624)) (node (lf 1450151) (lf 1013431976714698912) (lf 1450151) (lf 1450151)) (node (lf 16711622809) (lf 138555110105330) (lf 16711622809) (lf 16711622809)) (node (lf 1663115) (lf 3522881) (lf 1663115) (lf 1663115))) (node (node (lf 1237015) (lf 9150562459341049888920) (lf 123158187999296) (lf 1237015)) (node (lf 7315234859) (lf 7047274569) (lf 7315234859) (lf 7315234859)) (node (lf 35738221912093) (lf 942139) (lf 35738221912093) (lf 35738221912093)) (node (lf 6510223433) (lf 3473751) (lf 6510223433) (lf 6510223433))) (node (node (lf 6789122479188201341064) (lf 68725987057749) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 133053122240658) (lf 129757540335786) (lf 133053122240658) (lf 133053122240658)) (node (lf 106115490054304) (lf 139104060407996) (lf 106115490054304) (lf 106115490054304)) (node (lf 1089988771796639890) (lf 3457383) (lf 1089988771796639890) (lf 1089988771796639890)))) (node (node (node (lf 11476770955) (lf 999917328870719638) (lf 1245208) (lf 11476770955)) (node (lf 123708011454621) (lf 15101321431) (lf 123708011454621) (lf 123708011454621)) (node (lf 66524279136281) (lf 134706483716275) (lf 66524279136281) (lf 66524279136281)) (node (lf 14564270279) (lf 3424565) (lf 14564270279) (lf 14564270279))) (node (node (lf 12013707411) (lf 136904298930391) (lf 2031736) (lf 12013707411)) (node (lf 1515697) (lf 16309346531) (lf 1515697) (lf 1515697)) (node (lf 103916399648923) (lf 1693419988130267224) (lf 103916399648923) (lf 103916399648923)) (node (lf 14832738507) (lf 3293509) (lf 14832738507) (lf 14832738507))) (node (node (lf 118207768879251) (lf 14832787659) (lf 123159664394326) (lf 118207768879251)) (node (lf 166029477363750) (lf 16040960203) (lf 166029477363750) (lf 166029477363750)) (node (lf 139101174472891) (lf 8389566557) (lf 139101174472891) (lf 139101174472891)) (node (lf 123159329734856) (lf 3375457) (lf 123159329734856) (lf 123159329734856))) (node (node (lf 10537361555) (lf 15101305045) (lf 10537361555) (lf 10537361555)) (node (lf 1396146674501828646) (lf 8389500973) (lf 1396146674501828646) (lf 1396146674501828646)) (node (lf 178126521466952) (lf 3227907) (lf 178126521466952) (lf 178126521466952)) (node (lf 14832804051) (lf 3375473) (lf 14832804051) (lf 14832804051))))))
set_option maxRecDepth 65536 in
private def p2573448 : Prog := (q (q (q (q (q (q (q (q (q (w 0x73a237c1ef0431 0x6940c3447183b2 0xfd620e83f488e7 0x10441cc4475875e) (w 0x11e620e83ae88ef 0x103a1dbc389076d 0x11f61d8847b8822 0x100620784110801)) (q (w 0x61a23fc2bf0591 0x10741cb44818486 0x103c20883e28907 0xd0c242c2ab081f) (w 0x122616a833e890f 0x1032245c41d0819 0xe141fb448d87ea 0xe5e23c839687ef))) (q (q (w 0x11ca23cc48b0741 0x10741ff41bd837a 0xef420583fc8917 0x5ca180c17f0602) (w 0x18c10e43bd81ca 0x123e079800887fb 0x872248c11d01fd 0x6f2249c19d034a)) (q (w 0x9b415a82b703fa 0xc9a24ac29d04de 0xfa41f34497865e 0xaa424dc3b50933) (w 0xf2620283c8893b 0xf021e5c3e90795 0x10161c8817f0706 0xa3e149828f030d)))) (q (q (q (w 0xe8211dc23b0901 0x11f41a14293883a 0x40c14983ae8743 0xe1e1c383a68903) (w 0xf4a1eac41107a9 0x127e20683d3883a 0x61a1cec3890739 0xf4c1ef44a18512)) (q (w 0x106620d84188947 0xe42252c3bb02fd 0xd3a1c1c0ab0706 0xa7c1be4391865e) (w 0x12a60448148894f 0x512255c15f028d 0x5c2256c1470042 0x10741e344af8936))) (q (q (w 0x12c61108210883b 0x10ca1d1c4770745 0xd4c1aa843d01de 0x54421744778882) (w 0x3b4087415382a6 0xe14201442f80ba 0x12d60e283048967 0x11e608184790689)) (q (w 0x12de08d811d0855 0xb1a1c4c3890755 0x122c1e343ab815e 0x100c1c283b2878f) (w 0xcb40a78374870b 0x122e08e84348807 0x9ac250c2850941 0x21c0f882728973))))) (q (q (q (q (w 0x12f610283388977 0xdd225fc2610291 0x9b2260c275065a 0x8040fb44c3810e) (w 0x53c17d8376898b 0x132605780fe898f 0xf0a265c20906ed 0x57c1ba43c3882a)) (q (w 0x133e08f845a899b 0x61a268c1ef04e5 0x80c0c344d38502 0x8dc11e818689ab) (w 0xe8e1d180de89af 0xb0a26cc24d030d 0x9fc269448d891a 0x136e169835084ff))) (q (q (w 0xd2e1a580c7069d 0x43a26ec1b704e5 0x138608984df8172 0x5da271c36d0679) (w 0x44a0bcc179017e 0x3bc0a644e581de 0x101620280aa89cf 0x13a615b81a50569)) (q (w 0xa9a275c19f032d 0xfa420344af895e 0x13be0f7821a89db 0x13c614481b304dd) (w 0xc8a1fec23b07f9 0x13ce0f6826d0412 0xdd227ac229054d 0x67c10d44f78506)))) (q (q (q (w 0x72c01944f9843e 0x6fc13644fb8386 0x4fc04544fd84e6 0x3bc195408b808e) (w 0x29c0ed82b689ff 0x140e0ad816e8a03 0xad21d0c3a102dd 0x128c1554505813a)) (q (w 0x91c26c44a38422 0x8d4242834489b3 0xc0c178448585aa 0xf9e27683e68a0f) (w 0xaa2276c1d9061d 0xe1c1ec450983b2 0x76418543878202 0x143606884e68a17))) (q (q (w 0x143e058812b0221 0xa9a1e0c3c102fd 0xb741be451184ea 0x144e02c84a285bb) (w 0x123a1ecc3e907b1 0x28c15c43e981a2 0x145e0cc82188a2b 0x14661f583b70a05)) (q (w 0x86a1d4c3b90751 0xa9228dc2190026 0x145a28ec30b07ce 0x4b41a845178a36) (w 0xfb420a83ba8a3f 0x2e41a843bb82fe 0xb2a1f6c2d90596 0xdf2290c2d90166)))))) (q (q (q (q (q (w 0x540cb4523860e 0xdc2292c2c90596 0xbac1954527865e 0x6cc140826a8a53) (w 0x14b625085268a57 0x9aa0bfc3bf02fd 0xcf419143bf8366 0x36606c83008a5f)) (q (w 0x9ca180c40f067d 0x1464153433f8112 0xd1423e816e8a33 0xadc10182b88a63) (w 0x14d614783708a67 0x43229bc1b3030d 0x15229cc10f0022 0xa842684055807e))) (q (q (w 0x138e10484e289a3 0x1412287c0610a1d 0x8a428942918522 0xe061c080008a0b) (w 0x2aa000c37f0001 0xe3c055437f871a 0x3ee1cf80fa8157 0xd620fdc3d103f5)) (q (w 0x106c0fd4359882e 0x3ee20880fa83f7 0xe4a1c5c3b90715 0x102c1f7438d882a) (w 0x62058000871f 0xf32055c40b0155 0xf740bf439387ba 0xe061d6838082ff)))) (q (q (q (w 0xc3a1cfc04509c1 0x127c1074385870a 0x80419543ad8686 0x5641c143b9864a) (w 0xf3605a811082b3 0xada1e8c38107e5 0xa5614a81db013a 0x5cc1eec47d0689)) (q (w 0xfce0af837687df 0x83a1d6c0590759 0xbec185440b80b2 0xeb608f83ac8823) (w 0x10340b784030685 0x100e1ed83d3076e 0x103617f82fd0809 0xe7a20ac33506e1))) (q (q (w 0xce41b8439f8096 0x106e183847e882f 0xc1c23fc2bf05e1 0xccc0f583228a27) (w 0x7941c083ce83d7 0xee10682110076 0x73a0f2c2a106f9 0x6ec06c43cf8362)) (q (w 0x36616a830b0622 0x5bc0ddc49b054d 0x14f603284ee8a77 0x9ba26ec08909b9) (w 0x122229fc089036e 0xf4c23d820d062a 0xf122a0c3df07c6 0xf161e783818702))))) (q (q (q (q (w 0x6340ec85410555 0x150e18a820e8a83 0x151616881a10595 0x101c2a3c4990555) (w 0x5322a5c30b0a93 0x63c10e454d81ee 0x34404081488a9f 0x9bc02481f68103)) (q (w 0xa040d9852b0aa3 0xc2a140c29d030a 0x105a0eac1d505fa 0x3bc08642fd8606) (w 0xa2c14381868617 0xf3c1e184a4850f 0xf1e1e3830e8787 0x5221e7c0f90225))) (q (q (w 0x8e40c3441786de 0x88c15242398482 0x67c29244a584ee 0x92c0c345538592) (w 0x70c239424b84a6 0x154413544738406 0x155615085228aa3 0xd422abc303030d)) (q (w 0x6cc2834135826a 0xddc0a082f68a0f 0x13c60d984f10606 0x5140a4804701ed) (w 0x156e170836b0ab3 0x13c6283837b09e1 0xdf42aec3070581 0x3b408944f189e2)))) (q (q (q (w 0x13ae00984ea8227 0x61a1e6c0610799 0x3bc0a3455f8386 0xeee1dd82bc8ac3) (w 0x5f40f183810361 0xf4c238803b041a 0x76415283df083a 0x3ae07580fa8363)) (q (w 0xd2a07dc2830565 0xcd40c34381866a 0x102e114840a8ac7 0x10562508415030d) (w 0xa9a17ec2fd030d 0x224286440f881e 0x7cc033821a8acb 0x15a6079814c8acf))) (q (q (w 0xdd4194813f04d9 0xaaa2b5c33303da 0xf9c18843018602 0xbf614782fc8adb) (w 0xaaa2b7c2050675 0x12cc276456d8ada 0x15ce24c85088ae3 0x15d600880450011)) (q (w 0x14622bbc0d10291 0x9f4257451984fa 0x48c225457982b6 0x15ee01080088897) (w 0x14ee11a81230a75 0xc8a2bec0850291 0xafc2bfc20503fa 0x134e10184d28b03))))))) (q (q (q (q (q (q (w 0x160e073813102f5 0xfbe07282d507dd 0xf8c1ae847b0911 0xa9616a82a50a3a) (w 0x61a23fc30508fd 0xc1c2c085530352 0x80c136451d857e 0x12040b94585830e)) (q (w 0x161e02180088903 0x9cc13781ff0abd 0x162607a832a8abf 0x87c10d819f0331) (w 0xcaa2c5c1f10333 0x7bc2c4458d83de 0x161627e85848b13 0xbe2240c11b0901))) (q (q (w 0x3e4087458f81a6 0xdfa1e7c3cf0172 0xe5c06f437f871a 0x6a40d0821c871b) (w 0xebc14980fe8343 0x16461b6833a872f 0x6cc13781c905ed 0x7dc0ff826e8393)) (q (w 0x2bc23241ff867e 0x165605680de8b27 0xdcc12f813d05ed 0xdbc25f459786e2) (w 0xbe41bd826e897f 0xb7c132837c8b33 0xdd409f85988b37 0x96c1ba44bf897e)))) (q (q (q (w 0x12fc170813d06fa 0x12c07a85970b36 0xb8619783250646 0x70617981c105f1) (w 0xbc425fc1cd0065 0x30c064857f030e 0x13ec13745978352 0x6a40c380c90186)) (q (w 0x65400b44fb8afe 0x5e128823f00de 0x6cc2cb837b09f5 0x3d42bf81870286) (w 0xc94191804b0352 0x6560ec854a80df 0xbda27dc593088d 0x30c03781b3097e))) (q (q (w 0x6a42bf81870192 0x24062801680df 0xa7405c84d30a7e 0x1bc1a680f5049a) (w 0x5e19183250096 0x102a062c13704a9 0x11242148059070e 0xf0a1c3c46108ca)) (q (w 0x7640d884a504f2 0xf7c2648447089a 0xf5c1e983a90792 0x8840c6820d07b6) (w 0x7642a383a68793 0xf24222845f0992 0x3140cd8253070e 0xb8418981ef002e))))) (q (q (q (q (w 0x15fc11081e101d2 0xc8c037834d022a 0xb642a94017864a 0xc8c29183070426) (w 0xbc40e281de80df 0xc8c1bd82ad04ca 0x50c07a40c5834a 0x7142af819b85ee)) (q (w 0x69402581df0366 0x7140cd826e8427 0x84c15884d9037a 0x15fc19283230096) (w 0xd2c0378017018a 0xbec1e38470802f 0x76417c82f3035e 0x3160c6843a80df))) (q (q (w 0x66e19283b90679 0xb420d7c40f0685 0xafc16541bd857e 0x9961fa82c28427) (w 0xab619b84cb0671 0x662158c1d90555 0xc1c167433783e6 0xe1e1978372867b)) (q (w 0xf1e0e8818d0945 0x10e21e4c13302f5 0x1aa1ebc437053e 0x522205c21b0a36) (w 0x7740c3440f82d2 0x69c0ef41db83b6 0xb541864429838a 0x11160b0857c861b)))) (q (q (q (w 0xc3a224c15f02e9 0xedc2598171098e 0x113615583eb07ca 0x1122230c3570879) (w 0x141420f44718266 0x6a40cf841a897f 0x3d4003858e898f 0xc1c19583e90166)) (q (w 0xc1c23f44c9857e 0x34e01280d288ff 0x10e403c81d9097d 0x13cc191829d0416) (w 0x6cc0c3851d03da 0x31c21b8189057e 0x64400780130a4a 0x123c0a184310326))) (q (q (w 0xafc18380d301de 0x7cc00440d3804a 0x7d4004420b8326 0xcac1dc85370322) (w 0x34e15f802501a6 0x7d41dcc1b70011 0x8c0a480f4897f 0x3940374023800e)) (q (w 0xa740ba8439086a 0x8c004804704da 0xda405c80b70166 0xc8c195852f06d6) (w 0x60c0c88545097e 0xc1c06982f30312 0xccc1824023857e 0xbcc037c1ed0646)))))) (q (q (q (q (q (w 0x34c0e08023030e 0x11fa011c2bf060e 0x34e15f818503d6 0x82c06985570a5d) (w 0x34e0118513057e 0xca037c18500dd 0x61c0e681c50186 0x14940cb800f00de)) (q (w 0xafc18380230a26 0x134401080d2801f 0xc1c01182f9001e 0xd54220400f857e) (w 0x7c05b803280df 0x68c0ce802305f2 0xafc183800f0a8a 0x11c1b4827081a7))) (q (q (w 0x7d4191832b0a5e 0x68e11583ac832f 0x64406981970011 0x8c289800f0306) (w 0x67c1f6400f857e 0x3c15f83070047 0x65e16c852481a7 0xafc183820b01a6)) (q (w 0x5426440d3801e 0xafc18382d90596 0x61c0e081b3001e 0xafc0078331060e) (w 0x123c1aa843283d7 0x34c19581eb0322 0x65a069c441057e 0x82c02580090322)))) (q (q (q (w 0xc1c0698323064a 0xb82025c00f057e 0x34e15f83070a42 0xafc1838521001d) (w 0x70401181868323 0xc1c19880f507d2 0x12c0038003057e 0x5c0c8800f01a6)) (q (w 0x8e00782bf0322 0x12d405b80bb0065 0x12fc17c4191803e 0x34c0258003060e) (w 0xafc011832b001e 0x940c885128047 0x12c01182d90596 0xc1c15f800f01a6))) (q (q (w 0xc1c05e82d0801f 0x3e007841b057e 0x10ca011c27506ed 0xd4421f402580de) (w 0xd42025c221044e 0x8ac21340d38252 0x8a42334191844e 0x10920c8c1910856)) (q (w 0x107a0cbc45f046a 0x4940bd41c1846a 0x82e0c682c483d7 0x6460c8819708c5) (w 0x444086804301f1 0xb46007843c832f 0x135c15c42f38876 0xeb61048590864b))))) (q (q (q (q (w 0x15aa1f4c2a108dd 0xa742954285850a 0x109614484f08837 0x10fa215c0a70871) (w 0x117e16982d5069a 0x86a231c32d090d 0x104035446f8402 0x12fe0e6802a88ff)) (q (w 0xcea264c041028d 0xb541a042018402 0xd060f7851a8677 0x5ea265c08504dd) (w 0x157417b44d381ce 0x3bc0a242f785ea 0xc2c008810e89e3 0xab41b944f381de))) (q (q (w 0x8d41eb837c855b 0x13521ebc41f0456 0x135610d821f033e 0x144e19a8203069d) (w 0xd4228ec4990561 0x1b2290c1a7034a 0x14de11f852b84a2 0x442246c48d0911)) (q (w 0xbbc13845458166 0x1140c0832b0536 0x85c157806d04aa 0x15d4294407580ea) (w 0x1d41be80d10537 0x34c1a682050ade 0x2f4058815f02ba 0x2dc0bd8141021e)))) (q (q (q (w 0xd4c21e4075824a 0x1104068829b01a7 0xa7421c417b821e 0xcb4246429b84fa) (w 0x17419383d705aa 0xaec28680090aea 0x5ec1a9843d0336 0x57c2208075087e)) (q (w 0x2cc21d80b1015a 0x1d60a08125021e 0x1040a0c0890011 0x4940878075029a) (w 0xc2c06940758162 0x1d40af8441024a 0x1d40af847680eb 0xee0c6803a80eb))) (q (q (w 0x6240c683e9086d 0x5ee1a882d3058a 0xaec20682d70585 0x4fc046858d009a) (w 0x90420f858500fa 0xec21b81ef048a 0x136110843d029e 0x4027811901d5)) (q (w 0x2841ca841f0156 0x4e406f80cf09a6 0x23401e81e68003 0xfc4027839303f6) (w 0x28415e818d083e 0xc241e482c3058a 0xbfc026800101c2 0xf8c1f0837b06ba)))))))) (q (q (q (q (q (q (q (w 0xf4c1f5838b073a 0xfd4099817b0442 0x10f4057850907be 0x574216827d06a6) (w 0x57c220814f0872 0x117a000c0750862 0x40ca8367065a 0x10f4099817b0442)) (q (w 0xf7c1fa80af06a6 0x10c428483e10832 0x110413e814f00ea 0x10e40ae842d02be) (w 0x8c411683ba8003 0xb5415281d50586 0xfd42598001087e 0x76428483df07ca))) (q (q (w 0x10e413e8353015e 0x574216815f0882 0x752000c0750862 0x107c1e1813505a6) (w 0x8a41118225087e 0x6340d88221044e 0x107425981e5086e 0x14241ef83e506a6)) (q (w 0x110421c827d03b2 0x40ae842d02be 0xd4c16840018876 0x57c2208001007b) (w 0xd342b783508003 0x8ac02c8478809b 0xcbc1a6404f823e 0x13f426a826c80eb)))) (q (q (q (w 0x5c2046c2a103de 0x30401840ab81ca 0x81412b4035806a 0x38613b817e8183) (w 0x5b2075c15502b1 0xf0208cc34508fa 0x37a09ac27904ee 0x9e40704155819e)) (q (w 0xb240ce852481c3 0x5fe2b883b282b3 0x12cc18783630551 0x66e1da84990766) (w 0x130a0eac0d10951 0x9441a741e783ea 0xaa417d802283f7 0xed42598499061e))) (q (q (w 0xc0c29a40238766 0x9de14e826c84a3 0xad415b824903b5 0xa9619783748493) (w 0x1042157c1d90909 0xcb4159837103a2 0xc0c29642b78442 0xb82164c2530496)) (q (w 0xe8c24842d7857e 0xc261e882bc85ff 0x1d21aec05d0011 0x88426d43678186) (w 0xe4e13a85088717 0x1542051c0a30491 0x5ba124c33505be 0x5a40a34395823a))))) (q (q (q (q (w 0x10b408e85188747 0x10fc22082270862 0x221ddc09b086a 0xf4628781690aee) (w 0x34400443d7885e 0xf8e068840e87c3 0xbe21f4c50f0011 0x4440a180b50582)) (q (w 0x242798061021e 0x10bc1eb808904d2 0x10b205ac3bb0136 0x10d411381150a32) (w 0x26c05a843f0882 0x43c0308140816b 0x2d421c4141885e 0x66e0cd8170816b))) (q (q (w 0xd3c03c833100a9 0xf5e0c683aa8777 0x6c2206c01d00f1 0x10461a7840f8442) (w 0xc4c0a182f9063e 0xb1c2b983f8863f 0xc7c19582bb015e 0xa6c01e843b031a)) (q (w 0x99c0698441085a 0x4dc069c44104d2 0x99e04d80b50862 0x61c14dc2db06a1) (w 0x9c40d982c78496 0xe8c20883310642 0x10ec0c68353087a 0x99c04d80b5007a)))) (q (q (q (w 0x3fc057843a863f 0x140c1d78293007a 0x4541d180e9085a 0x3fe133809b063e) (w 0x10c2133c27d0859 0x3fe04d826701fe 0x62c11281d70945 0x3fe07f84408317)) (q (w 0x502133c0610011 0xf341604141825e 0x22413482f90012 0x10bc0a080ef0286) (w 0x4bc21783d1025e 0x10d405a809b01fe 0x5ea05ac0a10872 0xe9c1fb83d90962))) (q (q (w 0x3fe0c68105074a 0x3fc02b840f0775 0xf8c0048019015e 0x10f421d818d01e6) (w 0x26c0698353007a 0x110407480b504ea 0x26c21640d38862 0x10fc113811d0a32)) (q (w 0x110421a843101a6 0x24c047814681a7 0x24e1a98440811f 0x9741d140ff887a) (w 0x2d4069808f811e 0x89c09b843e81a7 0x10d404d842d0a32 0x11dc06981150882)))))) (q (q (q (q (q (w 0x10e405080b5011e 0x80c0d48254811f 0x61a05ac34f069a 0x112c21040d385b6) (w 0x133c2114141896e 0x16420f417b896e 0x154021807884d3 0xd2c1c8833501ee)) (q (w 0xf7a03cc01d026e 0x1304153426584ca 0xed423d84990686 0x4ac087431f8762) (w 0xe8e0ec844c8643 0x5fe072817f02e1 0xe961bb825d028d 0x12841d1c0e50745))) (q (q (w 0x26c03c822104a6 0x88c13d840480f3 0x142408b8157044a 0x12641de81710556) (w 0xc3c2048407076e 0x55e17d80e503b2 0xc4415582d30095 0xed425984990097)) (q (w 0x3940ec81710766 0x55c1d2814f026e 0x10d4218842d00f2 0xdec047809b0872) (w 0x9ee173827080f3 0xef2173c2270745 0x47407281d90046 0xdbc1d140238862)))) (q (q (q (w 0x5bc13a81ba861f 0x6ee113811d05ce 0x76425782750899 0x89c011814f01ca) (w 0x1e421c8435087e 0x9ea011c37b011e 0xdd41528377098a 0x11141468161010a)) (q (w 0x9ee07284ec80f3 0xd441a782db0ac5 0x4bc18182e78496 0x82409782c6874b) (w 0x8261bb83730512 0xaaa163c1b705e9 0x12cc24c83110716 0x7640b883b3076a))) (q (q (w 0xdec16342f581ca 0x8240a782f4858f 0x10e421a812f074a 0x8261bd808f0046) (w 0x99c08880b10011 0xf82133c42f0112 0x10bc13381490a1e 0xe2e29c800884cf)) (q (w 0x10ea1d2c089027e 0x2dc0598033078e 0x10fc0048227003e 0x43c0a6805700e6) (w 0x10bc077830b09e6 0xb041dc82f8803f 0xdec088850f0166 0xb1a039c13d085e))))) (q (q (q (q (w 0x10fc0048227061e 0x23c09e807300c2 0x532039c42f06f6 0x7c039853907c2) (w 0x10d42178267074a 0x4ac21c80230412 0xf9c284401f8046 0x39421a402384f6)) (q (w 0x142424d83bc80e7 0x2de1508436811f 0xaec1eb401f803e 0xfd416b82e10876) (w 0x5c41ab83af087a 0x10c4216815101ca 0x10dc04d80250866 0x6ec2204209803e))) (q (q (w 0x544113811d0a32 0x10fc21c84310866 0x10dc104809b085a 0x10ca104c435003e) (w 0x54417a4267803e 0x99c04d82c7885a 0x82621c8209025e 0x12bc22082750745)) (q (w 0x10fc0a8822706aa 0x824219809b085a 0x10e4072801f086e 0x26e1648390803f) (w 0x7e150801f0869 0x34a104c0290495 0xcc401b802f038e 0xde1a8834f0186)))) (q (q (q (w 0x14b40e681c50069 0x34e1c882530496 0x1ec03b820700a9 0x51c040848e80f7) (w 0x71e13e849c838b 0x14e4088800d00f5 0xcd41a7400d80c2 0x73609782e680f7)) (q (w 0xd441c880bd032d 0x3e405e8074832f 0x254038810f0222 0x65c2878009004e) (w 0x1da013c299025e 0x14402e81110176 0x1fc0044027804e 0x4bc01340518106))) (q (q (w 0x9e0e6850f00a2 0x5ca028c35308a5 0x12b41c54071863e 0x31c05c82ca80ff) (w 0x56c0cd409586f6 0x1264252803a8177 0xe641cd822107aa 0x33406f8137006e)) (q (w 0x2140e281490032 0x10f40ec80bb085a 0x110401e843b06a6 0x110401e843b015e) (w 0x3e621b84330862 0xf421d80af05fd 0x51c0a480e9019a 0x89c2bc842d010a))))))) (q (q (q (q (q (q (w 0x10cc2188441087e 0x3e600f80f9086e 0x974216815706ed 0x4740384157810a) (w 0x1da038c43f044e 0x34c07b803f0086 0x55c0a38137003a 0xc201fc43700e2)) (q (w 0x7c01f40718396 0x92c1a5403f8862 0x1de19783870606 0xfe07c803f0865) (w 0x4bc217847700fd 0x51c07683e880ff 0x15e42168081010a 0x10dc220843f044e))) (q (q (w 0x754004407f80fe 0x4bc2178079001a 0xc84030835c801b 0x1e627880ef01a2) (w 0xbec0ec854904f5 0x10fc1138079055a 0x7c03f8437001a 0x36150803f0866)) (q (w 0x3201dc3d30075 0x2bc105400d81ca 0xbc1048036807f 0x10b421e8137003a) (w 0x11040ec80bb06a6 0xd4c16a82f2803b 0xde08e82270232 0xd418e84b505e1)))) (q (q (q (w 0xa1c0d9802904e2 0x94c125856f010a 0x30c1a6835102d2 0xdc21f801d017e) (w 0x10c4220814f06f6 0x10cc072801f086e 0x4dc025401d801a 0xed421f84b30932)) (q (w 0x7640b881bb0766 0x3940a784370862 0xd608a808e8053 0xa8400e80290019) (w 0xa609582f4803b 0x5c401bc51d0769 0x10fc11380e50097 0x340a784370052))) (q (q (w 0x10f2006c2a1003a 0x9ea00ec35700ee 0xcb417d83430802 0x474146837506ee) (w 0x10fc21b8431044e 0x126428883748053 0x5bc1d083b5065a 0x89c014842d02a2)) (q (w 0x1bc00e843f023a 0x7600684370862 0xb1a014c06f0019 0x9e09c812f004e) (w 0xf4c01d81f90419 0xb540d8831107fe 0x1de0c6822703b2 0x39421e800f0876))))) (q (q (q (q (w 0x9c03cc43f06ae 0x740068437003e 0x454069401d8052 0xf5c1fd83b702da) (w 0x3c170843b0576 0x53c2188357087a 0x3940068437003a 0x10f200ec01f0052)) (q (w 0x7409783570136 0x10dc03c800d0052 0x10d421c82a1001a 0x762b28008801b) (w 0x3200fc355089d 0x3600680a10b06 0x9e1ab835508d5 0x9e013805108a9))) (q (q (w 0x10dc21d8077087d 0x14623084328053 0xb1203cc0e702e9 0xa40c682d501ba) (w 0xfd421e800f0876 0x76415583df06ae 0x3e21b843f0866 0x8d409280790002)) (q (w 0xa8c006841f087e 0xbec29640298542 0xb4c16d850b00ff 0xd5c259843d00ea) (w 0x8840ec82ab07ca 0x42198029032e 0xa6151812500f2 0x10d2040c1d9090d)))) (q (q (q (w 0x49403c40298052 0x23c0ae8024811f 0x26c00081668137 0x1172047c2a3011e) (w 0x23c21a401f803e 0xb6c12a40298052 0x23e03a83910afe 0x1042b482eb09fd)) (q (w 0x2ee036809b873e 0x34e0b580290a45 0x44410f80150331 0x3762bf852e802b) (w 0xbe207bc39f079d 0x67c12c40f981a2 0xce208cc21b043e 0x14fa08ec4bd08de))) (q (q (w 0x1fc0ca412f84ea 0xe4422f82210352 0x10ec094832f00ea 0x9421980d308c2) (w 0xb0c06d813a80ff 0x53c074831100fa 0xfd425982730576 0xc8c1b983270712)) (q (w 0xfac1ef83e50772 0xbec0338069065a 0x65400a83010556 0x10cc00781ef03b2) (w 0xa401282d5046a 0x10fc069843b02d6 0x454157400f80fe 0x10ec03f843f001e)))))) (q (q (q (q (q (w 0x3e219846101a6 0x51408780410af5 0x3bc2798001028e 0x49400782a301fe) (w 0x540738448802b 0x11a2007c125001e 0x561aa846d00ee 0xbda03bc1c90609)) (q (w 0x284269407d84c6 0x3e007841f024e 0x132203fc2a10681 0x39c0f540d38086) (w 0x29c007843881b7 0x4961ab8432801f 0x49e15c853304ad 0x1222007c00f01b5))) (q (q (w 0x2206dc30d0802 0x135c28b412981da 0x9aa09bc1ef0836 0x81408c413b83de) (w 0x159c0788067064e 0x1cc06f40f183e6 0x3bc26f84e480e7 0x3fc1be80bb0233)) (q (w 0x1dc17b40bb804a 0xb0404481b701a2 0x3b403384e080ef 0x1de03b800881ff) (w 0x7207fc0bb01fe 0x2ec15180ff01e2 0x10d40a9853a81ff 0x20c13a8433083e)))) (q (q (q (w 0x240db84d104d6 0x3c15181ef01e2 0x20e07f80bb004e 0x17421780b90225) (w 0x1de041807700bb 0x12e0a3814f0095 0x2ee1b0835f095d 0x20c03b805d0039)) (q (w 0x662013c027003b 0xd8c257405d83de 0x2ec22880db06ca 0x5421b407786aa) (w 0x2ee22a8065002b 0x2ec02e83130029 0x394189807708aa 0x20c013800f003e))) (q (q (w 0x14f421b4015803a 0x9c00a8221044e 0x137c08940158106 0x6dc0ff401d81da) (w 0x9e095840c803f 0x107a02ec00f0869 0xde203bc3ef0246 0x4bc257408385f6)) (q (w 0x53c2bb40bb81ca 0x12a05dc05d0176 0x39405d800901da 0x21c004404b80ba) (w 0x12e02580bb8112 0x1c00f40db8382 0x3c60948146803f 0x9a07fc065086d))))) (q (q (q (q (w 0x7c10d81e900aa 0x464068814d088a 0x88406d801501fe 0x165200ac04b044e) (w 0x4ac1d7810b0906 0x5340a780cd02e2 0xd7400480ed01e2 0x36c02e80e5002a)) (q (w 0xe340b840158176 0x3940ec856c803f 0x10ec007843505aa 0x12e032841e804f) (w 0x12c10d81ef01ed 0x8841138235086e 0x2200ac015004e 0x19c2c540278082))) (q (q (w 0x5600a843e8083 0x12602380490655 0x942025c0850131 0x2240ff40558302) (w 0x7c4261405d800e 0x19e0db826a80cb 0x106a04cc269086d 0x8dc17e84d703de)) (q (w 0x36e01580308177 0x110a078c19d0431 0x77415c40f782f6 0x42e0ee851481ff) (w 0x153a089c18f07f9 0x29c07f412b80d2 0x4be07383c881ff 0xd9a0a2c2bb04c9)))) (q (q (q (w 0x842784153817e 0x26421840218ac2 0x8bc11983c08133 0x106150804082af) (w 0x20a01bc0370779 0x12cc0b8827b029e 0xaac1f583e5076e 0x2aa041c1d901ca)) (q (w 0x4b4087415b82b6 0x59e014845682bb 0xd4207bc14101ed 0x9520a0c11109d6) (w 0x154c1f6416b801a 0x42e127810a82db 0x5c614e80a3051e 0x132a075c0eb02dd))) (q (q (w 0x78c1e241738366 0xf4c01d820d02fa 0x63415583df083a 0x2ee11e80ba8077) (w 0x132a06fc0e501bd 0xa440ef417b851a 0x44e0c0811282fb 0x65618b831b0345)) (q (w 0x65e11f81fb00d9 0x5ae10b852b02d5 0x66e00682a100d9 0x5841468085012d) (w 0x12a018c0310056 0x2a40168161051a 0x60406580e70062 0x6a402681a90a42))))))))) (q (q (q (q (q (q (q (q (w 0x41c005810901de 0x4a4030818300a6 0xa74083829b01da 0xcd41108082805b) (w 0x141c25081870702 0xdec21c80290882 0xa74016843d06a6 0xcf2014c0ef0582)) (q (w 0x4c084802905b2 0xb7c1b840298252 0xb6136826f098a 0x7dc0a482ed04e5) (w 0xb428980b506da 0x2d41b4807c805b 0xddc12483748063 0xb409f81430062))) (q (q (w 0x3b4077837d08ee 0xa40348061020e 0x148407d402d8252 0xa0426c8381030e) (w 0xa403480ef08ee 0xa60948107005a 0xb611c824b00d9 0xa2018c215067d)) (q (w 0x15bc0cb404b83aa 0x5ac018805c809b 0xb410181a9037e 0xc1d6834f069a) (w 0xc0cd853e805b 0x3b4014804b005a 0xbda018c10701de 0x80413b4053836a)))) (q (q (q (w 0xc4001804d069e 0x3b40838029005a 0xb6025813f01de 0xd3a026c24700f5) (w 0x14c0c3405d832e 0xdac29b835105b6 0xc4016804d00ba 0x3b4077804b027a)) (q (w 0xe0148003020e 0x842014c0d30011 0xc088402d80b2 0xc604d81188007) (w 0x432025c3970779 0xf4c2a140038006 0x2c40968002809b 0x86010802880a7))) (q (q (w 0x84a014c2a10275 0xa840324059860e 0x106002804080bb 0x5f2030c29f0649) (w 0xa7c09b40658306 0x1ee11f80ba80db 0x83a032c18500c9 0xb54027407d8806)) (q (w 0x89c0d74097815e 0x2ee24584308137 0xcaa065c2b10871 0x10fa069c1f301e6) (w 0x48c24240bb8176 0x116c157842281e7 0x10fa07dc45708b2 0x41e21d807780ee))))) (q (q (q (q (w 0xd2a084c11f055d 0x4de028810d865e 0x2d409682dd05c1 0xcbc09b82530482) (w 0xe1c14184a100a2 0xa340b2413780a2 0x4de09b813b8266 0x4dc03a81a90721)) (q (w 0x4de01280510942 0x1c1c384bf0071 0x3d409d81530152 0x6ac05a8133025a) (w 0xa8408684730496 0xa241468283065e 0x4dc12d84970942 0x9b2003c02500a2))) (q (q (w 0x146c0db821b004e 0x9e150802903de 0xa60e781b90785 0xe607a804704e1) (w 0x9c421480910065 0x125c01c800f02ca 0x95404781fd05c6 0x6a41a480c30192)) (q (w 0x136412582a1054a 0x1c1a585270606 0x11e0288025065e 0xb841718039092d) (w 0x11c03a8527025a 0xe60288025000e 0xf6c1db816f0869 0x2460f08099041e)))) (q (q (q (w 0x454099812d0072 0xc0c125804700ea 0x10dc152814f0a4e 0x1c1a582210542) (w 0xe60288025065e 0xb84171809104d5 0x53c08a8133025a 0x92c1108039054a)) (q (w 0xc0c1a58239086e 0x1c028832f0a4e 0xb740474047804a 0x92c11c84d9008e) (w 0xc0c01c832f0696 0x1c02880250a4e 0xaac0eb8134800f 0x48c21f4039854e))) (q (q (w 0x1fc21b4047883e 0x9fa028c221044e 0x1d614e80a30216 0x18426b806503b5) (w 0x8ac20f4061852a 0xa8419b4065887e 0xc1c0de408f800a 0x160426381868123)) (q (w 0x8ac1ee83bc8147 0x37428d40c38246 0x37607885168193 0x111c213804f08cd) (w 0x18604e8060809f 0x3c615a850109b1 0x662016c22b0059 0x24421e40f58542)))))) (q (q (q (q (q (w 0x42e2c6843c8123 0xfca099c0e708e1 0x4d600784cd0ab6 0x25e21f80970875) (w 0x13a09bc41f0862 0x119c27d846505aa 0x10dc0998136809f 0x3c2184137801e)) (q (w 0x107c0ca843e8277 0x8441ed83a90202 0xab417282cd0312 0xc1c02c843d0ab2) (w 0x5d408a80b9018e 0x264007815f01ce 0x4cc21b80a70322 0x5e409d8137001e))) (q (q (w 0x2840bb405982be 0x1660af80590262 0x128a047c08f0879 0x70421f40b983b2) (w 0x4060f7843c818f 0x10f2098c3270879 0xafc21e41338652 0x4ee197843c826f)) (q (w 0x10f209ec3330879 0x7d421e413f83da 0x3be077843c8287 0xb020a9c4d10879) (w 0x149c21e415f8626 0x596189842482c3 0x10f20b5c2850879 0x5c21e41758b12)))) (q (q (q (w 0x5de189854c802f 0x10f20bec3130759 0x13cc21e407f80fe 0x60e185843c8303) (w 0x10f20c2c3870879 0x23421e41958a5a 0x65e18982f6811b 0x10f20ccc2a50879)) (q (w 0xc4c08e419b83ce 0x1b6036843c823b 0x10f208cc1190879 0x139c21e40498092) (w 0x86010843c833b 0x10f2018c0310879 0x43421e4027804e 0x146028843c821b))) (q (q (w 0x10f2069c0d30879 0x159421e40a38146 0x68e277843c833f 0x4d2064c0c90879) (w 0x58c0bc41358626 0xa8410c409f813e 0x5e6031800882c7 0x42c02480430119)) (q (w 0x33a085c1750093 0x127c1a240cf81ae 0x3a607484aa82eb 0x252098c4e30261) (w 0xa7c030409585ca 0x6a612f84d480c3 0x105410e818f0011 0x1741b8811d0472))))) (q (q (q (q (w 0xa841be81a905be 0x1760d981250126 0x36c01980e70151 0x7a425c40338056) (w 0x135c01940db830e 0x44c0c7801b035a 0x59406d84930342 0x24c092805d02f6)) (q (w 0x17425d80090542 0x41a00dc2a1024a 0xbb40a6405d818e 0x2404384bb0086) (w 0x6c150812503ca 0x41407480728087 0xe741d4843b015e 0xcc0e882a907d6))) (q (q (w 0x9bc13a82830872 0x5dc06682ed02f6 0x18c005800500ae 0x6c02180690862) (w 0x24c1508165060e 0xcc239840a80e7 0x36e042828304c2 0x69405f835100b9)) (q (w 0x2a40ef802f034e 0x10d401584390066 0xbe0f481da8057 0xac03d81630566) (w 0x1cc04280db026a 0x24c150830702ca 0x18c0058069000a 0x79400d80430026)))) (q (q (q (w 0x65a002c3570866 0x344044853f082e 0xa8400281b7024a 0x4dc0b640058126) (w 0x15c08880988017 0x2cc0a082ce8027 0x6e16c837b025a 0x404013841b09ad)) (q (w 0x64c080821e8057 0x64c04840338542 0xdf2008c0330022 0x2140ce40318062) (w 0x10e0e180708067 0x59a02ec29d09d1 0xa840d14069801e 0x11040ad842c80e3))) (q (q (w 0x34c0854073886a 0x604010810e810b 0x17c0bc402181de 0x24c01e806c8123) (w 0x17e02f808e807b 0x10da047c0d90a11 0x10e4150841f0452 0x2540a440a9853a)) (q (w 0x6bc0a7832d06e6 0x48c13a825d0a76 0x26c02683de812b 0xc54040404d89ea) (w 0x2a4026827500fa 0x10e409183530882 0x1a6034843f009b 0x2540ec84630105))))))) (q (q (q (q (q (q (w 0x11c21f80a90a8a 0x10ea03ec00f086a 0x10e421f807d0a82 0x110403480570866) (w 0x2a405b835306ae 0x164026843480d3 0xd4c220843f024a 0xa8403484370132)) (q (w 0x764079843a809b 0x10d4026843f05a2 0x2e2034c439001e 0x2a4168807d818a) (w 0x1341508099086e 0x107c14e843900d2 0x4a41dc80f8809b 0x151405880ed02be))) (q (q (w 0x15c1bd8013021e 0x2a009c2a10132 0x2e150837b05b2 0x6c218811b006d) (w 0x134054829d0872 0x4a00dc4350542 0x7642518099025a 0x10e421b80c5000e)) (q (w 0x6c02680a9053a 0x2d404140138542 0x2a4150813b025a 0x1a614e8439009a) (w 0x11dc0ae80570171 0x10e402680a900d2 0xa8421b80c5053a 0x4e00d8013086a)))) (q (q (q (w 0x10e406281d90a09 0x4c21b829d0862 0x1a009c01b0542 0x24c150804d00b2) (w 0x2e026800b0026 0x26421b80a900f9 0x4c005800f0542 0x3420f829d0872)) (q (w 0xc0c0ca400b853a 0x148a006c2530496 0x9e415440138016 0x55c01c401b83a6) (w 0x6c09083830073 0x1a6005837c809b 0x61c15981a702b1 0xc1c14185070146))) (q (q (w 0xd1203ec00b026e 0x11ec259833b056e 0xb540b783b10766 0x17409340818016) (w 0x5c4030809d03b6 0x23a02ec00b052e 0x8b411884b30932 0xe5429883b3076a)) (q (w 0xaa030c1d905aa 0x9d4013402b8506 0x20e15885090442 0x2c08084f900d9) (w 0xad407f827e811f 0xefa04ac00b014e 0x93413f409b8016 0x256005809501e2))))) (q (q (q (q (w 0x4ca016c1750059 0x19c135808b05c6 0x95c27b8535027e 0x125415a84e90182) (w 0xa2033c00b0506 0x88c0ec8509031a 0x5140854029844a 0x89c01d408b8106)) (q (w 0x3c16a808b086e 0x2bc0ec82d10876 0x1c092843f0876 0xb4201dc4390026) (w 0x2c10f408b824a 0x28e00582b2813b 0x14fa053c00b09f9 0x2c0b540a98016))) (q (q (w 0x2ce00584c28163 0x12e205ac00b0b09 0x2c20540b78016 0x2fe00584dc8173) (w 0x52060c00b0335 0x2c09540158016 0x36600580dc81a7 0x5ca064c00b0191)) (q (w 0x2c01840db8016 0x5c401580668017 0xb2018c125013e 0xac21b822b018a) (w 0x29420f811f024a 0x10fc21d82d50062 0x3c01d8430805b 0x1c012808b005a)))) (q (q (q (w 0x104a016c00f0862 0xc616a83450a3a 0x9c0a8828d0859 0x884113843700c2) (w 0x10e421981250062 0x2ec21a843b087e 0x941ad80fd005a 0x62402b809c804f)) (q (w 0xa4c1fa81030756 0x4f402e403b815e 0x53c0a884f7085a 0x49402ec2830102) (w 0x10ec2198027004a 0x3f401680bb086a 0x960098007087e 0xbec24c839302c1))) (q (q (w 0x9e055817f076a 0x61413a82fb0045 0x10e4013814f0332 0x942184023886a) (w 0x9e0168434804b 0x5416a80510ad9 0x14621d81d9087e 0x1ba030c4990105)) (q (w 0xb4407280510046 0x9401384330872 0x11a012c02d024a 0x10d4037805d02e2) (w 0xb421f843b0866 0x4c0038125004a 0x6e00d8038800f 0x1a012c139000d)))))) (q (q (q (q (q (w 0x224003402781a2 0xe60438006805b 0x1a028c149000d 0x51c003405d8296) (w 0x1be054800680cf 0x1a040c02506b1 0x2cc00340878162 0x22e05f80068113)) (q (w 0x55204fc183000d 0x400340a5804a 0x2a606080068003 0x1a058c119000d) (w 0xc003401d803a 0x2ce0cf80068007 0x1a02cc059000d 0x9406740bf8302))) (q (q (w 0x30606d8006804b 0x1a067c129000d 0xcc003405380a6 0x2e00580068067) (w 0x22003c021000d 0x8608080850192 0x10fc05d82270061 0xa415840318876)) (q (w 0x50c09880a88053 0xd2c16d80b4810b 0x226044817d069a 0x29606a837f0149) (w 0xebc18c83f50755 0x12e05783bd0096 0x9606b837f0049 0x166049800500b1)))) (q (q (q (w 0x39406f80a50155 0x2940128384814b 0xa2012c0e501be 0xe6c014c3cb0932) (w 0x5c421c81d9004a 0x12c08d8117083e 0x10d40028437018a 0x24c21d80af00b2)) (q (w 0x32a012c0130862 0x65a025c22109ae 0x14202cc1b7004e 0x1bc016805906de) (w 0x2f40014027804e 0x362001c12d0a3e 0x1ec14180a3005e 0xbe1138540805b))) (q (q (w 0x74022808900cd 0x24067812d0072 0x10fa00ec02700a6 0x1421b801d005e) (w 0x24c009843b004a 0x30c03a841e800b 0x10fc01682d5086e 0x10d4009843b003a)) (q (w 0x1421c8025001e 0x13407540058126 0xebc1ef801b01c6 0x3c00a84568037) (w 0x76177805c802b 0x960ec82290945 0x1362011c0050045 0x4ec086802300aa))))) (q (q (q (q (w 0x21400e4023800a 0x22c03585870092 0x140808153011a 0x12c03f401d8046) (w 0x12640028101014e 0x4407d83bd076a 0x1401180f7003a 0x11fc08080f4803b)) (q (w 0x7600e80050aaa 0xe3c15e803b0875 0x1408084310102 0x4407d83bd075e) (w 0x3dc1ad8005003a 0xdc02740118046 0x64416880f701f6 0x8c0028011086e))) (q (q (w 0x21c015807c8023 0xaa00ec005026e 0x10fa013c011000a 0x10d4032843b07de) (w 0x74013843701ee 0x2fa008c0230022 0x5600a80fb022a 0x11c21c80c7006d)) (q (w 0x4c0158005002a 0x460118011000a 0x10ec21b806500ed 0x8c0098011086a) (w 0x126404184388023 0x1421a83bd076a 0x107c08d8430802b 0x5600a8435003b)))) (q (q (q (w 0x120408182930035 0x10c421d8441015e 0x26400e841f0872 0x4c0088435002a) (w 0x6e0728480802b 0x6c02b808f0131 0x107c218843b015e 0x4c00a8435000a)) (q (w 0xef403083b4802b 0xda00dc439000a 0x6c21b401d8452 0x6e21c841f003a) (w 0x39401980cd003d 0x1c056814f02d2 0x10d400d8115013e 0x1e0088015000a))) (q (q (w 0xf4004823d01a5 0x2200dc4410082 0x14059800b00a6 0x10fc03283ee803b) (w 0x2cc00d8437003a 0x6e00280130876 0x2fc001800b0a6d 0x6c08a80470162)) (q (w 0x540038011086a 0xba40244003800a 0x1fc05c847f02a6 0x404001800f00e2) (w 0xaec00b4007800a 0x1e408a83470076 0x421c808307be 0x1c009843b001e)))))))) (q (q (q (q (w 0x14080800300d2 0x6001800f0862 0x10ec21f81090871 0x10c40008013083e) (w 0x10e2000c003001e 0x10dc20f80c5004a 0xc00780010132 0x8f400340018026)) (q (w 0x4c00284a700da 0x10ac04a40078002 0x600180010546 0x10dc0098097083d) (w 0x3c2188001000e 0x1408640018006 0xe0008005001a 0x404038808b0121))) (q (q (w 0x1e0028001048a 0x3603984750755 0x10b403981d9038d 0x4600184390882) (w 0xd200ac02907f1 0xb4c1f8835101c2 0x541eb803f057a 0x10d4220843b0316)) (q (w 0x1c21b80050872 0xf5a001c0130006 0x16c21c80150612 0x4c00280030876) (w 0x302001c007086e 0x92c00140078516 0x10c40008011000e 0x2440384003803a)))) (q (q (q (w 0x14080808b0002 0x2740c4800c8023 0x8400482bb00c6 0x90c0d98007016e) (w 0x22c21d80110476 0x4002810100be 0x10e2003c0130006 0x4c00384370062)) (q (w 0xfa2001c4310006 0x1400180b30016 0x1d400040038002 0x28409740038006) (w 0x26a003c0010006 0x4400c823b0086 0x40402f808b0012 0xc0508013000a))) (q (w 0x5416240058002 0x10fc06280af05aa 0x4c21884390876 0x10dc0038003001e) (w 0x8075000a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2573448 : (runProg 5 (evenMask 217) (s2573448,get4 s2573448 0) p2573448).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2090 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h16 h23 h39 h55 h56 h59 h61 h79 h86 h90 h95 h109 h117 h123 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u8 := (R u39 (R u23 (R u7 Z310 7) 23) 39)
  have u5 := (R u39 (R u23 (R u7 Z316 7) 23) 39)
  have u3 := (R u39 (R u23 (R u7 Z319 7) 23) 39)
  have u15 := (R u39 (R u23 (R u7 Z320 7) 23) 39)
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u120 := (R u56 Z2859 56)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u72 := (R (R (R Z3897 u8 8) u15 15) u79 79)
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u84 := (R (R (R (R u82 (R (R Z916 u66 66) u81 81) 82) u86 86) u90 90) u114 114)
  have u20 := (R u84 Z970 84)
  have good : Claims4 f s2573448 := ⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u17 17) u33 33),(R u98 Z2151 98),Z3828,(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u17 17) u33 33)⟩,⟨Z652,(R u109 Z2357 109),Z652,Z652⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z2778 u50 50) u53 53),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,⟨(R u98 Z1735 98),Z3327,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R u65 Z237 65),Z2223,Z3923,(R u65 Z237 65)⟩,⟨(R u72 Z820 72),(R u127 (R u109 Z2420 109) 127),(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1406,Z2948,Z1406,Z1406⟩,⟨(R u98 Z1828 98),Z3572,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨(R u65 Z443 65),Z2257,(R (R Z3980 u15 15) u79 79),(R u65 Z443 65)⟩,⟨(R u84 (R u82 Z1008 82) 84),(R (R (R Z2538 u81 81) u97 97) u114 114),(R u84 (R u82 Z1008 82) 84),(R u84 (R u82 Z1008 82) 84)⟩,⟨Z1481,(R (R Z3093 u59 59) u64 64),Z1481,Z1481⟩,⟨(R u98 Z1937 98),Z3641,(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩,⟨⟨Z546,(R u109 Z2309 109),Z4118,Z546⟩,⟨Z1182,(R u117 Z2730 117),Z1182,Z1182⟩,⟨Z1536,(R u61 Z3184 61),Z1536,Z1536⟩,⟨Z2064,Z3759,Z2064,Z2064⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u98 Z2160 98),Z3832,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u109 Z664 109),(R u109 Z2363 109),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1381,(R u56 Z2872 56),Z1381,Z1381⟩,⟨Z1746,Z3339,Z1746,Z1746⟩⟩,⟨⟨(R u72 Z288 72),Z2230,Z3934,(R u72 Z288 72)⟩,⟨(R Z826 u79 79),(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z826 u79 79),(R Z826 u79 79)⟩,⟨Z1427,(R Z2963 u125 125),Z1427,Z1427⟩,⟨(R u98 Z1839 98),Z3579,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨(R u65 Z450 65),Z2262,Z4044,(R u65 Z450 65)⟩,⟨(R u84 (R u82 Z1012 82) 84),(R Z2641 u123 123),(R u84 (R u82 Z1012 82) 84),(R u84 (R u82 Z1012 82) 84)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3117,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R u98 Z1948 98),Z3684,(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩,⟨⟨Z558,(R u109 Z2317 109),Z4157,Z558⟩,⟨Z1235,(R u117 Z2738 117),Z1235,Z1235⟩,⟨(R (R Z1552 u86 86) u90 90),Z3220,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u109 Z2091 109),Z3763,(R u109 Z2091 109),(R u109 Z2091 109)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z2195 u47 47) u59 59),Z3861,(R u65 Z128 65)⟩,⟨Z705,Z2368,Z705,Z705⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R u56 (R Z2884 u55 55) 56) u64 64),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨Z1782,Z3496,Z1782,Z1782⟩⟩,⟨⟨(R u72 (R Z401 u71 71) 72),Z2240,(R (R Z3964 u15 15) u79 79),(R u72 (R Z401 u71 71) 72)⟩,⟨(R u84 Z951 84),Z2472,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u84 Z1437 84),Z2994,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R (R (R Z1877 u5 5) u33 33) u45 45) u53 53),Z3616,(R (R (R (R Z1877 u5 5) u33 33) u45 45) u53 53),(R (R (R (R Z1877 u5 5) u33 33) u45 45) u53 53)⟩⟩,⟨⟨Z486,Z2268,Z4059,Z486⟩,⟨(R u117 Z1069 117),(R Z2646 u123 123),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1503,(R (R Z3122 u123 123) u128 128),Z1503,Z1503⟩,⟨Z2011,Z3708,Z2011,Z2011⟩⟩,⟨⟨Z595,(R (R u109 Z2327 109) u125 125),Z595,Z595⟩,⟨Z1277,(R (R u117 Z2747 117) u125 125),Z1277,Z1277⟩,⟨(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R Z3224 u125 125) u128 128),(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R (R Z1630 u16 16) u31 31) u64 64)⟩,⟨(R u109 Z2103 109),Z3773,(R u109 Z2103 109),(R u109 Z2103 109)⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z2217 u123 123),Z3874,(R u72 Z172 72)⟩,⟨Z722,Z2375,Z722,Z722⟩,⟨Z1397,(R u61 Z2930 61),Z1397,Z1397⟩,⟨(R (R Z1795 u97 97) u103 103),Z3539,(R (R Z1795 u97 97) u103 103),(R (R Z1795 u97 97) u103 103)⟩⟩,⟨⟨(R u72 Z405 72),Z2252,(R (R Z3972 u15 15) u79 79),(R u72 Z405 72)⟩,⟨(R u84 (R u82 Z998 82) 84),(R Z2486 u128 128),(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨Z1447,(R (R Z3015 u90 90) u114 114),Z1447,Z1447⟩,⟨(R u34 Z1910 34),Z3620,(R u34 Z1910 34),(R u34 Z1910 34)⟩⟩,⟨⟨Z522,Z2275,Z4073,Z522⟩,⟨(R u18 Z1089 18),(R u84 Z2682 84),(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨Z1515,(R u61 (R (R Z3149 u45 45) u53 53) 61),Z1515,Z1515⟩,⟨(R u56 (R u39 Z2019 39) 56),Z3722,(R u56 (R u39 Z2019 39) 56),(R u56 (R u39 Z2019 39) 56)⟩⟩,⟨⟨Z615,Z2343,Z615,Z615⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R u117 Z2752 117) u125 125),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R (R Z1656 u95 95) u128 128),(R Z3228 u125 125),(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩,⟨(R u34 Z2122 34),Z3791,(R u34 Z2122 34),(R u34 Z2122 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z2154 98),Z3829,(R u65 Z24 65)⟩,⟨(R u109 Z653 109),(R u109 Z2358 109),(R u109 Z653 109),(R u109 Z653 109)⟩,⟨(R (R Z1366 u31 31) u59 59),(R u117 Z2787 117),(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩,⟨(R u98 Z1736 98),Z3328,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R u65 Z238 65),Z2224,Z3925,(R u65 Z238 65)⟩,⟨(R u72 Z821 72),Z2435,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1413,(R (R Z2959 u123 123) u125 125),Z1413,Z1413⟩,⟨(R u98 Z1829 98),Z3575,(R u98 Z1829 98),(R u98 Z1829 98)⟩⟩,⟨⟨(R u65 Z446 65),Z2258,Z4035,(R u65 Z446 65)⟩,⟨(R u84 (R u82 Z1009 82) 84),(R (R Z2616 u55 55) u59 59),(R u84 (R u82 Z1009 82) 84),(R u84 (R u82 Z1009 82) 84)⟩,⟨Z1490,(R (R Z3094 u59 59) u64 64),Z1490,Z1490⟩,⟨(R u98 Z1942 98),Z3661,(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩,⟨⟨Z547,(R u109 Z2311 109),Z4122,Z547⟩,⟨(R u23 Z1184 23),(R u117 Z2732 117),(R u23 Z1184 23),(R u23 Z1184 23)⟩,⟨Z1542,(R u61 Z3185 61),Z1542,Z1542⟩,⟨Z2068,Z3760,Z2068,Z2068⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u98 Z2163 98),Z3854,(R u65 Z116 65)⟩,⟨(R Z665 u79 79),(R u109 Z2364 109),(R Z665 u79 79),(R Z665 u79 79)⟩,⟨(R Z1388 u95 95),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u39 Z1751 39),Z3458,(R u39 Z1751 39),(R u39 Z1751 39)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z2233,Z3938,(R (R Z298 u66 66) u86 86)⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u50 50),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u50 50),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u50 50)⟩,⟨(R u84 Z1428 84),(R (R Z2964 u123 123) u125 125),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u98 Z1840 98),Z3596,(R u98 Z1840 98),(R u98 Z1840 98)⟩⟩,⟨⟨(R u65 Z452 65),Z2265,Z4048,(R u65 Z452 65)⟩,⟨(R u84 Z1021 84),(R Z2642 u123 123),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1498 u125 125),(R (R Z3118 u123 123) u128 128),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u98 Z1949 98),Z3686,(R u98 Z1949 98),(R u98 Z1949 98)⟩⟩,⟨⟨(R Z559 u79 79),(R (R u109 Z2323 109) u125 125),Z4166,(R Z559 u79 79)⟩,⟨Z1238,(R u117 Z2739 117),Z1238,Z1238⟩,⟨Z1606,Z3221,Z1606,Z1606⟩,⟨Z2093,Z3764,Z2093,Z2093⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2197,Z3863,(R u65 Z129 65)⟩,⟨Z713,Z2369,Z713,Z713⟩,⟨(R (R Z1393 u95 95) u123 123),Z2912,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨Z1792,Z3517,Z1792,Z1792⟩⟩,⟨⟨(R u72 (R Z402 u71 71) 72),Z2241,(R (R Z3965 u15 15) u79 79),(R u72 (R Z402 u71 71) 72)⟩,⟨(R u84 Z952 84),(R Z2482 u128 128),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u84 Z1438 84),Z2997,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u117 (R u109 Z1886 109) 117),Z3617,(R u117 (R u109 Z1886 109) 117),(R u117 (R u109 Z1886 109) 117)⟩⟩,⟨⟨(R (R Z509 u66 66) u90 90),Z2269,Z4062,(R (R Z509 u66 66) u90 90)⟩,⟨(R (R (R Z1070 u81 81) u86 86) u87 87),Z2647,(R (R (R Z1070 u81 81) u86 86) u87 87),(R (R (R Z1070 u81 81) u86 86) u87 87)⟩,⟨Z1504,(R u63 (R u61 Z3125 61) 63),Z1504,Z1504⟩,⟨(R u39 Z2013 39),Z3716,(R u39 Z2013 39),(R u39 Z2013 39)⟩⟩,⟨⟨Z596,(R (R u109 Z2328 109) u125 125),Z596,Z596⟩,⟨Z1280,(R (R u117 Z2748 117) u125 125),Z1280,Z1280⟩,⟨(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R Z3225 u125 125) u128 128),(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R (R Z1631 u16 16) u31 31) u64 64)⟩,⟨Z2106,Z3774,Z2106,Z2106⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z2219 u123 123),Z3875,(R u72 Z174 72)⟩,⟨(R u72 Z814 72),Z2381,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨Z1400,(R u61 Z2931 61),Z1400,Z1400⟩,⟨Z1799,Z3542,Z1799,Z1799⟩⟩,⟨⟨(R u1 Z421 1),Z2253,(R (R Z3975 u15 15) u79 79),(R u1 Z421 1)⟩,⟨(R u84 (R u82 Z999 82) 84),Z2488,(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨(R Z1468 u31 31),(R (R Z3016 u90 90) u114 114),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R u34 Z1922 34),Z3632,(R u34 Z1922 34),(R u34 Z1922 34)⟩⟩,⟨⟨Z528,(R u109 Z2303 109),Z4077,Z528⟩,⟨(R u23 Z1130 23),(R u84 Z2693 84),(R u23 Z1130 23),(R u23 Z1130 23)⟩,⟨Z1516,Z3177,Z1516,Z1516⟩,⟨(R u72 Z2052 72),Z3724,(R u72 Z2052 72),(R u72 Z2052 72)⟩⟩,⟨⟨Z616,Z2344,Z616,Z616⟩,⟨Z1311,Z2753,Z1311,Z1311⟩,⟨(R (R Z1657 u95 95) u128 128),(R u127 Z3260 127),(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩,⟨Z2140,Z3792,Z2140,Z2140⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z2157 98),Z3830,(R u65 Z25 65)⟩,⟨(R u109 Z654 109),(R u109 Z2361 109),(R u109 Z654 109),(R u109 Z654 109)⟩,⟨(R (R Z1367 u31 31) u59 59),(R (R (R Z2805 u86 86) u114 114) u120 120),(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩,⟨(R u98 Z1739 98),Z3335,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨(R u65 Z239 65),Z2228,Z3929,(R u65 Z239 65)⟩,⟨Z822,(R (R Z2456 u47 47) u64 64),Z822,Z822⟩,⟨(R u84 Z1425 84),(R (R Z2960 u123 123) u125 125),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u98 Z1836 98),Z3577,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨(R u65 Z447 65),Z2259,Z4039,(R u65 Z447 65)⟩,⟨(R u84 (R u82 Z1010 82) 84),(R (R Z2619 u55 55) u59 59),(R u84 (R u82 Z1010 82) 84),(R u84 (R u82 Z1010 82) 84)⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z3096 u59 59) u64 64),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R u98 Z1943 98),Z3670,(R u98 Z1943 98),(R u98 Z1943 98)⟩⟩,⟨⟨Z548,(R u109 Z2313 109),Z4135,Z548⟩,⟨(R u56 (R u23 Z1191 23) 56),(R u117 Z2733 117),(R u56 (R u23 Z1191 23) 56),(R u56 (R u23 Z1191 23) 56)⟩,⟨(R (R Z1547 u86 86) u90 90),(R u61 Z3186 61),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R (R Z2089 u33 33) u45 45),Z3761,(R (R Z2089 u33 33) u45 45),(R (R Z2089 u33 33) u45 45)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z2191 u47 47) u59 59),Z3858,(R u65 Z117 65)⟩,⟨(R Z694 u16 16),(R u109 Z2365 109),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R u56 (R Z2881 u55 55) 56) u64 64),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u39 Z1763 39),Z3488,(R u39 Z1763 39),(R u39 Z1763 39)⟩⟩,⟨⟨(R u72 Z393 72),Z2235,(R (R Z3940 u15 15) u79 79),(R u72 Z393 72)⟩,⟨Z917,Z2466,Z917,Z917⟩,⟨(R u84 Z1429 84),Z2965,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z1850,Z3613,Z1850,Z1850⟩⟩,⟨⟨Z471,Z2266,Z4049,Z471⟩,⟨Z1023,Z2643,Z1023,Z1023⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z3119 u123 123) u128 128),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R u98 Z1950 98),Z3704,(R u98 Z1950 98),(R u98 Z1950 98)⟩⟩,⟨⟨(R Z560 u79 79),(R (R u109 Z2325 109) u125 125),Z4167,(R Z560 u79 79)⟩,⟨Z1273,(R u117 Z2742 117),Z1273,Z1273⟩,⟨(R (R Z1628 u31 31) u64 64),Z3222,(R (R Z1628 u31 31) u64 64),(R (R Z1628 u31 31) u64 64)⟩,⟨(R u109 Z2096 109),Z3765,(R u109 Z2096 109),(R u109 Z2096 109)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2200,Z3866,(R u65 Z130 65)⟩,⟨Z719,Z2370,Z719,Z719⟩,⟨Z1394,(R u61 Z2918 61),Z1394,Z1394⟩,⟨(R (R Z1793 u97 97) u103 103),Z3521,(R (R Z1793 u97 97) u103 103),(R (R Z1793 u97 97) u103 103)⟩⟩,⟨⟨(R u72 (R Z403 u71 71) 72),Z2242,(R (R Z3966 u15 15) u79 79),(R u72 (R Z403 u71 71) 72)⟩,⟨Z963,(R Z2484 u128 128),Z963,Z963⟩,⟨Z1439,Z3003,Z1439,Z1439⟩,⟨(R u117 Z1888 117),Z3618,(R u117 Z1888 117),(R u117 Z1888 117)⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),Z2271,Z4064,(R (R Z510 u66 66) u90 90)⟩,⟨(R u18 Z1081 18),(R u56 Z2652 56),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z1513,(R u63 (R u61 Z3128 61) 63),Z1513,Z1513⟩,⟨(R u56 (R u39 Z2014 39) 56),Z3719,(R u56 (R u39 Z2014 39) 56),(R u56 (R u39 Z2014 39) 56)⟩⟩,⟨⟨Z598,Z2329,Z598,Z598⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R u117 Z2750 117) u125 125),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R (R Z1654 u95 95) u128 128),(R (R Z3226 u125 125) u128 128),(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩,⟨(R u109 Z2109 109),Z3784,(R u109 Z2109 109),(R u109 Z2109 109)⟩⟩⟩,⟨⟨⟨(R u84 (R u72 Z184 72) 84),(R Z2221 u123 123),Z3881,(R u84 (R u72 Z184 72) 84)⟩,⟨(R u72 Z818 72),(R u127 (R u109 Z2411 109) 127),(R u72 Z818 72),(R u72 Z818 72)⟩,⟨Z1401,Z2946,Z1401,Z1401⟩,⟨(R u98 Z1826 98),Z3543,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨(R u1 Z424 1),Z2254,(R (R Z3978 u15 15) u79 79),(R u1 Z424 1)⟩,⟨(R u84 (R u82 Z1000 82) 84),(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,⟨Z1478,(R (R Z3017 u90 90) u114 114),Z1478,Z1478⟩,⟨(R u98 Z1932 98),Z3635,(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩,⟨⟨Z541,(R u109 Z2306 109),Z4078,Z541⟩,⟨(R u23 (R u7 Z1135 7) 23),(R u117 Z2727 117),(R u23 (R u7 Z1135 7) 23),(R u23 (R u7 Z1135 7) 23)⟩,⟨Z1529,(R u61 Z3182 61),Z1529,Z1529⟩,⟨(R u72 Z2055 72),Z3756,(R u72 Z2055 72),(R u72 Z2055 72)⟩⟩,⟨⟨Z618,Z2345,Z618,Z618⟩,⟨Z1341,(R u56 Z2767 56),Z1341,Z1341⟩,⟨(R u34 Z1723 34),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u98 Z2145 98),Z3813,(R u98 Z2145 98),(R u98 Z2145 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u98 Z2158 98),Z3831,(R u65 Z28 65)⟩,⟨(R u109 Z663 109),(R u109 Z2362 109),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1370,(R u127 (R u117 Z2843 117) 127),Z1370,Z1370⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3337,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨Z282,Z2229,Z3931,Z282⟩,⟨(R u72 Z823 72),(R (R (R Z2458 u16 16) u47 47) u64 64),(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1426,(R (R Z2961 u123 123) u125 125),Z1426,Z1426⟩,⟨(R u98 Z1837 98),Z3578,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩,⟨⟨(R u65 Z449 65),Z2261,Z4041,(R u65 Z449 65)⟩,⟨(R u84 (R u82 Z1011 82) 84),(R (R Z2620 u55 55) u59 59),(R u84 (R u82 Z1011 82) 84),(R u84 (R u82 Z1011 82) 84)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3113,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R u98 Z1944 98),Z3680,(R u98 Z1944 98),(R u98 Z1944 98)⟩⟩,⟨⟨Z554,(R u109 Z2315 109),Z4139,Z554⟩,⟨(R u84 (R u72 Z1225 72) 84),(R u117 Z2736 117),(R u84 (R u72 Z1225 72) 84),(R u84 (R u72 Z1225 72) 84)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z3203 u64 64),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R (R Z2090 u33 33) u45 45),Z3762,(R (R Z2090 u33 33) u45 45),(R (R Z2090 u33 33) u45 45)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z2193 u47 47) u59 59),Z3860,(R u65 Z118 65)⟩,⟨Z701,Z2367,Z701,Z701⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R u56 (R Z2883 u55 55) 56) u64 64),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨Z1781,Z3491,Z1781,Z1781⟩⟩,⟨⟨(R u72 (R Z400 u71 71) 72),Z2236,Z3960,(R u72 (R Z400 u71 71) 72)⟩,⟨(R u23 Z935 23),Z2468,(R u23 Z935 23),(R u23 Z935 23)⟩,⟨Z1430,Z2992,Z1430,Z1430⟩,⟨Z1852,Z3614,Z1852,Z1852⟩⟩,⟨⟨Z472,Z2267,Z4050,Z472⟩,⟨(R (R (R Z1048 u5 5) u17 17) u53 53),(R Z2645 u123 123),(R (R (R Z1048 u5 5) u17 17) u53 53),(R (R (R Z1048 u5 5) u17 17) u53 53)⟩,⟨Z1500,(R (R Z3120 u123 123) u128 128),Z1500,Z1500⟩,⟨(R (R (R u39 Z1979 39) u47 47) u55 55),Z3706,(R (R (R u39 Z1979 39) u47 47) u55 55),(R (R (R u39 Z1979 39) u47 47) u55 55)⟩⟩,⟨⟨(R Z561 u79 79),(R (R u109 Z2326 109) u125 125),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1274,(R u117 Z2745 117),Z1274,Z1274⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),Z3223,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,⟨(R u109 Z2102 109),Z3769,(R u109 Z2102 109),(R u109 Z2102 109)⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z2203,Z3869,(R Z139 u71 71)⟩,⟨Z720,Z2371,Z720,Z720⟩,⟨Z1395,(R u61 Z2919 61),Z1395,Z1395⟩,⟨(R (R Z1794 u97 97) u103 103),Z3536,(R (R Z1794 u97 97) u103 103),(R (R Z1794 u97 97) u103 103)⟩⟩,⟨⟨(R u72 (R Z404 u71 71) 72),Z2250,(R (R Z3970 u15 15) u79 79),(R u72 (R Z404 u71 71) 72)⟩,⟨(R u84 (R u82 Z997 82) 84),(R Z2485 u128 128),(R u84 (R u82 Z997 82) 84),(R u84 (R u82 Z997 82) 84)⟩,⟨(R u84 Z1440 84),(R (R Z3013 u90 90) u114 114),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u117 (R u109 Z1898 109) 117),Z3619,(R u117 (R u109 Z1898 109) 117),(R u117 (R u109 Z1898 109) 117)⟩⟩,⟨⟨Z512,Z2273,Z4070,Z512⟩,⟨(R u18 Z1083 18),(R u56 Z2653 56),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z1514,(R u63 (R u61 Z3137 61) 63),Z1514,Z1514⟩,⟨(R u39 Z2016 39),Z3721,(R u39 Z2016 39),(R u39 Z2016 39)⟩⟩,⟨⟨Z612,Z2341,Z612,Z612⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R u117 Z2751 117) u125 125),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R (R Z1655 u95 95) u128 128),(R (R Z3227 u125 125) u128 128),(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩,⟨(R Z2114 u97 97),Z3789,(R Z2114 u97 97),(R Z2114 u97 97)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z2222 u123 123),(R (R Z3919 u15 15) u79 79),(R u65 Z226 65)⟩,⟨Z819,(R u127 Z2414 127),Z819,Z819⟩,⟨Z1404,Z2947,Z1404,Z1404⟩,⟨(R u98 Z1827 98),Z3566,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨(R u65 Z440 65),Z2255,(R (R Z3979 u15 15) u79 79),(R u65 Z440 65)⟩,⟨(R u84 (R u82 Z1007 82) 84),(R u117 Z2525 117),(R u84 (R u82 Z1007 82) 84),(R u84 (R u82 Z1007 82) 84)⟩,⟨Z1479,(R (R Z3092 u59 59) u64 64),Z1479,Z1479⟩,⟨(R u98 Z1936 98),Z3639,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩,⟨⟨Z542,(R u109 Z2307 109),Z4115,Z542⟩,⟨(R (R (R u23 Z1151 23) u31 31) u55 55),(R u117 Z2729 117),(R (R (R u23 Z1151 23) u31 31) u55 55),(R (R (R u23 Z1151 23) u31 31) u55 55)⟩,⟨Z1530,(R u61 Z3183 61),Z1530,Z1530⟩,⟨(R (R Z2058 u103 103) u120 120),Z3758,(R (R Z2058 u103 103) u120 120),(R (R Z2058 u103 103) u120 120)⟩⟩,⟨⟨(R u109 Z651 109),(R u109 Z2356 109),(R u109 Z651 109),(R u109 Z651 109)⟩,⟨(R (R Z1363 u31 31) u59 59),(R u56 Z2768 56),(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3321,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩,⟨(R u98 Z2148 98),Z3826,(R u98 Z2148 98),(R u98 Z2148 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2573448 ok2573448)
