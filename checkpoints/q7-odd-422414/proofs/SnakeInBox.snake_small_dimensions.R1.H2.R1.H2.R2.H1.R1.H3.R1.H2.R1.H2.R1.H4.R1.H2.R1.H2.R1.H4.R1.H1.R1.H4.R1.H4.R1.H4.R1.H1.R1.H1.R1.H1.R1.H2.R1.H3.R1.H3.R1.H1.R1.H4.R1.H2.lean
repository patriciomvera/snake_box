import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s2576197 : Store4 := (node (node (node (node (node (lf 90119) (lf 35737953558569) (lf 1585320401323098192) (lf 105562780467216)) (node (lf 14161207443) (lf 614467) (lf 132507124957360) (lf 12214640694)) (node (lf 2342934) (lf 22414966854) (lf 3383707) (lf 2342934)) (node (lf 166029477404710) (lf 53332287348761) (lf 3359055) (lf 166029477404710))) (node (node (lf 9597689991) (lf 136352328261814) (lf 57731273252903) (lf 117657945423896)) (node (lf 5838659591) (lf 5839069255) (lf 134156727894226) (lf 13087801408)) (node (lf 319523) (lf 132505178546321) (lf 3178789) (lf 319523)) (node (lf 62126769446929) (lf 136904298930377) (lf 3440993) (lf 62126769446929))) (node (node (lf 2885787659) (lf 103366643761306) (lf 108807456308923179341512744) (lf 126454307012636)) (node (lf 119307817394327) (lf 7047159881) (lf 1693419988130267224) (lf 16107724912)) (node (lf 126455515504774) (lf 5973385299) (lf 3522863) (lf 126455515504774)) (node (lf 133603213631667) (lf 14161633435) (lf 3309929) (lf 133603213631667))) (node (node (lf 114908697059465) (lf 12953559197) (lf 130857051963562) (lf 105564793733166)) (node (lf 12550627475) (lf 1679437) (lf 1802428) (lf 16107044965)) (node (lf 1532075) (lf 48934106587159) (lf 3408193) (lf 1532075)) (node (lf 31339772698647) (lf 1810589) (lf 3449251) (lf 31339772698647)))) (node (node (node (lf 1204359) (lf 66524279136281) (lf 1013431976714764448) (lf 9664503824)) (node (lf 86321931657363) (lf 1663171) (lf 1990771) (lf 136351656640566)) (node (lf 123705863938201) (lf 6510223433) (lf 3522833) (lf 123705863938201)) (node (lf 8781442908838841073806) (lf 66526963769369) (lf 3539279) (lf 8781442908838841073806))) (node (node (lf 11208351879) (lf 4094124083) (lf 1612345298024710182) (lf 133051108442136)) (node (lf 100615582834823) (lf 6912794631) (lf 133605831098546) (lf 126456722931776)) (node (lf 434217) (lf 1080978823225868432) (lf 3326245) (lf 434217)) (node (lf 106114751783057) (lf 8265118743802991411352) (lf 3539297) (lf 106114751783057))) (node (node (lf 11476787339) (lf 35738222026805) (lf 136904835915977) (lf 11677319203)) (node (lf 7969822190145161576584) (lf 15638012103) (lf 136905641238745) (lf 16644595832)) (node (lf 7046832169) (lf 7852499029) (lf 3359031) (lf 7046832169)) (node (lf 133053122240658) (lf 120960373571738) (lf 3375473) (lf 133053122240658))) (node (node (lf 7674638256168252833928) (lf 1441187618913452080) (lf 16175194287) (lf 123156980039726)) (node (lf 51129237069837) (lf 5436448781) (lf 1949918) (lf 133056342933606)) (node (lf 11745452171) (lf 1540279456911376406) (lf 3522881) (lf 11745452171)) (node (lf 1396146124410372118) (lf 123709890863261) (lf 3187075) (lf 1396146124410372118)))) (node (node (node (lf 1597587) (lf 66524816023593) (lf 13060808269526108487714) (lf 136349106503696)) (node (lf 1677910035) (lf 11953940565911115726914) (lf 64329148424243) (lf 117660227125306)) (node (lf 106113677861009) (lf 62128917192781) (lf 3244315) (lf 106113677861009)) (node (lf 1450033) (lf 123709622509769) (lf 3424599) (lf 1450033))) (node (node (lf 13356032135) (lf 3959840795) (lf 131407277777063) (lf 100066027552796)) (node (lf 118209782145159) (lf 127007083520135) (lf 16712114419) (lf 14362001475)) (node (lf 56628540203047) (lf 12470512450370236071954) (lf 3326247) (lf 56628540203047)) (node (lf 16174686353) (lf 14967087307) (lf 3309923) (lf 16174686353))) (node (node (lf 13624500363) (lf 12953559227) (lf 136355549880520) (lf 1597475)) (node (lf 1946378251) (lf 15638143177) (lf 136905573990584) (lf 131955757547606)) (node (lf 1400875) (lf 14832804051) (lf 3506487) (lf 1400875)) (node (lf 7852171315) (lf 53332555702301) (lf 3539313) (lf 7852171315))) (node (node (lf 1812127763) (lf 106115557105825) (lf 1974385) (lf 133052584837166)) (node (lf 10478164998020038606860) (lf 14027432139) (lf 3285391) (lf 136355683172466)) (node (lf 1548465) (lf 8191327264458147414166) (lf 3227973) (lf 1548465)) (node (lf 100617327796375) (lf 1843423) (lf 3416479) (lf 100617327796375)))) (node (node (node (lf 2617319431) (lf 136902151184567) (lf 860261) (lf 102264782405656)) (node (lf 47832447000599) (lf 1745097) (lf 13651113095330339110962) (lf 131953878499386)) (node (lf 864779649611399312) (lf 123709085556881) (lf 3440927) (lf 864779649611399312)) (node (lf 62126769446959) (lf 119311441666201) (lf 3244381) (lf 62126769446959))) (node (node (lf 110511187435657) (lf 103916399648923) (lf 1071984270166769830) (lf 13087506460)) (node (lf 1253401) (lf 1035945575395639430) (lf 136355885498580) (lf 1597541)) (node (lf 127005875364007) (lf 14430134419) (lf 3408175) (lf 127005875364007)) (node (lf 32439284424723) (lf 14832722075) (lf 3457383) (lf 32439284424723))) (node (node (lf 79174434898054) (lf 1548475) (lf 15973761226) (lf 16241279011)) (node (lf 10404224881745549475850) (lf 5167996939) (lf 16443482301) (lf 126458870415456)) (node (lf 12550791339) (lf 14564368533) (lf 3391803) (lf 12550791339)) (node (lf 7852236853) (lf 1843421) (lf 3342709) (lf 7852236853))) (node (node (lf 10134659219) (lf 106115489988768) (lf 1657386792527724592) (lf 12214362166)) (node (lf 19193348118) (lf 14832738445) (lf 3449251) (lf 19193348118)) (node (lf 1433647) (lf 1777753) (lf 3162439) (lf 1433647)) (node (lf 100617260679318) (lf 1585320401323098192) (lf 9663963152) (lf 100617260679318))))) (node (node (node (node (lf 155659) (lf 35737953558553) (lf 123710025212065) (lf 13087408144)) (node (lf 12013756563) (lf 680003) (lf 132507124760752) (lf 126456051843126)) (node (lf 19193348118) (lf 1712209) (lf 3178761) (lf 19193348118)) (node (lf 166029410254886) (lf 66526426882073) (lf 3440975) (lf 166029410254886))) (node (node (lf 11208302727) (lf 136351858475160) (lf 1612345848116297798) (lf 123155503644696)) (node (lf 5838921751) (lf 6912811079) (lf 134156727894194) (lf 117660629778496)) (node (lf 352291) (lf 132506252353681) (lf 3195173) (lf 352291)) (node (lf 12953460911) (lf 123709622395033) (lf 3473761) (lf 12953460911))) (node (node (lf 2885902347) (lf 846779546229620890) (lf 108807751488355205353373736) (lf 131951865233436)) (node (lf 6789122479188201341064) (lf 7047028745) (lf 1693419988130267192) (lf 16241279043)) (node (lf 126456052375686) (lf 6241820755) (lf 3162419) (lf 126456052375686)) (node (lf 133602945163411) (lf 122060556353738) (lf 3244397) (lf 133602945163411))) (node (node (lf 6493974569610265067656) (lf 1548445) (lf 200118431940684) (lf 11677491246)) (node (lf 12550627467) (lf 5436448843) (lf 16376365244) (lf 16241279077)) (node (lf 1400971) (lf 48934106488855) (lf 3440961) (lf 1400971)) (node (lf 1396146674501828646) (lf 15101305045) (lf 3473785) (lf 1396146674501828646)))) (node (node (node (lf 1597575) (lf 35737953542169) (lf 1013431976714698912) (lf 126453501706256)) (node (lf 117108525703317) (lf 1728707) (lf 7852679267) (lf 105565599039546)) (node (lf 106113677893777) (lf 7584096337) (lf 3391763) (lf 106113677893777)) (node (lf 1071953480082866318) (lf 123709622509781) (lf 3162451) (lf 1071953480082866318))) (node (node (lf 13355835527) (lf 4094124075) (lf 131407277777123) (lf 136349643374616)) (node (lf 118207768879239) (lf 98531217821732469624815622) (lf 2007157) (lf 131954281152576)) (node (lf 1315106070263562274) (lf 1728595) (lf 3162407) (lf 1315106070263562274)) (node (lf 132503030849681) (lf 9150562459341049888920) (lf 3162467) (lf 132503030849681))) (node (node (lf 13624270987) (lf 35738222026781) (lf 136905372803273) (lf 12214255651)) (node (lf 7969822190145161560200) (lf 14564335817) (lf 136905641238713) (lf 123159664394326)) (node (lf 3825541129) (lf 6241820693) (lf 3408183) (lf 3825541129)) (node (lf 133053390676114) (lf 122059885199514) (lf 3457393) (lf 133053390676114))) (node (node (lf 1204243) (lf 175926223011896) (lf 1958119) (lf 11677769774)) (node (lf 51131384569883) (lf 7315628109) (lf 3162371) (lf 136354877866086)) (node (lf 12550758539) (lf 1540278906820018198) (lf 3547567) (lf 12550758539)) (node (lf 101717107957927) (lf 15101304989) (lf 3219847) (lf 101717107957927)))) (node (node (node (lf 106662426919046) (lf 66524816023577) (lf 16309346531) (lf 85772107743256)) (node (lf 1677910023) (lf 1646787) (lf 7718330451) (lf 123157785346106)) (node (lf 123705863905425) (lf 62128917192777) (lf 3391773) (lf 123705863905425)) (node (lf 35737416622121) (lf 136904298930391) (lf 3473751) (lf 35737416622121))) (node (node (lf 9740205152083657170950) (lf 3959775259) (lf 131407143526567) (lf 102265050841116)) (node (lf 819738705199775878) (lf 127008023044231) (lf 136905641320661) (lf 14362894422)) (node (lf 88858040197222780681601030) (lf 14430150867) (lf 3162411) (lf 88858040197222780681601030)) (node (lf 132504104607889) (lf 14967087259) (lf 3342691) (lf 132504104607889))) (node (node (lf 10537279629) (lf 106115557187741) (lf 16040878283) (lf 14362001443)) (node (lf 3959660571) (lf 15638012041) (lf 136904768684216) (lf 133055269191766)) (node (lf 32438747488267) (lf 16443416787) (lf 3522871) (lf 32438747488267)) (node (lf 4094107701) (lf 1567303803253391388) (lf 3359091) (lf 4094107701))) (node (node (lf 5570224147) (lf 106115288670369) (lf 62129454063665) (lf 136351119769646)) (node (lf 121506840682651) (lf 14832738507) (lf 3293443) (lf 121506840682651)) (node (lf 1450125) (lf 999917878962176150) (lf 3260741) (lf 1450125)) (node (lf 101167352135846) (lf 15101321431) (lf 3383707) (lf 101167352135846)))) (node (node (node (lf 2617434119) (lf 136901614297241) (lf 893029) (lf 105563317338136)) (node (lf 3691175955) (lf 1745101) (lf 134706483716307) (lf 133053390143546)) (node (lf 1008894837687255184) (lf 132505178579089) (lf 3473695) (lf 1008894837687255184)) (node (lf 62125695688721) (lf 136904298930389) (lf 3293533) (lf 62125695688721))) (node (node (lf 109960827576454) (lf 102816351084699) (lf 1071983720075411622) (lf 117658213859356)) (node (lf 10330573028832560988180) (lf 5436416071) (lf 2039929) (lf 15435874371)) (node (lf 127005338427527) (lf 133605092909203) (lf 3440943) (lf 127005338427527)) (node (lf 63225878470707) (lf 14967005387) (lf 3506535) (lf 63225878470707))) (node (node (lf 95667109314694) (lf 12685107357) (lf 15973761194) (lf 16643981347)) (node (lf 10537361555) (lf 1486229663507824650) (lf 1999068) (lf 131956428636256)) (node (lf 11745452171) (lf 16443482325) (lf 3277117) (lf 11745452171)) (node (lf 7852171285) (lf 15101304989) (lf 3252619) (lf 7852171285))) (node (node (lf 12013707411) (lf 106115221553312) (lf 1657386792259289136) (lf 13087719478)) (node (lf 19193348118) (lf 183623811153990) (lf 3482023) (lf 19193348118)) (node (lf 1360113478899417126) (lf 53332287348821) (lf 3162443) (lf 1360113478899417126)) (node (lf 1515577) (lf 193520556802136) (lf 95667175669776) (lf 1515577))))) (node (node (node (node (lf 9518817198302440800262) (lf 66524816023607) (lf 123709890961569) (lf 117657408552976)) (node (lf 14161240211) (lf 811075) (lf 1085498367650955440) (lf 131953610063926)) (node (lf 88521223381137) (lf 6510223437) (lf 3457297) (lf 88521223381137)) (node (lf 96218744414351) (lf 66526963769429) (lf 3457359) (lf 96218744414351))) (node (node (lf 13355786375) (lf 136352328261784) (lf 1612345848116297766) (lf 126454038577176)) (node (lf 100615582834835) (lf 6912925767) (lf 134156727763122) (lf 123158187999296)) (node (lf 417827) (lf 1080987069898653896) (lf 3260709) (lf 417827)) (node (lf 11879702673) (lf 136904298930329) (lf 3490145) (lf 11879702673))) (node (node (lf 5033517067) (lf 102816283967642) (lf 136905372803303) (lf 133051376877596)) (node (lf 7969714099905612644488) (lf 14027399367) (lf 1693419988130136120) (lf 16241942642)) (node (lf 3825541159) (lf 6241853525) (lf 3277107) (lf 3825541159)) (node (lf 133603213598867) (lf 122060556353690) (lf 3342701) (lf 133603213598867))) (node (node (lf 7674566190327676371080) (lf 1581121) (lf 1974511) (lf 13087653934)) (node (lf 837755303000948874) (lf 6241755211) (lf 16376365244) (lf 16643981413)) (node (lf 102816082649227) (lf 1540279456911474758) (lf 3473729) (lf 102816082649227)) (node (lf 1396146674501828630) (lf 123709890928797) (lf 3506553) (lf 1396146674501828630)))) (node (node (node (lf 1204363) (lf 66524816023605) (lf 1013431976446263456) (lf 131951059927056)) (node (lf 116558702747794) (lf 1859779) (lf 7852679251) (lf 12482797626)) (node (lf 123705863938193) (lf 6510223377) (lf 3424537) (lf 123705863938193)) (node (lf 1071953480082833550) (lf 136903762043093) (lf 3293523) (lf 1071953480082833550))) (node (node (lf 11208417415) (lf 4094124059) (lf 128108608643271) (lf 10469269532)) (node (lf 118209782161559) (lf 127008023060679) (lf 66528306159669) (lf 133053792796736)) (node (lf 1368103) (lf 63227757764691) (lf 3211559) (lf 1368103)) (node (lf 12953460881) (lf 9150593986187708924056) (lf 3228003) (lf 12953460881))) (node (node (lf 11476885643) (lf 35738221977629) (lf 131957033582792) (lf 12482723875)) (node (lf 1269787) (lf 15638077641) (lf 136905574121688) (lf 14362124374)) (node (lf 7046897705) (lf 7852433429) (lf 3424567) (lf 7046897705)) (node (lf 3825639475) (lf 1810525) (lf 3482023) (lf 3825639475))) (node (node (lf 1812111379) (lf 175926223011888) (lf 1958063) (lf 126455514972206)) (node (lf 51131384569877) (lf 6241755149) (lf 3187075) (lf 133057014022256)) (node (lf 1450155) (lf 119311441748167) (lf 3178821) (lf 1450155)) (node (lf 101717107957911) (lf 14832803997) (lf 3277179) (lf 101717107957911)))) (node (node (node (lf 1105927) (lf 94300641405253634983526424) (lf 133056343859394) (lf 95667712540696)) (node (lf 3691192343) (lf 1745091) (lf 7718330419) (lf 12483076154)) (node (lf 123708011454617) (lf 62128917192721) (lf 3359007) (lf 123708011454617)) (node (lf 62125695688745) (lf 123709622509721) (lf 3490135) (lf 62125695688745))) (node (node (lf 84122371432583) (lf 11584825526706189451290) (lf 1071984270166999238) (lf 105563585773596)) (node (lf 963853893275631750) (lf 963880284776317062) (lf 16443662549) (lf 15033172035)) (node (lf 88859811084653856798556166) (lf 16309199059) (lf 3309867) (lf 88859811084653856798556166)) (node (lf 1466419) (lf 14832787659) (lf 3359079) (lf 1466419))) (node (node (lf 96216999387275) (lf 12953559227) (lf 16040681643) (lf 15435874339)) (node (lf 3959644179) (lf 8560262142083443769480) (lf 942139) (lf 136353804124246)) (node (lf 1342097980609806346) (lf 14832836821) (lf 3211577) (lf 1342097980609806346)) (node (lf 3825639445) (lf 15101305045) (lf 3277173) (lf 3825639445))) (node (node (lf 5570453523) (lf 106115490054320) (lf 1657386792527921232) (lf 102266795671606)) (node (lf 6936696433977169445004) (lf 13758980237) (lf 3326211) (lf 6936696433977169445004)) (node (lf 1548429) (lf 999917878962077846) (lf 3293509) (lf 1548429)) (node (lf 101167352135830) (lf 1827031) (lf 83572547584016) (lf 101167352135830)))) (node (node (node (lf 4764917767) (lf 136902151184537) (lf 958565) (lf 10201096216)) (node (lf 5838659603) (lf 116561924391106) (lf 134706483716275) (lf 136351925076026)) (node (lf 1008911880453062808) (lf 132506252353737) (lf 3490079) (lf 1008911880453062808)) (node (lf 35737416572945) (lf 123709622493337) (lf 3318163) (lf 35737416572945))) (node (node (lf 1138699) (lf 103366643826858) (lf 1908841) (lf 123155772080156)) (node (lf 10330573028832560988168) (lf 5973352521) (lf 66528306077753) (lf 15436636262)) (node (lf 127005875298439) (lf 16309182611) (lf 3457327) (lf 127005875298439)) (node (lf 92487031319405306755432466) (lf 14967005339) (lf 3539303) (lf 92487031319405306755432466))) (node (node (lf 1225023082331250700) (lf 12953559197) (lf 15973564586) (lf 100067235512366)) (node (lf 10537361547) (lf 1679563) (lf 1999036) (lf 133055940280416)) (node (lf 1433771) (lf 16443416725) (lf 3350935) (lf 1433771)) (node (lf 1499191) (lf 1810645) (lf 3375481) (lf 1499191))) (node (node (lf 10403111059) (lf 1597507) (lf 132506789224625) (lf 117659958689846)) (node (lf 19193348118) (lf 22415016010) (lf 3514795) (lf 19193348118)) (node (lf 1360113478899417126) (lf 53332287348809) (lf 3244363) (lf 1360113478899417126)) (node (lf 35737953558581) (lf 193520556802128) (lf 100065222246416) (lf 35737953558581))))) (node (node (node (node (lf 1138823) (lf 66524279136297) (lf 1013431976714764496) (lf 123154966773776)) (node (lf 14161436819) (lf 1630403) (lf 132506722107568) (lf 133053121708086)) (node (lf 106113677893785) (lf 7583965261) (lf 3490065) (lf 106113677893785)) (node (lf 1071953480082866342) (lf 66526963769417) (lf 3490127) (lf 1071953480082866342))) (node (node (lf 10134610055) (lf 1531963) (lf 1612345848116068390) (lf 131951596797976)) (node (lf 118207768879251) (lf 5839052807) (lf 1099011914909499570) (lf 12885729344)) (node (lf 811043) (lf 1008921229187940496) (lf 3309861) (lf 811043)) (node (lf 16174686383) (lf 136903761928345) (lf 3514795) (lf 16174686383))) (node (node (lf 10403045515) (lf 1548349) (lf 132506789404873) (lf 136349911810076)) (node (lf 7969822186296669536392) (lf 14564270279) (lf 1693419987324829752) (lf 16643981379)) (node (lf 3825606697) (lf 5973385237) (lf 3326259) (lf 3825606697)) (node (lf 102266796662930) (lf 122060556288154) (lf 3285391) (lf 102266796662930))) (node (node (lf 7674638256168252850312) (lf 35738222010417) (lf 16175194343) (lf 117659421818926)) (node (lf 1286173) (lf 6241787981) (lf 1958111) (lf 131956831289446)) (node (lf 12550791339) (lf 1540279456911474710) (lf 3506497) (lf 12550791339)) (node (lf 1396146674501730326) (lf 15101305037) (lf 3539321) (lf 1396146674501730326)))) (node (node (node (lf 1597579) (lf 35737953443865) (lf 1859683) (lf 133050571571216)) (node (lf 1237015) (lf 696397) (lf 7852679219) (lf 13087752250)) (node (lf 123708011454621) (lf 7583965201) (lf 3522841) (lf 123708011454621)) (node (lf 1071952929991475342) (lf 119311441764505) (lf 3359063) (lf 1071952929991475342))) (node (node (lf 13355901063) (lf 3959840811) (lf 128108608643239) (lf 95667980976156)) (node (lf 118209782145171) (lf 118210990497927) (lf 13724904574675183108148) (lf 136352327729216)) (node (lf 30239724216359) (lf 12470512451469814947906) (lf 3309863) (lf 30239724216359)) (node (lf 16174817457) (lf 14967087315) (lf 3260771) (lf 16174817457))) (node (node (lf 13624369291) (lf 1423171021246464028) (lf 136355080093896) (lf 12885426211)) (node (lf 1946378259) (lf 14027399305) (lf 136905574121656) (lf 126458199326806)) (node (lf 7046766601) (lf 14564368595) (lf 3473719) (lf 7046766601)) (node (lf 4094074931) (lf 53332555767837) (lf 3506545) (lf 4094074931))) (node (node (lf 3422724115) (lf 175926222979120) (lf 16040911023) (lf 131953073193006)) (node (lf 10478164998020038606868) (lf 7315496973) (lf 3227907) (lf 136355548954736)) (node (lf 1548459) (lf 999917878962176198) (lf 3195205) (lf 1548459)) (node (lf 101717107859607) (lf 14832738461) (lf 3342715) (lf 101717107859607)))) (node (node (node (lf 1543577607) (lf 106115288719513) (lf 827491) (lf 100065759117336)) (node (lf 5838675991) (lf 1679561) (lf 7718199347) (lf 126456320278586)) (node (lf 123708011454609) (lf 132506252353741) (lf 3408159) (lf 123708011454609)) (node (lf 35737416622097) (lf 136903762043081) (lf 3539287) (lf 35737416622097))) (node (node (lf 110510650499207) (lf 103916399648939) (lf 1071984270166999206) (lf 10469531676)) (node (lf 963870385950048390) (lf 1035937878814244998) (lf 16712114389) (lf 15033983072)) (node (lf 100617059360903) (lf 16309215443) (lf 3359023) (lf 100617059360903)) (node (lf 32439284441139) (lf 14832787611) (lf 3424615) (lf 32439284441139))) (node (node (lf 96216999387271) (lf 12685107357) (lf 15235375275) (lf 16107044899)) (node (lf 3959644171) (lf 1663051) (lf 25368084538) (lf 15033213024)) (node (lf 1342104577679573002) (lf 16443449557) (lf 3359035) (lf 1342104577679573002)) (node (lf 7852204085) (lf 15101305037) (lf 3309941) (lf 7852204085))) (node (node (lf 82814444134824463330082835) (lf 106115490054304) (lf 1657386792527921200) (lf 105565330604086)) (node (lf 8117414157133615939724) (lf 14832771277) (lf 3350935) (lf 8117414157133615939724)) (node (lf 103365905563788) (lf 999917328870719638) (lf 3342661) (lf 103365905563788)) (node (lf 101167352037526) (lf 1843297) (lf 85771570872336) (lf 101167352037526)))) (node (node (node (lf 4765048839) (lf 105565532897432) (lf 1892455) (lf 13087473688)) (node (lf 3691175943) (lf 1630279) (lf 134706483585203) (lf 12885450816)) (node (lf 1008911880453062800) (lf 123709085524113) (lf 3522847) (lf 1008911880453062800)) (node (lf 62126769446953) (lf 136903762026649) (lf 3375457) (lf 62126769446953))) (node (node (lf 1812045835) (lf 103366643826842) (lf 66528037642343) (lf 10469810204)) (node (lf 84122774184073) (lf 5436416009) (lf 66527500640313) (lf 16107044931)) (node (lf 100067236438150) (lf 8929188018558074372242) (lf 3506479) (lf 100067236438150)) (node (lf 102816619585683) (lf 14966939803) (lf 3211625) (lf 102816619585683))) (node (node (lf 1225023082331250696) (lf 1581245) (lf 15168258218) (lf 102266258800686)) (node (lf 12550643867) (lf 1663115) (lf 16376365244) (lf 136354475212896)) (node (lf 12550758539) (lf 1761367) (lf 3375425) (lf 12550758539)) (node (lf 31339772796951) (lf 1810637) (lf 3424633) (lf 31339772796951))) (node (node (lf 12013723795) (lf 581699) (lf 132507124957392) (lf 123157516910646)) (node (lf 2342938) (lf 22415016006) (lf 3547567) (lf 2342938)) (node (lf 166029477404714) (lf 66526963769431) (lf 3342667) (lf 166029477404714)) (node (lf 66524279136309) (lf 193520556769360) (lf 102264245534736) (lf 66524279136309))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19a2379c33706dd 0x118a37ac6070336 0x684330441b8836 0x66430046f78336) (w 0xbea37bc6f70bf6 0xb2c14e46f98616 0x1bf637b847a8df7 0x157c37fc5f30b69)) (q (w 0x17cc28a47018852 0x3f4382c55f0e07 0x1c262f0853a8e0f 0x1c2e36c843f0dbd) (w 0x189a386c5f30abd 0x1c3e37786db0712 0x14622b4c4ff0ad1 0x159a388c5b70bc2))) (q (q (w 0x1c4e28e826f09fa 0x177a38ac0cd047d 0x1c662b187178bc2 0xeb238dc26f0986) (w 0x13fc2f3471d8596 0x10d238fc51f098a 0xe6414e47218826 0x1c962f985368e47)) (q (w 0x1c9e2ef85e10b41 0x1cae262872987fe 0x167a396c43f0981 0x1cc6080872f8e06) (w 0x1312399c5f30bb9 0x167a39ac4f90bbe 0x1bfc2ee47378be6 0x1ce621f872d0846)))) (q (q (q (w 0x16e22abc5f30aad 0x1c3429b473b89f6 0x1cf639985488e1b 0x1bea39fc1fb03e9) (w 0x17cc2e4474185e2 0x1d1639384c48e87 0x147a3a3c59f07fd 0x1d2607f851f89fe)) (q (w 0x118c2b885db0b85 0x169c28344638522 0x1d2e0b3818e8a0f 0x3343a6c1510481) (w 0x145429b80ff02fe 0x4dc0fb474f8a02 0x126c22c47518152 0x1d5639285c88ea7))) (q (q (w 0x9ba3abc0cd0481 0x173428d47598332 0x92c321475b8a7a 0x1d7e14684588ebb) (w 0x2ac1ba47618512 0x1bf621f86fc8ec7 0x9bc1ff84bf08f5 0x1d962af859f0b92)) (q (w 0x150a3b3c1c50025 0x8140f145438bd2 0x62c025845c8ed3 0x1db63ad80fe8ed7) (w 0x8ac116876f8306 0x1c5612387148ee3 0x157c28d826b01fe 0x14dc29e850109f6))))) (q (q (q (q (w 0x14de04a81008a03 0x1a923b9c16f09b9 0x1a923bac1070212 0xd3c3a0477787b2) (w 0xf1c1e284090816 0x12c4252474187e2 0x9b438281008ef3 0x1df622584cc8ef7)) (q (w 0x16923bfc6b30025 0x1e0e2b387818b4e 0x17342c2478587fa 0x1e2618e840c8f0f) (w 0x14fc2c3c5a70b0d 0x1e3627c854c8f17 0x15623c7c72f07f9 0x1e1413645598be2))) (q (q (w 0x1e4e35080128f23 0x4a3cac6b70025 0x5c413d47978d1e 0x13dc2bb479984ee) (w 0xa723cdc5290522 0xf9e1f3879d87c6 0x1c8a3cfc25f09c1 0x13ec29e438f871e)) (q (w 0x1c8e2b281810a7b 0x1e86007801101c9 0x1e8e144828b0785 0x13122a4c5f30a91) (w 0x15242af47a58e32 0x154627e85508f4f 0x16423d4c51d03ce 0x1eb628c87ab8bc2)))) (q (q (q (w 0x17cc2c747af86d2 0xda43d9c5dd0f63 0x14563a185148f6b 0x17423dbc78d0a31) (w 0x7a23dcc47b09fe 0x2da3ddc51d0aa2 0x19ec00940b780fa 0x13fe27f85408f7b)) (q (w 0xda43dfc7ab0b05 0x56c0c547c185fe 0x19f410286d48f87 0x4e40fc47c58d46) (w 0x1f261ef829c8f8f 0x19fc33e837f0d11 0x1f363d8859e8f97 0x1b7a27ec4fd0a39))) (q (q (w 0x147633f86a5040a 0x4ac2aa85eb0a45 0x3ee3d780fa8aab 0x14940de84f10a89) (w 0x15162b6829089e3 0x13de09584f70a51 0x75614881d50aee 0x7ac0098047031d)) (q (w 0x564120823d0106 0x1f3e25884d08a53 0x8f23e8c0e30481 0x1f4e128827502da) (w 0x167a3eac255047d 0x1e0c13647d78e4a 0x1f6e19c83728fb3 0x1f76143828b06ed)))))) (q (q (q (q (q (w 0x116a3efc16708b9 0x1c8c13647e18826 0x1f962f985808fc7 0x1fa617f87e78b3e) (w 0x109a07cc7b701f1 0x12c426647eb8b6e 0x1fbe3c3851a8fdb 0x13e43f547f185fe)) (q (w 0x1536384854c89f3 0x1e62384c1af04f1 0x1fce10b87eb822a 0x4023f8c7f10201) (w 0x1fde33387f58f5e 0x10e23fcc5e10b05 0x63a3fdc13908de 0x92c32047fd8272))) (q (q (w 0x92c34d47ff8d2e 0x10fc21348018c8a 0x201638981009007 0x1b9410ac5550429) (w 0x201e33280128aab 0x1a8a404c7dd0025 0x1d6c08047c18f82 0xb34227480b8302)) (q (w 0x1902406c4830902 0x7d2320c69701a6 0x172a407c0a5037e 0xdfc339481189f6) (w 0x5bc22e48138cce 0x205e0cb826e902b 0x10022e9c5f30ba5 0x157c13544018e4e)))) (q (q (q (w 0x15362a681829033 0x148440dc5e909d5 0x130a40ec12b000a 0xe24262481f887a) (w 0x5fc386826c9043 0x13b427580049047 0x79c39e84c689d7 0x80c102862a89db)) (q (w 0x209e1028660904b 0x91c3a648298cba 0x20ae10484c48e9b 0x1004410c2091041) (w 0x4c421444018712 0x1340278460905b 0x1240258460905f 0x1d563aa81809063))) (q (q (w 0x131a419c20504dd 0x1d0c2c04835887e 0x13ec2b2474388f6 0x20de25584da89f7) (w 0x137a27dc4fb0b95 0x1b222e5c4ab048e 0x1f2241cc6a1040a 0x20ee1e187c987ba)) (q (w 0x9ac3d3c7a703c9 0x25407c81e4907b 0x29c1b840f98412 0x137a41fc011071e) (w 0xf12420c3cd0956 0x5c40c5484381c2 0xd4c19f484582de 0x212612384e0908f))))) (q (q (q (q (w 0xf2a425c35b09c1 0x162a426c2890516 0x10f4211458b8bd2 0x15ee2f4857a909f) (w 0x1832428c25509bd 0x664429c66f032e 0x1bdc429485582f2 0x215e10486ae90a7)) (q (w 0x16da42cc3370795 0xf5c14e485b8bc2 0xb4018837690bb 0x21861aa829c90bf) (w 0x11fa399c7330b01 0xe4414e444f889e 0xe8414e48638716 0x219e1c184c490cb))) (q (q (w 0x1332434c43d09a5 0xb7c1e5486b889a 0x21be29e817e90db 0x7e22a0c7b90a81) (w 0x187c00947b98282 0x21ce3c681e490e3 0xa44002881b0ad9 0x21d611182769037)) (q (w 0x7e243bc31d0539 0xbdc20448798382 0x704122487b881a 0x21fe128824090fb) (w 0x10223cdc79b0255 0x136a440c40b0596 0x1f641fd488386ae 0x169e2d385ce8fb3)))) (q (q (q (w 0xf1a2e7c33706e5 0x1d8a442c3df05ba 0xe041fd4763871e 0x22261ec84de910f) (w 0x222e1bb82c706e5 0x123c278c4f10255 0xcdc376488d83a2 0x11ac3f0488f89aa)) (q (w 0x3f43d683668fc3 0xf2c17983c49123 0x225604b80fc9127 0x128244bc1c10951) (w 0x1edc08048998826 0x1e94135489b83ca 0x102408683288f4b 0x227614d8299080e))) (q (q (w 0x121244fc4570489 0xffa450c4e7088a 0x9da451c3690f9a 0xe7414e48a5820e) (w 0x10f424248a78746 0xe6e1cd88649153 0xffa432c31710ed 0x22ae07f88778e5e)) (q (w 0x34c07e48ad861a 0xe2439484c6915f 0xe043d74729887e 0x1692458c895012e) (w 0xc2c1fe45a58b4e 0xffc3f382fa8b4f 0x7942a885949167 0x165612382408aa3))))))) (q (q (q (q (q (q (w 0x79245ac1b503c9 0x1eb408048b78f6e 0x3f245dc3671173 0x28c07d48bd90ee) (w 0x23061f88668917f 0xffa461c16b10f9 0x94c45248c58612 0x15de2bb8290918f)) (q (w 0x103c23048c9860a 0x102408983289197 0x1032466c465080e 0xadc1b748cf8226) (w 0x154e2b5855291a3 0x234e1b7802f06e5 0x235623a85a507f1 0x7da468c8d311a1))) (q (q (w 0xfea46bc031005e 0xe4c43548d986f2 0x23761c9840691b7 0x7cc0fa802d0281) (w 0x23861a9886a91bf 0x3f2471c2a506c9 0x33444a48e58146 0xe6c47048e7878e)) (q (w 0x17a42b648e1853a 0xa722b6c2910b56 0x119427448e9866a 0x23b621f842291d7) (w 0x23be2d087ab06cd 0x23c621d802f03f1 0x13a2479c30b07f1 0x15c414848f588d6)))) (q (q (q (w 0x10dc01882b48ae3 0x114421a48f7886a 0x23ee22284cc91f3 0x136a47ec21903ed) (w 0xf5c1e148ff8962 0x1f2447f490185ba 0x241604b86149207 0x1f361b487cd07f1)) (q (w 0x240a483c1610cbd 0x2b41d649098cca 0xa42485c36f06ee 0xf3426d45758aea) (w 0x17cc2cf83f9121b 0x108c39c85b50956 0x19bc185866d087e 0x243e1e688368e73))) (q (q (w 0x167c2ee83f90e5a 0x244e109826a9223 0xa7448ac2dd1075 0xe1423149178cca) (w 0x17244888475070e 0x244621f866b0cc6 0xfe448cc7270981 0x138426e83cd0956)) (q (w 0x16d42f989109237 0x103c152830b0846 0xfc416e866908b2 0x245c27383f50cce) (w 0x19bc4848673087e 0x199414e82e10cda 0xdcc053861485c3 0xff2488c3790712))))) (q (q (q (q (w 0x247617e89178fce 0x5b4241491f861a 0x173428d80fe9243 0x248e17f85858b0a) (w 0xc0c17b83c9019a 0xfd433382a51242 0x119416e845d09d2 0x24963f483fe9243)) (q (w 0x199414e892105c1 0xd541e142e18cda 0x249e07183ca9243 0x1982494c3dd11fd) (w 0x25c451492b84be 0x792497c615125b 0x24a417049318146 0x24ce232844e9253))) (q (q (w 0x1cce37c87330e59 0x119422783031165 0x204c15287330cde 0xf0c16b88d10cce) (w 0x19b449486730cca 0xb841ad83570956 0x24de33288d0926b 0xe0c04b87b50981)) (q (w 0x19bc30a82a5087e 0x199c2748465119a 0xa6c49a8669126e 0x12ac33689290ce6) (w 0x1ed6170835b06ae 0x1284466c4530785 0x1ed417084e906aa 0x19a440988f2926b)))) (q (q (q (w 0x167c1e183cd07aa 0xa9421185b50be6 0x23443378667087e 0x19b4332846508a6) (w 0x103c494867305c2 0x1ed649a87b50942 0x13a2479c3dd09b5 0x23b433747b58f6a)) (q (w 0x1fe42db49358cda 0x12d41f184da8b6f 0x1284207873887c7 0x16d239cc66d054a) (w 0x108c1ff87378e6e 0x6c43368481087a 0x1ce42278303064e 0xa941f886691026))) (q (q (w 0x139c339866d0536 0x1ed4250840f0cce 0x22ca39cc2e11252 0x1ce23fcc45905ae) (w 0x1ed41fa82e1096a 0x64421e848085c3 0x1ed61f384da8e73 0x13a2494c2a50df1)) (q (w 0xb7414e493787e2 0xb8423589369273 0x204c21e84c09277 0x24f6339866511ee) (w 0x234c49fc07f0025 0x177449e83f506e6 0x199437c85810be6 0x23e414f866f05ae)))))) (q (q (q (q (q (w 0xc0c1ff458180a2 0x17840b685a10906 0xfd4409893d0bbe 0xd5c259858109d2) (w 0x12a425084ab0cd2 0x11ac20984590fc2 0x199449c893b05c2 0xb84235841308b2)) (q (w 0x1606222847e85c3 0x21742efc33505c1 0x45437e493b8cca 0x185418183190dfb) (w 0xde41c184070812 0x17342e4859306ca 0x24d42da85b90be6 0x24ec19b8667054a))) (q (q (w 0x19b419585df053a 0x1994170840f09ce 0x239a2dac4650cde 0x16442f0851907ae) (w 0x199c30a82a506ca 0x236c4708379074a 0x114c2da867310d6 0xb8419586650936)) (q (w 0x16d623284e70cda 0x1ed22dcc7b306c9 0x7ca24fc665093e 0x248a2efc1f5005a) (w 0x19b415284070606 0x185246dc0cd07ae 0x1cb433983a5112a 0x17cc2f085dd0a32)))) (q (q (q (w 0xde41b2858f0b22 0x127c25184ab11b6 0xb741eb83c7019a 0xcd4333829d054a) (w 0xb841958665066e 0x119433784e70cda 0xa3420a449f8b6a 0x1ee03d808c882b)) (q (w 0xad215cc2870571 0xa2c19f42b5850e 0xade14382b6867f 0x214a2c7c3f510b1) (w 0xa2c423459184ca 0x17ce1f988dc8b6b 0x11020aac12302a9 0x107425744418832))) (q (q (w 0xaae13f82aa895f 0x55a16dc28105b5 0x106422141578246 0x6f609281bc8887) (w 0xcc2099c1210265 0xa0c19743318506 0x4d60908134865f 0x1552208c1270821)) (q (w 0xf9444e45558cb6 0x214e20e888c908f 0x12279c4f30009 0x13bc00244f589ea) (w 0x1de2858076800b 0x4aa277c5210255 0x1494095450b8a46 0x4ae293812a8a43))))) (q (q (q (q (w 0xa42291c56f0521 0x17b426b42918ae6 0x135e2f784d68a4b 0x1da289c5f10a25) (w 0x178428640778be2 0x14162e685048a1b 0x143a284c56b0a11 0x17a42d5450f8ad6)) (q (w 0x15ae2f485788a4f 0x14ca295c5e90a55 0x17ac28545338bd2 0x148e2f585228a17) (w 0x122b7c5db0b59 0x176c2b840058bb6 0x15ce2e385ae8ae3 0xa42290c5c70a41))) (q (q (w 0x16742c642918b8e 0x16362ce859a8af3 0x15d2279c59d09e5 0x157429845758b3a) (w 0x151e2ae85468a63 0x104227ac55d09e9 0x4a208c417050a 0x19440094417851a)) (q (w 0x166e13e80128abb 0x4a2cec6b90025 0x1b1400945ab8d7a 0x16be36080128b5b) (w 0x4a2e3c6390025 0x180c00945cd8d92 0x178609288528bb7 0x17a633288e905c1)))) (q (q (q (w 0x24da2dcc5b90e59 0xb7422c449f893e 0xfc447a849e8bd7 0x17b6125826a893f) (w 0x20600480810f71 0xd9a2f7c56904d9 0x131a2f8c4c50f66 0x79231cc5190e2e)) (q (w 0x1efc18046b98aa6 0x214e051889a8f67 0x13a242cc5850601 0x27427a488d88ce) (w 0x23ea44ec1010142 0x97413c48db8966 0x238618182fc91bb 0x16ca473c13d03ed))) (q (q (w 0x43420548e989ea 0x131a1f4c3e90632 0x10f438cc26f0e32 0x23ee241847f0322) (w 0x10e249dc51f0201 0x161417e493d825a 0x201a4a0c30f0b0b 0x9542704943827a)) (q (w 0x12ac12387a4928b 0x25c448494789c2 0x252e15983769293 0x9aa4a6c29f05f5) (w 0x2642f8494f8ad2 0x1e76332879c8be3 0xdd24a6c94d06dd 0xa40094951811e)))))))) (q (q (q (q (q (q (q (w 0x17c610485f092a7 0x22ea4aac5750b81 0x13124abc383012e 0x17744acc26b0b96) (w 0x256e2cb87b10ad2 0x257628585bf0881 0x201a4afc2a501f5 0x13c1b988d300fa)) (q (w 0xccc4b0c3c3078a 0x1464246873492c7 0x131239ac8951292 0x24da248c1e50922) (w 0x1e1c470496588ca 0xb5c06680ff0a36 0x1e7420383c3078a 0xd4c26d48e187e2))) (q (q (w 0x1e74332829d11c2 0x95426a865e91c3 0x84c39a49679112 0x259c3304735819a) (w 0xde41f883c50e6a 0xe741ab86670c2a 0xa74470838b069e 0x19c4339879d0cca)) (q (w 0x2ac4034735893e 0x94413c483f907e 0x12dc26d48e1835e 0xa743ce873512cf) (w 0x3341e347358cca 0xf0a4b4c2d70f3b 0x25b6195896b85ae 0x13ee13784fb08f5)))) (q (q (q (w 0x2024b7c2a50845 0xac1bb4081810e 0x25ce25c84da92e3 0xa724bac14d0881) (w 0x220a1f7c3ed07de 0x111c21a488386aa 0xb24162847e92ef 0x120c166848092f3)) (q (w 0x1c86235872092f7 0x11ac4bec41308b1 0x131c0eb84ae92ff 0x6c419349818982) (w 0xa6c232847f0902 0x130421e89730532 0x260e33984db0956 0xd941b480730661))) (q (q (w 0x13840b787e080e7 0x120c0d885fa8663 0xffc2fdc303061a 0xfdc4c185e50f02) (w 0x13124c2c813079a 0xf4a4bac4c112ea 0x13a22ccc5710b32 0xd5c4b1498787ea)) (q (w 0x258e1fa84db12e6 0x11fa17ac2f500c9 0x2c44a5498988ca 0x11d417584629297) (w 0x5bc22d42eb887e 0xfd419b896088c7 0x9ac3c183fa88eb 0x253e4a785a892c3))))) (q (q (q (q (w 0x163a1b8c83f06e1 0x2b42e7483f81ba 0x1d263a485a89317 0xf341e280cd1155) (w 0x250e4078942931b 0x197c436c0e310d9 0x250c21c498f89aa 0x131426081fb087a)) (q (w 0x10f449e87689323 0x20a426284c7091e 0xb7c1e348298cba 0x11ac414493d81c6) (w 0x123439648298cc2 0x16843d8871706ca 0x1cec49a49938b3e 0xd942dc85930916))) (q (q (w 0x264c1fc898d0656 0xa94475866f0616 0x199c33988f50cda 0x17ea2dcc6711026) (w 0x139c4c245fb89ce 0xec40b0845c930b 0x168438b8983131b 0xfdc2fd898507f2)) (q (w 0x19c426a865f1026 0xf222fdc5b909ce 0x26424c1c0e305be 0x261626a865f106e) (w 0x260c4c289451051 0xbfa414c4d50cbe 0x1f9438b8829053e 0x16a42cf85a10aa6)))) (q (q (q (w 0x261618583cd07fe 0x13140fd894303ed 0x23c051848d0cba 0x20a414f87cd06ca) (w 0x154c26a865f1306 0x1c5c2cf87b10b52 0x241a414c3f90b42 0xec4338845d09aa)) (q (w 0x199c33989851052 0x16e427386711026 0x20a62fd866f0616 0x25c483c73107fd) (w 0x6d424c49438616 0x5ac2308245081e 0xa7c32e88371322 0x1c5c1b383650146))) (q (q (w 0x167c2d087b10ba6 0xebc1dd83bd07fe 0x250c30a88290656 0x19cc2fd866f0616) (w 0x135432f88130cce 0xef62dc84e70ce2 0x116414c83b112e5 0xc0c185866f089e)) (q (w 0xa943fc841509ce 0x139c1de866d082a 0xef640986670b72 0xd9a227c2d705f9) (w 0xac421d4499891a 0xcc41de42b1827a 0x10ec16484368663 0x25f41d884e88b73)))))) (q (q (q (q (q (w 0xef419885d388d6 0x23c28f80fc8663 0x7ec3a283f88bf7 0x19bc25581f30616) (w 0x225c44684a50866 0x8fa219c4e90382 0xfea3a2c4a509b2 0x12ac39947f991de)) (q (w 0x13a4232866f09b6 0x1cce33683c305ae 0x19bc270817112f5 0x33407f48298616) (w 0x16a41e4851f11df 0x20a445983ff05ae 0xa94170873309ce 0x204c1de83310cda))) (q (q (w 0xfe2399c6730cce 0x260e152830b0fd2 0x19ba4c2c0df047d 0xf344c8c98311d6) (w 0x199c40983310cda 0x92c3ec49938e66 0x26540d78660932b 0x2656232897b0322)) (q (w 0xda2427c84f1311 0x7043d8865d0146 0x197c1fd87450b3e 0x1f241f0862f132a) (w 0x260c33789930766 0x204c3328733079a 0xcc433682a5077a 0x119441447338cce)))) (q (q (q (w 0x17a449482fb0cde 0xa941e3888505ae 0x11943a984da8e8b 0x20a618582fe8ea7) (w 0xf043a989838cde 0xd942c987870e8a 0x1d1633682a50656 0x1d4c49a840f08b1)) (q (w 0x19cc3a284e70776 0xd942c9873b077a 0xa9440987330656 0xeee33383310cda) (w 0xeec1e683af1321 0x199c198866d0e66 0x23c1bb43319026 0xb5c45988bd053e))) (q (q (w 0xfd41e283c3019a 0xef64b183308777 0x19ba399c2af06e9 0xb2c168830b1312) (w 0x11d41bc82e10776 0x8e427043bb866e 0xcc41dd83bc8e8b 0xef64bc836e8777)) (q (w 0x1d4e232899506f2 0x176420d828f1301 0x51c0eb84f70b8a 0x1c5c23d872d098e) (w 0x23542d185a11022 0x3f20ebc43f07f2 0x23c069828f8f1e 0xc2c0eb837906e6))))) (q (q (q (q (w 0x19b431787530cde 0xcdc2e987c907c2 0x19ac33284d50ce2 0x17161e683f50c92) (w 0x174e16582d11311 0xcc4317c3f511d5 0x95441381328ea7 0xaa4277891b0a56)) (q (w 0x131c49a8425028e 0x10fc24584ad08f6 0x19ac47a866d0e5a 0x1c5c337830b0c92) (w 0x168c2d086ff1022 0xc2c256c3f90b3e 0x245c37c478f8cde 0x201c07083cb05ae))) (q (q (w 0x18541b8829f055e 0x263c3c783790712 0xdc6337830b07ea 0xc2c33883cd0959) (w 0x154c45a44ad8cde 0x5ac3b188068f1f 0x199447a841508be 0x10540b5845e9027)) (q (w 0x204c15782ad100e 0xed425683890c2a 0xf7c3a983710672 0xfd433286710f92) (w 0xeec2e2865f079a 0xef21b8c6730662 0x7921dec4650ba6 0x6d40e0865d0412)))) (q (q (q (w 0x19941de87c8895b 0x19723a9c33707ea 0x1cb4200866d0866 0x1c5c25684a50956) (w 0x18542d485a10aa6 0xde41cc808f07f2 0xc2c1e6836f06ee 0x192433581d68803)) (q (w 0x75e337866d0616 0x38c219c2df0b1d 0xab40eb8911100e 0x19bc3e48401055e) (w 0xdc424483370ea6 0xeec1e685c50cbe 0xcc4339866507ea 0xf1c042833e83af))) (q (q (w 0xf5c16e89010663 0x102a1b8c3f10536 0x1c8433643bb90ca 0x12b60b082408803) (w 0xc5c39a45c584a2 0x25ca324c407063a 0x19a439a866b8536 0xa644b9473583ae)) (q (w 0x75c33483d90e6a 0x127c1ec88808e6b 0x1d4e0eb86690e6a 0x2622403c1c103e5) (w 0x1e40464813888e 0x1d4a03cc0c90196 0x32e0eb866907e2 0x9aa3a9c1d71181))))))) (q (q (q (q (q (q (w 0x174c32445cb8b96 0x19a439a849f0ea6 0x172437e464983ae 0xbfc04b87e50c2a) (w 0x1c8433682a50fe2 0x192433780cb0ce6 0xc7c16282cd0606 0x75c3348735093e)) (q (w 0x75c33483f1080e 0x32c23a86668197 0xa943fb40cb8e6a 0xe443338379012e) (w 0x127c06583a30c2a 0x10040eb86690e6a 0x127c06582c705a2 0xf640eb86690e6a))) (q (q (w 0x9aa065c1d70cd2 0x15ec2a241d783f6 0x192615282fe8803 0x112c4c446fd8616) (w 0x1cd6181830b0cde 0x120a3a9c21904e9 0xc409f47f18366 0x7e23fbc437086a)) (q (w 0xcac1e148278396 0xe5c1c6829c916b 0x10d416388f6871b 0xe9c1cf829c9183) (w 0x235610e827a873f 0x1bee1aa82f70df5 0x244616b83b51299 0x1382198c3310785)))) (q (q (q (w 0xfd447a491b902a 0x253610e84d2926b 0x13824b1c0db0789 0x964270498f84c2) (w 0x11ac4c688f49323 0x7224c9c991131b 0x265611e82410106 0x19c426a89910cbd)) (q (w 0x26660b0845e932f 0x1f944c986490cd9 0x1f2439a83fd0b3e 0x266e1e680cb0cca) (w 0x199c1fa89111331 0xff42cf87e51336 0x265c1e687c90e6a 0x19a43328993082a))) (q (q (w 0x32c33884d50cbe 0x264e23584149223 0x24b4152898d0cd9 0xe9c1cb86150cce) (w 0xde44c887c90e6a 0x19a426a865f1222 0x1cd633880cb0cca 0x197c488c3d91321)) (q (w 0x197e39a867109aa 0x7e239ac39306e1 0xc0c450498d837e 0x266613184e0932f) (w 0x26224cdc43d1311 0xdb4170499d90ca 0x104c23582c71182 0xdba1b6c6650e42))))) (q (q (q (q (w 0xcf425448c18592 0x268604a80fc933f 0x239a4d1c3df11fd 0x70411f48e78152) (w 0xfd446087c8934b 0x11d63328475066e 0x32c19b839705c1 0x11944c146658cbe)) (q (w 0x1cec211840f08b2 0xa941b285930f0e 0xcac16e897f0cda 0x10f416882e10bd2) (w 0x199c32f83790cd2 0xe9c49745e98cca 0xbfa460c37905c2 0xcac1b285930f0e))) (q (q (w 0xde4334830b1182 0x17a41b6866d054a 0x1994333865f0196 0xb841d389049183) (w 0xde41b283690656 0x24161bc83fe85c3 0x1684482830308fd 0x19bc23282e10f56)) (q (w 0xdb433682a51182 0x199c32f86690196 0xe32170c5e90cca 0xbdc241436d9346) (w 0x15b62b684108bd3 0x24aa332c1710479 0x15a426e824704d6 0x19b60fd83f90b52)))) (q (q (q (w 0x7ec123878504d5 0x185410e866109ba 0x11d4333866d0702 0x133426886690616) (w 0x32c32f82e10962 0x1334225890888eb 0x32c32f82e10962 0x23fa170c4750cde)) (q (w 0x32c32f82e1079a 0x11d6128827485c3 0x40230ac7030201 0x149c2774669811e) (w 0xf64203466d8822 0x12c426682cd0cdf 0x32c32f849f0742 0xfc417040cb85c2))) (q (q (w 0x12dc43540cb8196 0x11140a042e18532 0x1f244b3829c893f 0x3fc068889c8cbf) (w 0x22763d8836490d7 0x13da393c72707f5 0x28c08048c1833e 0x242610c8276920b)) (q (w 0x9e2179c2f310c1 0x38c461492b835a 0xcec0578372925f 0x260e19a84a092cf) (w 0x268e2e988830539 0xf124d3c1c50489 0xcd426f84a70472 0x15d42eb44a7896a)))))) (q (q (q (q (q (w 0x26a61bf83fe8baf 0xffa4b1c33d12c5 0x76426149199232 0x16962d2847a9357) (w 0x13324b9c3e712e5 0x226a4d6c4db0df6 0x16941ff49af812a 0x26ce20884229363)) (q (w 0x11ea4dac40f0849 0x26e640889b78616 0x23e24ddc7810b4d 0x5ac12048f98826) (w 0x26fe0b28240937b 0x51c174834703a9 0x1a22077c0f101de 0x59c12241478426))) (q (q (w 0xba618683fc83ab 0xd1e1c4821312c1 0x13d2386c70d02fd 0x13ba4e0c0d501ae) (w 0xc6c24149c38326 0x271e0c9812a938b 0x13da4e4c30d0bf9 0x37c12049cb8422)) (q (w 0xd5c1a784a0939b 0x273e12d84e0869f 0xd3a4e8c1670481 0x69c0c549d38826) (w 0x21761aa885c93ab 0x275e1e380850785 0xbf23fac0970fe9 0x175c4c049d98fce)))) (q (q (q (w 0x26060d688dc8baf 0x1c624edc1c5047d 0x267a38cc199087e 0x277633d87bd0ece) (w 0x277e12080830479 0xf124f0c1710905 0x4b40c049e38f92 0x10f409684ec93cb)) (q (w 0x20324f3c4350876 0x15040c049e9834e 0xc9e17883268a83 0x27ae14e83550789) (w 0x12a24f6c1f10489 0xb1c15b49ef838e 0x27c61bb8373056f 0xcdc25449f38672))) (q (q (w 0x27de19b89ee93eb 0x7da4f5c89313d5 0x4fc21d49f98272 0x27ee1f0863a827f) (w 0x209a4fec2ad0539 0x66c2ff49ff8282 0xb4416483749403 0x157c2a481e29407)) (q (w 0xf061e08376940b 0x1162490c4531241 0xac15b4a0788ca 0x10ea15bc37706e6) (w 0x27aa504c0290056 0x1f741bb8373055a 0xcfc1a883c6855b 0x54c40e4927924e))))) (q (q (q (q (w 0x282e09886d893d7 0x283614e833513c5 0x11fa454c3031151 0x8dc22f4a0f8896) (w 0x71c26d84dd076a 0x12c425184a1010e 0x28461878922846f 0x19fa509c30f08f5)) (q (w 0xc3c3034a0b9416 0xc2c4ec83fe942b 0x285e15287f493b3 0x113250cc0a306cd) (w 0xf5c1e34a1b85a2 0xc0250ec3f105ba 0x1ecc1b24a1f8f0e 0x34c3214a21854a))) (q (q (w 0x119422d4a238d32 0x289e19b84a0944b 0xc02514c30b05f9 0x28b63738a2b854a) (w 0xa9449484f90b05 0xd94249842289f3 0x124e15287b10dfe 0x254a29ac4f30a69)) (q (w 0x254e0c58187008e 0x564517c24113be 0x13741ad84b89463 0x4dc05481f89467) (w 0x27a623489e8946b 0x131251bc469030d 0x5bc11f47278e4e 0x16e415a4a39848a)))) (q (q (q (w 0x28ee209843a856b 0x28f635482a50d45 0x264251fc413086d 0x10ea519c2591466) (w 0x1f9c1ff4a41853e 0x290e0e4823c8fcf 0x12e2522c2591329 0x5740c744b99096)) (q (w 0x2276152889c9097 0x11b4523c15d08b5 0x56442282409493 0x293618583fe9497) (w 0xffa19dc33b13e1 0x11ac21c4a4f861a 0x294e024824094a3 0x1d2a52ac4b109b9))) (q (q (w 0x59c230474b88da 0x1f361c087cc94af 0x29661b988d30165 0x4ee504813b0319) (w 0xa72502ca0504d1 0x63218cc319063e 0x139c504c027005a 0x296e0fb81f3127e)) (q (w 0x275252ec7c909c1 0x57451249d588da 0x29860e1841514bf 0x298e16f80dd078d) (w 0x1efe1b287bf05f5 0x16a42b4884904d9 0x119c2404a6587fe 0x11944bd4a67888a))))))))) (q (q (q (q (q (q (q (q (w 0x29ae02780e494d3 0xa72536c865080d 0xb1c3904a6f8642 0xfd41564a7185a2) (w 0x1e2e3c58180855b 0x13822f8c3830be1 0x98c2724a73879a 0x7ca53ac3ef09cb)) (q (w 0xe0c30c4a778432 0xe0c30b4a798d3a 0xe0c3114a7b8d12 0xe0436f4a7d86fe) (w 0x188253fca7d0c56 0x109a540c6cb0712 0x20445094a83854a 0x29fc54086d4950b))) (q (q (w 0x2026404877e950f 0x23423fec46f0ff9 0x1b72544c36f0592 0x9d2545c6290702) (w 0x2a3e0d18a8d84be 0x72a548c049030d 0x2a4e0fb81f300fe 0x1aba54ac46d09d1)) (q (w 0x5a43b54a9786fe 0x636548818c82d3 0x1dae14b88a70f11 0xf12548c46f09d1) (w 0x94c13b4a99879a 0xc2c3424a9b843a 0x2a7e0698630953b 0x1e42550c8630819)))) (q (q (q (w 0xe4442e47918496 0x1bce1fa86f290bb 0x1f7a551c4650bd5 0x119c2c047df88da) (w 0x29f653e8a808b03 0x2a6a179c28905e5 0x12d44794a81820e 0x27560ae89d491e7)) (q (w 0x5a254dc4650901 0x2c3b1416988da 0x24b61c0892c8ec7 0x129a552c28b1205) (w 0xfc448044a787ba 0x23e623588f89203 0x2a9e152830d05fd 0x3924b8c02712e1))) (q (q (w 0x9d2003c0070012 0x7c09940e58446 0x4ce18685f6803f 0x2aa600780110f25) (w 0x2aae23481391019 0x4a556c02703ed 0x56e55481c302b6 0x10de21b85b908a1)) (q (w 0x1bc2228c16d0fc1 0x10ea554c6e9087e 0x1f405942b5856a 0x2abe0ae8a368877) (w 0x1e5a558c3f1078d 0x1f411f4ab38022 0x2ade25c84dc956b 0x8f255cc3d909c1))))) (q (q (q (q (w 0x68c23a4abb82a2 0x2afe187860e957b 0x19f22adc5210ab5 0x10fc2614a7b94f6) (w 0x59c2368a2e9583 0x2b1619b88d29587 0x33e06880cf09e9 0x9da049c09309e9)) (q (w 0x95c1204ac784a2 0x2b2e02b818e9593 0x264e22e899308bd 0x7d2566c1c10479) (w 0x2b3e0e08807005a 0xddc3ee82c710c1 0x2b34519486186e6 0x1342568c25102c2))) (q (q (w 0x2932569c4b706aa 0xa45564ad58f02 0xb3416584d2955b 0x2b66236846095af) (w 0xf2254cc32b1531 0xc0c17f4adb88ae 0x2b7e152842895bb 0x13b246cc8d909a5)) (q (w 0x13b610483830132 0x14602680510b1d 0xff4176814b0f35 0x167c02e805f04de) (w 0xdf41bd85050abe 0x3fc456851b0e06 0xa2422c479b861a 0x2b86258841514ba)))) (q (q (q (w 0x2b8e0fb80a90235 0x2b9612f81af04e9 0x110a573c4b1099d 0xc6c14e444392aa) (w 0x16b426a879692ab 0x2ba612a84dc8f2f 0x2b9426e84cb1535 0x1ba2575c25f035e)) (q (w 0x2bbe34b8aed89aa 0x2bc633a84d50d0d 0x2bce05180950c41 0x2bd630c80970d21) (w 0x2bcc30b80970cf9 0x1f5e3eb817e95ef 0x1baa57cc1311015 0xf1257dc6890262))) (q (q (w 0xfd419b889310c2 0xb2416886f295fb 0xb1416586f295ff 0x2c0639885a68597) (w 0x2682581c0a303cd 0x58422d4b0581a6 0x2c260b08acc960f 0x3fa585c15102f9)) (q (w 0x2c3e2af8b0d8e06 0x9aa588c19904d9 0x6e40f44b138406 0x2ac00941b980e2) (w 0x154c5814b15814e 0x2c660cb8804962f 0x2c6e1fa80a30d95 0xea2a3c5470bb1)))))) (q (q (q (q (q (w 0x1aaa01dc2cf00c2 0x9e2030c8550dee 0x7ac0c346f78352 0x7042524855847a) (w 0x2c7e1ab83aa963b 0x15923f8c4650fe1 0x135433649b99372 0x2c8617583fc8cdb)) (q (w 0xe1c2bb8b238622 0x2c8c2ba4b25870a 0xe1c24584110b62 0x1e0426384c3070a) (w 0x15942b387171022 0x92421f826b0ac6 0x23042ec448b841a 0x130c1c281d9095e))) (q (q (w 0x23122ecc26b098e 0x4e421b48c5870e 0x10d416288f69647 0x1d6412489ca91ef) (w 0x13da4e5c19904da 0x1f42593c20703fe 0xcf442147d182d6 0x23b400f84249087)) (q (w 0x14c4592401f887e 0x20443c0801f098e 0x15942b386ff0e2e 0x14c621f855f0ac6) (w 0x13bc37f852b003d 0x9ac2ec82490bba 0x10fc0cf81990a62 0x172459283fe8a63)))) (q (q (q (w 0x7c2dd86ff0f02 0x83446084ef0a56 0x14ae0cf81990a62 0x13aa298c43f136d) (w 0x111426745d981ae 0x2c961d284d0936f 0x1172594c0d30c75 0xf9418c4b2b85ba)) (q (w 0xfa4453840d0812 0x2cb60d08a1287cb 0x2372597c12d03d1 0x11a427448dd820e) (w 0x23760d188dc9663 0x2bdc10187a71625 0x13aa3d3c67d0c42 0x236c14e4b33813e))) (q (q (w 0x228418d8321073e 0x236e53983fc9143 0x207a59ac5670f02 0x1b543e2881f8956) (w 0x2cde47f84db0902 0x138259cc3850aed 0x2cf61318b3b87c2 0x9b459fc0d3161d)) (q (w 0x18ec3518b418496 0x2d0e0c88691167a 0x136c5a2c97b0f91 0xc2c59086ce968f) (w 0x159c40887810fc2 0x5bc1c383850aca 0x1b543e287a504d6 0x1b3435884ab0962))))) (q (q (q (q (w 0x1a8c348863b0496 0xc2c3c84b218d96 0x2d2e587826c9693 0x11a45a6cb4509c1) (w 0xebc2524b4f8d66 0x2d4e27084e916a3 0x1f1413589bb0acd 0xf343658b530962)) (q (w 0x1a8c31d824b09c2 0x26ee5a786d108da 0x136a5a9c0290285 0x12c4268839f0bd2) (w 0x17a635981fb0f8a 0x17a4587cb0f04d5 0x18ec069824b08d2 0x2a422f4c6a30d22))) (q (q (w 0x61c014814316a2 0x11b426d816f108a 0x50e2f486d11642 0x12c42f4c7c5161d) (w 0x18ec06986a30496 0xf6426d48458d22 0x2d0c59e8143108a 0x50c55c89ba8287)) (q (w 0x50e3488b3d1686 0x211621f88370985 0x26ee381823101f9 0x2bdc135855f0f4e) (w 0x1e9e33e86210406 0x3f428c822910e5 0x1e9c548c22d10e7 0x188457b867d0406)))) (q (q (q (w 0x50e34886a30286 0x1a443d3c4d50da5 0x1a440a187a69573 0x2c8606980fe961f) (w 0x1c0c4cc8b438c76 0x644351826d0abe 0x28a459b86d096a3 0xf241f882d70d96)) (q (w 0x71c043808312c6 0x158c3f2871708da 0x1a8c3e2826b0abe 0xf2425884e48793) (w 0x1a445878b511572 0x34c2f486a28793 0xf2431d87a711fe 0x1b4a1e4c8490d22))) (q (q (w 0x1a440da81bb0286 0xfc41e241438cfa 0x26c04f853489cb 0x3c402088af02aa) (w 0x1c0c2ab8513046a 0x106069855f0ac2 0x12c426883df073d 0x7ec3e287a70d66)) (q (w 0x18ec02086a304d6 0x19f432986b107c2 0x27ea020c3cd02f2 0x10635180410496) (w 0xf8431d824b1079 0x1043108af70406 0x19f434881430792 0xe7418c40418d46))))))) (q (q (q (q (q (q (w 0x137a078c4090816 0xf845a141438962 0x5561fe85a90a3e 0x27ea1e4c30b0e51) (w 0xfec2d4851f160a 0xf3433e8621150e 0x1e7c02045358d96 0xc543a483fc8aaf)) (q (w 0x4443028b4f0da2 0x18ec069825f04f2 0x68c1e6853511ba 0x1b2c34880410aae) (w 0x10229aca9507e2 0xc540aa456184be 0x1b441e681a90c0a 0xa3a0aac6cb15d6))) (q (q (w 0xf8431d80d30616 0x158413a821d15ee 0x1b4434886cb02aa 0xf34020853515d6) (w 0x1062ab83d90aae 0x55626a8a550da5 0x78a29ac44909a5 0x60a2abc207025e)) (q (w 0x3542ec45618262 0x17a604d8b328bb3 0x15824fdc4110849 0x1c942a48769045e) (w 0x1f14098826b0abe 0x2c1633e86a30daa 0x8bc020876f0ccd 0x19f4098876f8462)))) (q (q (q (w 0x2c3e34880410cce 0x1b4454d844b1205 0x2cce35981910332 0x188459bc3a71205) (w 0x28140fd82030f9e 0x13543698b0f1666 0x1a443598131160a 0x1a8c02086670cfa)) (q (w 0x1da43b78690940b 0x9ac2af85490cfa 0x1da635187c50daa 0x16e414e84b51305) (w 0x17ac3b4876f825a 0x1354369846b0826 0x281436786910d66 0x260e20982368ed3))) (q (q (w 0x1b3c3b484d50da6 0x2cea3b4c691140a 0x1da4125863b048e 0x25523b4c6a30d22) (w 0x2556241897b11e6 0x23a2502c4651019 0x10942138411003a 0x15cc2ea84ae803b)) (q (w 0x130c2638411070a 0x6bc54d48e9884a 0x2c1621e843f0da2 0x2c3e38b885b11d1) (w 0x1b54587853b0ac1 0x40a0dbc1b70262 0x60c587c53f09fa 0x6dc0ef82310262))))) (q (q (q (q (w 0x1da426a8b05045e 0x1a4402086670d96 0x128a0dbc67d0daa 0x1ac400e806b038e) (w 0x109420786d30ca6 0x104333867d0262 0xaa403b84f280d7 0x60c0a9823300d6)) (q (w 0x76c2d88579065e 0x23a420884ab070a 0x109421384c3098e 0x152429e873b0bba) (w 0x1ac40f1854f0a96 0x19f409886cb0ca6 0x135458280410cce 0x6dc3b486d50d22))) (q (q (w 0x6e406b801c80d7 0x1e3442d823503d2 0x158429c853b0ab2 0x7609886530d62) (w 0x16f42a985e903d1 0x13bc2d98411084a 0x81c00e8153164e 0x2c140db806b03fe)) (q (w 0x194c36686b10262 0x1da402086670cfa 0x7634884d50daa 0x1fda035c1830ccd) (w 0x14ec38b84c3087a 0x1b3c209846b00d6 0x2c3c020806a80ef 0x128c255807703be)))) (q (q (q (w 0x19f40da8231045e 0x1b4c36784130082 0x116a035c69109aa 0x104c235818302a2) (w 0x13ba03bc4d50da6 0x1b3435882350bb2 0x27c04d89eb0ca6 0x155c0f181e903fe)) (q (w 0x14e429d85590f1a 0x1b34358806b00ee 0x1b54333867d0ca6 0x104348801d0d9e) (w 0x11ac20985eb0ede 0x1354369801d0d9e 0x55200ec6910d66 0x1a4400e806b84be))) (q (q (w 0x2c144fd401d8ed2 0x12d426f40778912 0x23a204dc7c9053a 0x152439d85dd1356) (w 0x60a0a9c1e30a9e 0x16cc03b85bd09fe 0x4c45828153164e 0x1b4c33e86530d9a)) (q (w 0x4b42dc809a80ef 0x11ac20985eb0ee2 0x199c35980770d9e 0x91c3b486cb0082) (w 0x1b4c00e822b0452 0x1b5200ec69109aa 0x1a443b4801d00d6 0x1062328482803b)))))) (q (q (q (q (q (w 0x65c36886050646 0x1022035c1910332 0x874592407787ce 0x54e47a86ce8137) (w 0x1e7a0dbc75b02fd 0x743b481b987b2 0x77e0ae845c83b7 0x29ba154c16d08b9)) (q (w 0x1096241832f8636 0x23c39289e503ed 0x109e136877b0abe 0x7cc0c68a09127d) (w 0x28da0c6c13913f2 0x76c0d3815d1556 0x24341fe45398da2 0x92c13585670f02))) (q (q (w 0x132c1818a750c76 0x69c240848312f6 0x14ee34886b303f6 0x1f3c20a8aa30cbd) (w 0x7d404788bd06f2 0x1dfc31d8a6101a6 0x296c52e813704c6 0x1040b4897b0606)) (q (w 0x1acc47581a7031a 0x1b4429d81db0d22 0x5a635186cb0a72 0x61a0c6c4130f4d) (w 0x14ee09c853982ba 0x7a2a5c0a50efd 0x834285866d0a5a 0x17442b4826f0422)))) (q (q (q (w 0xc2c3b2847b0dfe 0x77434886530d9a 0x230200fc43f03b6 0x14ac20885b30916) (w 0x1b3c00f84d50616 0x1a4432986cd0d62 0x7e36a81db03ba 0x1a4400f818d1645)) (q (w 0x11c40ed86670d96 0x7e33381690d46 0x57422e83b111fd 0x9bc1858b34831b) (w 0x4e40c3819102e2 0x57422d818d082a 0x122e0ed84e903f6 0x14ae3e78a1b15cd))) (q (q (w 0x14b623886910f4e 0x2b9c0a182d107dd 0x122c29643ef8f9e 0x2a4c0c684e88a5b) (w 0x1b2c245852d0272 0xde4434418d83b6 0x5a40c6801e8917 0xba200fc6a30cce)) (q (w 0x5c430284e1079a 0x9bc2b387810362 0x5a640681fb0322 0x11440c6c171156d) (w 0x130c48783fc85d3 0x158c2b387170f02 0x10f452e824704d6 0x10454d897b0606))))) (q (q (q (q (w 0x1b54359816905d2 0x14c4367416983f6 0x159440881990daa 0x1b2c0b486d10eb2) (w 0x2c2c3f042e983f6 0x1e9c2098437025a 0x1d642af872505d2 0x7ec0b486d10332)) (q (w 0x237a0b4c6cb0d22 0x5c422d84dd093a 0x76c00f817902da 0x7c3518169101a) (w 0x14b60b78ab685d3 0xba6174841508b6 0x2972190c3211025 0x1f84298c97b02de))) (q (q (w 0x6342abc6b308a2 0x116c2178a92831b 0x2a6c4bd8a5d02de 0x1acc1748557031a) (w 0x1a8c00f816903b6 0x91c4dc826c82d3 0x7c35181990d96 0x2d2431d418d887e)) (q (w 0x1b2c27083cd07c2 0x155e115817e85d3 0x634174456184da 0x1b5436786910332) (w 0x5a400f86a30da2 0xc441898b38831b 0x157c3b283fb1396 0x14fc39283cd0f02)))) (q (q (q (w 0x5440b7817d09c2 0x104c21b87e1025a 0x1a4432986cd0d62 0x1e9c36881990daa) (w 0x1b2c3488169031a 0x1020b4c01f0d46 0x1e041fe830302e2 0x91c1e6826d0ace)) (q (w 0x1a443d38a5511fe 0x181418d865e831b 0x6440cb804112f6 0x63636586b3031a) (w 0x1b4c47f83cd0b4d 0x1e0436884d505d3 0x1a44123826d0ace 0x63436881990d96))) (q (q (w 0x7e00f86a302d2 0x1a420c6c3ef0f4d 0x7e0b4801f02aa 0x86c22483a709a5) (w 0x17442b4856082ab 0x10fc3b2847b0e4a 0x66423586cf0daa 0x1b44185846d0cce)) (q (w 0x1e04174416988ca 0x1a44136856709aa 0x9bc0fd818c85d3 0x91c1258b350c76) (w 0x664185816905d2 0x11b423286670da2 0x1a8c36586910d66 0xfac270401f803e)))))))) (q (q (q (q (q (q (q (w 0x9b4123824b0c76 0x6360e1899e82d3 0x7a0b4c06b02d1 0x44c31042e9926e) (w 0x181418182130816 0x2044509847b108a 0x158c2b2843f0e2e 0x139c23581690d9e)) (q (w 0x1b4423686670daa 0xf64174869108ca 0x3c20b4c6a3003e 0x1ac33340f18226) (w 0xba4351816908da 0x23fc369406b803e 0x1ac1ec869109aa 0x12c154401f803e))) (q (q (w 0x5a6102826a80d7 0x1d1a174c2050c61 0x59c5644561861a 0x16c621e86388af3) (w 0x158648287030ac1 0x5fa31cc1971065 0x5ea336c26d0e9a 0x9040fb8151025a)) (q (w 0x40412380cd011e 0x13fc28f826d01fe 0x1edc581417b8ad2 0x1d3602a87bc8e8f) (w 0x1da62af87031209 0x16a43b7c51f1209 0x27406884f28ee3 0x147c08080ff0142)))) (q (q (q (w 0x1428880d88f6f 0x3660d2818a800b 0x404288c75b0305 0x1fde1958b1c8eb7) (w 0x1fa2419c1c11471 0x1fa615088c50612 0xdaa3b4c76904d5 0x12b2434c27f0506)) (q (w 0x67413748e984ae 0x37c474419d8402 0x28c45b88e491d3 0x93e2ad824e916f) (w 0x21ba2adc2a51059 0x2b2a437c51b04ce 0x21bc482493782ce 0x228a437c0a31136))) (q (q (w 0xa86150837d0612 0x267e09680430305 0x1dea4d5c1b10849 0xdfc1fd49b9832e) (w 0x191c09989a89397 0xc34185860c8267 0x27ae2098a4093cb 0x10a416b81511195)) (q (w 0x4c41528a2b0306 0x27ee0b0823c9197 0x133c1aa82d10751 0x51c30b44cf89a2) (w 0x215c30d4147904a 0x5845124825904a 0x282604b810090af 0x1e04262884107f5))))) (q (q (q (q (w 0x21062b185670e2e 0x1d64108820d0255 0x28de474811e9437 0x128451cc28d073d) (w 0x296e12c8a549483 0x2992256c2590959 0x3842564a618616 0x8fa52dca5b0392)) (q (w 0x964537c4e10766 0x6645304a5b94b6 0x5443eb83fc94c3 0x1f5e2708241079a) (w 0x2d3253ac3030081 0x139c12c824102da 0x2b261d989909557 0x8142fe4aab9556))) (q (q (w 0x24143444acb8c22 0x2394102871e960b 0x2c2e1bf8a610d0a 0x9ac2af870311c9) (w 0x29843424b0f840a 0x12ac26f8247161e 0xdfc06683b31616 0xc2c59a875894c3)) (q (w 0x2c3e10288529617 0xc2c3b2872502fd 0x6d458786850332 0x2c8e120823f02a2) (w 0x21223b4c2050ed1 0x2c043bd8b25879a 0x1a2437780a30332 0x1f641e68a64964f)))) (q (q (q (w 0x1a140cc8a658616 0x298459182470ed2 0x2bea530cb2706fe 0x6d43e481e90642) (w 0x1a243648a6f09c2 0x28c28c878d04b2 0x1302582c689160a 0x13fc38b817f0e72)) (q (w 0x9042d485a102a2 0xf341d984ab07f6 0x96427384e109ba 0x32c5308b0506fe) (w 0x175c09484408e73 0x16fc4ba848d095e 0xc1414885230baa 0xfec1a182a50616))) (q (q (w 0x167c50c836907fe 0x146438187170f56 0x28c48287e906fe 0x1a9c34f86af0cee) (w 0x91c53741298e72 0x6d4381855f04d6 0x1474051889b120a 0x47c09486a50cfe)) (q (w 0x24fa094ca5b11d2 0xe406380a902be 0x1d7c10d839f053a 0xf7c1ad8241011a) (w 0x137453783b10766 0x203c47484e709c2 0xb7c22e415f8436 0x11ec24583fe8523)))))) (q (q (q (q (q (w 0x15942b388110f02 0x122e0cc830b04da 0x57a148c4e70521 0xc2c355415f84b2) (w 0x17563e887948a47 0x4a4474815f023d 0x8fc0e08ab682bf 0x1ce41d984e08e73)) (q (w 0x4a40af82590e73 0xc2c2d285a68253 0x16961fa86ca82bf 0x1d7e2d387830eb1) (w 0x93a3c1c575138d 0x205c1368211041a 0x1d3c2af4a5b8ad2 0x29863598aaa8e9f))) (q (q (w 0x16a40f084ff0301 0x29cc18583fd1602 0x1b3a0f0c1991616 0x4c414f843d0872) (w 0x60417f847b025a 0x159439287e51022 0x784123826d0abe 0x2984368830b0332)) (q (w 0xfd427386a30cfa 0x2d144c844398b4a 0x9ba555c4e70362 0xc1459c474f8e9e) (w 0xff41fd80cf160b 0x1c0c3c080ff118a 0x2d32585c55f0ace 0xf3c2bb4b2389ce)))) (q (q (q (w 0x2c141fd4b2787a2 0x10e40654b0587fa 0xf341fe44398252 0x13841d987d69667) (w 0xc2c2458199048e 0x1b2c3518a610da2 0x10e410d81290196 0x2314582448b87ea)) (q (w 0x8440bd84f70b52 0x91c126874f03f6 0x1c9400d818082f7 0x9b43bd855f1616) (w 0x2aac368417b82f6 0x1ac40bd87d78332 0x18ec35986530d9a 0x2c9a0bdc0cb020a))) (q (q (w 0x1c0c27b859f118a 0x3ac3a780ff0422 0x2c9a530c247049a 0x1c4068801b09ea) (w 0x1e0407f8181118a 0x157c2b387030e4a 0x2986530826d0ef6 0x15d4381859f1189)) (q (w 0x93407589c701fe 0x2982582c3cf07a2 0x41431d817b0fae 0x1b2c35186d5146e) (w 0x1ac436686530d66 0x122c09480cb0872 0x5ee0cb8a5a8253 0x26e2094c3f50251))))) (q (q (q (q (w 0x182a21cc1970aae 0x10e430788cb1306 0x135442d853d0f0e 0x28c48285190a36) (w 0x2cf408f448b89ce 0x4c43c586488faf 0x2c9c22288d88f17 0x4c40fd84f70d2e)) (q (w 0x19344058805025e 0x1a5a46cc6950d1a 0x2c9c09883fd132e 0x64c13384f71606) (w 0x78434c88d90322 0x1a343268247049a 0x1e3405182a10d2a 0x2414381859f0a32))) (q (q (w 0xff41bd88c883c3 0x7f427b8b2707f6 0x7843bd826b0326 0xa84381855f0b3e) (w 0x1a5431980a3120a 0x78633a864d0d1a 0x8a6115822910dd 0x216c437c4e71195)) (q (w 0x146c3c3853d0a32 0xc6c51c48d9920a 0x1ba402082370f9e 0x299c37649978dce) (w 0x23644cbc9971306 0x9ac0c8819903f6 0x1c0c2af82290ef6 0x2366051890509aa)))) (q (q (q (w 0x265c02083030c91 0x6640fd868509aa 0x9b44cbc26b0322 0x146c38187870abe) (w 0x18c412580d301fe 0x41406581e111b2 0x19fc46c8692946f 0x7c3eb80cb146e)) (q (w 0x8a40b44a378252 0x14f42af84390c22 0x28c482851b0e06 0x286403a85e08873) (w 0x64c38b87ab098a 0x241440288530a32 0x28c34e837f040a 0x1bbc4aa86f080eb))) (q (q (w 0x9ac10288390bc3 0x1dec2af81910332 0x241426a82290e06 0x20e605184e700ea) (w 0x214c54889bb1031 0x28c41c851d0d26 0x83427b8b269033 0x167c13583fb0422)) (q (w 0x1fa407f87030abe 0x1f2c318824b01a6 0x19e433f86750d12 0x7c40c86810c96) (w 0x28dc3eb81051033 0x1aa241cc1290196 0x1e1c50cc9831196 0x146c356885b0a7a))))))) (q (q (q (q (q (q (w 0x139c48284d50a32 0xdfc2b04a378cee 0x19dc0658a370d5e 0x1a9400f86010d16) (w 0x1ab22b0c1291072 0x216c27384d51432 0x146c3c3853d0a32 0x286633b80d311ca)) (q (w 0xc2c41bc83712e9 0xf3c2ba85c1054a 0xfec17382bb079a 0x1abc1bf88bf117a) (w 0x28c34f86a71432 0x1c0c2cf85190e2e 0x19dc31a80d311ca 0x1a943458561020a))) (q (q (w 0x4a400f80cb1072 0xbfc43588c88577 0x14fc1b184fd0b0e 0xdec1be81811016) (w 0x127c00584248ac3 0x15840c881990d32 0x1f3c25b8a93025a 0x139c1bc84d309a2)) (q (w 0x1a34326821b0196 0xc2459345618d2a 0x1e0443583ff07f6 0x51410a483989fa) (w 0x9b41378181049a 0x2a0a10ac53f0ace 0x11145498697025a 0x86c26987cf087a)))) (q (q (q (w 0x12844da86969193 0x2b9c55289b7087a 0x111420a49b58962 0x5444da8a9b08b6) (w 0xe9c0fb812d0306 0x66434c88c90182 0x14fc2dd82150322 0x2e427385611072)) (q (w 0x193410d84bb03ba 0x41431986950d1a 0x4a400f87d70196 0x98c57040c18576) (w 0x134c268844b088a 0x1e6a222c21b09ce 0x196436186e3045a 0x91c12481430c1e))) (q (q (w 0x136a124c42709aa 0x164422284810992 0x47c1f082490322 0x304065821b09ce) (w 0x926094801f0576 0x12c41d783df1481 0x91c40081430f9e 0xebe10d842709aa)) (q (w 0x167c222c90d07f5 0x1f3c258870306f2 0x132651186ed01fe 0xde422247d78436) (w 0x111610d87cf0962 0x299c18186490dd1 0x1e1c2cf84450082 0x240a222c51b0e06))))) (q (q (q (q (w 0x2b9c24f83a70016 0x23c32281f70f9e 0x111407f810101a6 0x6440cc84d50fae) (w 0x32c1248105075e 0xaec10d8129003e 0xfbc36e40c18182 0x65c21384d5048e)) (q (w 0x92635b8607023e 0x1f3c020831b073d 0x66436d84d50dba 0x18f412584270322) (w 0x86c0658249020a 0x30434986b70576 0x8cc58640c18252 0x92613688230abe))) (q (q (w 0x39c1ff817b0b51 0x19342ff811f061a 0x1cc41fd40e78d2a 0x7dc593808f02f7) (w 0x7ec108812d09ee 0x9b41378181049a 0xfbe3f28adc8637 0x11042cf8485054a)) (q (w 0x131c1fd85bf087a 0x9341338b050a16 0x20e42f287e909ce 0x64c0cc819106fe) (w 0xfec3db85a88883 0x8344e384f7164e 0x64c34c844104d6 0x159c29f831b0332)))) (q (q (q (w 0x39c08286331072 0x1a3434a837f0fd2 0x39e00f869d0c9a 0x111628d853d0aad) (w 0x924222822d01fd 0x10f418189188493 0x136c54d80410956 0x1644308837f07c2)) (q (w 0x47c1248191032e 0xaec06080e7003e 0x2a6a222c1290196 0xdfc11680ff0b62) (w 0x92c13386470c86 0x24e224fc1990322 0x1bc422e897b11e6 0x73411a84d502a2))) (q (q (w 0x15642af826b0aaa 0x34c07f85170e06 0x139c36486470dde 0x155e02086428aab) (w 0x162c2ba827f00e5 0x1302039c9c3138e 0x8d22c5c41d0832 0x1cc091812501a6)) (q (w 0x1fa42ab83cf0b16 0xffc106830305ce 0x157c2cf826b07f6 0x1c0c2ac87170f56) (w 0x6640c885170a32 0x8344a7407386fe 0x176418189c307fe 0x18dc31f862d0aae)))))) (q (q (q (q (q (w 0x40407f80a101a6 0x15541bf84d500e6 0x6440cc8193093e 0x39c22281050492) (w 0x4a400f80cb0172 0x1ce06082bb03ba 0x1b72060c76d02fd 0x1b6c30384d512aa)) (q (w 0x9240c88199032e 0x139c03986b70d26 0xa72039c1290196 0x2cdc3e740e791e6) (w 0x86c26a86ad046b 0x1cc34586a10576 0x27ac35442bb8252 0x60c55382ff025a))) (q (q (w 0x167c35684ff0fca 0xffc11984d50b52 0xdfc273830d115a 0x15564cd86aa888b) (w 0xf3c181830b0bae 0x167c1fd83ff07a2 0x135428c87030e2e 0x41431a80d301fe)) (q (w 0xdfc3f484450c02 0x7c06582bb0d5e 0x1a2c352869f0d4e 0xc9a039c12900e6) (w 0x139c22e804112f6 0x4b40fd81f68253 0x157c15dc18104de 0x111628d87030a7a)))) (q (q (q (w 0x109a039c3f500e5 0x52c2774427832e 0xa1c21a414b89d6 0x6c40204435851a) (w 0x155e0b0899489d7 0x9644de45599306 0x175e2738b068b63 0x324061835900f5)) (q (w 0x3fc021800480f7 0x28404e855f0e06 0x16411877b04da 0x12b2061c28908c1) (w 0x65c10a43599592 0x171c2ed855d0b3a 0x7dc011807a88c3 0x159a03dc0a90bbe))) (q (q (w 0x38c2d845c79072 0x5de12381768bb3 0xb4c46f81f10191 0x134425b829d02aa) (w 0x12de10d839f09a6 0x26e445683631245 0x17f44e4824b01a6 0x852245c48b0c62)) (q (w 0x13f43c3855f132e 0x34c07f851b0e06 0x1a0432586310496 0x2e40f0848b11b2) (w 0x12ec1ac801f0196 0x3ac1fe41e1967a 0x85412687810f36 0x18cc0cb830d084e))))) (q (q (q (w 0x193434686950bfe 0x504549442783ba 0x139c4bd8a671206 0x44230448b8436) (w 0x3fc27e848b001e 0x65c2c885f701a6 0x2e421383af0322 0x86c0ee84bb0196)) (q (w 0x122c0078ab2884f 0x8540c881990d32 0x1a5431985611072 0x12ec05c864d0d1a) (w 0x3e065842703ba 0x122a213c1990991 0x64426a84270ec2 0x86c03d800f075e))) (w 0x1cc2738b3d03c2 0x3e1ac801f0196 0x3ac0750ce9 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1764733063250139436341436602400796),(3,102265051635847),(7,5050874655852376300691940791033921),(14,1008923976758902870),(15,117660630597718),(29,114908562792582),(32,16174940336),(40,133605092581515),(48,8855301942176215605295),(53,130853763145867),(57,8265145753303577272473),(58,614074481251212436433839538223),(59,8302034751047253639328),(60,65289816507427531120648328),(61,6789226065828324253831),(64,1035943925054292115),(73,123615100178949695544115210),(77,1121530462734917785),(91,963870386218524806),(96,26391433527322),(97,130857051906218),(101,1425454),(103,15089733908563463725062),(108,1071952929991303310),(114,9150454358654328373400),(115,133604354621634),(119,25942769225122153660684405521167855167062856146970),(120,8302034753245873905809),(124,544965794837250073),(125,396364600662245398),(148,8892339572451893919888),(149,1819509228529057826),(153,106394622413788640529014812),(154,10847144907794660253702),(157,8781690634856295686279),(159,71939609680754869359984774),(161,136905506914492),(163,1116992773347090489),(165,2028404385679464256615426952339462),(169,122060152815702),(170,1121523314298642585),(171,163831125205002),(173,601696894284350887331099623488),(175,508963939007823920),(180,1441218405574606903),(187,96768432898109),(189,53332488683542),(198,133605830877331),(206,1441187618577784849),(219,157783140196394),(220,1843393),(222,11289920815357093109778),(234,102816284008602),(235,175934276116540),(237,117660227911766),(239,15973564591),(266,71116131911253092294913902682617126936),(276,3210026236340305584175),(282,1121529910898655385),(283,136905506963638),(292,35738087718959),(295,30225396254380090307395612),(327,436899746758737942),(328,14966669451),(336,53332153016342),(340,15973564593),(341,12027736550504451858438),(342,1040449725516693654),(344,8781690634857973473415),(346,8781690634858845749382),(347,8486502191235264069775),(348,126458200121478),(349,96725208226832054089023535),(357,133605092892873),(365,181424519471114),(368,1121528264047395029),(372,6715317470896962609180),(373,61146942257473754413815136910865662018),(377,121510599155912),(378,62871706699349633019265160),(396,1013426478418247825),(397,239480016144382653859532128152500462611426988322471965),(400,132506654941329),(403,1008921229120831632),(407,1085484072456175761),(408,8929224051753341321418),(413,73450730043779953600913542),(415,1089988771796639890),(419,4464548965583463874585),(423,133605831155925),(428,1827003),(438,1121529912442413250),(440,133056008208589),(454,1121515618656944322),(455,977399330331181209),(461,1121520016837673154),(463,1121515617918664857),(477,72846082666534654858248352),(478,1085489570417098953),(480,8191322754260644618390),(484,4464621029226963206169),(497,16309297365),(498,68010268581477917295583377),(499,123709890822338),(500,1013431975707648145),(503,27717673030),(512,12212194982943049449538),(520,23757471843),(522,16242229475),(523,124804368777350),(525,24428519500),(530,8892402616800571162769),(537,133605092442251),(538,130857454854339),(539,9150666055327894225062),(540,74958713870249142851657775),(541,819740354534367366),(544,22016355110099644277213964860783083269302624993309),(545,2434166482744992868098160277864488),(546,10589255339508825980975),(551,22416023632),(552,16309346481),(561,15973761213),(570,106115422945456),(584,7626953570371634206016490371997718),(585,15237528576022754820183),(588,12618099930801560543254),(591,5030423848317532455675784637849647),(595,1094498969164882107),(598,1532058),(599,1675403390463148084),(603,616555801939080677987508813977),(604,136355885498556),(615,75264635291046463315312792),(619,27381350458),(626,123709823795354),(629,16174940305),(630,4464580488031405129753),(631,1747451634491129890),(632,282280554242613596177530372114),(633,14942159955973048975366),(634,15089733908562725388294),(635,1842027226665910306),(636,34155991790804699544371238),(637,4169432579004432842800),(638,3514655),(639,3547439),(640,1364693503376367672),(642,3481873),(643,3514641),(644,3547409),(645,1769969632627982370),(646,3449113),(647,3547417),(648,157783073046566),(649,3416349),(650,3023135),(654,9150593972441799458873),(655,3547423),(656,1805998429646946338),(657,1080969470195408960),(658,26844479546),(659,3187043),(660,589318098538910366929173995654),(661,1121529913986039992),(662,16644980907),(664,1085498365100556459),(665,3186987),(666,1121523315305423032),(667,19193585689),(668,130853696299174),(669,1071983717189550255),(670,3481903),(672,4169432579003291918374),(673,3186995),(674,14315123807345938333762),(675,3055923),(676,3383607),(677,64684283546847403920375894),(678,170977212579878),(680,1544765462205054998),(681,3547447),(682,936854283126382656),(683,133053524959414),(684,1121523313426260150),(685,13208332681419566800943),(686,80273610948643),(692,3547457),(693,3187015),(694,34458075653734221088358466),(695,3252579),(696,14647165200672710262850),(697,3285347),(698,14942313105852063088706),(699,15052993570294320398402),(700,102816082534554),(701,3187019),(704,136905372786896),(706,5369315354),(707,3514703),(709,206716307021912),(710,3318109),(711,133605092835482),(712,1080959577744744497),(714,102815746965565),(716,30226576963107594317611036),(717,80273610948675),(718,80273610948709),(722,123160268374102),(723,193521630584924),(725,1035908187906162790),(726,1089951383434608754),(727,1080944184179867760),(728,12550619275),(730,1103514963975757970),(731,2941263),(732,1071983720075436198),(738,12953542810),(739,794787731945769217114652295197),(741,1441272834889883704),(742,1116972981198831736),(743,1094496769738989718),(745,16175014089),(746,8264988124565960966240),(747,15168430267),(748,1532043),(751,101167352135815),(752,614090197729945100642230878320),(756,14351864157160289263626),(757,15973761229),(758,1441187618846343197),(759,238048629981232),(760,4464634531228745654297),(761,1121520017039089872),(765,29059375130),(778,3383318),(791,1974487),(796,11806461178466844139537),(800,1035930179346415643),(804,183625354764368),(815,136902889504962),(818,102816284025002),(820,2343063),(821,136355683991757),(822,96725208244848651621761071),(823,123709958062288),(860,1950089428668399638),(889,133605160050886),(890,8264925050529462878257),(891,869298093920878737),(892,1504264404458881094),(893,121510599205058),(894,1504264404861722711),(895,3383655),(896,1445712111812001830),(897,3383583),(898,2629919),(899,21542158358),(900,132504104698016),(901,9150621011627119288416),(902,176474837868586),(903,9150666047626010296409),(904,2941215),(905,157784281120816),(906,102816283074587),(907,3449209),(908,36574175471422335386845231),(909,4464634540573453647920),(910,9150593986187708997784),(911,1292599621294161976),(912,133606233923782),(913,176474837868582),(914,3383599),(915,4464634536726975152184),(916,36574175471427284195803161),(917,4464634536726706651192),(918,13872496542763753201752),(919,2892063),(920,2891798),(921,8191327264457543041159),(922,1121529363223486669),(923,2941281),(924,1117015315752378551),(925,3481959),(926,3088695),(927,100617260548153),(928,1013430875457847450),(929,1508768004556062768),(930,120958829879451),(931,1292580925569687590),(932,2891802),(933,102816082608270),(934,55012581810496695578968118),(935,6936817980582996082735),(936,828762948495417479),(937,1121502422705299632),(938,202863116935206),(939,103366643761179),(940,1441214007528063023),(941,25841342136342),(942,8855139778499468304443),(943,4169401060404111015983),(944,1949891),(945,8191322754810400415879),(946,124523824041332732282282032),(947,8965991420966902775942),(948,544983388030206007),(949,72846082666524208289546393),(951,29058850871),(952,23690141751),(953,1999019),(954,725165861937872960),(955,121508920557632),(956,136905506832562),(957,35738154827798),(958,1121530463808848073),(959,963850593868234838),(960,3514721),(961,16617053857906804223007045228454862882),(962,176478126571600),(963,3481935),(964,8892344075504450085024),(965,3800421136335905357871),(966,3449143),(967,1950157048700657686),(968,29319845686888028321480733),(969,864771402066083904),(970,1008886590141939808),(971,1089973374204067974),(972,12953518240),(974,122060556288027),(975,1802433),(976,107214867234971),(977,14899970243),(978,4464634531777360658488),(979,133055268962363),(980,1292563883072208918),(981,3449175),(982,2810143),(983,1292581477405999126),(984,3383639),(985,23018946630),(986,134155519721666),(988,8486326530506415587462),(989,1292563332980850710),(990,819735405792378934),(991,3247018815225808371782),(992,64684615295467717686460438),(993,1071953480082636939),(994,9150548936445525671993),(995,1040432131183337622),(996,14832697538),(997,9150593984536427307062),(998,29319845718421472788291606),(999,136905506881720),(1000,12617998475),(1001,106115422945458),(1002,106115422896282),(1004,3579082729848245289008),(1005,999917878961684627),(1006,122060220686486),(1007,13557522607),(1008,16309346474),(1009,292766964349526054),(1010,3383631),(1011,184174707933264),(1012,66526963753033),(1013,123708011643033),(1014,136905507012824),(1015,2744607),(1016,132505111371921),(1017,123708011634841),(1018,48384350666777),(1019,1099011912292032595),(1020,3579082729849721864214),(1021,1044962120432017583),(1022,1040432130981970062),(1023,8486340029205837258813),(1024,8929061886975671803965),(1025,13208413754460270542886),(1026,35737886392342),(1027,1094477526137757862),(1028,8191029988944757440598),(1029,26391433494550),(1030,1117025214712823984),(1031,842274297670213779),(1032,3481969),(1033,132506654998729),(1034,15973564605),(1035,1441187618644942865),(1036,337597330892960171386547914506419936174127),(1037,2028448957264014187361744988487686),(1038,247607957051741242705001398278),(1039,1693488165703065656),(1040,13872496542762679066649),(1041,292766964349526058),(1042,1116998270905163831),(1043,8929061901822569136274),(1044,183626025934918),(1045,13872496542762075086873),(1046,13208332681418425950255),(1047,130857051578507),(1048,130857051480203),(1049,133603213631642),(1050,13872496541113814548536),(1051,931039720983483672916476493896),(1052,1062182780431411356492863127581),(1053,999914579554795714),(1054,2398346976349900914710),(1055,1094492920508293259),(1056,11843656438578441551928),(1057,1094496770007195795),(1058,13872942401875641950264),(1059,8855450587357031080093),(1060,1802301),(1061,130853629116558),(1062,14899765402),(1063,13208954238642357551174),(1064,134155184119995),(1065,47832514355250),(1066,589316285113278448538756702378),(1067,16175087803),(1068,4966629402),(1069,3449191),(1070,1013431426757615810),(1071,999917328870465671),(1072,8191349782456284315798),(1073,1013429227600052418),(1074,1085491219483205826),(1075,13872496542762007986201),(1076,188022327369750),(1077,15090724729621026455581),(1078,122059885076619),(1079,886466024577107878232021458991),(1080,684627416971264024),(1081,2250768520160596934678),(1082,9150454358654328242328),(1083,157786428866640),(1084,1094477526070509718),(1085,1013431976446238880),(1086,1094477526070542490),(1087,106115422830746),(1088,1013431976714641568),(1089,1777877),(1090,14899847322),(1091,1585320401323089945),(1092,16376406204),(1093,999917328870744214),(1094,16175128798),(1095,1080982122229792827),(1096,396364601467551766),(1097,122059885224090),(1098,157236001456153),(1099,1094498968359362743),(1100,134156727935186),(1101,30790016974870),(1102,1860043276859138130),(1103,1022428728394137754),(1104,5050921703014662662329309477413009),(1105,3579064714900986707990),(1106,869298094524833945),(1107,1013429226861772953),(1108,1085498363892015185),(1109,53332220182554),(1110,53332219740177),(1111,157234122432534),(1112,436896997308579865),(1113,436897547735875654),(1114,122060556288083),(1115,391843957598208026),(1116,2809878),(1117,48384350765078),(1118,436897547735482390),(1119,396364600662482970),(1120,123616834470152191827386402),(1121,1094477526070411403),(1122,193522167455817),(1123,869297544769020057),(1125,886466024577175432226432016431),(1126,1076485120411271378),(1127,8302034751047790174353),(1128,69521425955105635693035714),(1129,999917878962176135),(1130,1121502421899804825),(1131,109413756493959),(1133,193526663749712),(1134,106114617417881),(1135,1035929081647349934),(1136,132504104689824),(1137,1540287703315832914),(1138,157236001693722),(1139,1040432681274515591),(1140,1532061),(1141,1974494),(1142,13208413754460270772294),(1143,2343067),(1144,71939609680746622754275463),(1145,1990869),(1146,1892574),(1147,71939646596776410226499778),(1148,9150679567226287751366),(1149,72846562218775742375272504),(1150,1121502422369616022),(1151,16712098012),(1152,15101214925),(1153,136905506750658),(1154,19193847863),(1155,53332220182550),(1156,1121502422705299616),(1157,5030592245946530158944270576828599),(1159,958557),(1160,1843387),(1161,1441218405574606873),(1162,999914579756122306),(1163,184174707966032),(1164,4464634540575601393744),(1165,15973712074),(1166,53332488618058),(1167,53332488568849),(1168,8818566106408933826770),(1169,5369282586),(1170,53332220182598),(1171,599230082293228958457462407307),(1172,12322934004627232448586),(1173,106115489857681),(1174,436896997980028953),(1175,133603213631627),(1176,1396163716999209010),(1177,1117025214175772872),(1178,1892567),(1179,8781492448434473541767),(1180,116561857282242),(1181,3547158),(1182,122060556165259),(1183,873796744135131270),(1184,62127373238289),(1185,508960090113105945),(1186,14765531323),(1187,9039895454562061393976),(1188,396364601467551769),(1189,8523395679382683443335),(1190,1121523865061171353),(1192,999917878962077719),(1193,71938244396500788295458962),(1194,8966203118187942641809),(1195,66526292623385),(1196,113650833950840760916516920),(1197,12655457293009133510712),(1198,277330306866276256178634031138),(1199,463919145969467414),(1200,3579082729848245289016),(1201,1094496770006950035),(1202,1974497),(1203,8966117537701804040339),(1204,122060555247643),(1205,122060556353611),(1206,122060555313227),(1207,1612345848116297815),(1208,999917328870269063),(1209,9150675055379048104130),(1210,931039717331005828323848421448),(1211,8892402627248079315142),(1212,132507124703431),(1213,132507124703408),(1214,133606636576970),(1215,16309346506),(1216,106113610784913),(1217,136905507004598),(1218,103366643826845),(1219,1949911),(1220,16175136976),(1221,8966117537701804040345),(1222,842273746773524627),(1223,14765531293),(1224,1802427),(1225,16242000042),(1226,1089974476467519658),(1228,1802397),(1230,1085495068646342850),(1231,1360178899841146891),(1232,157233853972505),(1233,132505715441858),(1234,1094478076094898330),(1235,1094477525197996179),(1236,1585333595798167632),(1237,1085498366308663441),(1238,1121530463204810946),(1239,30790016974873),(1240,4169432588351825379376),(1241,13209463093723271061574),(1244,292766964282212369),(1245,227053110976534),(1246,103366643630219),(1247,846779546028163211),(1248,15089733922307694616582),(1249,117269494144196338226946082),(1250,1085498365838753937),(1251,122105197422654854925770786),(1253,1585333595798208599),(1254,103366643761309),(1255,14765482141),(1256,103366643802266),(1257,133606166700245),(1258,16174669966),(1259,122060556288147),(1260,62128917250122),(1261,1094478076094660755),(1262,73450582312183234219262006),(1263,103366643761299),(1264,132507124760765),(1265,999914579420528794),(1266,131951059804241),(1267,4827785482278861670450123736801302),(1268,136355616964783),(1270,6899906535768877908119),(1271,8966135548799832473746),(1272,8486502191235264069766),(1273,8486502191231237513350),(1274,133605831139506),(1275,8966135551548611543186),(1276,1040432681274695830),(1277,12617998514),(1278,8523364152535621886146),(1279,599232499111764944048062873734),(1280,6862837375892594237487),(1281,1049460773398061206),(1282,136355616964784),(1283,16175087818),(1284,19193847833),(1285,8486511180284925698087),(1286,8966117531103727730842),(1287,1121528814340014281),(1288,62127104802833),(1289,1657386792259026961),(1290,1008885488952279121),(1291,56630755123225),(1293,1000352270272777460028017074210),(1294,15101173914),(1295,28521873478),(1296,463919145969926218),(1297,1080966175620202523),(1298,16175087786),(1299,134156727894231),(1300,183626025934922),(1301,183625354764362),(1302,12323506031599903498314),(1303,71938244450550581296488618),(1304,8781523980780100255919),(1305,16644980923),(1306,824256600088977543),(1309,1094505566838505638),(1310,1035945574924869696),(1311,1094505566905884838),(1313,8929070911221921038482),(1314,133053457809578),(1315,15973761199),(1316,1851567),(1317,1071959527396688014),(1318,193521630584920),(1319,193520556769297),(1320,127558852591782),(1321,846779544618786955),(1322,16712097980),(1323,1071980969685639343),(1324,67103352950441142543122578),(1326,13423362236),(1327,16175087791),(1329,122060555919499),(1330,4169401058205087793200),(1331,136905372786864),(1332,16174882992),(1333,914332989407846546),(1334,72846082666534655126831298),(1335,122608164495538),(1336,133606166700233),(1337,1540189),(1338,16174678097),(1339,1121502422369714342),(1340,9150422813659485626426),(1341,9150548930945954291766),(1342,1008923974476701785),(1343,1117015863091470423),(1344,1121502422637977753),(1345,1612345848116207654),(1346,1914091971019145233),(1347,1117015867252736089),(1348,70428415494743934782554306),(1349,8929233021562488823895),(1350,12953518256),(1351,12953518255),(1353,1089973376754573478),(1354,1818799),(1355,9150449805020680085568),(1356,122056126210131),(1357,16175136944),(1358,1080963972637270070),(1359,819740898048262171),(1360,68010268676079900903882912),(1361,16175087821),(1362,136905506840776),(1363,1504258906900848657),(1364,9150675058121249792105),(1365,1085490118763438225),(1366,101167351849095),(1367,132502963740838),(1368,123709823729818),(1370,846779546229465235),(1371,16644980924),(1372,133055269781590),(1373,103366643826731),(1374,106115422945455),(1375,1089950282312196177),(1376,13872496542763753201720),(1377,873801694353686703),(1378,1094496769738989703),(1379,106115422945440),(1380,14966808731),(1381,9150404794861318774800),(1382,1094478076094898346),(1383,1094477526137757831),(1384,136352395387063),(1385,136904030462136),(1386,235852828254296),(1387,136903225057464),(1388,124258371362986),(1389,1022438075786420378),(1391,1612345298024849446),(1393,554652754939808653133839728775),(1394,16174817464),(1395,136905507012792),(1396,16376144059),(1397,16712081601),(1398,133056342835259),(1399,133056343523430),(1400,133053390700598),(1401,117657945169943),(1402,963872585039691799),(1403,117659959230487),(1404,463901001410535446),(1405,9150620988537844391975),(1406,133605092442262),(1407,133606300901577),(1408,62128917282838),(1409,1396163716999208998),(1411,15973761211),(1412,133603280773303),(1415,544983388030165042),(1416,1441214007528095791),(1417,1441187618913443865),(1418,968380582781444234),(1419,1950106471165780006),(1420,292764765258956817),(1421,1008928918520389655),(1422,1099011913835569335),(1423,9150688561780017922200),(1424,19193618461),(1425,1085490118763446448),(1426,761917),(1427,123314123386407213708361757),(1428,963856087936098331),(1429,15973589162),(1430,1657386792259166225),(1431,1396207697397170198),(1432,16175055023),(1433,193528878342224),(1437,1540253),(1438,157),(1439,21542428701),(1440,35738087718941),(1443,1099010816203047088),(1445,35738154827802),(1449,126456052375695)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576197,get4 s2576197 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576197 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x78627386c90bc1 0x92421c81970bf9 0x32c59e881900ea 0x21041374075803e) (w 0x13fc18d824e875f 0x29cc1fd424f8ad2 0x84412785a90637 0x193412383af041a)) (q (w 0x9b2127c6950d1a 0xdfc12780050b8e 0x193434686950fd2 0x110459d8632800b) (w 0x1a54346864d048e 0x13ca127c1990d32 0x28404e81f7133e 0x147c07f8101011e))) (q (q (w 0xd2426043af89fe 0xc142428575087a 0x179c1fd83ff0606 0x8344e383af0b52) (w 0x1fa41bf84e703f6 0x22a41ff44278322 0x159c38b8781098e 0x93c213826b0ac6)) (q (w 0x140c881990d32 0x1a3434a869d06fe 0x32a002c4e70c9a 0x13540f0424f8492) (w 0x65c30881990322 0x32c002824f0196 0xc141a4859883c3 0x10e638f80fe884f)))) (q (q (q (w 0xf8426f822d0956 0xdfc123849f04ce 0xd94152897484cf 0x2c9c1e983430692) (w 0x179c1ff83fb060a 0xebc2df85970b52 0x271c28584f70b1a 0x6641bf81fb041a)) (q (w 0xfea0c9c7e90326 0x1e0441c83ff084e 0x64c13587a50ace 0x19620c9c7e906fe) (w 0x19442fc865712aa 0x29d4459434389ce 0xebe13f82810d7e 0x10643708a751231))) (q (q (w 0xd0c1d78193083a 0x6640cb826709aa 0x7841bf824f0322 0x7c0078075000a) (w 0x2c22002c0cb06b2 0x139c4e2400f84b2 0x208c11980fe80eb 0xfd40024193888a)) (q (w 0x1b64450851c800b 0x157c36d88cb04d6 0x66442d853d0f0e 0x146c38186070322) (w 0x24144dc877b0a32 0x1adc273867f0146 0x5440a18a4283c3 0x19b40bf83b301c2))))) (q (q (q (q (w 0x66459186da849f 0x93e35b824f0322 0x1b7c58781b514dd 0x146c29e80cb049e) (w 0x19fc48287030abe 0x1ec2ea424f800a 0x2aac303407b901e 0x1d3c0cc81970db6)) (q (w 0x1cc127807b03f6 0x96406580050d6e 0x1ee00286cb11d2 0x782127c54d03d1) (w 0x19fc26a86dd0452 0x1d44bd80e683c3 0x92c59d863c80eb 0x23c3bd40e7848e))) (q (q (w 0x1d430341938326 0x6440cc81970db6 0x64a03ac6b709ce 0x135436e807501ce) (w 0x1b2c03d869303c2 0x161fa80050196 0x19203ac5a70d09 0x1f94324407b85f2)) (q (w 0x64e0988a8281cf 0x786102837f098d 0x16f2114c5271385 0xba432342678bde) (w 0xbe60fd875e85d3 0xd0e23d80e70b91 0x139c23143af887e 0xa341448a0687a7)))) (q (q (q (w 0x109e12c8558883b 0x1a2a220c4e708b5 0x1ab4222c4d50bae 0x1cec4374461846e) (w 0x165c2c984ff0f0e 0x16f40fd8b1688c7 0x103c20a855b0f9e 0xde41bf86af08c2)) (q (w 0x1a9451e846306d2 0x28c1af86a90262 0xfd435144618cee 0x14330846108c7) (w 0x120c0d8860088c3 0x12162738303061a 0x118422289830d59 0x109c345448b800a))) (q (q (w 0x122c20986ad09aa 0x1302213c00508c2 0x1234181830b0aaa 0x1eac2cf836707fe) (w 0x241428c87030e2e 0xfd435180a306fe 0x1144591448b8d5e 0x1a8a24fc41307a6)) (q (w 0xc2c43b83f5120a 0xdfc350849f0d56 0x122c35683f50d46 0x109c35286af0cee) (w 0x1112213c461000a 0x105400286ad000a 0x1354519868a888b 0x1a8411a44618d5a)))))) (q (q (q (q (q (w 0x8d621380050436 0x1e4c245c2df08b1 0x127e27380a9014a 0x14f40c181510881) (w 0x262416780c88883 0xa74355843d0ba6 0x12ac25a872d0982 0x164c1b2832b0942)) (q (w 0x7dc09684410bc6 0x1a8427385eb093e 0x11061bf86a9054a 0xc2c39d884f0d55) (w 0xda43e085930606 0x127e35482a506be 0xc0c18580410d55 0x161c0c086490322))) (q (q (w 0x10a42de85bb09fe 0x127c04781f7025a 0x1aa41528441081e 0xec4270444186fe) (w 0x139c22c83d3093f 0x121624286aa87a7 0x1e1c39d864911da 0xec422e44c1854a)) (q (w 0x1314255877309b6 0xf4c20784c10bc6 0x7ec1bf86a909ce 0x1abc35280730882) (w 0x19842138445046a 0x8d60028463000a 0x7cc49f82df1235 0x86c47384e703ee)))) (q (q (q (w 0x110635081550f92 0x110425b82dd1235 0x55435084e70f92 0x109c11a8073000a) (w 0x556185848480e7 0x16002807308c1 0xf4a039c4d50d15 0x1611a80050826)) (q (w 0x1a7211ac25f156d 0x109e34b86991582 0x1a62220c25f0e11 0x2c8431e44459402) (w 0x1e640024461820e 0x4a40b78274890b 0x121408884b7835e 0x4ca264c0050983))) (q (q (w 0x12099c6310ee2 0x167c46d450b951a 0x9c408889e50e06 0x3fc54f867484e3) (w 0x9c60838271120a 0x1413883f503b5 0x9c624284c90a16 0x5fc16b815108b9)) (q (w 0x12dc36d86f51282 0x1184069851b0a7a 0x9c4349863d0c0e 0x139c24281070222) (w 0x4a2138c0050196 0x110408882730a62 0x14138841d09ce 0x44412f82788253))))) (q (q (q (q (w 0x34c0994273800a 0x109c1fa801d0e92 0x27941fe85a10e2e 0x118428a847a803b) (w 0x1b6c37a8a150e16 0x12e4209801d0d26 0x138426e83cd0956 0x97c13c810707a6)) (q (w 0x9c410e812903f6 0x1e7a00ec273000a 0x139c00e82a90762 0xefc154401d800a) (w 0x4a612882750b8a 0x14099cac90b89 0x294009401d803a 0x24fa138c1f50bbe))) (q (q (w 0x17da139c1f715c6 0x288c0cd85ff01a6 0x109e12f800487a7 0x1302220cb290d21) (w 0x1216002801d042e 0x161c08889e505f9 0x12dc2308692896f 0x4b40c0853f09fa)) (q (w 0xb5c144827104e6 0x12140b682a90522 0x229413a81110322 0x139c065842704ee) (w 0x4a4002801d042e 0x1400e821709ce 0x76128892a800b 0x22aa094c1ad0235)))) (q (q (q (w 0x189c30c830b01a6 0x110407f42738c26 0x1a6426a86ec8523 0x11860d68274884f) (w 0x97c13b812904e9 0x4a61fb8179000a 0x1fd4242c2a50dcd 0x12ac44c44b79286)) (q (w 0xa9443386ed0dce 0x22c438b84d50656 0x1a6451185191292 0x9cc4a18a090dde) (w 0x12e61fb8179000a 0x12e40d7841d1645 0x1454381fb0e72 0x86412f83f702f2))) (q (q (w 0x167c18d44b98252 0x2b4422080ff0e06 0x864543825f0972 0xfdc0bc80050252) (w 0x864568412987ea 0x4a659e81288637 0x16a428f8a0908c5 0xffc1c084628973)) (q (w 0x1430d81550972 0x4a609483f702f2 0x184a0aaca090c31 0x135431444639412) (w 0x60a260c6190973 0xc2c38744c98466 0x142e1fb83fb07fa 0x241a28ac08f1601))))))) (q (q (q (q (q (q (w 0x7043e9453193ca 0x133c12f81428a9b 0x4a447a41438962 0x23ac25b455584ca) (w 0x99409483810aaa 0x12de1c084b68ab3 0x9d40d68b3b0235 0x944584456184ee)) (q (w 0x166657582348b1b 0x16f612a82190ac1 0x27c22dfc2550ac1 0x171e0fb83770062) (w 0xf3407e872f0a15 0x142e1e583c3019a 0x183a2eac10b1301 0x10c427445db861a))) (q (q (w 0x99409488ea8bbf 0x209c01889fe8bc3 0xc2c48345e38102 0x171a2f7c6d10bcb) (w 0x13c49f45f9866e 0x1e8c46f850b078a 0x2c404788ff066e 0x167c1fd862d879a)) (q (w 0x5e42f781010e06 0x18fe04782650252 0x142a328c25f0ac1 0x17bc19b89f508a6) (w 0x8640f6808f0172 0x17842ac80b90c7e 0x1554132812909d2 0x18fe1fb86508bdf)))) (q (q (q (w 0x1a62328c25f09b9 0x2e431f466d911e 0xddc16383ac8c7f 0xf2436a43ad86e6) (w 0x2662384c6cf0da2 0x2bf416380070f92 0xcdc4f8837306ee 0x994094871f8fba)) (q (w 0x7ec10c87090bde 0x15642f085550c7e 0x2a1c3168b008bdf 0xfdc0bc87cf0e1e) (w 0x23c1bc82650252 0x97c5398b008c5b 0xfdc31682190e1e 0x17e4543462d811e))) (q (q (w 0x18fe1bc83f70f9e 0x18fc10c871f150d 0x1554316863f87ee 0x2e413281290bde) (w 0x72c46f45ef8bc2 0x72a316c179015e 0x18b40fa85c70102 0x18b60bc82650252)) (q (w 0x2ae431682190469 0x237c00481ca8e13 0x1bc20e5ca930282 0x1564384470f89aa) (w 0x16342acc5550bde 0x1c261e6893c8bdf 0x2e41fb85bd1465 0x167a05cc5ef0ab2))))) (q (q (q (q (w 0x124e18583ff0926 0x1e621e9c3d30301 0xf3428a45598222 0x23d413984e10c7e) (w 0x189c59e82650252 0x12e405c825f0bc2 0x14aa05cc0b90c32 0x2b42fc4273842e)) (q (w 0x10ac55284a08973 0x2b9c25882730892 0xde43794273842e 0x19241ff829f0daa) (w 0x1c0c3c3859f05fe 0x1bac18580ff0a36 0x191c06986ef11ea 0x2cf447582730d3a))) (q (q (w 0x99409484e90172 0x14561bf87e68857 0x1322298c5590a61 0xffc2d4874909fe) (w 0x13242ac89e48993 0x14c404781f7025a 0x13262f080b9042e 0x169c28d881105d5)) (q (w 0x1b3c185874901fe 0x110436886b10d9a 0x13241c2838706fe 0x15542f0842b167a) (w 0x12e610b84b88883 0xc2c264c5150c91 0x1a6434b86910a2b 0x99409484b90882)))) (q (q (q (w 0x15542f0842b0172 0x1bb437e86e88857 0x1a6437e86968883 0x3fa220c44109aa) (w 0x4b43cc811107a6 0x147c080808f03ee 0x2ae21e9c21709fe 0x15541e985890882)) (q (w 0x2cf405c842b0b32 0x2e421582170c5a 0x1c3c34e40b98aaa 0x2b9413984e887a7) (w 0xee44c94273842e 0x5b44a2887f0857 0xc6c05c84750a9a 0x24841a740b98172))) (q (q (w 0xc6e19b8ac5075a 0x2b1201dc0210075 0x5e4030434f87ea 0x11061f88b1a80c3) (w 0x1daa25cc07f1569 0x4141f245318526 0x15361dc824087cb 0x27c22aac46d126d)) (q (w 0x25c218dc3370636 0x13543494559866e 0x1b6438583428bc3 0x5e437a88f5142a) (w 0x17be50b86228687 0x183c2fcc4d50bfd 0x18fe26a86188c5b 0x188a37ec8f50db1)))))) (q (q (q (q (q (w 0x1c3e3658a870fea 0x285431e80d31245 0x1a4c38781110eea 0x1bf436d858d054a) (w 0x2e413286cb11d6 0x70c535470f846a 0x1c7e25483c50786 0xcac1ec83c308a6)) (q (w 0xdac15286ea8e73 0x14643d5873912ae 0x284239cc0970202 0x186431380d3054a) (w 0x1ce430985f50c4a 0x10fc0cd8a848e73 0xa4436886cf0a36 0x163439c86d50c0a))) (q (q (w 0x45c08a88eb11ea 0x8d4274870f021e 0x15c419683648523 0x106c26985c306f2) (w 0x11e416182ef087a 0x172402f805d1426 0x160c3f285090f56 0x285415286490b12)) (q (w 0x5e430386f50dfa 0x1b2c36b86b50432 0xa4457586db0dba 0x16f434942ef8172) (w 0x1b74177811109aa 0x22ba177c0b90522 0x9cc0a1432d812e 0x50e148821905de)))) (q (q (q (w 0x50c139c3d91289 0x5e414882190396 0x1e1c32442ef91ea 0x142614584a088f3) (w 0x1f3c258840509b5 0x50c148821905de 0xa4612989cc8287 0xeea177c8a70819)) (q (w 0x24221cec409073a 0x1b721ddc27b02e2 0xc3c324458d8bc2 0x172643486b08b7b) (w 0x1b2c36d81ad0685 0x1b5e1ec840a8687 0x2e413c81b90685 0x13a4232825f0286))) (q (q (w 0xd0e0df80128287 0x1a46348837f0d25 0x116a37aca950195 0x24ec2f346fd88da) (w 0xa1c14a890a8e1f 0x240443188d08e73 0xcdc1e1474f866e 0x1db60698a108ed7)) (q (w 0x1c7e19b83d90e3d 0xcdc2e380ad0ac1 0x127438f45618286 0x237c2b0810f1112) (w 0x8d456880cb0286 0x404047831a8ac3 0x12ac26185e70a3e 0x1b6c36f870b0ca2))))) (q (q (q (q (w 0x7ec10b81b90637 0x32c0a180b90ac2 0x1c7a261c23509d2 0x158619b83d9119a) (w 0x130e3cc825f0985 0x158606585610285 0x15842e3c3eb1331 0x7ec27480b90636)) (q (w 0x50c11a84c3042e 0x1a5a0a1cad10196 0x135434c431b89aa 0x1b441bf86da8987) (w 0x135434e45618dde 0xdfc3d386908e3f 0x50a348c58d07a6 0x24aa0a1c8eb152a))) (q (q (w 0x23d40a1477184be 0xa4c14587388287 0xcdc16f850a8527 0x1ce602a87c28a17) (w 0x1c623bac0af0fb5 0x1e4c2d788710426 0x84c43847198b56 0xf34580479b8f26)) (q (w 0x1ede0a088788f4f 0x1f060df80af0f71 0x26323e1cad50acd 0x2992052c0a50282) (w 0x1f5e11f8141848e 0x249a3f3c2590481 0x1c2458047e985be 0x1a8a407c793011e)))) (q (q (q (w 0x186c40780af096e 0x5ac16f8992896f 0x203e25b87930f6e 0x203c3e084930d45) (w 0x10fc25b87b70d5a 0x12de30d83890d52 0x12dc05285d90f25 0x18543b244b78286)) (q (w 0x23c30ac1990616 0x66438487d8901f 0x1c2412389bc8e13 0x1f5a384c4b70196) (w 0x50c3848719037e 0x1f5e06584b70332 0x1f5c07180e10e31 0x1d9238cc0cb0286))) (q (q (w 0x66418582ff0fca 0xfdc5438375053e 0x32c38c880f06f2 0x91c4114719896e) (w 0x1d96122823f02a2 0x1f5e461800d0fd1 0x5043f4c343047d 0x12dc0cc8709109a)) (q (w 0x1c2607181418196 0x286c1fd83490ae9 0x1c5c2af859f0e5a 0x146438183110626) (w 0x16b2188c0fd117a 0x23c3db88090926 0x15742cd843f0622 0x1c2407085ab0b3a)))))))) (q (q (q (q (q (q (q (w 0x32c25b8141019a 0xc46056854a8283 0x202400882590fd1 0xdfc38c85b10622) (w 0x38440443138282 0xdfc18980e30622 0x1e920a0c7190282 0xc4e1098347121e)) (q (w 0x91c18980a50c4d 0x443e087e90ac2 0x1aac1fb85b10b5e 0x16ba052c1410286) (w 0xd26071831381c2 0x1792052c141014a 0x1854047861b0712 0x50604780cb0286))) (q (q (w 0xf1c19583cd0ff1 0x7c1bf82df0796 0x50c0478141015a 0xc2c4d84141814a) (w 0x1d22249c43f0332 0xf841fd863501a6 0x12de16f83c7079a 0x2bf42a5c4d50d59)) (q (w 0x1a2c25b837f003e 0xf1c1e6815e896f 0x32c0cc843f05be 0xf843ff87d882bf) (w 0xb5c4ec455d879a 0x6642ae83c70b3b 0xdcc19b8aec8b5b 0x16b41bc837f003e)))) (q (q (q (w 0x50425b815f0d2e 0x50605280cb0286 0x7c30d80ad0fb5 0x57e1bc837f0712) (w 0x13541e5833d0d59 0x1a2c0af89d905ae 0x50405281430f26 0x12de24980ca82bf)) (q (w 0x7c14987750025 0x50c25b837906fe 0x259c00f429387ee 0xf142ae837906fe) (w 0x16ac26a86e9067a 0x2940a182930d2e 0x32c0af81990282 0x57e18588aa8283))) (q (q (w 0xe2400f898b0c35 0x1ab40af837906fe 0x57e34580cd09aa 0xde41bf8373003d) (w 0x294249815e8527 0x12de0a081430196 0x33425b87ff1695 0x2940af80dd0332)) (q (w 0x12de0a081430196 0x23c056850b0981 0xdd419b85e28b5b 0xe2400f85ad06e6) (w 0x29425b837906fe 0x16744eb44b78286 0x66424985ab0aba 0xc4443844938196))))) (q (q (q (q (w 0xcdc3cb431180fa 0x7c1888293010a 0x12dc249837f0712 0x50c052814102be) (w 0x57e44e859e8283 0x158419583cd07f6 0x163c1e583c7003e 0xfdc26a86ed05be)) (q (w 0x1b9c05286990286 0xf3c3c143118282 0x2d2c1ff83fb060a 0x92c37086bf0cae) (w 0x124e07f87030b3e 0x15842d6866d13e1 0x244c462820d0926 0x1c0c2af859f04d6))) (q (q (w 0x374321824b01fe 0x32c1fb8311019a 0x50434c81430d56 0x114c2744311814a) (w 0x70c19e84a90796 0x16bc34c84d50dda 0x92c39f87a488a7 0x36c25286430956)) (q (w 0x21414984d50dda 0x16bc229808300fa 0x1a640a186ab0622 0x29654a8141014a) (w 0x5060b381bf0489 0xa4e2cf87e51251 0xf12188c0af13e5 0xa94380445387c2)))) (q (q (q (w 0x12de1f086468927 0x19cc2aec46d0e71 0x6440d081990c22 0xf84323830b0f22) (w 0x1a7416f83c7079a 0x1d922cec6af0fae 0x6fc0a086730332 0x50c357859d0b9a)) (q (w 0x169a2d5c0a50dde 0xf2c1e682d70526 0x16ac1e9833d078a 0x1bbc36a859d0b9a) (w 0xa4e0a180a50dd6 0x9b40cc8a950ce5 0xf342d385a90ad2 0x16764de8247127a))) (q (q (w 0x10ce2ce843307a5 0xf4a0a0c1410f81 0x1734057814115fa 0x1abc37782930866) (w 0x17320a0c143014a 0x50405280e101c6 0x19242c382148527 0x99c21442158332)) (q (w 0x62c207812d0322 0x19cc2368ad9031e 0xc2c152892d042a 0x1b9432d81dd0daa) (w 0x2b428542158dd6 0xf0c14b8861011e 0x92c10a83371076 0x11c02680dd0c8e)))))) (q (q (q (q (q (w 0x1abc37786c9009e 0x124c13540dd8286 0x7d40fc81fb025a 0x1bac0a186af0daa) (w 0x191c207824b13e2 0x1f404280db0952 0xf4c06e85cd0106 0x1abc0a082930d3a)) (q (w 0x27c2052c143014a 0x14b451240818102 0x5060b78a2481bb 0x12a210ac9bf0fd1) (w 0xf0a042c083010a 0x292133c32b079a 0xd54468429391d6 0xf4e2a5868a86ab))) (q (q (w 0x2bf2219c2d710b1 0x10f45964493815e 0x14b60b282448a17 0xa1e145828706dd) (w 0x152e3ac81990e45 0x24022cec2df0785 0xe2c4b98863066e 0x1940b980668b57)) (q (w 0x1bcc14389fc80cf 0xb16162836e8b5b 0xa34145801113dd 0x23604680c48bc7) (w 0x19da062c16f1325 0x9c1ba4615904a 0x8244f346738056 0x2c4c04a87068e03)))) (q (q (q (w 0x1c6600284e88e13 0x2c0239cc31f0819 0xc7c467473f812a 0x1e4615787628f07) (w 0x1cca3cbc7a901f9 0x66413447338162 0x1ce608b873884d3 0x167c35cc9bb0d71)) (q (w 0x42c37b47c18b52 0x1bde3ae86aa8217 0x28ba2e8c5d11425 0x1d761358191048e) (w 0x1a121a8c35106a9 0x284a1aac6e70262 0x1ea408047558eaa 0x180403087548f53))) (q (q (w 0x2543d440618d56 0x1d763ae826e8faf 0x104420d856f0b85 0x15be09887d68837) (w 0x170e04a82090f51 0x1364d2804d1599 0x1dea3ecc7051621 0x98408547db848e)) (q (w 0x4c013818e8217 0x14223fcc1bf03e2 0x4c41274509851a 0x202615484828fff) (w 0xdaa3d6c7ad06d5 0x1e84426480f854a 0x19f457c86ce8f43 0x20e62d386ec9033))))) (q (q (q (q (w 0x17a420c11d00c5 0x1fbc514484f862a 0x21be501844c90d3 0x402188c3f50621) (w 0x1b440d41b7836e 0x5c0a5406d8696 0x17c07f8071007e 0x5e0e9810100ba)) (q (w 0x10c00d81451039 0x3fc0c0817f00e2 0x74c28f84ff0202 0x6c02184f48297) (w 0x3fc0c0817f00e2 0x6e38187250202 0x9b2040c0090101 0x52e2b4826f0296))) (q (q (w 0x74e2b484ff0575 0x2fc045832f00c9 0x157c2e58866817f 0x84c28c87030e2e) (w 0x1c5c2af89588577 0x1bb21a5c5190e06 0x1f0c3ac44ff91d6 0x31606284e08b97)) (q (w 0x3023e1c6c50f92 0xb5c4c981510f3a 0xc2c492479d85fa 0x12bc2a381bc9037) (w 0x5fe0cd817e895f 0x12b22a3c3f50da5 0x4e420a43b38766 0x139c0ae81870dfa)))) (q (q (q (w 0xaa40b8849e895b 0x12b6256849f89ce 0x20760df807d0489 0x63a444c1bf03ea) (w 0x5940f8818700d6 0x12ac3fb406b88da 0x4a609486a48fef 0x223e273813d11e1)) (q (w 0x105244ec7ad0205 0x51c30a45358a6a 0x1e263c480768c2b 0x278c16b80cd0b09) (w 0x25b418048a18786 0x146c3d5878706d6 0xdae48280a30a32 0x1a9434985ed0c79))) (q (q (w 0x22a63b08a5c914b 0x232623481a71461 0xd9a27dc19909f5 0x10da465c383012e) (w 0x57406c48cd89ce 0x9ac38a889481b3 0x61a38ac5690a3e 0x1b2a23ec47d085e)) (q (w 0x237433380b90fe6 0x225606f801f03b6 0x233e36881b100d1 0xf92389c71301fd) (w 0x76a1f2c6b307e2 0x11cc1ff48d981be 0x157c2cf84c704de 0x11ce28c87030e2e))))))) (q (q (q (q (q (q (w 0x15e644a857903b5 0x3d404489bd0efd 0x22540ed825700a6 0x14c07a48db820a) (w 0x22540ed825701eb 0x2c0436848df820a 0x14c07b80bf079a 0x1b2c359808f11be)) (q (w 0xf9444a81db04ae 0xbe435140bf820a 0xcbc0d680c90da2 0x19403183cd0df6) (w 0x1acc045805301ee 0xd405f80f5020a 0x76c12b86cb11b6 0xf942bc88950cce))) (q (q (w 0x41407a4063820a 0x233a032c1db04ae 0x1b4205fc3030616 0x6440cc8069065e) (w 0x2fc1fe85a90296 0x1acc01a80570cce 0xd635886530d9a 0x1a8c01a8a530efd)) (q (w 0x14c07b83cd0baa 0x2364032808b0112 0xf94365825700c6 0x28ba01ac1db020a) (w 0x14e0ac82510346 0x134a031c0050751 0x5643f04065843e 0x22608a800480d3)))) (q (q (q (w 0x22e0cc870d0eb1 0x175a05fc1991009 0xfc400240c98826 0x76c06488f481eb) (w 0x62c5a981868193 0x3fc06885e881ef 0x19f435886531032 0xd431d84ef020b)) (q (w 0x7f429f862109fa 0x152c0c082030402 0x194c36686a30332 0x199c33e8131083e) (w 0x20640c88474806b 0xd4563811115ee 0x806333841f03b6 0x53c019c2c30065))) (q (q (w 0x141c18a884f0a82 0x53e0cd81810a7e 0x152a10fc7eb0d95 0x1a8c0ce812b03fa) (w 0x1c942af86530d9a 0x53c10f819b0302 0x414068850309e6 0x3fc03886b10ca6)) (q (w 0x4c40c0853f09fa 0x206404a809f15ee 0x199c10086050336 0x5a038c67d083e) (w 0x1a8c2a587e3061e 0x2bdc038863b118e 0x194c36681db1032 0x13f4283841f0d62))))) (q (q (q (q (w 0x18140cd81810a7e 0x199c33e81310402 0x9540b68994802f 0x1b3c0ed80c908ea) (w 0x80c4024071802e 0x41633e862115ee 0x41200bc01702a5 0x5c082c3f1000a)) (q (w 0x199c03886a30332 0x1c618a83fc802f 0xc3c23d803300bd 0x25409785e90a06) (w 0x5fc2a58043013e 0x1ac432980ff1632 0x1c9438181990cfa 0x159428288110abe))) (q (q (w 0x199c00b81fb0eb2 0x99401a40338c0a 0x41447a40338066 0x1e0a01ac6670332) (w 0x10e07883e70746 0xce01980350d9d 0x1d5200ec1110039 0x1b54302843f0336)) (q (w 0x1ea201ac21d003a 0x1b3c098803515ee 0x7ec333867d0192 0x76c01986a3002e) (w 0xcc35182550aae 0x29544ca401783b6 0x11b43ae403382da 0x14d432f403582ce)))) (q (q (q (w 0xfc4021405f8dfa 0x2a541ac81da813f 0x59c5124017802e 0x4160a4895c8193) (w 0x1c6a095ca4503b5 0x120c23f8191087a 0x76c0b0812a825f 0x2244468a048257)) (q (w 0x23840d78ae50446 0x76c12a86b31192 0x52600b86d115d6 0x53e42883b70949) (w 0x181436587850c71 0xf34181832f10ca 0x119435984e1025e 0x12d433386d50f8a))) (q (q (w 0x13744648a550956 0x1b4433e86b304b2 0x1a8c0ed812b002e 0xdf42bb40178292) (w 0x20d4341412b86f6 0x5b413c41498d12 0x6761c083fe82a7 0x167a0edc4d50ce9)) (q (w 0xf9a073c3ff01ce 0xe442d54201863a 0xf0c53583c4843f 0x99607185ae84af) (w 0x4dc360821513be 0xb0c0b283128587 0x96409b86c1042a 0x61a10ac1f702cb)))))) (q (q (q (q (q (w 0xbe623682c382e2 0x1b040a184e700a5 0x3fa029c16511fa 0x9bc2af87030eae) (w 0x7ec0c382c30322 0x14c355821502ca 0x9aa029c46d02ce 0xbe411e41658e0e)) (q (w 0x14c0f781ed02b2 0x4dc13241ef83e6 0x14c40e824503de 0x68c3bd86aa83df) (w 0x7c423681870322 0x14c047824703de 0x63c02387f883df 0x8f4120846d03e2))) (q (q (w 0x59c02986c103de 0x2bc05885ae80a7 0x1a74102868a831f 0x5f60cc817c83df) (w 0x215210ac2190775 0x2af40d1815904a2 0x169c36e424589ce 0x2c442b383d90f02)) (q (w 0x8b44114265879a 0x66412442c38182 0x3fc11587d885f3 0xbd2189c1990586) (w 0x211c19242f585e2 0xd6614b8790863b 0x6642d3814b0b51 0xede16b87de86fb)))) (q (q (q (w 0x19640a585890f39 0x26ba1ddc6e30d86 0x54406043e58406 0x1d9411e80cd08f7) (w 0x91c3ec80fe8a07 0x6643b28503019a 0x14d624c88668a07 0x17c22a5c4ab0e4d)) (q (w 0xb6a247c48f092e 0xc1c045857f008a 0x205a2abc01b0602 0xbfa2bcc1970e46) (w 0x9bc2af87e50aae 0x1eb448245578332 0x15b421145ab8146 0x1cec17f8309060a))) (q (q (w 0x11b452b456d8f0e 0x141fa80b48bab 0x105c2ea81bf07e2 0x175e0df80130512) (w 0x23ac3ca8b010b5d 0x175c3d183cd07b2 0x175e0df8013011e 0x17be36c85ef0d95)) (q (w 0x29442f8c415160d 0xbc0f881c105a2 0x17c20f8c5d709ce 0x7040f884d30892) (w 0x26420f8c1ed09ce 0x175c00581f10f92 0x17c61c085f483e3 0xf142dac5b509b5))))) (q (q (q (q (w 0x90422a83ca8c0b 0x2b4c26784d9067e 0x10ac27044cf8c0a 0x13a426782390476) (w 0x2a40f681bf0382 0x8ee2eb81f10162 0xb8414e8ad70cdd 0x23d41b8800b0736)) (q (w 0x8ec0f880b10382 0x7c447585d703da 0x16c20f8c7d103db 0x7b60f681f10472) (w 0x7c608087ef0601 0x8ee4f28a150db5 0x28ca170c0cd0b29 0x142df81c10432))) (q (q (w 0x59c37e4245848a 0x91412889fa899f 0x16562738986848b 0x2a1c54781fb0a95) (w 0xf3454782170b2a 0x152e12f84dd09c2 0x16c634784d50d89 0x12da061c28d0185)) (q (w 0x16a428f86d5065a 0x18ac122869d07f6 0x1654543854b079a 0x2a3c10b825f09c2) (w 0x16fe152881a8a97 0x2a3a29cc4e70a71 0x152e2a585d78432 0x1c5c263859514f9)))) (q (q (q (w 0xcb42d245958a32 0x2cf431e45a58d26 0x1b7c38585950b4a 0x7ec10b853b0c46) (w 0x68c27386db151e 0x85e2eb82450a96 0x1adc10b825f1645 0x113a10bc1a30a96)) (q (w 0x1d4c28d82a90f0e 0x46c50a825d0202 0x1b6c10c84e70f32 0x188c1fa86cb012e) (w 0x2a3212ec217000a 0x2b9410c825d035a 0x85c06580b90432 0x13841d8897e84bb))) (q (q (w 0x2a1c2f7858d04be 0x97405c800507ea 0x2e612282170196 0xda210bc30f05fd) (w 0x113e1c082458132 0x18ea29dcaf51015 0x24222a5c6131412 0x14ea087c10f04c2)) (q (w 0x2c842a54261888a 0x6060c0853f09fa 0x29dc0f6c1ed03ed 0xcac44844fd8432) (w 0x105c14588968a77 0x12e625c854b8026 0x9ac35788670c35 0x146438187170abe))))))))) (q (q (q (q (q (q (q (q (w 0x16961ef866a8b2b 0x12620f6c1ed03e5 0xa941b541f38f62 0xa741c6873286d7) (w 0x1e4401b88408933 0x19cc4698333053a 0x12e602684b8806f 0x2d619e83370169)) (q (w 0xe8e16683a3080d 0x175e06585910fc5 0x1e1c07f89690601 0xd942cb85930a3e) (w 0x96e12d89848bdf 0x1daa302c3f50ee9 0x11ac51f461387ea 0xc4600483108c73))) (q (q (w 0x2caa333c3f10dad 0x1194404466b88ca 0x19f614388d08ce7 0xd42143c2871511) (w 0x10d447b43518532 0x1b361f98aa0886b 0xca082c4190209 0x119c23e403382e2)) (q (w 0xc7614c831c88fb 0x228236bc3f30e9d 0x11b40c546fd8f92 0x12ec149470782ce) (w 0xa5614a83508977 0x87a1a8c3f50b59 0x2bc040421f8726 0xc7614d831c8103)))) (q (q (q (w 0x16aa2d6c395069d 0x1364252470b854a 0xd3403784ae8e1b 0x20ac05d81e503a2) (w 0x143c1c180990412 0x1ec42ee85970aa6 0x9540a7823e80df 0x7461bf8726829f)) (q (w 0x4021a6c0e30a59 0x28c40744af90d2 0x1c6e1f88a6c8a5b 0x50a391c2090e4d) (w 0xc5c4d1474f8172 0xc5e33383f10f46 0x50e3a783f10285 0x2a4c54785df0395))) (q (q (w 0xfcc1c984d30f9e 0x2a4a2efc1430432 0x13f410c825f14aa 0x97c3a944fd8286) (w 0x72a3a9c1430e9f 0x50c10c852b151e 0x134a3aac2730a57 0x100c20284e90862)) (q (w 0x7b410a825509c2 0x8563aa81430432 0x1fcc08b818104c1 0x177c0c88143021e) (w 0x4b43cc82150196 0x2a3c27e81430432 0x50c3a781430432 0x14ac12e88f4821f))))) (q (q (q (q (w 0x2512087c10f0286 0x5b443f8acd0856 0x43e3a9810f04aa 0x7c205cc0b911d6) (w 0x259405c4143854a 0x2bc00940b9821e 0x84c34e410f8162 0x57407b41818c32)) (q (w 0x240068058842b 0x7be0f786748433 0x1a1435582050ddd 0x986109872884bb) (w 0x1abc30d83c90d55 0x2852201c6a50d52 0x1572202c2fd1452 0x16dc401442b834a))) (q (q (w 0x28c341443185fe 0x14ae2cf8a4c89fb 0x1634260830b1259 0x1576362839b073e) (w 0x163418580a31145 0xd7c1bc855d06e2 0xb741ef891a8abb 0x177e05185e48b6f)) (q (w 0x1ba447a83f10b1a 0x15761bc855d054a 0xe341cb82dd0f85 0x57403147298d8a) (w 0x174c1f8829b0cd6 0x1ca436288eb1346 0xcc4256800480c7 0xdc416e83df0752)))) (q (q (q (w 0x32a14dc2970536 0x1a6c256833185f2 0x2bba1d4c0b90d5a 0xc2c1d488f501ce) (w 0x1a1c14d839b0b1a 0x18c55c86ed0aba 0x18e1bc86c50e52 0xc2c47a864915dd)) (q (w 0x31214dc59f0fca 0x2932062c2dd07be 0xe3455c83790536 0x18c26a868f018a) (w 0xe6c2c689a30d32 0x18c26a868f018a 0x1a6457a85e48537 0x1a3c1bc89a3073e))) (q (q (w 0x16341fa806309aa 0x139c2db829b07e2 0x13ac21340638536 0xffc181830d0c5a) (w 0x28242f287030b3e 0x142608381012e 0xfc42c683f51572 0x191408586ac8537)) (q (w 0x8b406985691626 0x2934085c8bd0b52 0x135427586ed0616 0x176c43b8536873f) (w 0xffa1d4c3f10b1a 0xea41cf83030216 0x163426a84ad15e2 0x2ae404b829b07e2)))))) (q (q (q (q (q (w 0x241c2c6410b87ea 0x13ac316439f87e2 0xea6185830d0d32 0x25c085839f0606) (w 0xfc42c683f51572 0xfc41d4858c8217 0x157610d805e8753 0xe7e1cf83030751)) (q (w 0xc2c2ed84eb0dd9 0x14bc0a281348753 0x154c279893103d2 0x8c406a82a5054e) (w 0x22f445185a901ae 0x196436180a307fe 0xc0c1d440d589aa 0x28c1cf84d501aa))) (q (q (w 0x42c260855d15e2 0x2ae42d880c500c6 0x5e41f8858d07ea 0x18c02f40d58536) (w 0x1a6202fc5b1018a 0x42e49d85891452 0x226c08582310f2d 0x61c54d82d7025a)) (q (w 0x136c24f891b0996 0x2bc4051805f03f6 0x3541c084c10aba 0x2ae427385b1018a) (w 0xa6c1f8858d07ea 0x17e14d815d00c6 0xec414d815d1325 0x125c1b3405f80be)))) (q (q (q (w 0x101c166865e81ab 0x16c4062806307b2 0x31432f413580be 0xe0426041458b62) (w 0x167c57883f90436 0x24a427c87e50262 0xb5c1da836f1572 0x136c2688993079a)) (q (w 0xc2c02f80630ee6 0xdc2eb80608537 0x91c0b8825f02ea 0xed419c84e10026) (w 0x4c427c8017050e 0xb5c16f81cb15e2 0x109c59e85b11326 0x32c577858d087a))) (q (q (w 0x2bc201bc4151492 0x43c030c4c10e7e 0x109c2d8886f162a 0x245c32441cb82c6) (w 0x13841e681cb1572 0xa6c265803702de 0x2bbc524830b0196 0x51422482c9082a)) (q (w 0x18c21e81350b1a 0xde213805f018a 0x1a2a09ac0990f99 0x200413241458ebe) (w 0x13540a241cb8d5a 0x16341e68b3d0396 0x2534030414587b2 0x134c0fd81450172))))) (q (q (q (q (w 0xf3401b842700c6 0x57406583d90b1a 0x23d2030c16f09c2 0x51412b41cb80be) (w 0x32c213805f167a 0x2419f84151492 0x197c14c81cb0572 0x4d2132c5b1018a)) (q (w 0xf341ec858d0616 0x97c4a684e10982 0x109c0318ab904ca 0x4d614f8af1006e) (w 0x23c0f38a1f0a9d 0xabc009833906e6 0x17c031829f026a 0xb5c2d880c50cbe))) (q (q (w 0x4c4030899305be 0x2bc420a8a490196 0x19209ac1cb15de 0x1384009825f0156) (w 0xdd41b783b50672 0x1634181866e84cb 0xa9416b892905f6 0x8743ac86ac8537)) (q (w 0x156c04c84950982 0x154c42d81e703c6 0xa6c2c485830ad2 0x4c409a82651572) (w 0x10545778a490196 0x16c40318af10396 0xb7c01b842700be 0x4d60fd80611326)))) (q (q (q (w 0x514270824704d1 0x1ccc009414587a6 0x2bbc14d8ab90c0a 0x5142af87e511ea) (w 0x4d405c8a950196 0x197c213805f00c6 0x264c16f85b1018a 0x18c26981fb00c2)) (q (w 0x7ec2694037806e 0xff42d4856904de 0x16340b884e1079a 0x25ec4ce83030322) (w 0x197c14c844b141e 0xdc575846507a6 0xde03180c50b62 0x7e00f80b9002d))) (q (q (w 0xdc25885090f91 0x18652a803680bf 0xfec349832d0c79 0x157c2b387030f02) (w 0xe5c00f83a106f2 0x23d42df86a880c7 0x18c13588a50d56 0x7c1d0837903f6)) (q (w 0x25843114063872e 0x98c12f80630c36 0xf341bc83a70742 0x7ec123805f11d6) (w 0x1d7c065406380c2 0x189c30d8623152a 0x11dc183841a826b 0xa940cc84fb0846))))))) (q (q (q (q (q (q (w 0x1b6c36c8a950196 0x1bfc4088781110e 0x9ac2af85650ace 0xdc3f6843d0912) (w 0x1aa41c085be828b 0x4d40a286ab0eee 0x7ec12388eb079a 0xf64030825f0892)) (q (w 0x1fb402f8aff003e 0x108a09ac03700c6 0x103c51e85a70e6e 0x1aac3bb86a9046e) (w 0xdc3f6843d079a 0x1b9c242856c828b 0xdec18586e10d7e 0x1b620e5c3fb07fa))) (q (q (w 0x1bfc3c081cb12de 0x9ac2af85650ace 0x10f41e68489028a 0x103c00f83d90fda) (w 0x4d410d8037046e 0x7ec12388eb15fe 0x18c12f87ed0892 0x186030803700be)) (q (w 0x18457382d10f9d 0x20fa02fc03700be 0xe6c269406185be 0x4d640a8a5480c7) (w 0x4d20a2c30b0d31 0xdc02f83b109ce 0x1f420b84a880bf 0xb7c1b983c5127e)))) (q (q (q (w 0xfd4309833711a6 0xdc02f88fe826b 0xd9415284fc806f 0x57c526405f86ce) (w 0x3be15e80ee82bf 0x7a0e5cacf0f6d 0x78e1bc837f069e 0xc7211bc3f11529)) (q (w 0x1b3443183190646 0xe0c50b425f87d2 0x9a642d88ec84cb 0x1204241847d08b5) (w 0x3bc1fd429b89ce 0x167c136826b07fa 0x145c38185130abe 0x2c8434e40ef8496))) (q (q (w 0xfd419d424b8c8e 0x59c06142a78012 0x90201ac46d006a 0x3a402e40c382a6) (w 0xc54283878100e2 0x3a6209808480e3 0x146a157c8b70cfd 0xb26080830d08f2)) (q (w 0x1a843bb821f080d 0x268a168c6a507ea 0x147c29b42fb8b4a 0xffc1818988860f) (w 0x131c21e85230712 0xc1c2d485e707fe 0x185433b86af0712 0x262429143078c36))))) (q (q (q (q (w 0x1b615f806c862b 0xafe05380ab0f25 0xc0435583211479 0x11944d5431d9452) (w 0x1f942cf83fd0a46 0x1a8448f8601063a 0x11ac51d431d86be 0x14cc00181568643)) (q (w 0x1a8a191c4ef09e2 0x22ac32483790de6 0xcee07f851b0f0e 0x19ca19fc3f50ab1) (w 0xc0c2918a2b05ae 0x3fc28d87870676 0xc8419f86a90d46 0x238a1b9c0290056))) (q (q (w 0x4ac16d839b8f66 0xdc54b412b8afe 0x19242c187ab11c6 0x270406b812b060a) (w 0x16ac33b88790d16 0x4ae327869f0d4e 0x167c080836107f5 0xc042c487e50a3e)) (q (w 0xf2c1e282d7079a 0x1554300439f8656 0x186c1648037000a 0xdfc1c083610d5e) (w 0xc3407343a187ee 0x186c00280570c02 0x4ac1cf83a10fea 0x541fb8373019a)))) (q (q (q (w 0x28f435486a3004e 0xa40158321067e 0xfc43bb83c48257 0x1ddc2f743738d4a) (w 0x1a1cfc6a507e2 0x19dc1e1887907b6 0x33442c88bf05ae 0x9c1cf832b06e6)) (q (w 0xfc419f86a30052 0x149c4d9439f8d4a 0xf9c16a8545087a 0xf0c18182e3057a) (w 0x216c3c382d70c92 0x33428c851b10b2 0xd841a083730202 0x1a9c35084890656))) (q (q (w 0x1aa435180210d3e 0xe7c1bc86a507e2 0xc8419f8a3d0256 0x25aa010c0290056) (w 0x334003885907b6 0xaf635283f106e6 0x1c08483030ccd 0x1e1c1e3861b0c92)) (q (w 0x227428d82d7012e 0xb561f880ff10b2 0xdc2c182690d5d 0x16cc16b84110602) (w 0xb5406689c1078e 0x1a7c350871b0d56 0x1a8c35480150c9e 0xcd43bb868b07e2)))))) (q (q (q (q (q (w 0x16ac33b8879057a 0x1a941cf83790042 0x9c2448a3d0256 0xac190833f0d46) (w 0x36c3c940218052 0x1d9c0ea4027808e 0x8401384528257 0xa4c461803683ab)) (q (w 0x8451e85ab0cee 0xf6c352841f06be 0xcac19e879314c6 0x9e010802703aa) (w 0xb6c3c382e30c91 0x34c59088590a36 0x27405084f50afe 0x193c34f80d3113a))) (q (q (w 0x16ac33b409d8c6a 0x274345887d0143 0x12c1e5832b147a 0x107c1af803d0092) (w 0xc743e4403d804e 0xf3416b877707ba 0x1e4c19e83c50796 0xf601086a1007a)) (q (w 0xf343bb89cb0d5d 0xb5c2cf89d7006e 0x1a2c59088590e06 0x18d420f835f147a) (w 0x11c3c980e10f26 0x84013803d019a 0x18040d58040804f 0xc0c1868523000a)))) (q (q (q (w 0x34c458833b0c36 0x107c51e83f10d4a 0xc0c18a403d86be 0x1e1c2118649087a) (w 0x146428d841110b6 0x135c292886b0ae6 0x107c51e864f0d3e 0x122431a803d06be)) (q (w 0x9c15c83f10d4a 0x2cf41af841f0042 0x16c0c287e0804f 0x11ac2098831056a) (w 0x841af80270d52 0x1fc0748afc804f 0x104c41889f50f26 0x9c351802108d6))) (q (q (w 0x1e4c03e82b6807b 0xcdc1fa8021008e 0x12601e80270d46 0x185416883890e4d) (w 0x129401b84ab0d5e 0xb2c09584930c36 0x16c3c982bf127e 0x12c1e68295053a)) (q (w 0x2bf42c783c51126 0xfd419b803d0092 0x8435080270d46 0x274c538829c8043) (w 0xf60cb814a804f 0x1b62024c37f06c9 0x16e36786eb1352 0x9bc135819102ed))))) (q (q (q (q (w 0x4ae14f844e813b 0x9020bbc13d086d 0xf144f78a2709b2 0x1c320c2c33707ea) (w 0xb1433e4197838e 0x188c27686de83ab 0x43412f42698cfe 0x97e31786d2821b)) (q (w 0x20c2e242958146 0x304038853e856b 0x1ba2038c19b02fe 0xad40e440c191ea) (w 0x4c42a041c98172 0x2afc3748aa90336 0x1a1c23288f50dda 0x3d4274860f0172))) (q (q (w 0x2b1a15ac671003a 0x1b4a15bc2b5043a 0xa5440542b98146 0x30405c86870262) (w 0x22412882750322 0xad410e8671056e 0x1bb455d80708113 0x45436e82510112)) (q (w 0x74322860f056e 0x72433882b51502 0x6540e68322803b 0x202c3ad81e903ce) (w 0x14643c686e30cb2 0x2a2c2f240718202 0xfd41f886d30dba 0x2e4343809511ea)))) (q (q (q (w 0x1c409886e90c52 0x89c05c8687012a 0x19c4376801d0c52 0x226545825e80e3) (w 0x16a4369851f1411 0x25120cac3fb0c5e 0x1b740448195079a 0x22600e80710c52)) (q (w 0x2540db81910081 0x19c4128823d02a2 0x18a40e480b90d0e 0x1b140388201003a) (w 0x97c1b580c0803b 0x2e434383f1003a 0x8d200ec08900e2 0xe7200ec01d006e))) (q (q (w 0x1c61f8853107ce 0x2261e6894709b5 0xd1c255824709b9 0x84c1c480890e4e) (w 0x22600e86ad0c52 0x11944c38a090da5 0x82c27b84d68183 0x1bb40cac759041e)) (q (w 0x16a42b4851f0182 0x19c4371865907f6 0xdc113801d0d5a 0x1b8c32c81948183) (w 0x13fc00e86ad0ce2 0x65601b82270ad2 0x6542d488eb1071 0x30454586d307ea)))))))) (q (q (q (q (q (q (w 0x224378862907ee 0x6561e683ba8183 0x30401b83cd1321 0x18a044c0890de2) (w 0x150421e84d30e6a 0x23ac0f686ed025a 0x19c4362803707e2 0x2244b286dc80c7)) (q (w 0x254450e88628183 0x3fc369829f019a 0x196450481010aae 0x1c0c1f886c50d86) (w 0x30437687590abe 0x18a404486dd0ce2 0x1b4a060c01d0d5a 0xc0c04b83d90be6))) (q (q (w 0x4b40cc80631016 0xfc447581ed0dda 0x1b740fd8671006e 0x1a1c10986f10112) (w 0x1ab431480c10406 0xe541b84063803a 0xccc2da4089914e 0xbf416b89d70786)) (q (w 0x2242038a6d0606 0x1b0c371803d0b12 0x183c00e86ad0cb2 0x18c36280710226) (w 0x3061ec867107e2 0xf6420383030775 0x19c406086ed0332 0x2241f8801d0d5a)))) (q (q (q (w 0xdf2044c6c500c6 0x1b0c32c830b032a 0x22400286dd0dc6 0x74356819900c6) (w 0x2cf4322401d8ce2 0x6440a881b68183 0xda20cac041144a 0x24720e4c2a506fe)) (q (w 0xf2c1e282d7079a 0x167c59983c2839b 0x3fc2c2870305ae 0x23aa0e6c1cd019a) (w 0x1bb40318089000a 0x278455b401d803a 0xb0425f844280c7 0x8240f34089829a))) (q (q (w 0x7b61c18244829b 0x22a2100c3f513e1 0x5bc23e420b94d2 0x104105880d1492) (w 0xdc00e84691536 0x83e113801d034e 0x293211ac21b03e9 0xae434342458d22)) (q (w 0x94600e84ad07ea 0x1c0c2cf80370489 0xfc436e835f01fe 0x151c34d820f0dda) (w 0x91600e8167041f 0xb5c14d8a290dd9 0x265420a881502e2 0x1e1c273801d099e))))) (q (q (q (q (w 0x12b412880fd0a36 0x9141f886dd003a 0xdec200420f841e 0xffc01f82ed05b6) (w 0x167c02e82fd07fa 0x146c38185050f0e 0x1bb201fc30d0202 0x3dc16b829b095e)) (q (w 0x1b742568251102a 0x139c0b7817107e2 0x34c060405d803a 0x743628a310d36) (w 0x127c02e820f09ce 0xb6a00ec01d152a 0x15ec15582fd0002 0xbac2a282ff0ad6))) (q (q (w 0xff4462838507a2 0x1f94408878107fe 0xc2c2af85650ace 0x17608a82ee8003) (w 0x11bc09c81a7030d 0x4e433281868183 0x10f43a1420f88de 0xac1878a5105fa)) (q (w 0x69429482d70c02 0x6443a581710552 0x4e4350846f030e 0x2e40b380c10d56) (w 0x2ab403580128057 0x1a840df802b13f2 0x83c05c81390e96 0xaa40c3402b82ce)))) (q (q (q (w 0x1ff4025846f0272 0x162025c0b90f26 0x61c025800d034a 0x57423781390ffa) (w 0xbc19083d28097 0x4e405c87c70096 0x4ec0ad402f8056 0x11bc09c80b9030e)) (q (w 0xf4c017841308a2 0xae05c86610056 0xbe30f83910dad 0xe44017861f12e5) (w 0x23d2017c3930716 0x1bf2017c02f07e6 0xb2c1f3404b8666 0x187c1ec813480b3))) (q (q (w 0x12a035c4c1005e 0x187c18c831f0c3e 0xfcc1ec84070606 0x273c08c404b805e) (w 0x1ac1ec804b0812 0x1da017c3f3005e 0xba025c1170e72 0x220c1d5402f8372)) (q (w 0xc8400e406b8ba6 0x3064fa801c80ef 0x22da08cc2551585 0x274411e80cd036a) (w 0x2e433d81fb02b2 0x2e400b82750232 0x175208cc1a304aa 0x291209dc28d0512)))))) (q (q (q (q (q (w 0x3920acc0b902c2 0x2e43b9816d0962 0xcc43a40e584aa 0xce12a80b904f2) (w 0xabc0e888b70d11 0x131439e893082b7 0x6d4255815a8373 0x3341e6823d09ba)) (q (w 0x1e7c0a981fb043a 0x95400b82770186 0x10e2061c0b904e6 0x27ea0adc2af06fe) (w 0x95400b815b036a 0x56e05c81fb04e6 0xf340e888530cfd 0x3343ea81b5128a))) (q (q (w 0x7ec139801702b6 0x1d244e5415b8172 0x6d443f80cd055e 0x21440a78773079a) (w 0x56400b815b0956 0x53e0fd80b904e6 0x2bec0bf888d0ddd 0x14f411e8b0302a2)) (q (w 0x146428d81b50f1a 0x184405181011136 0x7ec10e814f0d12 0x9cc0028255002e) (w 0x44408c80b90196 0x127422f40c38186 0x5b44a284dd0a9a 0x95406187d308ea)))) (q (q (q (w 0x3cc08d40c382b2 0x9cc23a81ad128a 0x30c072887f0066 0x12c4328403382b2) (w 0x56406180330446 0x2e443a40338172 0x1b6c21f82688187 0x39636f8a0b0db2)) (q (w 0x3ce152830d1145 0xf641f883170f11 0x1a243c586ea8233 0xbe04a802e829f) (w 0x720acc3d909c9 0xf643d1415b8952 0x1de400e417f87e2 0xbe0178af2835b))) (q (q (w 0x1f9a0dfc46d1495 0x8e4464420f82ce 0x250211cc6c9041e 0x33411c86ef076e) (w 0x173402b8611041e 0x8e610780470106 0x6440d18b4b0d5d 0x11b4364821912a6)) (q (w 0x8f4123820f019a 0x173211cc1670472 0x11c11c805701c2 0x269c00e4047841e) (w 0x8e6153801c841f 0x1a8c4ea852301cd 0x32c352802107ea 0x916094802b0d52))))) (q (q (q (q (w 0x8403c80d9023d 0x134c259829d05a6 0x1abc30d821b09a2 0x9141bc837f0702) (w 0x1a8427381290196 0xfc41fa86a50d46 0x1aa40348036823f 0x1a8c33b80a30592)) (q (w 0x364300406987ea 0x1a6273802100d2 0xe04357861b000a 0x47c1f886a506fe) (w 0xfa128c3f50d46 0x22f40c586010322 0x2754291815d01b2 0xfe353869f09ce))) (q (q (w 0xfd435182a10042 0x104c18181948317 0x285c2cf86a907fe 0x179430d87030d56) (w 0x62c06580050202 0x47c33b80a304a2 0xfd435183f10d4a 0x285c4bf86a8823f)) (q (w 0xfd435180050c36 0x8416e82a1007e 0x1a8c12286770146 0xfe1fa86a5023e) (w 0x86c26989d50899 0x8416e806912fa 0x186c002829709ce 0xde41bf83810d5e)))) (w 0xfd435186a5007e 0x1fc3f1023e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,794794079396672052970954178589),(2,123160269013145),(3,102265051635847),(7,16308986039),(11,14362787926),(13,15238852613418789494818),(14,1982578),(15,14362820694),(16,133603548848192),(19,1094501717608333506),(21,127005874454574),(23,123705259122711),(25,14362878139),(26,1441254696840339512),(27,2039994),(29,14026924169),(30,130869909619371662761017361),(31,1094497317883707456),(32,16174940336),(33,1013431974969417873),(35,1116995523670302840),(36,12618117935304398225478),(37,8302034751046850977937),(38,1094478076094898315),(40,133605092581515),(41,1080966727188471920),(44,8966131051249465434306),(45,106394622747099001271402576),(46,68010268644552503817937049),(47,12618608874393092939858),(48,133605092466827),(49,1117025764670030032),(50,9187523502581048852632),(51,936836693155233928),(53,1117025213303406744),(54,136128400686889749762659555718424179056646),(55,103669853657478479611355161),(56,1085491218274844825),(57,105565599457344),(58,12987588791864161697846),(59,127006881923186),(60,65289816507427531120648328),(61,66800826302568819349110920),(64,8486502191233452327059),(66,133605830647955),(68,277330306792439746886575341625),(69,508942495779250218),(70,534854175943384603354314457224),(73,123615100178949695544115210),(77,1121530462734917785),(78,1441245348642693176),(79,123708078497937),(80,7084369427270908559424),(82,74962256289212361784475745),(90,1094490718129545350),(91,963870386218524806),(92,1581239),(95,508942495779250198),(96,124259243802738),(97,1116998823077740696),(98,1982669),(100,132506319282351),(101,1425454),(103,15089733908563463725062),(106,12618090908758831423510),(108,130853628944526),(110,136355684163810),(114,5030631862445970836595770831593519),(115,463924093839401040),(116,133606166192275),(119,47688082829932397457944366957449158682),(120,8302034753245873905809),(121,3800466176732372844561),(122,14966702233),(123,8781686107067412504746),(124,544965794837250073),(125,396364600662245398),(130,33853797224871843798065186),(133,8855274878242556166166),(134,8302034750497094869137),(135,968380584794710154),(140,132506252230816),(148,8265145753304180457519),(149,12618469216075332902937),(151,72846562218775744254320696),(153,14966857915),(154,1094495670227361986),(157,13087760559),(159,71939609680754869359984774),(160,16175087805),(161,56630687907862),(162,1080966171660525626),(163,1116992773347090489),(164,931005871429744064899861381174),(165,130869909619371662828232738),(166,11437526291493953937430),(167,614087779435331780147197378607),(169,106115489947808),(170,1288131758210605114),(171,163831125205002),(172,15101214874),(173,124258908258418),(175,4169428084752198066258),(178,292766964886224918),(180,1441218405574606903),(187,74962256325246109491847303),(189,53332488683542),(190,11142342363015744405542),(191,1843395),(192,9150422813657874776121),(194,73450582438284025933283474),(198,133605830877331),(199,8855405529915917942896),(201,13208337187767973240879),(203,73450397948329140065583250),(206,1585320400987488281),(214,136903291977842),(219,26391433527318),(220,36574286084332232873795634),(222,11289920815357093109778),(223,102816082509966),(228,12618117938603604238358),(229,73450729886136926427529366),(230,122059884339280),(232,4464634536726975143992),(233,15975704609032015052847),(234,8486502191785355919569),(235,175934276116540),(237,102266796138550),(239,15973564591),(240,113643491624268673533354039),(241,8965955363578688839769),(246,12618117929805699014681),(247,9150449853955188408377),(248,4966629398),(249,15237537589268316872726),(256,1035946125889290374),(261,132507124596912),(263,842266599142613106),(266,1071983167366627503),(267,183626025713681),(268,9866182799),(271,123709622509762),(276,107295856132375647535620130),(282,1121496924475826326),(283,1843375),(284,1035946121862733938),(285,131956428898385),(292,35738087718959),(293,1288165845353332856),(295,2029367053930761338902),(299,8191345276106266869906),(301,12550815901),(302,9150666030035837517881),(304,36574175471427284195876889),(306,66527366406169),(307,122059347435603),(312,7158165463548002771082),(323,8597218688323234226386),(327,436899746758737942),(328,106115422830749),(329,9150621010532305518689),(333,8892371097649285554346),(336,53332153016342),(340,15973564593),(342,1040449725516693654),(344,8781690634857973473415),(349,10589421956753596620825),(353,292766414593712170),(356,463924093771759633),(357,133605092892873),(365,181424519471114),(368,102815746203675),(372,9150404801458388541468),(377,121510599155912),(378,7564079388915934544008),(380,62126769528879),(381,1117025764669857986),(387,9150449851754152206400),(392,126458267099283),(393,508942495980576794),(396,1013426478418247825),(397,126456320385126),(403,1008921229120831632),(406,1288077326143430681),(407,1085484072456175761),(408,95665095450683),(415,133605092352135),(417,7158178974346951868550),(420,1080966725309087856),(421,10589421956753663729720),(422,102816284008587),(423,133605160050823),(424,8966158070098450612428),(426,8855473083357954695207),(428,999917328266371207),(437,999920070468231223),(438,1121529912442413250),(454,1121515618656944322),(455,977399330331181209),(461,3800425643785635577926),(465,8597196170325365694617),(470,614085967522769794793001386134),(471,4464621029226292314160),(473,14967087291),(478,1085489570417098953),(480,8191322754260644618390),(484,4464621029226963206169),(497,16309297365),(498,35737819299865),(499,123709890822338),(503,27717673030),(513,614090803521236679886690058296),(514,1504325430508658762),(520,23757471843),(522,16242229475),(523,124804368777350),(526,1974467),(530,8892402616800571162769),(533,11745239179),(536,4464621029225822470182),(537,13623672858),(538,8781695141208057888977),(541,819740354534367366),(544,122601989398551),(546,8855274904080005603375),(551,12618009843414642122777),(553,122059884830874),(560,106115490054289),(561,1288115265536188444),(569,86744892178375571109584952),(573,94011465785370),(578,1080990361923018823),(581,15973761163),(583,4464630027627306311705),(584,7626953570371634206016490371997718),(588,616561242880162815798276448391),(591,1826993),(595,1094498969164882107),(599,62128917135382),(603,136354273886236),(604,8965964399369407094918),(605,8486502173637977514081),(609,131953878524016),(612,544992186270933072),(615,15168135343),(619,27381350458),(629,16174940305),(631,1747451634491129890),(640,1364693503376367672),(641,842270994436988975),(644,16376553667),(645,1657452763560812561),(646,3449113),(647,3547417),(648,157783073046566),(650,544997684231807063),(654,9150593972441799458873),(655,3547423),(656,1805998429646946338),(657,1080969470195408960),(658,26844479546),(661,226506979418200),(662,1540287703248683063),(665,3186987),(666,7627032798534148470356282938957846),(668,122607359090854),(669,950307905725480982),(670,3481903),(672,4169432579003291918374),(673,3186995),(676,3383607),(677,8965959893568273334406),(678,995407130697097386),(680,1544765462205054998),(681,3547447),(685,13208332681419566800943),(688,9150666047630171045977),(692,3547457),(695,463901551636111385),(696,14647165200672710262850),(697,3285347),(698,14942313105852063088706),(699,15052993570294320398402),(700,292764765259087889),(704,136905372786896),(706,5369315354),(707,3514703),(709,206716307021912),(711,133605092835482),(712,1080959577744744497),(714,710652543034858720026270597176),(716,16242319553),(717,80273610948675),(718,122060556353675),(722,16644980941),(723,193521630584924),(726,1094498418938814599),(727,1080944184179867760),(728,16241942714),(732,1071983720075436198),(734,1504264404861640721),(735,508963389251977303),(737,66524144779289),(739,1843357),(740,188030850195478),(741,4169401058205087760431),(742,1116972981198831736),(743,1094496769738989718),(744,1945617168410738705),(745,16175014089),(748,1532043),(751,508960090113105975),(752,123157785501792),(753,133603750527158),(754,62128917250070),(756,14351864157160289263626),(757,15973761229),(758,1441187618846343197),(760,5608458770086332391440),(764,102264246001680),(765,29059375130),(777,133605428486346),(778,1116998272919207993),(791,1974487),(796,133606233923750),(799,102264782872600),(800,1035930179346415643),(804,183625354764368),(808,1999041),(815,136902889504962),(820,2343063),(821,16174915754),(822,1080982122230399088),(840,9150675054829426393177),(860,15976740386917927280662),(875,8966153571446625468610),(889,133605160050886),(890,1818670),(891,8855301932278463569979),(892,1504264404458881094),(893,121510599205058),(894,999914579420528720),(895,3383655),(896,4827785482278861670450123669446678),(897,3383583),(898,2629919),(899,102816149790862),(900,292766964819116057),(901,56630687973431),(903,3088406),(904,2941215),(905,35737886392346),(906,130873119857255742324539417),(907,3449209),(908,130856917516441),(909,8892344074404938547394),(910,9150593986187708997784),(911,136351925076083),(912,133606233923782),(913,36574286124867380446683161),(914,3383599),(917,4464634536726706651192),(918,13872496542763753201752),(919,2892063),(920,2891798),(921,8191327264457543311495),(925,3481959),(928,1013430875457847450),(930,120958829879451),(931,1292580925569687590),(934,55012581810496695578968118),(936,828762948495417479),(940,1441214007528063023),(941,25841342136342),(944,1949891),(945,8191322754810400415879),(947,8965991420966902775942),(948,544983388030206007),(950,508945244759498769),(951,29058850871),(952,12953321617),(958,1121530463808848073),(959,963850593868234838),(960,3514721),(963,3481935),(965,3800421136335905357871),(966,3449143),(967,1950157048700657686),(970,1008886590141939808),(973,58034047809302028981575737),(976,122058878435484),(977,14899970243),(978,4464634531777360658488),(979,121503618965526),(980,30790016876566),(981,3449175),(983,1292581477405999126),(984,3383639),(985,23018946630),(986,134155519721666),(988,8486326530506415587462),(989,1292563332980850710),(990,819735405792378934),(991,3247018815225808371782),(992,1589803107813351446),(996,14832697538),(997,9150593984536427307062),(1003,30790016876569),(1005,103908211294230),(1006,122060220686486),(1008,16309346474),(1010,3383631),(1011,12550750362),(1012,58639839069354975732777094),(1016,132505111371921),(1018,48384350666777),(1019,1094477526070108243),(1021,1044962120432017583),(1023,3800277004654618165270),(1025,13208413754460270542886),(1026,35737886392342),(1027,1094477526137757862),(1029,26391433494550),(1030,1117025214712823984),(1032,3481969),(1033,132506654998729),(1037,62128917250118),(1039,1693488165703065656),(1040,13872496542762679066649),(1041,292766964349526058),(1042,1116998270905163831),(1043,8929061901822569136274),(1044,183626025934918),(1045,13872496542762075086873),(1046,13208332681418425950255),(1047,130857051578507),(1049,133603213631642),(1051,931039720983483672916476493896),(1053,999914579554795714),(1054,2398346976349900914710),(1057,1094496770007195795),(1058,13872942401875641950264),(1060,1802301),(1061,130853629116558),(1062,14899765402),(1065,47832514355250),(1067,16175087803),(1068,4966629402),(1069,3449191),(1070,1013431426757615810),(1071,999917328870465671),(1072,8191349782456284315798),(1073,1013429227600052418),(1074,1085491219483205826),(1075,13872496542762007986201),(1078,122059885076619),(1080,684627416971264024),(1081,2250768520160596934678),(1083,157786428866640),(1084,1094477526070509718),(1085,1013431976446238880),(1086,1094477526070542490),(1087,106115422830746),(1088,1013431976714641568),(1090,14899847322),(1091,1585320401323089945),(1092,842274297670353043),(1093,999917328870744214),(1094,16175128798),(1095,8523413698177427456135),(1097,122059885224090),(1099,1094498968359362743),(1100,134156727935186),(1103,1022428728394137754),(1106,96722330575308749361905720),(1107,1013429226861772953),(1109,53332220182554),(1110,53332219740177),(1111,157234122432534),(1112,436896997308579865),(1113,436897547735875654),(1114,122060556288083),(1115,391843957598208026),(1116,2809878),(1117,48384350765078),(1118,436897547735482390),(1119,396364600662482970),(1120,123616834470152191827386402),(1121,1094477526070411403),(1125,1540297598853333017),(1126,9150666051479267958950),(1130,1121502421899804825),(1131,109413756493959),(1134,106114617417881),(1137,1540287703315832914),(1138,157236001693722),(1141,1974494),(1142,13208413754460270772294),(1143,2343067),(1145,1990869),(1146,1892574),(1148,9150679567226287751366),(1149,72846562218775742375272504),(1151,16712098012),(1152,15101214925),(1153,136905506750658),(1154,19193847863),(1160,1843387),(1162,999914579756122306),(1164,4464634540575601393744),(1172,12322934004627232448586),(1174,436896997980028953),(1175,133603213631627),(1176,1396163716999209010),(1177,1117025214175772872),(1178,1892567),(1180,116561857282242),(1183,873796744135131270),(1184,62127373238289),(1189,8523395679382683443335),(1195,66526292623385),(1197,12655457293009133510712),(1199,463919145969467414),(1201,1094496770006950035),(1206,122060555313227),(1211,8892402627248079315142),(1212,132507124703431),(1213,132507124703408),(1215,16309346506),(1217,136905507004598),(1219,1949911),(1220,16175136976),(1223,14765531293),(1224,1802427),(1225,16242000042),(1232,157233853972505),(1233,132505715441858),(1236,1585333595798167632),(1238,1121530463204810946),(1245,227053110976534),(1253,1585333595798208599),(1256,103366643802266),(1260,62128917250122),(1261,1094478076094660755),(1262,73450582312183234219262006),(1264,132507124760765),(1265,999914579420528794),(1267,4827785482278861670450123736801302),(1268,136355616964783),(1270,6899906535768877908119),(1271,8966135548799832473746),(1272,8486502191235264069766),(1275,8966135551548611543186),(1282,136355616964784),(1284,19193847833),(1285,8486511180284925698087),(1286,8966117531103727730842),(1288,62127104802833),(1291,56630755123225),(1296,463919145969926218),(1297,1080966175620202523),(1298,16175087786),(1299,134156727894231),(1301,183625354764362),(1302,12323506031599903498314),(1305,16644980923),(1306,824256600088977543),(1310,1035945574924869696),(1314,133053457809578),(1315,15973761199),(1316,1851567),(1318,193521630584920),(1319,193520556769297),(1322,16712097980),(1324,67103352950441142543122578),(1326,13423362236),(1327,16175087791),(1331,136905372786864),(1332,16174882992),(1334,72846082666534655126831298),(1340,9150422813659485626426),(1341,9150548930945954291766),(1343,1117015863091470423),(1347,1117015867252736089),(1354,1818799),(1356,122056126210131),(1358,1080963972637270070),(1361,16175087821),(1363,1504258906900848657),(1367,132502963740838),(1368,123709823729818),(1371,16644980924),(1376,13872496542763753201720),(1381,9150404794861318774800),(1383,1094477526137757831),(1387,136903225057464),(1389,1022438075786420378),(1391,1612345298024849446),(1396,16376144059),(1402,963872585039691799),(1403,117659959230487),(1405,9150620988537844391975),(1406,133605092442262),(1407,133606300901577),(1408,62128917282838),(1411,15973761211),(1422,1099011913835569335),(1423,9150688561780017922200),(1424,19193618461),(1426,761917),(1427,123314123386407213708361757),(1430,1657386792259166225),(1431,1396207697397170198),(1432,16175055023),(1438,157),(1439,21542428701),(1440,35738087718941),(1443,1099010816203047088)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576197 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x93a034c1a911a9 0x47e09181250242 0x179c46587f710cd 0x740e087150b2e) (w 0x1a644768696824b 0x6560d38aae8317 0x72122c7e10039 0x128c00e424f866e)) (q (w 0x97e250801c84a3 0x72134c4a50039 0x1d9c00e42738826 0x9e624e801c84ef) (w 0x72144c49b0039 0x12d400e42958962 0xa9e19a801c852f 0x72155c33d0039))) (q (q (w 0x12cc00e41c18382 0x7160e2801c855f 0x720e1c1c30039 0x122420a42b58b1e) (w 0xae644b801c856f 0x7215ec8c30039 0xf8c00e42bf90f2 0xb16390801c8583)) (q (w 0x72168c8f30039 0x1bcc00e42d392fe 0xb8e1b6801c85ab 0x72175c8f90039) (w 0x258c00e42ed894e 0xbf64fb801c85df 0x7218ac489104d 0x277400e4317941a)))) (q (q (q (w 0xc7e4ed801c863b 0x72190c4891465 0x289c00e4323869e 0xcde2448ab6866b) (w 0x7219dcacf0039 0x295400e433d900e 0xd1e58e801c8683 0x721a7c9ef0039)) (q (w 0x240c00e405180a2 0xb2e165801c86bf 0x264a1b0cafd0039 0x2bfc00e436d8912) (w 0xdce4c1801c86e3 0x721bec8430039 0x1b5c00e43899132 0xe7624485988727))) (q (q (w 0x3720c6c18d0039 0x12242d240dd8912 0xe862448690873f 0x72042c0850039) (w 0x13400e43a78c26 0x3e007801c809b 0x721a8c3510039 0x21f400e43a98bc6)) (q (w 0xed6284801c8757 0x721dbc6390039 0x20cc00e43bb8a96 0xf4e25c801c87a3) (w 0x291205ac0b50039 0x122406243db8912 0xf8e47f801c818b 0x7209ac1350039))))) (q (q (q (q (w 0x18400e41e383c6 0x72e0e5801c80c3 0x721f4c4890b61 0x9c00e40e981d2) (w 0x86010801c804f 0x18a0cbc1970039 0x16b400e40638912 0xff6497801c87f3)) (q (w 0x72200c5cf0039 0x122417d4185830a 0xcfe19f801c85f7 0x7202cc0590039) (w 0x2b2c300401d807e 0x104e232820a807f 0x40a20ac6f70d31 0x454017441b8f76))) (q (q (w 0x10de18588b2884f 0x17f221cc9a30d09 0x268c1924443813e 0xbc414e81350716) (w 0xe9a192c3a70596 0xfac4c7438b85ba 0x112613984ce87d7 0xb2e1b882cb08fd)) (q (w 0x74448c830d007d 0x1474097437186fe 0x11fc21e83710d4a 0x1844186814e825f) (w 0x644409812f0dbe 0x53a097c46512f6 0x1c64412414f84e6 0x9cc02d437183a2)))) (q (q (q (w 0x2742b3878b0f02 0x53c1b886a50a3a 0xb2c00b812f0606 0x5cc06584dd0956) (w 0x6bc0d3816d02e2 0x11944bd81910362 0x1f241ec83cd03ba 0x29a40b68a24825f)) (q (w 0x4be20e812f0f92 0x4bc27081711409 0x4bc270816f048a 0x112c4d68486825f) (w 0xf7c1da81710cbe 0x4bc1f182950682 0xadc42b8036825f 0x1c64032414f825e))) (q (q (w 0x160453386fb034e 0x112c0ee814f08ce 0xe741ec841d0f92 0x264401b4065825e) (w 0x372032c065029f 0x4bc03280dd856e 0x31c30a859482db 0x1c05b8017120a)) (q (w 0x6244f1836f0076 0xe740ee82210536 0x27841318259048e 0x116c217842d05f6) (w 0xd74255848102de 0x25ec1cf829d06a6 0x5b42338761168e 0x4bc032833702e2)))))) (q (q (q (q (q (w 0x40407a85948077 0x12ac12380a309d2 0x5b42338761168e 0xec032833702e2) (w 0x77400b812f073a 0x2de1fa836e8077 0xec0ee84d503dd 0x2d1c14e8353016e)) (q (w 0x116c3b082fb085a 0x5b4233897b0902 0xcdc12c817102de 0x4bc1ce8065073e) (w 0x1964bc89768077 0xcd2063c0ab0f29 0x23b4396840f0956 0xb541a8829f0d06))) (q (q (w 0x137403f8196825f 0x1cb4255826915d2 0xe3c34181490c2a 0xef4342812f004e) (w 0xf741ef824f10c2 0x167c37f867b0f92 0xf341fd85a10e2e 0x1fc1b0412f8d12)) (q (w 0xbf4042c0c1010a 0xf5c3a288928293 0x30412783f510c6 0xf143a280c082db) (w 0x5be12783f50292 0xe34191886d0f79 0x93c1fa867b1126 0x5ce0a480c1038a)))) (q (q (q (w 0xf7c2d485fb10c1 0xde40b6867f07f6 0x19ec071831d0646 0xf340a4824f07ea) (w 0xc8c1bc812e82db 0x5cc1ec867f07ea 0x1ef40288184825f 0x52406081c5025e)) (q (w 0x4bc066816c825f 0x179421c412f82de 0x218c33f8379011e 0x526191867b0716) (w 0x5241bb829f10b1 0xf1406683a705ae 0x24e20a4c3f5049e 0x100413482c706ae))) (q (q (w 0x1ef403e808306ee 0xe9c1e2804f0292 0x13e12783f50cf6 0x147c1dc866906c1) (w 0x217433f83fb0b52 0x13c1e683790cf6 0x52447782b48293 0x19fc1fd85a90a3e)) (q (w 0xf341bc867b10ba 0x1d433f4149809e 0x1c0c2cf83d91312 0x18433a8631115e) (w 0xf3403e87bd10da 0x10040478323009e 0x4bc13981d5050e 0x13e12783f50292))))) (q (q (q (q (w 0x23c03ac29f03e1 0x13c15a82d705aa 0x13e0a483f50802 0x16f4505844314f5) (w 0x1e1c40181c906d2 0x146c34487ab10b6 0x19ec08080370a32 0x4be00b8683054a)) (q (w 0x10c318876d0bf9 0x1f2a021c67b0b8e 0x19fc40d8149806e 0xa940978af70086) (w 0x11b434186850cba 0x5c273846b08ca 0x524073412f8cea 0xc2c1fb804f002e))) (q (q (w 0x1be416b82d282db 0x167c0a48a4c82df 0x5b4341816f0fca 0xa720a4c3f7009e) (w 0x9cc55182d100ca 0x1df20b6c67b00cb 0x5be1af82950ba6 0x6ac33b82490cb9)) (q (w 0x1042fe81910366 0x1f2c0738303061a 0x1a140b6868302de 0x19d433d83f70292) (w 0x5260278017025e 0x644032816f1019 0x1c408a86771682 0x13c57b812f0cf6)))) (q (q (q (w 0x5b633a85c70c62 0xfc40b680430d09 0x2bdc33a81490cfe 0xf641d14043809e) (w 0xaac0e3414987e2 0x2464255838904a2 0xbac0a4867f0616 0x2bdc34283730d12)) (q (w 0xb1421e827306c6 0x13c00b82a50d06 0x4fa0a4c043053e 0xa9c1a7800914be) (w 0x5245518447053a 0xa943418273058a 0x5c33d8043053e 0x1a0a021c04f025e))) (q (q (w 0x5c33d82a500ca 0x14e2097c04f025e 0x4a4015413f8272 0x5b62f886068293) (w 0x29620b7c17f013d 0x2640a64173871a 0x6162558268829b 0xb9c05d806d0179)) (q (w 0x626255882080db 0x17220cbc3f51529 0x9a20d5c6b10146 0x91c20941af89b2) (w 0x81413781690322 0xa0413f87b28363 0x71601b86c68367 0x71e140827f0601))))))) (q (q (q (q (q (q (w 0x20b20eac5bb0b0e 0xc02110c28504fe 0x884131c5bb0b0e 0xa0413f846b0d76) (w 0x3d457b81f08443 0x13a214dc28104fe 0x774331829b0442 0xa6c11089868537)) (q (w 0x9fc02442218cc6 0x2a5411040498506 0x1eac0d5422187ea 0x88414083010b06) (w 0xa5c14e41ab84fe 0x16742cd813d0b72 0xfc413e83891202 0x19e4139818d08d6))) (q (q (w 0x17ac14e42218356 0x9f42cd813d0b72 0x19e4139818d08d6 0x20bc558427d8356) (w 0x884153827d05be 0x8861ec827308d6 0xa0413f826311d9 0xcf2131c6bb050a)) (q (w 0x15943ac803703f6 0x6ac33c80b90d3e 0x4b414083010f0e 0x9fc33181d50852) (w 0x98c36382850d76 0x1afa0eac221046e 0x7561f881d511d6 0xfc41ec85d314d9)))) (q (q (q (w 0x23c11a42218532 0xdfc2e4861d0d8e 0x160c3df87ab0702 0xa0413f86f90616) (w 0x1ac40d586790506 0x1ad40d586790382 0xdfc0e2426383aa 0xa0413f830b0f7e)) (q (w 0x98c0ea86b50506 0x166a0e2c6bf0d62 0x11ac139818d0916 0x19e412783f51296) (w 0x22bc31b42638356 0x23c1fe80610d1a 0x93c1fa89f10b36 0x9f60d586790622))) (q (q (w 0x9fc1918379086d 0x7140ea86b50502 0x9f40e242858d7e 0x1ad437c85890a3e) (w 0x9fc35f828103aa 0x7160e28263050a 0x23ac0e242638c5e 0x77e27381de838b)) (q (w 0x3d430e809703e1 0x166a13ec28104fe 0x86c11a87510386 0x17241c0808f0c3a) (w 0x77c16f81b306ca 0x71413e828304fe 0x75435a81ab0cf2 0x1220e2c2630d62))))) (q (q (q (q (w 0x1ad413186b10366 0x714363404983aa 0x133c34640498092 0x12415b804909aa) (w 0xfd413e86b08367 0x7c20d9c1b3038b 0x756140827f011e 0x74e0e981990d7d)) (q (w 0x198c180858911d6 0x1a7c140827f152a 0x6cc0d586790172 0xb8413641b383aa) (w 0x16240c8856910b2 0x4e40b381c7030e 0x2e434f828104fe 0x135434681b308d6))) (q (q (w 0x1260d586790092 0x22342c4808f03a5 0x198c0e2830103e2 0xa0413f81b30092) (w 0x6ac33c80b90d3e 0x57c24689188093 0x17841d0830b087e 0x8dc00f80370e3e)) (q (w 0x107c15b84cf032e 0x57412280f6830f 0xfc411180050346 0x24404940f78172) (w 0xfcc08640918092 0xd5c1f684e28127 0x65e0298698821b 0x61e18d84d5030e)))) (q (q (q (w 0xab20cac1390329 0x2060408339015e 0x126414e83590449 0x19a0d1c0b905ba) (w 0x19e3b1871d023a 0xdb208ec2dd06d9 0xf6c08788d70782 0x43e0b080e307ea)) (q (w 0x6ae04781f715ed 0x93c09a890110c5 0xedc40f82508367 0x79c0da812d04e6) (w 0x7163c6871703ca 0xacc0e3c24f06ed 0x274401b41d387ea 0x8541548171077e))) (q (q (w 0x2b7c32a41d589ce 0x12093c121024e 0x20320eac3f703aa 0x11620efc4e700ca) (w 0x16f402d82d704e6 0x77c36d823b080a 0x1e1c2cf85e1093e 0x34c07f851b0e06)) (q (w 0x1a4c31e8607006e 0xfd400f84e70d6e 0x9cc523405b87e2 0xdfc45541df89ce) (w 0x92a0f8c6eb0c82 0x1f9428f859f1352 0x19240f8421b8b12 0xfd400f821b03e3)))))) (q (q (q (q (q (w 0x140ef83f10476 0x18320efc05b07e2 0xaa111ca23115a 0xa7c0ed87fb0a16) (w 0x88c2fc8217120a 0x16a42d1851f1022 0x7c41d0817907fe 0x7c10d801f0476)) (q (w 0x8ec02d800507ea 0xb4a015c1df07e2 0x7c42c282d70e3e 0x1844069830d0436) (w 0xfd400f869d0c8e 0x4e403b41df80b6 0x76a097c29f025e 0x7c417f812f032a))) (q (q (w 0x1f942d4851f120a 0x141bf83ff0b3e 0x77c02d802b07e2 0x192097c3f5003e) (w 0x27a430184e70bf2 0xfc4002812f061a 0xae01b802b00b6 0x16e0808b2115e9)) (q (w 0x4be35282131149 0x6d40dd818510cd 0x2e433f80f90412 0x1c3c2af832b025e) (w 0x1b7c06987031176 0x674349863d0202 0xac04b8037150e 0x3e61fa801f07e2)))) (q (q (q (w 0x257c36c85e100c9 0x1adc349863d01a6 0xc3411d801f012e 0xdc54384e701f2) (w 0x3e61fa83f10056 0x16a428f805b08c5 0x16e1fa802b003e 0x16c07c8a4f0c45)) (q (w 0xfc41fa8037150e 0x72441b405b8056 0xc24185801f0c22 0x15d42e08037117a) (w 0x167c1fd83cd079e 0xc2418287170f56 0xcb445e85190e06 0x18242fb80d3012e))) (q (q (w 0x181c0b685f50bfe 0x7c1f8802b00b6 0x1a202dc04907ea 0x6343bf40698222) (w 0x30613b831d0182 0x26440b083b906d9 0xf644e586da81f3 0x5ac4f6412f879a)) (q (w 0x1b6a071c4c301c6 0x294030825707b2 0x38c1fe80370cda 0x2bc0c780b107ea) (w 0x10545118164815f 0xdc37780610426 0x3340b240618d56 0xcf415e824703f6))))) (q (q (q (q (w 0x63c0478061009a 0x2b431380b90d56 0xb7c0b5836c809b 0x23d405740618986) (w 0x63c1fa8061009a 0x1ee4127885e809b 0xfd40e08053057e 0x7da056c04d126a)) (q (w 0xc416e838f044a 0x222c1bb89f11076 0x2b401b866d0802 0x2e41fa86c1126a) (w 0x33421940ad809a 0xddc4f1883b053e 0xd0a057c6c11116 0xfd403086c10346))) (q (q (w 0xf1a071c0ad0986 0x2bc19980e301f2 0x2b41fa804d0986 0xd641cb8224815f) (w 0x2e436087c90e66 0xd0c02681f7015e 0x130c1fa80610d82 0x43c3f340af815a)) (q (w 0xd0c05781eb02c2 0x2b426180610d82 0x47424c8066815f 0x15e40c1860d02a2) (w 0xccc1ba821f0a02 0x8c42f80310052 0xfd405c86ab0d82 0x4b412d80530196)))) (q (q (q (w 0x2bc0fa81fb03f2 0x8e02680ad0986 0x8c00980e10101 0x2b4261806100a6) (w 0x1da009c3f50d82 0x8e0e9802d0566 0x22c2014c1d90209 0x2cfc2f6402d890a)) (q (w 0x2e435581f503f6 0x38434c808300fa 0x130a018c0db0c86 0x1f411c404d81c2) (w 0xdac1f886da80a7 0x186051812f0392 0x1bbc03082390da1 0x1c0c3d5859f006e))) (q (q (w 0x1f406680ff0a32 0xc434286e701c2 0x38426180e9009a 0x1bbc39186da8063) (w 0xf341bc839710ba 0x13403a836e809b 0x9a4255835b053a 0x23c053807f0c4e)) (q (w 0xb5c449801106c2 0xaac01883c50796 0xaac018845280c3 0x22bc39789ca80cf) (w 0xf3436d80670c86 0x1a641558031078a 0x18436880a30dde 0x1a14155803102b2)))))))) (q (q (q (q (q (q (q (w 0x9cc0524061806e 0x240d683d90db6 0x70c018818d078a 0x56a030c2ab00c2) (w 0x440048277113e 0xc415583cb00c2 0x136456d4061801a 0x83c18f826900cf)) (q (w 0x44004827702b6 0x1de1558031001a 0x8243138a4901e9 0x1a140dc86850dde) (w 0x1b440da81c304f2 0xfd401b85610dde 0x1dc255806107e2 0x189c46e825c80ff))) (q (q (w 0x20ac26286430196 0x1cec2ee88af0ab6 0x165c2c987b10a3e 0x1bbc0ee80a30392) (w 0x9c43134081881e 0x3400881fb0426 0x742041c0b90d56 0x1aac04187a5164a)) (q (w 0x1b9c04086850172 0x12ac03f815b04e6 0x1a6436d86d10556 0x1dc01b85610dde) (w 0x1fe03083f107ea 0x1cec49884bd0845 0x7242cb85930aa6 0x121434280a30102)))) (q (q (q (w 0x6d40e1840f0dce 0x1fc134825f0712 0x1a6401b86ef0ac2 0xfc436886db00ee) (w 0x186155806107ea 0x1de1fa88530da1 0x4e40d282191095 0x13a203fc4e7027e)) (q (w 0x21c01883cb08aa 0x64413a86aa8103 0x189c0db81fb07ca 0x1a1407a8af700ee) (w 0x24008800d0fd2 0x32c1208151036a 0xc412080810062 0xfd415689f080ef))) (q (q (w 0x240068011127e 0x274403b400d810e 0xc411f8031001a 0x3603084c304b2) (w 0xca2018c0590811 0x21ec56b82af0632 0xe9410e809b081a 0x1242b84059822a)) (q (w 0x1de024857680c3 0x17a2040c049019d 0x12459340838092 0x26e024814a810f) (w 0x3ba00dc0490035 0x12404440a58092 0xf6024803c8113 0x1b2000c0490001))))) (q (q (q (q (w 0x342d740498092 0xd24028887e80db 0xd241b0406d80da 0xe54018840c815b) (w 0xe9c17b807a8063 0x22b4306811105ea 0x1b041fc838f0db6 0x941918379067e)) (q (w 0x961fa824f06ee 0xb8c26f82970759 0xfdc1fd83cd04aa 0xde412783f50d82) (w 0x1b6a03dc06d0646 0x1c0c2cf807b0726 0xacc01286271342 0xfd4360888b06ee))) (q (q (w 0x1b412780b90d0a 0xe441f381b2804b 0x1b419186c100f7 0x137c0c486ee815f) (w 0xfec1e6825505c6 0x1c5c2cf80af0db6 0x3f431385190e06 0xde4012808f0156)) (q (w 0x2e434286c10646 0x9a2012c0cd00da 0xfec25585a90f1e 0x1b6c3778209009a) (w 0xbcc42e81730c4e 0xde404780ab079a 0xf2c1b083c51126 0x24012824f0646)))) (q (q (q (w 0x1b0405c868500da 0xf340bd402587ea 0xd841e2808f009b 0xc8c1bc824f07ea) (w 0x2ec07683fa80db 0x1464381850d0b3e 0x80c04a87091342 0x70405881f88157)) (q (w 0xd6448a838e815f 0x37c32180ab0c4e 0x1aac360806d019a 0xc8c1bc86db004a) (w 0x93c42f80af0d0a 0x1d405b402587ea 0xeac059838f00db 0x224c047805105ae))) (q (q (w 0xd2405685af0796 0x93c1fa86c1004a 0x2174036400d801a 0x1b041e583c505ae) (w 0x96127800d07ea 0x941a4807b0645 0x96047800d0d82 0x34012807b0801)) (q (w 0x7a006c3f50d82 0x2e40944025844e 0x1b61fa840080a3 0x52203ac17f0231) (w 0x11b406c407b8172 0x22620c80888157 0x852056c17f0441 0xe0450b40af88da)))))) (q (q (q (q (q (w 0x2ee398819c816f 0xf12067c76f0bcd 0x82402440d9849e 0xcec1e981f48093) (w 0x81424840db8382 0xa9432080fe81c7 0x2a641fd40e98602 0x159c3d8878106ce)) (q (w 0xc2c0e640ed8abe 0x3d64c3803281df 0x1e8207cc37f10ed 0x7b2082c7a307c2) (w 0x22aa087c627090a 0x23c3ed41198606 0x29e05380c6823b 0x71a018c3f50061))) (q (q (w 0xe3c03640c7853e 0x1f74445829c8253 0x1e040ce413f87ea 0x5841b641498606) (w 0x2a1c14a83b1006e 0xfd4543814f07ea 0xfd401b8a868297 0x56c12c84dc82b7)) (q (w 0x4020a5c3f10296 0x136109804d0696 0x56e1fa8321003d 0x293418180630ddd) (w 0x139c381859f033a 0x18e0a586df1412 0x221c0e881f30b3d 0x1c5c3d5853482d7)))) (q (q (q (w 0x5b428c8a0882db 0x18c0b6c14b0426 0xa943d7406380f6 0x256a0b9c6eb1412) (w 0x6040e4816b079a 0x52c2f080730636 0x5b40b9416b89aa 0x324291417b8296)) (q (w 0x14451e80cb125a 0x5cc0b5817b0d4a 0xfd40a58063056e 0xc8457a40638172) (w 0xfd40ad84d500c6 0x1eac06a81e480c7 0xcc28c86150f1a 0x5c34e86891412))) (q (q (w 0x214a064c4d515ee 0x3560ed848f0412 0xcc0b683070d49 0x5c57b80c901aa) (w 0x18e1fa814b00c6 0x159a064c30311f5 0x139c0d888fb0292 0x5260b1824481ab)) (q (w 0x1bba092c2130249 0x1b2427380650bca 0x58c05b86ea82c7 0x52c1fa86d5012e) (w 0x223c060416380c6 0x70435981dd04e6 0x3061fa801f07fa 0x24447d80d10231))))) (q (q (q (q (w 0x96c31d84d7009a 0x194c012801f09ce 0xf24368821307ea 0x7040a580c10d9e) (w 0x1a8c1098063003e 0x960b183f50172 0xe24255870f0989 0x25c10989570656)) (q (w 0x1ee0a5807b009b 0x16c25583e109b5 0x23ec181832f0e56 0x246273841d05a2) (w 0x30604b830b0175 0x288c1b483e112b5 0x25c1098485005a 0x1ec060c0c1005b))) (q (q (w 0x58c01282130122 0x7203dc14b00c6 0x18c05c807b167a 0x32c06f81be80f7) (w 0x494028801d0042 0x58c05c806300f6 0xac414e4025804a 0x6342f582970f2a)) (q (w 0x139c13981490712 0xf8431e40518d6e 0x3ec4ad80d300f7 0x37e1fa86cb06d2) (w 0x37c15280510db1 0x49434989570656 0x1b2c031814b012e 0x1a9436f821307ea)))) (q (q (q (w 0x1542012c0b9004a 0xa7c472844f0462 0x9cc0e287010a32 0x146104809909ce) (w 0x2662f386b90bb9 0x12206fc27313cd 0x2f40f383fb0032 0x35c28785530b3e)) (q (w 0x22fc49685970f62 0x139c06f4019889e 0x244185802c8093 0x52c0a380bb009a) (w 0xfd457b801700c6 0x1a12016c0250d12 0x139c03280bd8bca 0x1fc434240d78752))) (q (q (w 0x24b42fe83030616 0x1a0a06fc2a501e6 0xb433b80df01ae 0xfd400b8af700c6) (w 0x1bba016c14b004a 0xc34185861109d6 0x30205dc0bb0606 0x2ec0a580d5009a)) (q (w 0x2bdc00b8063028e 0x136016802507ea 0x139c03285df0ddd 0xc2c3f886ee8177) (w 0x3cc49686110606 0x1abc05d86eb054a 0x124037812a8177 0x1a5a024c20900a2))))))) (q (q (q (q (q (q (w 0x62028c06f0392 0x6610484850cae 0xec00c87c11499 0x12402880990b16) (w 0x52c02680bb0412 0xea41fa8af7002e 0x66016802500c6 0xb613988570179)) (q (w 0x18c01680b70d05 0x9400b8af70032 0x1c1a016c14b07ea 0x14ac377404d834a) (w 0x1b2450480650e06 0x2412024c4e70092 0x1bc06a810f08e6 0x52c0a3804902e6))) (q (q (w 0xfd457b801700c6 0xb400c8227004a 0x18c0a5804880a3 0x941fa8af7002e) (w 0x28f42274049805a 0x5c113803300de 0x144024817307ea 0x2bdc00b80630296)) (q (w 0xb400c802507ea 0x7b421086d88033 0x1eac0e284c7029a 0xb610487170f1a) (w 0x1b7c01685190201 0x52c57b80190cfe 0xfd4012801700c6 0xc8431f401987e2)))) (q (q (q (w 0x38c1b340258032 0xb638b878d0f56 0x189a024c8b90391 0x12431280650bca) (w 0x188430f814b09ce 0xfc4311862b07ea 0x19c44440518032 0x21c415c834700fa)) (q (w 0xcec06d81f5016a 0x18e1fe81c10032 0x1e6a028c02500a1 0x189a033c149027a) (w 0xc3418585f509d6 0x19c31280e70606 0x7ec0d581f50386 0x188c31586210296))) (q (q (w 0x2bdc047801907e2 0x19e01283f500a2 0x5240c6817710e1 0x187c273827300ca) (w 0x894031406f8032 0x188c315814b0122 0x2bdc00c861b07e2 0x19c01283f500a2)) (q (w 0x18c2df862680c7 0x52c012806f0c4a 0x641f886230c42 0x961fa805115ee) (w 0x154c4dd8b2f1199 0x189c52685a90b3e 0x189431f827300ca 0x52c2738af70092))))) (q (q (q (q (w 0x185c310862b0c3e 0x18641f886230172 0x641fa80250066 0x53a012c0370033) (w 0x9400c80518766 0x9602880368033 0xe82028c1a7015d 0xc52031c3f50642)) (q (w 0x147c080808f00fe 0x65c2f08a4d0b52 0x1409c81950642 0x1a62033c4d50032) (w 0x158c2d081b1149a 0x76c38f8073005a 0x76a037c32109aa 0x1be03780a30642))) (q (q (w 0xd4051802d0ac5 0x1a9428e867f0d26 0x14033806f0dbe 0x56c26a80630032) (w 0x1c1401a4025804a 0x2924002402d8202 0x9601282b70032 0x9201acaa70bf9)) (q (w 0x4443b8402587e2 0x237401280190056 0xcc00c8005004a 0x961f883f5004a) (w 0x2922031c1a5015d 0x64002802504e6 0x1c0c3f280e880cf 0x5d40fd809d0abe)))) (q (q (q (w 0xec40e184e104e2 0x117402b841705ae 0x2924055842b051a 0x139c015801d02ba) (w 0x7c00c8005004a 0x7659e806707ea 0x1be37582c90c21 0xfa03ec0a30085)) (q (w 0xfe136826b0342 0x64002849f015d 0x1200ec01d00ce 0xeea028c01900a2) (w 0x3841e84067804a 0x7041a68a3500ce 0x19e00c8005004a 0x6400280250891))) (q (q (w 0xc3407c810080ff 0x13402b874c8123 0x11e023804c8133 0x13402b805504ed) (w 0x1fc00e4055804a 0x19c024801680af 0x167c4d4407f87ea 0xd42fe87e5061a)) (q (w 0x264070820e806b 0x64002802502ce 0x5c3448683006a 0x15c00e806707ea) (w 0x24403f860a806b 0xfd4033801700de 0x84123876880df 0x1540268047047a)))))) (q (q (q (q (q (w 0x9409d816700de 0x28c02b8019000a 0x740338017006a 0x1104016402187ea) (w 0x84352867f0a3a 0x740338019000a 0x15c0ea80188043 0x86010801d00ce)) (q (w 0x18c3c385bd0c0d 0x2414028851b0db6 0x15c01086d90cfe 0x19c00b8019000a) (w 0x241200ec3f5003a 0x3dc13d40218e8e 0x139c01581a90222 0x7400c8005004a))) (q (q (w 0x6446e8004804b 0x16a012c025003a 0x14012806911ba 0x72002c01d0032) (w 0x161f880050266 0x2a5200cc38500ed 0x14475401d800a 0xae00288f4804b)) (q (w 0x159c00087811351 0x20c39840018616 0xb607580d10b4e 0xa3c45e8387010d) (w 0xb641c38018806b 0xd404185851156 0x67c46084ef005a 0x660b4826f049a)))) (q (q (q (w 0x10d2016c01d0195 0x9c14e8407059a 0x9cc23583d90bd6 0xd8400f4027800a) (w 0x4840be8656806b 0x1360028104808f 0x6642c8816f0c4d 0x6041a540518196)) (q (w 0x37202ac15514f2 0x12dc1e340578056 0x16e00280cd01a6 0x6642a0812d0629) (w 0x12ec06580090152 0x98430c843f030e 0x1434c86970616 0x19d40f780188013))) (q (q (w 0x2cf431980010012 0x193434a871f0616 0x135401580570d32 0x5c440640018bc2) (w 0x26056846514ba 0x211200cc3d91091 0x18e13585630e2e 0x1442ff803d0ba1)) (q (w 0x84c0c3809f0196 0x6403181ef0302 0x193400484c3087e 0xc6c1ec83e90d2a) (w 0x4015871f09aa 0x14598400180e6 0x18e0d8804e8033 0x140ac84530c79))))) (q (q (q (q (w 0x1a61ec807a80cf 0x664515809b0b11 0x193434a8a950196 0xbe437a406f800a) (w 0x1405884ba80e7 0x1a4c1de810a80ef 0x5644f1808f05ae 0x21341278361056a)) (q (w 0x135a03dc005019a 0x5432686330102 0xe6a00ac0050976 0x114c1e3832b05ae) (w 0x3341bf801507c2 0x1a5c03d801f054a 0xf42c44015800a 0x44c16b85ff0602))) (q (q (w 0xf6403a83c700aa 0x6406580150d26 0xa943268695019a 0x434e807b003e) (w 0x56002802b0d2e 0x1ba01ec37f1035 0x1a4c1ec83c705ae 0xa9400a8699007a)) (q (w 0x1ec00f8697019a 0x1401580010d3a 0xdfc07681b0802b 0x1c6a01ec0050146) (w 0xf6415388851346 0x213401e869302b2 0x1433a801f0d3a 0x15606781e0807b)))) (q (q (q (w 0x1a4c0ac832b0e15 0xf434c843f00aa 0x1ec00f80150cea 0x4015869d0d2e) (w 0x1dc1b04015819a 0x22145348316807b 0x21344118191000a 0x32c119822d019a)) (q (w 0x50202ac0050032 0x1be26d84e10512 0x2a42b481d703ed 0x57c4948a7f0b12) (w 0x173409b82370dbe 0xbbc19580cb003e 0xf8422982f901b2 0x191c37782d705be))) (q (q (w 0x34c06686eb00b6 0x190a02dc005045a 0x1b9a03ac6410a2a 0xcac16b89d91442) (w 0x1d41f08453078e 0x12ec01e81e3003e 0xf600280d3019a 0x1ce00280730dcd)) (q (w 0x50c36d809700a1 0x7406582f90492 0xf1c00f82d700e6 0xf40338069049e) (w 0x1406980cd00b6 0x54000802b00aa 0x23c0518034807b 0xba4318883d006b))))))))) (q (q (q (q (q (q (q (w 0x8c4116803d167a 0x4066801501a6 0xf64398164802b 0x15600283bd1265) (w 0xef402a83030df9 0xf640d9405b800a 0xb74086813e80cf 0x1f2441d824704ae)) (q (w 0x1b4445805302d2 0x414127804f06c2 0x13402d4053800a 0x140774073849e) (w 0xf64049825680eb 0x2cb42ff80750d26 0x1407f851b1022 0xc440398699087e))) (q (q (w 0x1a5c34e804d049e 0x11740c8847a80e7 0xbfc18184650082 0x216428d82d70f0e) (w 0xa9400c80cb01fe 0x1de34b8073003e 0x62c20885730a49 0x1dc07f851910b6)) (q (w 0x1a5c039801f054a 0x93c02d40738d3a 0xc9c03783c280b7 0x10421287c910ca) (w 0x14168846514d2 0xb0c115826c8083 0x1dc0c8804080ef 0x13407f87030abe)))) (q (q (q (w 0x1cc00080190196 0x1060158001002a 0x4e009801d0661 0x1437783130de9) (w 0xd940288560809b 0xb5c1e1832b1196 0x1dc0978485145a 0x13400e80cb05f2)) (q (w 0x14643d58013003e 0x167c2af851b0f0e 0x1cc00280ff0e06 0x400a802b0082) (w 0x272c13388e28027 0x10600284bb03c6 0xf8428e80a50c8d 0xdac01e83cd07b2))) (q (q (w 0x3fc02d801f0146 0x1b940008105002a 0x1a7401586eb0cb6 0x13600280130d12) (w 0x1a0c0e480090cfd 0x1eac08281b100fa 0x157c031801f0a32 0x1401580010e06)) (q (w 0x401d804280a3 0x54026805101fa 0x1f24192403b8026 0x14127888b00aa) (w 0x10c03e801e8087 0x10e002808f020a 0x13637780750dbd 0xf434980750d31))))) (q (q (q (q (w 0x1341028053011e 0x93c07f87030abe 0xf3409a404d809e 0x14652685a706f2) (w 0x1408280670099 0x5bc41486de809b 0xf42de88251596 0x1a743778689054a)) (q (w 0xec009802b0dd6 0x5407e851b0f0e 0x72452686e680a7 0x147401e405586fe) (w 0xfa031c6930cfe 0x1a1430b884901e2 0x73c460403f800a 0x9bc34a869909ae))) (q (q (w 0x8140b4803d116e 0x18c1ec82bb007e 0x167c093805300aa 0x1c0c3d5885b0abe) (w 0x7c03e80fd0a32 0x4c00a802b009a 0x1401d8001020a 0xc0416b80408027)) (q (w 0x1c0c3d587870b3e 0x29b200ac5190a36 0xf84037403b8582 0x34c31a800508a6) (w 0x5201ec68b019a 0x16c07f801f147a 0xac35486af0d42 0x560008013007a)))) (q (q (q (w 0x1eac0e48987003d 0x5402180fd0a32 0x1aa43578465007a 0x4c35280010056) (w 0x41278074802b 0x132400f80130d56 0x1aa435780150a46 0x5600986a50056)) (q (w 0x4c01586a10011 0xe0c3fa4009802a 0x18d4084861b007b 0x1a8406680d30e82) (w 0x25c1c180fa807f 0x2844300816f0c36 0x19c00f8a3d007e 0xfe34586a107b2))) (q (q (w 0x14127888b0725 0x1abc000803e8083 0x2435580150056 0xa8c03040018026) (w 0xb6c3c3857d05fe 0x2608084af0a36 0xa5417182870999 0x12a009c005049e)) (q (w 0x4540384015800a 0x102c4408328807f 0x8bc2884043800a 0x263a025c41b0206) (w 0x1af4028404d87c2 0x16e066803480a7 0x1c0c373859f00a5 0x152029c1010ffe)))))) (q (q (q (q (q (w 0x1c0c37587ab0b3e 0x7c48287ff0a32 0x16c118803700a6 0x1b62029c4d50466) (w 0x8cc02d80530ffe 0x27c2029c4d50462 0xd4127804d000e 0x28c00f808f0056)) (q (w 0xd52003c4d5000a 0x167c26a804b00a2 0x13541d480fd0e06 0x12c02a8afa806b) (w 0x1c0c2cf85190f56 0x32c01a801f01fa 0x282c0254035806e 0x2e40298007006a))) (q (q (w 0x1e015801d0196 0x7c3e5807d0bc9 0x1c33f8685009e 0x1e05c84d5006e) (w 0x1a01ac0cd06c1 0xe40464007804a 0xccc222829d0222 0x1d42a0838f0672)) (q (w 0x1a3c59e8145018a 0x1a7434c843f0d26 0x740658131006e 0x7c047802b0d2e) (w 0x19d404a86190146 0x10c201cc0070172 0x7c01c8145018e 0x1a74349808f0146)))) (q (q (q (w 0x32c0988699006e 0x1a5c05c8675003a 0xe6002802b000e 0xd1417280450011) (w 0x2c042f2875b095e 0x1a4c34a8039028a 0x7406581310d32 0x1c34b80b90cea)) (q (w 0xdc06e40098056 0x54433581288073 0x3fc28d853d0306 0xd459880cb0262) (w 0x25400f86190072 0x1a5c347808f0146 0x2405c86750056 0x2201ac005000e))) (q (q (w 0xc0de40198032 0x14cc2a181e902ae 0x81c28c84ef0f1a 0x1ea4080875b03fe) (w 0xe400c80cb0262 0x1a5c3268695006a 0x1a7405c86750056 0xe0048007006e)) (q (w 0x7c1ca83d90811 0xc051802f084e 0x1e00280b90cea 0x170c222809f0c31) (w 0x7406581311016 0x19d401b869d000e 0xac05c868f0d2e 0x10400f40078006))))) (q (q (q (q (w 0x2e4047817f00fa 0x19a004c0030056 0xc0bf800709aa 0x761f580028033) (w 0x34c320806906d5 0x7400183f70056 0x14ec480401d800a 0x14204804306f2)) (q (w 0x5fc08a809f07b2 0x6400f801d0006 0xbe00384d50012 0x10244408b1f0f69) (w 0x250201ac00507b2 0x189430588cb12da 0xdac00286e70dd6 0x1eac1ec8035022e))) (q (q (w 0xbc00280fd0a32 0xac00c801f003a 0x1c26a8009006e 0x17f200cc00302fe) (w 0x3ec5088379002a 0x18c400f80d3054a 0x1a0c34285c7009e 0xac05c817f0032)) (q (w 0x1c26a80090006 0x2601b8057000f 0x141ec806b0075 0xc01f862f002b) (w 0x1d840048037000e 0x17a001c00708ca 0x10c1bc82f1116a 0x1405c84090816)))) (q (q (q (w 0x260028376800f 0x20ea00cc00505d9 0x14436401d800a 0xbe002837c803f) (w 0x73201ac0050525 0x1402e4039800a 0x1600280588077 0x26a2020c1790395)) (q (w 0x22021c37f0192 0x79c416829f011e 0x2609885490dfe 0x601b80030001) (w 0x2001c37b0111 0x3d40004037844e 0x12e1488000808b 0x2026c1610001))) (q (q (w 0x8f4000405184a6 0x156121800080a7 0x202bc1c10001 0x964000405984aa) (w 0x17601b852480b7 0x201bc03709ad 0x6400040619322 0x7e00f80008033)) (q (w 0x2017c02f0001 0xeac00040638a9a 0x1ae583800080d3 0x2037c5030001) (w 0x10400040719222 0xce01980008083 0x2007c00f0001 0x3400040738676))))))) (q (q (q (q (q (q (w 0x1de06d8000801b 0x1baa000c5d90001 0x17c3e5837f0a5a 0x814010405f802e) (w 0xaac0d7802e80f7 0x5c51e80a0805f 0x48c023864e80fb 0x644123820a808f)) (q (w 0xdb203fc80504d6 0x13402d806100c6 0x2e401a86a480c3 0x12c0288152806b) (w 0x14622b80548097 0x156030805b0681 0x24fc042802f00a1 0xad41b0801f0166))) (q (q (w 0xda017c061049e 0xb40cc80610036 0x1d642af8725008e 0xbc00dc0230806) (w 0x3402a8615005a 0x93c100402380c2 0x8c03089350876 0x1854030800d0036)) (q (w 0x8200dc02d00aa 0x3942e5868506aa 0x1aa011c6150806 0x2a1c011846b04e6) (w 0x184016801b002e 0x2dc354401b80aa 0x1fa011c6a50c36 0x119408087030abe)))) (q (q (q (w 0x11940308064805f 0xdc0178022806f 0x6c317801715ee 0x9a00dc0550c2a) (w 0x184139801900ce 0x19dc2b786a88033 0x6c03080668047 0x8e011861a804f)) (q (w 0x1bbc342835500f5 0x5430a8023017e 0x64013801715ee 0x154030802d0036) (w 0x100c0fd8072802b 0x3340344019806a 0x184045871302a2 0x1da00dc02d0332))) (q (q (w 0x6c0fd8041023a 0x6e030802d0332 0x189c36880b70dcd 0x6400d800d0db6) (w 0x94015806700c2 0x6602a801500c2 0x28f4357803d0d45 0x994373401b8c36)) (q (w 0x1bc37786270da2 0x6c016806100ae 0x54012802b0032 0x164061401580aa) (w 0x6e03a86d88033 0x177456087d70c55 0x1182004c1310012 0x1944255800903f6))))) (q (q (q (q (w 0x104400c811b0036 0x2cf4127805d0ae6 0x940068059005a 0x11423580330026) (w 0x2e4027801500c2 0x2603080150066 0x18400a80670065 0x1e9c05340098012)) (q (w 0x6644054013811e 0x563528a0b0db6 0x1b9c48287111059 0x7f41144019890a) (w 0x6e010880b0822 0x8603e832b00e9 0x1b8400c80a30035 0x184355865706aa))) (q (q (w 0x4c09a4019805a 0x93c00f800900da 0xb7400e401380c2 0x34009838f0732) (w 0x360048061049e 0x20141028afb1015 0x28c00a80210332 0x5c00c8017005a)) (q (w 0x4e02a802b001a 0x66454e83af002d 0x13c34486850d06 0xb400986770cfe) (w 0x4e02a802b00c2 0x5635780490d51 0x78440280290989 0x1bac102837f0ed2)))) (q (q (q (w 0x146438b811f0542 0xda200cc0a30202 0xa940c987a90006 0xe418280190262) (w 0x1eac42d805f0656 0x28c01681010a32 0x28c2388015002e 0x154009862f002e)) (q (w 0x282c3d440038056 0xb405180030a3a 0x154009862f002e 0xfbc2cf40038056) (w 0x17200ac04311f6 0x54108820d0a42 0x1a04325846500c2 0x1a243e58683054a))) (q (q (w 0x5c00186770cfe 0x4c02a802b0c5e 0xe0388061001e 0xc01980250019) (w 0x24083804a801b 0x134029400f8006 0x7ec42981b500b2 0xec45382cf00f2)) (q (w 0x1c1eb83d507ce 0x3c48285190f56 0xc405c8017007e 0x2404f8061022a) (w 0xeba003c003001a 0x1a24341830f0336 0x1401685fd0d0a 0x27c0188017007e)))))) (q (w 0x24030800d022a 0xac00380030172 0xa002c00b0007 0x4400140078516) (w 0x1c03a86b68013 0x1400085af0006 0x94001817f0012 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2085 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2936 := (m.lowC 56 0 [57, 58, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h7 h15 h16 h39 h55 h59 h61 h79 h86 h90 h95 h109 h117 h123 h126 h128
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u118 := (R u126 (R u117 (R u86 Z2788 86) 117) 126)
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576197 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1399,(R (R Z2461 u16 16) u64 64),Z3903⟩,⟨(R u65 Z447 65),(R u34 (R u1 Z1666 1) 34),(R (R Z2907 u118 118) u128 128),Z4042⟩,⟨(R (R (R (R u15 (R Z749 u7 7) 15) u16 16) u31 31) u47 47),(R (R (R u39 (R Z1984 u7 7) 39) u47 47) u55 55),Z3341,(R (R (R (R u15 (R Z749 u7 7) 15) u16 16) u31 31) u47 47)⟩,⟨(R (R (R Z1154 u7 7) u31 31) u55 55),Z2230,Z3680,(R (R (R Z1154 u7 7) u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z115 65),(R (R Z1442 u84 84) u90 90),Z2604,Z3929⟩,⟨(R u15 Z530 15),(R u39 Z1751 39),(R (R Z2959 u123 123) u125 125),Z4066⟩,⟨(R u18 (R u1 Z833 1) 18),Z2056,Z3488,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1202,Z2266,Z3760,Z1202⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z1497 u95 95) u125 125),Z2670,Z3955⟩,⟨Z598,(R u34 Z1813 34),(R (R Z3092 u59 59) u64 64),Z4096⟩,⟨(R (R Z966 u81 81) u84 84),(R u34 Z2119 34),Z3543,(R (R Z966 u81 81) u84 84)⟩,⟨Z1274,(R u109 Z2320 109),Z3799,Z1274⟩⟩,⟨⟨Z386,(R u126 Z1542 126),(R (R u117 Z2752 117) u125 125),Z4019⟩,⟨(R u109 Z663 109),Z1905,(R (R u126 (R (R Z3227 u118 118) u125 125) 126) u128 128),Z4145⟩,⟨(R u117 (R u86 Z1058 86) 117),Z2174,Z3615,(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1349,(R u126 (R u109 Z2365 109) 126),Z3861,Z1349⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1404,(R Z2484 u128 128),Z3910⟩,⟨Z486,(R u98 (R u65 Z1692 65) 98),Z2912,Z4048⟩,⟨Z816,(R u39 Z2016 39),Z3399,Z816⟩,⟨Z1178,Z2242,Z3688,Z1178⟩⟩,⟨⟨(R u65 Z126 65),(R u61 Z1454 61),(R (R Z2620 u55 55) u59 59),Z3937⟩,⟨Z546,(R u39 Z1765 39),(R (R Z2964 u123 123) u125 125),Z4073⟩,⟨(R u18 Z891 18),(R Z2060 u103 103),Z3496,(R u18 Z891 18)⟩,⟨Z1216,Z2271,Z3764,Z1216⟩⟩,⟨⟨(R u65 Z232 65),Z1501,Z2681,Z3981⟩,⟨Z616,(R u98 Z1828 98),Z3111,Z4100⟩,⟨(R u18 Z983 18),(R u34 Z2134 34),Z3572,(R u18 Z983 18)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R u109 Z2327 109) u125 125),Z3826,(R (R Z1285 u81 81) u90 90)⟩⟩,⟨⟨Z405,(R (R Z1628 u31 31) u64 64),(R u127 Z2841 127),Z4025⟩,⟨Z680,(R u34 Z1918 34),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4155⟩,⟨(R u117 Z1065 117),(R (R Z2195 u47 47) u59 59),Z3619,(R u117 Z1065 117)⟩,⟨(R (R Z1367 u31 31) u59 59),Z2370,Z3866,(R (R Z1367 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1412,(R Z2513 u53 53),Z3916⟩,⟨(R u15 Z513 15),(R u34 (R Z1729 u2 2) 34),Z2922,Z4054⟩,⟨Z820,Z2025,Z3445,Z820⟩,⟨Z1182,Z2254,Z3719,Z1182⟩⟩,⟨⟨(R u65 Z130 65),(R u61 Z1466 61),Z2627,Z3944⟩,⟨Z558,Z1782,(R u126 Z2992 126),Z4081⟩,⟨Z935,(R Z2089 u45 45),Z3506,Z935⟩,⟨(R u86 Z1224 86),(R u109 Z2304 109),Z3773,(R u86 Z1224 86)⟩⟩,⟨⟨(R u65 Z239 65),(R u86 Z1528 86),(R (R Z2699 u84 84) u114 114),Z3990⟩,⟨(R u15 Z620 15),(R u98 Z1839 98),(R (R Z3120 u123 123) u128 128),Z4120⟩,⟨Z1023,(R u98 Z2148 98),Z3578,Z1023⟩,⟨(R u18 Z1297 18),Z2344,Z3832,(R u18 Z1297 18)⟩⟩,⟨⟨(R u1 Z417 1),Z1646,Z2859,Z4031⟩,⟨(R Z695 u16 16),(R u98 Z1932 98),Z3324,Z4165⟩,⟨(R u86 (R u82 Z1113 82) 86),Z2218,Z3635,(R u86 (R u82 Z1113 82) 86)⟩,⟨Z1381,(R u127 (R u109 Z2411 109) 127),Z3875,Z1381⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1427,(R u34 (R u18 Z2557 18) 34),Z3924⟩,⟨Z522,(R u98 Z1736 98),(R Z2936 u59 59),Z4061⟩,⟨(R Z824 u79 79),Z2052,Z3463,(R Z824 u79 79)⟩,⟨Z1191,Z2258,Z3745,Z1191⟩⟩,⟨⟨Z185,Z1479,(R Z2645 u123 123),Z3948⟩,⟨Z565,(R Z1798 u103 103),(R (R Z3015 u90 90) u114 114),Z4089⟩,⟨Z961,(R u109 Z2103 109),Z3538,Z961⟩,⟨Z1247,(R u109 Z2311 109),Z3789,Z1247⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R u126 (R u86 Z1535 86) 126),(R (R (R u117 Z2747 117) u118 118) u125 125),Z4011⟩,⟨(R Z643 u45 45),(R u39 Z1856 39),(R u126 Z3222 126),Z4135⟩,⟨(R u86 Z1051 86),(R u98 Z2158 98),Z3591,(R u86 Z1051 86)⟩,⟨(R u18 Z1306 18),(R u126 (R u109 Z2358 109) 126),Z3849,(R u18 Z1306 18)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z1656 u95 95) u128 128),(R (R Z2883 u55 55) u64 64),Z4036⟩,⟨(R (R (R u15 (R Z745 u7 7) 15) u16 16) u31 31),(R u98 Z1949 98),Z3333,(R (R (R u15 (R Z745 u7 7) 15) u16 16) u31 31)⟩,⟨Z1129,Z2223,Z3642,Z1129⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2456 u47 47) u64 64),Z3898,(R (R Z1393 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z1400,Z2465,Z3905⟩,⟨(R u65 Z449 65),(R u34 (R u1 Z1668 1) 34),(R (R Z2909 u118 118) u128 128),Z4044⟩,⟨(R (R (R u15 (R Z750 u7 7) 15) u31 31) u47 47),Z2011,Z3351,(R (R (R u15 (R Z750 u7 7) 15) u31 31) u47 47)⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),Z2233,Z3683,(R (R (R Z1155 u7 7) u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1444 u84 84) u90 90),(R (R Z2615 u55 55) u59 59),Z3931⟩,⟨(R u15 Z531 15),(R u39 Z1752 39),(R (R Z2960 u123 123) u125 125),Z4068⟩,⟨(R u18 (R u1 Z836 1) 18),Z2057,Z3489,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u86 Z1210 86),Z2267,Z3761,(R u86 Z1210 86)⟩⟩,⟨⟨(R u1 Z211 1),(R Z1498 u125 125),Z2673,Z3957⟩,⟨Z612,(R u34 Z1815 34),(R (R Z3093 u59 59) u64 64),Z4097⟩,⟨(R (R Z967 u81 81) u84 84),(R u34 Z2122 34),Z3553,(R (R Z967 u81 81) u84 84)⟩,⟨Z1277,(R (R u109 Z2323 109) u125 125),Z3813,Z1277⟩⟩,⟨⟨Z400,(R u126 (R u86 Z1546 86) 126),(R (R (R Z2778 u22 22) u53 53) u62 62),Z4020⟩,⟨(R u109 Z664 109),(R u34 Z1906 34),(R u126 (R (R Z3228 u118 118) u125 125) 126),Z4147⟩,⟨(R u117 (R u86 Z1059 86) 117),Z2179,Z3616,(R u117 (R u86 Z1059 86) 117)⟩,⟨(R (R Z1363 u31 31) u59 59),(R u126 Z2367 126),Z3862,(R (R Z1363 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1406,(R Z2485 u128 128),Z3912⟩,⟨Z498,(R u98 (R u65 Z1694 65) 98),(R u61 Z2917 61),Z4050⟩,⟨Z817,(R u39 Z2019 39),Z3403,Z817⟩,⟨(R Z1179 u95 95),Z2250,Z3697,(R Z1179 u95 95)⟩⟩,⟨⟨(R u65 Z127 65),(R u61 Z1456 61),Z2621,Z3938⟩,⟨Z547,Z1770,Z2965,Z4075⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),Z2064,Z3498,(R (R u18 (R Z900 u2 2) 18) u22 22)⟩,⟨Z1218,Z2273,Z3765,Z1218⟩⟩,⟨⟨(R u65 Z233 65),Z1503,Z2690,Z3983⟩,⟨Z617,(R u98 Z1836 98),Z3112,Z4115⟩,⟨(R u18 Z984 18),(R u34 Z2135 34),Z3574,(R u18 Z984 18)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R u109 Z2328 109) u125 125),Z3829,(R (R Z1286 u81 81) u90 90)⟩⟩,⟨⟨Z406,(R (R (R Z1629 u16 16) u31 31) u64 64),(R u127 (R u117 Z2843 117) 127),Z4026⟩,⟨Z681,(R u34 Z1922 34),Z3317,Z4156⟩,⟨(R u117 Z1069 117),(R (R Z2196 u47 47) u59 59),Z3620,(R u117 Z1069 117)⟩,⟨Z1369,(R u126 Z2371 126),Z3868,Z1369⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z1413,(R u117 Z2525 117),Z3918⟩,⟨(R u15 Z517 15),(R u98 Z1730 98),(R u61 Z2929 61),Z4056⟩,⟨Z821,Z2028,Z3452,Z821⟩,⟨Z1187,Z2255,Z3721,Z1187⟩⟩,⟨⟨(R Z165 u2 2),(R u61 Z1467 61),Z2633,Z3945⟩,⟨(R Z559 u79 79),Z1792,Z2994,Z4082⟩,⟨Z938,(R u109 Z2091 109),Z3517,Z938⟩,⟨Z1228,(R u109 Z2306 109),Z3774,Z1228⟩⟩,⟨⟨(R u86 Z287 86),Z1529,(R u117 Z2738 117),Z3995⟩,⟨(R u15 Z621 15),(R u98 Z1841 98),(R (R Z3122 u123 123) u128 128),Z4121⟩,⟨Z1037,(R u98 Z2151 98),Z3579,Z1037⟩,⟨(R u18 Z1299 18),(R (R Z2354 u45 45) u62 62),Z3833,(R u18 Z1299 18)⟩⟩,⟨⟨(R u1 Z421 1),Z1649,Z2878,Z4032⟩,⟨Z701,(R u98 Z1936 98),Z3325,Z701⟩,⟨(R u86 (R u82 Z1114 82) 86),(R Z2219 u123 123),Z3637,(R u86 (R u82 Z1114 82) 86)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u127 Z2414 127),Z3881,(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1430,(R u34 (R u18 Z2560 18) 34),Z3925⟩,⟨(R u15 Z524 15),(R u98 Z1739 98),Z2946,Z4062⟩,⟨(R Z825 u79 79),Z2053,Z3464,(R Z825 u79 79)⟩,⟨Z1192,Z2261,Z3747,Z1192⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1490,(R Z2646 u123 123),Z3950⟩,⟨(R Z588 u16 16),(R u34 Z1800 34),Z3071,Z4091⟩,⟨Z962,Z2106,Z3539,Z962⟩,⟨Z1248,(R u109 Z2313 109),Z3791,Z1248⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R u126 Z1536 126),(R (R (R u117 Z2748 117) u118 118) u125 125),Z4013⟩,⟨(R u109 Z651 109),(R (R Z1877 u45 45) u53 53),(R (R u126 (R (R Z3224 u118 118) u125 125) 126) u128 128),Z4137⟩,⟨(R u86 Z1052 86),(R u98 Z2160 98),Z3602,(R u86 Z1052 86)⟩,⟨(R u18 Z1308 18),(R u109 Z2359 109),Z3854,(R u18 Z1308 18)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z1657 u95 95) u128 128),(R (R Z2884 u55 55) u64 64),Z4037⟩,⟨(R (R (R u15 (R Z746 u7 7) 15) u16 16) u47 47),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3335,(R (R (R u15 (R Z746 u7 7) 15) u16 16) u47 47)⟩,⟨(R (R Z1150 u7 7) u31 31),Z2224,Z3661,(R (R Z1150 u7 7) u31 31)⟩,⟨Z1394,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3900,Z1394⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1401,Z2474,Z3907⟩,⟨(R u65 Z450 65),(R u34 (R u1 Z1669 1) 34),(R Z2910 u128 128),Z4046⟩,⟨Z814,(R u39 Z2013 39),Z3395,Z814⟩,⟨Z1167,Z2235,Z3684,Z1167⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1446 u84 84) u90 90),(R (R Z2616 u55 55) u59 59),Z3934⟩,⟨Z541,(R u39 Z1763 39),(R (R Z2961 u123 123) u125 125),Z4070⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z2058 u103 103),Z3493,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u86 Z1211 86),Z2268,Z3762,(R u86 Z1211 86)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1499 u95 95) u125 125),Z2678,Z3958⟩,⟨Z613,(R u98 Z1826 98),(R (R Z3094 u59 59) u64 64),Z4098⟩,⟨(R u18 Z972 18),(R u34 Z2128 34),Z3559,(R u18 Z972 18)⟩,⟨Z1280,(R (R u109 Z2325 109) u125 125),Z3817,Z1280⟩⟩,⟨⟨Z401,Z1606,(R u127 (R u117 Z2834 117) 127),Z4021⟩,⟨(R Z665 u79 79),(R u34 Z1910 34),(R (R u126 (R Z3229 u118 118) 126) u128 128),Z4149⟩,⟨Z1063,(R (R Z2191 u47 47) u59 59),Z3617,Z1063⟩,⟨(R (R Z1364 u31 31) u59 59),Z2368,Z3863,(R (R Z1364 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1407,(R Z2486 u128 128),Z3914⟩,⟨(R (R Z510 u66 66) u90 90),(R u98 (R u65 Z1695 65) 98),(R u61 Z2918 61),Z4051⟩,⟨Z818,(R u39 Z2020 39),Z3434,Z818⟩,⟨(R Z1180 u95 95),Z2252,Z3704,(R Z1180 u95 95)⟩⟩,⟨⟨(R u65 Z128 65),(R u61 Z1457 61),Z2623,Z3941⟩,⟨Z548,Z1780,Z2969,Z4076⟩,⟨Z917,Z2067,Z3500,Z917⟩,⟨(R u86 Z1222 86),Z2275,Z3769,(R u86 Z1222 86)⟩⟩,⟨⟨(R u65 Z237 65),Z1512,(R (R Z2696 u84 84) u114 114),Z3985⟩,⟨Z618,(R u98 Z1837 98),(R (R Z3118 u123 123) u128 128),Z4116⟩,⟨(R u18 Z985 18),(R u34 Z2137 34),Z3575,(R u18 Z985 18)⟩,⟨(R u18 Z1290 18),Z2329,Z3830,(R u18 Z1290 18)⟩⟩,⟨⟨(R u1 Z411 1),(R (R (R Z1630 u16 16) u31 31) u64 64),(R u127 (R u117 Z2847 117) 127),Z4028⟩,⟨Z690,(R u34 Z1923 34),Z3318,Z4162⟩,⟨(R u86 (R u82 Z1103 82) 86),Z2198,Z3632,(R u86 (R u82 Z1103 82) 86)⟩,⟨Z1370,(R u126 Z2374 126),Z3870,Z1370⟩⟩⟩,⟨⟨⟨Z88,Z1418,(R (R Z2538 u81 81) u114 114),Z3922⟩,⟨(R u15 Z518 15),(R u98 Z1732 98),(R u61 Z2930 61),Z4057⟩,⟨Z822,Z2031,Z3460,Z822⟩,⟨Z1189,Z2256,Z3722,Z1189⟩⟩,⟨⟨Z172,(R Z1468 u31 31),(R Z2641 u123 123),Z3946⟩,⟨(R Z560 u79 79),(R Z1794 u103 103),(R u126 Z2997 126),Z4085⟩,⟨Z940,(R u109 Z2096 109),Z3524,Z940⟩,⟨Z1235,(R u109 Z2307 109),Z3784,Z1235⟩⟩,⟨⟨Z329,(R u126 Z1530 126),(R u117 Z2742 117),Z4005⟩,⟨(R u15 Z630 15),Z1850,(R u63 (R u61 Z3137 61) 63),Z4122⟩,⟨(R (R Z1046 u22 22) u53 53),(R u98 Z2154 98),Z3582,(R (R Z1046 u22 22) u53 53)⟩,⟨(R u18 Z1302 18),(R u109 Z2356 109),Z3847,(R u18 Z1302 18)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z1654 u95 95) u128 128),(R (R Z2880 u55 55) u64 64),Z4034⟩,⟨Z718,(R u98 Z1938 98),Z3327,Z718⟩,⟨(R u86 (R u82 Z1119 82) 86),(R Z2221 u123 123),Z3639,(R u86 (R u82 Z1119 82) 86)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u127 (R u109 Z2420 109) 127),Z3895,(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1439,(R u34 (R u18 Z2561 18) 34),Z3926⟩,⟨(R u15 Z525 15),(R (R u98 (R Z1745 u66 66) 98) u114 114),Z2947,Z4063⟩,⟨(R Z826 u79 79),Z2054,Z3465,(R Z826 u79 79)⟩,⟨Z1199,Z2262,Z3756,Z1199⟩⟩,⟨⟨Z194,(R (R Z1495 u95 95) u125 125),Z2647,Z3952⟩,⟨(R Z590 u16 16),(R u34 Z1810 34),Z3086,Z4092⟩,⟨Z963,(R u109 Z2109 109),Z3540,Z963⟩,⟨Z1260,(R u109 Z2315 109),Z3792,Z1260⟩⟩,⟨⟨(R (R Z377 u7 7) u16 16),(R u86 Z1540 86),(R (R (R u117 Z2750 117) u118 118) u125 125),Z4017⟩,⟨(R u109 Z653 109),(R u117 (R u109 Z1886 109) 117),(R (R u126 (R (R Z3225 u118 118) u125 125) 126) u128 128),Z4138⟩,⟨(R u117 (R u86 Z1053 86) 117),(R u98 Z2163 98),Z3613,(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1341,(R u126 (R u109 Z2361 109) 126),Z3858,Z1341⟩⟩,⟨⟨(R u65 Z443 65),Z1659,Z2904,Z4039⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R (R (R u39 (R Z1982 u7 7) 39) u47 47) u55 55),Z3337,(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2228,Z3665,(R (R Z1151 u31 31) u55 55)⟩,⟨Z1395,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3901,Z1395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1403,(R Z2482 u128 128),Z3909⟩,⟨(R u65 Z452 65),(R u98 (R u65 Z1689 65) 98),(R (R Z2911 u118 118) u128 128),Z4047⟩,⟨Z815,(R u39 Z2014 39),Z3397,Z815⟩,⟨(R Z1177 u95 95),Z2240,Z3686,(R Z1177 u95 95)⟩⟩,⟨⟨(R u65 Z125 65),Z1447,(R (R Z2619 u55 55) u59 59),Z3936⟩,⟨Z542,(R u39 Z1764 39),(R Z2963 u125 125),Z4071⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z2059 u103 103),Z3495,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u86 Z1212 86),Z2269,Z3763,(R u86 Z1212 86)⟩⟩,⟨⟨(R u65 Z231 65),Z1500,Z2679,Z3959⟩,⟨Z615,(R u98 Z1827 98),(R (R Z3096 u59 59) u64 64),Z4099⟩,⟨(R u18 Z981 18),(R u34 Z2132 34),Z3561,(R u18 Z981 18)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R u109 Z2326 109) u125 125),Z3823,(R (R Z1282 u81 81) u90 90)⟩⟩,⟨⟨Z404,Z1617,(R u127 Z2837 127),Z4023⟩,⟨Z671,(R u34 Z1916 34),(R u127 Z3260 127),Z4154⟩,⟨(R u117 Z1064 117),(R (R Z2193 u47 47) u59 59),Z3618,(R u117 Z1064 117)⟩,⟨(R (R Z1366 u31 31) u59 59),(R u126 Z2369 126),Z3864,(R (R Z1366 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1411,Z2488,Z3915⟩,⟨Z512,(R u34 Z1723 34),(R u61 Z2919 61),Z4052⟩,⟨Z819,(R u39 Z2021 39),Z3439,Z819⟩,⟨(R Z1181 u95 95),Z2253,Z3716,(R Z1181 u95 95)⟩⟩,⟨⟨(R u65 Z129 65),(R u61 Z1465 61),Z2624,Z3943⟩,⟨Z554,Z1781,(R Z2990 u62 62),Z4077⟩,⟨Z922,(R Z2085 u45 45),Z3505,Z922⟩,⟨(R u86 Z1223 86),(R u109 Z2303 109),Z3771,(R u86 Z1223 86)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1525 u22 22) u62 62),(R (R Z2697 u84 84) u114 114),Z3987⟩,⟨(R u15 Z619 15),(R u98 Z1838 98),(R (R Z3119 u123 123) u128 128),Z4118⟩,⟨(R u18 Z986 18),(R u98 Z2145 98),Z3577,(R u18 Z986 18)⟩,⟨(R u18 Z1293 18),Z2342,Z3831,(R u18 Z1293 18)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z1631 u16 16) u31 31) u64 64),(R u127 Z2850 127),Z4030⟩,⟨(R Z694 u16 16),(R u34 Z1924 34),Z3321,Z4163⟩,⟨(R u86 (R u82 Z1107 82) 86),(R Z2217 u123 123),Z3633,(R u86 (R u82 Z1107 82) 86)⟩,⟨Z1375,(R u126 Z2375 126),Z3872,Z1375⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z1426,(R u34 (R u18 Z2551 18) 34),Z3923⟩,⟨(R u15 Z519 15),(R u98 Z1735 98),(R u61 Z2931 61),Z4059⟩,⟨Z823,Z2051,Z3462,Z823⟩,⟨Z1190,Z2257,Z3724,Z1190⟩⟩,⟨⟨Z174,Z1478,(R Z2642 u123 123),Z3947⟩,⟨(R Z564 u79 79),(R Z1795 u103 103),(R u126 Z3003 126),Z4086⟩,⟨Z960,(R u109 Z2102 109),Z3536,Z960⟩,⟨Z1236,(R u109 Z2309 109),Z3787,Z1236⟩⟩,⟨⟨Z332,(R u86 Z1534 86),(R u117 Z2745 117),Z4009⟩,⟨(R u15 Z632 15),Z1852,(R (R u61 (R (R Z3149 u45 45) u53 53) 61) u62 62),Z4133⟩,⟨(R (R Z1048 u22 22) u53 53),(R u98 Z2157 98),Z3589,(R (R Z1048 u22 22) u53 53)⟩,⟨(R u18 Z1303 18),(R u109 Z2357 109),Z3848,(R u18 Z1303 18)⟩⟩,⟨⟨Z429,(R (R Z1655 u95 95) u128 128),(R (R Z2881 u55 55) u64 64),Z4035⟩,⟨Z721,(R u98 Z1942 98),Z3328,Z721⟩,⟨(R (R u86 Z1126 86) u118 118),(R Z2222 u123 123),Z3641,(R (R u86 Z1126 86) u118 118)⟩,⟨(R (R Z1392 u95 95) u123 123),Z2435,Z3896,(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1441 u84 84) u90 90),Z2594,Z3927⟩,⟨(R u15 Z529 15),Z1746,Z2948,Z4065⟩,⟨(R Z827 u79 79),Z2055,Z3467,(R Z827 u79 79)⟩,⟨Z1200,Z2265,Z3758,Z1200⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z1496 u95 95) u125 125),Z2652,Z3953⟩,⟨Z593,(R u34 Z1812 34),Z3091,Z4095⟩,⟨(R (R Z964 u81 81) u84 84),Z2114,Z3542,(R (R Z964 u81 81) u84 84)⟩,⟨Z1273,(R u109 Z2317 109),Z3794,Z1273⟩⟩,⟨⟨(R (R Z378 u7 7) u16 16),(R u126 (R u86 Z1541 86) 126),(R (R (R u117 Z2751 117) u118 118) u125 125),Z4018⟩,⟨(R u109 Z654 109),(R u117 (R u109 Z1898 109) 117),(R (R u126 (R Z3226 u125 125) 126) u128 128),Z4139⟩,⟨(R u86 Z1057 86),Z2170,Z3614,(R u86 Z1057 86)⟩,⟨Z1344,(R u126 (R u109 Z2363 109) 126),Z3860,Z1344⟩⟩,⟨⟨(R u65 Z446 65),(R u34 (R u1 Z1663 1) 34),(R (R Z2906 u118 118) u128 128),Z4041⟩,⟨(R (R (R (R u15 (R Z748 u7 7) 15) u16 16) u31 31) u47 47),(R (R (R u39 (R Z1983 u7 7) 39) u47 47) u55 55),Z3339,(R (R (R (R u15 (R Z748 u7 7) 15) u16 16) u31 31) u47 47)⟩,⟨(R (R (R Z1153 u7 7) u31 31) u55 55),Z2229,Z3670,(R (R (R Z1153 u7 7) u31 31) u55 55)⟩,⟨Z1398,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3902,Z1398⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
