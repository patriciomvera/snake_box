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
private def s2108206 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 663623) (lf 139104060407996) (lf 141841429446674)) (node (lf 12550627467) (lf 119311441764505) (lf 3277139) (lf 12550627467)) (node (lf 132503030849681) (lf 133056343859394) (lf 11678187544) (lf 132503030849681)) (node (lf 139101174472891) (lf 1657386792527724592) (lf 126456320278586) (lf 139101174472891))) (node (node (lf 13758472331) (lf 1080978823225868432) (lf 3244315) (lf 13758472331)) (node (lf 123708011454609) (lf 14967087259) (lf 3228003) (lf 123708011454609)) (node (lf 7852171315) (lf 1071984270166769830) (lf 102265050841116) (lf 7852171315)) (node (lf 581699) (lf 134706483716275) (lf 15033983072) (lf 581699))) (node (node (lf 46732801187861) (lf 6241820693) (lf 3326247) (lf 46732801187861)) (node (lf 7046832169) (lf 68725987057693) (lf 3539313) (lf 7046832169)) (node (lf 35737953558553) (lf 16040960203) (lf 16643981347) (lf 35737953558553)) (node (lf 5839069255) (lf 138555110105330) (lf 138552827412566) (lf 5839069255))) (node (node (lf 118209782161559) (lf 999917878962077846) (lf 3522881) (lf 118209782161559)) (node (lf 1548465) (lf 1827031) (lf 10201727000) (lf 1548465)) (node (lf 4094124083) (lf 1974509) (lf 105565330604086) (lf 4094124083)) (node (lf 14564335817) (lf 1024059) (lf 138554572243056) (lf 14564335817)))) (node (node (node (lf 1204363) (lf 6510223433) (lf 3162371) (lf 1204363)) (node (lf 10478164998020038606868) (lf 119311441666201) (lf 3473751) (lf 10478164998020038606868)) (node (lf 1466419) (lf 958565) (lf 10201096216) (lf 1466419)) (node (lf 12953559197) (lf 1085498367919587504) (lf 138550948364346) (lf 12953559197))) (node (node (lf 936845489248239752) (lf 12470512450370236071954) (lf 3440927) (lf 936845489248239752)) (node (lf 811043) (lf 14966939803) (lf 3424615) (lf 811043)) (node (lf 93091568025198314593337364) (lf 62129454243913) (lf 10469810204) (lf 93091568025198314593337364)) (node (lf 1630403) (lf 134156727763122) (lf 16241279043) (lf 1630403))) (node (node (lf 1677910035) (lf 14832836821) (lf 3359031) (lf 1677910035)) (node (lf 11745452171) (lf 15101304989) (lf 3375481) (lf 11745452171)) (node (lf 66524816023605) (lf 16040878283) (lf 12886327360) (lf 66524816023605)) (node (lf 118210990497927) (lf 2039929) (lf 136354475212896) (lf 118210990497927))) (node (node (lf 10330573028832560988180) (lf 66526426882133) (lf 3260741) (lf 10330573028832560988180)) (node (lf 1071953480082866342) (lf 193520556802136) (lf 12483428410) (lf 1071953480082866342)) (node (lf 103916399583387) (lf 16980517101) (lf 12214640694) (lf 103916399583387)) (node (lf 1663051) (lf 8389566557) (lf 1663051) (lf 1663051)))) (node (node (node (lf 11208417415) (lf 132506252353741) (lf 3326211) (lf 11208417415)) (node (lf 221207) (lf 136903762026649) (lf 3375457) (lf 221207)) (node (lf 102816619585683) (lf 1612345848116297766) (lf 126454038577176) (lf 102816619585683)) (node (lf 175926223011896) (lf 1990771) (lf 123158187999296) (lf 175926223011896))) (node (node (lf 5570224147) (lf 14430134419) (lf 3195173) (lf 5570224147)) (node (lf 100617059360903) (lf 122060556288154) (lf 3309929) (lf 100617059360903)) (node (lf 1396146674501730326) (lf 136905372803303) (lf 138548935098396) (lf 1396146674501730326)) (node (lf 696397) (lf 66528306159669) (lf 16912449603) (lf 696397))) (node (node (lf 47832447000599) (lf 1540279456911474758) (lf 3522871) (lf 47832447000599)) (node (lf 1400971) (lf 139103322218709) (lf 3539321) (lf 1400971)) (node (lf 66524816023577) (lf 130857723052202) (lf 15033811040) (lf 66524816023577)) (node (lf 1035937878814244998) (lf 1693419988130136120) (lf 16643981413) (lf 1035937878814244998))) (node (node (lf 1269787) (lf 53332287348761) (lf 3244363) (lf 1269787)) (node (lf 130853629149350) (lf 123709890896033) (lf 14362476630) (lf 130853629149350)) (node (lf 103366643761306) (lf 16175194287) (lf 136351656640566) (lf 103366643761306)) (node (lf 1679437) (lf 68727329366109) (lf 1679437) (lf 1679437)))) (node (node (node (lf 110511187435657) (lf 123709085524113) (lf 3514795) (lf 110511187435657)) (node (lf 106113677893777) (lf 136903761928345) (lf 3490145) (lf 106113677893777)) (node (lf 102266796662930) (lf 131407143526567) (lf 138548666662936) (lf 102266796662930)) (node (lf 106115490054304) (lf 64329148424243) (lf 138551351017536) (lf 106115490054304))) (node (node (lf 12013723795) (lf 6241820755) (lf 3162407) (lf 12013723795)) (node (lf 126455515504774) (lf 68725987057749) (lf 3375473) (lf 126455515504774)) (node (lf 101167352037526) (lf 131957033582792) (lf 12885426211) (lf 101167352037526)) (node (lf 1745097) (lf 139104933028083) (lf 126458199326806) (lf 1745097))) (node (node (lf 100615582834835) (lf 119311441748167) (lf 3408193) (lf 100615582834835)) (node (lf 12550758539) (lf 139103053652125) (lf 3375485) (lf 12550758539)) (node (lf 105565532897432) (lf 68727060930637) (lf 16241770610) (lf 105565532897432)) (node (lf 14027399367) (lf 136905574121656) (lf 136354877866086) (lf 14027399367))) (node (node (lf 1270046982634954770) (lf 66526963769417) (lf 3440975) (lf 1270046982634954770)) (node (lf 11879702673) (lf 1013431976446263456) (lf 16644178040) (lf 11879702673)) (node (lf 35738222026781) (lf 1974385) (lf 13087752250) (lf 35738222026781)) (node (lf 7315628109) (lf 139104127525053) (lf 7315628109) (lf 7315628109))))) (node (node (node (node (lf 1138823) (lf 183623811153990) (lf 1139544861982818492) (lf 1138823)) (node (lf 837755303000948874) (lf 123709622509769) (lf 3342675) (lf 837755303000948874)) (node (lf 16174817457) (lf 827491) (lf 100065759117336) (lf 16174817457)) (node (lf 12685107357) (lf 1657386792259289136) (lf 131953878499386) (lf 12685107357))) (node (node (lf 10537279629) (lf 1728595) (lf 3326235) (lf 10537279629)) (node (lf 319523) (lf 14832787659) (lf 3309923) (lf 319523)) (node (lf 7852204085) (lf 1071983720075411622) (lf 10469531676) (lf 7852204085)) (node (lf 614467) (lf 134706483585203) (lf 15435874371) (lf 614467))) (node (node (lf 117108525703317) (lf 7852433429) (lf 3309867) (lf 117108525703317)) (node (lf 1400875) (lf 15101305045) (lf 3359091) (lf 1400875)) (node (lf 66524816023607) (lf 15906660555) (lf 16912449571) (lf 66524816023607)) (node (lf 6912811079) (lf 136355885498580) (lf 126458870415456) (lf 6912811079))) (node (node (lf 118209782145171) (lf 999917328870719638) (lf 3547567) (lf 118209782145171)) (node (lf 1941681) (lf 1843297) (lf 1179683) (lf 1941681)) (node (lf 4094124059) (lf 16980484301) (lf 12214362166) (lf 4094124059)) (node (lf 15638077641) (lf 942139) (lf 136355683172466) (lf 15638077641)))) (node (node (node (lf 1597579) (lf 7584096337) (lf 3187075) (lf 1597579)) (node (lf 88521223397525) (lf 136903762043033) (lf 3490135) (lf 88521223397525)) (node (lf 30240126951443) (lf 1892455) (lf 13087473688) (lf 30240126951443)) (node (lf 16980123837) (lf 1085498367919390896) (lf 12885450816) (lf 16980123837))) (node (node (lf 1204243) (lf 14430150867) (lf 3490079) (lf 1204243)) (node (lf 1315106070263562274) (lf 14161633435) (lf 3457383) (lf 1315106070263562274)) (node (lf 1499191) (lf 62129454243881) (lf 131951865233436) (lf 1499191)) (node (lf 1663171) (lf 133605831098546) (lf 16241942642) (lf 1663171))) (node (node (lf 47830433718291) (lf 16443449557) (lf 3424567) (lf 47830433718291)) (node (lf 1433771) (lf 16980353237) (lf 3424633) (lf 1433771)) (node (lf 66524279119897) (lf 15235375275) (lf 1425475) (lf 66524279119897)) (node (lf 127007083520135) (lf 66527500640313) (lf 138553498501216) (lf 127007083520135))) (node (node (lf 10330573028832560988168) (lf 48934106603545) (lf 3293509) (lf 10330573028832560988168)) (node (lf 1071953480082866342) (lf 193520556802128) (lf 12886081600) (lf 1071953480082866342)) (node (lf 102816351084699) (lf 16175177933) (lf 126456051843126) (lf 102816351084699)) (node (lf 181424519471170) (lf 8389566525) (lf 181424519471170) (lf 181424519471170)))) (node (node (node (lf 13355901063) (lf 123709085556881) (lf 3350935) (lf 13355901063)) (node (lf 19193348118) (lf 136904298930377) (lf 3408225) (lf 19193348118)) (node (lf 133603213631667) (lf 1612345848116068390) (lf 131951596797976) (lf 133603213631667)) (node (lf 175926223011888) (lf 7852679267) (lf 131954281152576) (lf 175926223011888))) (node (node (lf 5570256915) (lf 16309182611) (lf 3227941) (lf 5570256915)) (node (lf 127005875364007) (lf 120960373571738) (lf 3244397) (lf 127005875364007)) (node (lf 1396146124410372118) (lf 132506789404873) (lf 1425443) (lf 1396146124410372118)) (node (lf 11953940565911115726914) (lf 68727597867093) (lf 16913031292) (lf 11953940565911115726914))) (node (node (lf 3691175955) (lf 1540279456911474710) (lf 3359035) (lf 3691175955)) (node (lf 102816082649227) (lf 123709890928797) (lf 3187075) (lf 102816082649227)) (node (lf 106115288719513) (lf 129757540335786) (lf 1425509) (lf 106115288719513)) (node (lf 1646665) (lf 1693419987324829752) (lf 16912449637) (lf 1646665))) (node (node (lf 1946378259) (lf 66526426882121) (lf 3293515) (lf 1946378259)) (node (lf 1450033) (lf 1013431976714764496) (lf 15033565280) (lf 1450033)) (node (lf 102816283967642) (lf 1958119) (lf 138550679928886) (lf 102816283967642)) (node (lf 6241755211) (lf 14020088509751603462204) (lf 6241755211) (lf 6241755211)))) (node (node (node (lf 11476885643) (lf 132505178546321) (lf 3547567) (lf 11476885643)) (node (lf 123705863938193) (lf 8265118743802991411352) (lf 3514795) (lf 123705863938193)) (node (lf 133053390700723) (lf 127008828350631) (lf 10469269532) (lf 133053390700723)) (node (lf 106115489988768) (lf 7718199347) (lf 14362001475) (lf 106115489988768))) (node (node (lf 12013756563) (lf 7852433491) (lf 3211559) (lf 12013756563)) (node (lf 7046766631) (lf 53332555767837) (lf 3457393) (lf 7046766631)) (node (lf 100617260679318) (lf 136355080093896) (lf 14362001443) (lf 100617260679318)) (node (lf 1745101) (lf 136905641320661) (lf 131955757547606) (lf 1745101))) (node (node (lf 118207768879251) (lf 999917878962176198) (lf 3440961) (lf 118207768879251)) (node (lf 1450155) (lf 9298167940976408625308) (lf 3391869) (lf 1450155)) (node (lf 136351858475160) (lf 1639378441399468108) (lf 16644423800) (lf 136351858475160)) (node (lf 14564270279) (lf 136905573990584) (lf 138553901154406) (lf 14564270279))) (node (node (lf 10537361547) (lf 66526963769369) (lf 3457359) (lf 10537361547)) (node (lf 16174686383) (lf 1859683) (lf 16912613500) (lf 16174686383)) (node (lf 68723839311901) (lf 62129722695761) (lf 117660227125306) (lf 68723839311901)) (node (lf 14832738507) (lf 139104597410012) (lf 14832738507) (lf 14832738507))))) (node (node (node (node (lf 1204359) (lf 1712209) (lf 1958111) (lf 1204359)) (node (lf 33537051025429) (lf 136904298930391) (lf 3359063) (lf 33537051025429)) (node (lf 16174686353) (lf 860261) (lf 102264782405656) (lf 16174686353)) (node (lf 16980091067) (lf 132506789224625) (lf 133053390143546) (lf 16980091067))) (node (node (lf 13758603405) (lf 47834460741651) (lf 3391773) (lf 13758603405)) (node (lf 352291) (lf 14967005387) (lf 3342691) (lf 352291)) (node (lf 4094074901) (lf 1908841) (lf 117658213859356) (lf 4094074901)) (node (lf 680003) (lf 134156727894226) (lf 16107044931) (lf 680003))) (node (node (lf 116558702747794) (lf 14564368595) (lf 3326259) (lf 116558702747794)) (node (lf 19998793762) (lf 15101305037) (lf 3342709) (lf 19998793762)) (node (lf 66524279136281) (lf 15906660523) (lf 12215238710) (lf 66524279136281)) (node (lf 6912925767) (lf 138554908754132) (lf 131956428636256) (lf 6912925767))) (node (node (lf 118209782145159) (lf 1777753) (lf 3178821) (lf 118209782145159)) (node (lf 1941693) (lf 53332555800657) (lf 1425552) (lf 1941693)) (node (lf 3959840795) (lf 2072813) (lf 117659958689846) (lf 3959840795)) (node (lf 15638143177) (lf 207816020082746) (lf 138554706460786) (lf 15638143177)))) (node (node (node (lf 1597587) (lf 62128917192781) (lf 3227907) (lf 1597587)) (node (lf 8117414155484147122316) (lf 136904298930389) (lf 3539287) (lf 8117414155484147122316)) (node (lf 63225878470707) (lf 57731273252903) (lf 117657945423896) (lf 63225878470707)) (node (lf 139101174472861) (lf 1085498367650955440) (lf 13087801408) (lf 139101174472861))) (node (node (lf 1812111379) (lf 16309199059) (lf 3522847) (lf 1812111379)) (node (lf 1368103) (lf 122060556353738) (lf 3506535) (lf 1368103)) (node (lf 1396146674501828646) (lf 66528037642281) (lf 133051376877596) (lf 1396146674501828646)) (node (lf 1728707) (lf 2007157) (lf 16643981379) (lf 1728707))) (node (node (lf 3691192343) (lf 16443482325) (lf 3473719) (lf 3691192343)) (node (lf 12550758539) (lf 16980353229) (lf 3449251) (lf 12550758539)) (node (lf 35737953443865) (lf 130857723248842) (lf 1597614) (lf 35737953443865)) (node (lf 127008023044231) (lf 1693419988130267224) (lf 15435874405) (lf 127008023044231))) (node (node (lf 7969822186296669536392) (lf 53332287348809) (lf 3342661) (lf 7969822186296669536392)) (node (lf 130853696299178) (lf 193520556769360) (lf 1179715) (lf 130853696299178)) (node (lf 103366643826858) (lf 1974511) (lf 131953610063926) (lf 103366643826858)) (node (lf 1679563) (lf 8389501021) (lf 1679563) (lf 1679563)))) (node (node (node (lf 13356032135) (lf 132505178579089) (lf 3449251) (lf 13356032135)) (node (lf 88521223381137) (lf 123709622395033) (lf 3440993) (lf 88521223381137)) (node (lf 133602945163411) (lf 1612345298024710182) (lf 133051108442136) (lf 133602945163411)) (node (lf 175926222979120) (lf 7852679251) (lf 133053792796736) (lf 175926222979120))) (node (node (lf 12013707411) (lf 8929188018558074372242) (lf 3309861) (lf 12013707411)) (node (lf 127005338427527) (lf 122059885199514) (lf 3342701) (lf 127005338427527)) (node (lf 101167352135846) (lf 136904835915977) (lf 12214255651) (lf 101167352135846)) (node (lf 1646787) (lf 68727597867061) (lf 123159664394326) (lf 1646787))) (node (node (lf 5838659603) (lf 1540279456911376406) (lf 3350935) (lf 5838659603)) (node (lf 12550791339) (lf 139103322218701) (lf 3219847) (lf 12550791339)) (node (lf 136901614297241) (lf 130857051963562) (lf 15436464230) (lf 136901614297241)) (node (lf 5436416009) (lf 136905641238713) (lf 131956831289446) (lf 5436416009))) (node (node (lf 3959660571) (lf 66526426882073) (lf 3342667) (lf 3959660571)) (node (lf 62126769446953) (lf 1013431976714764448) (lf 15436218470) (lf 62126769446953)) (node (lf 1548349) (lf 1958063) (lf 105565599039546) (lf 1548349)) (node (lf 7315497035) (lf 139104664527069) (lf 7315497035) (lf 7315497035)))) (node (node (node (lf 13624369291) (lf 132506252353681) (lf 3490073) (lf 13624369291)) (node (lf 106113677861009) (lf 14967087315) (lf 3539297) (lf 106113677861009)) (node (lf 133053122240658) (lf 1071984270166999238) (lf 11678220316) (lf 133053122240658)) (node (lf 106115221553312) (lf 13651113095330339110962) (lf 14362894422) (lf 106115221553312))) (node (node (lf 14161240211) (lf 6241853525) (lf 3227943) (lf 14161240211)) (node (lf 3825606697) (lf 68725987057741) (lf 3482023) (lf 3825606697)) (node (lf 1515577) (lf 136355549880520) (lf 15435874339) (lf 1515577)) (node (lf 116561924391106) (lf 139104664576213) (lf 133055269191766) (lf 116561924391106))) (node (node (lf 100615582834823) (lf 8191327264458147414166) (lf 3473729) (lf 100615582834823)) (node (lf 1548459) (lf 1843423) (lf 3416479) (lf 1548459)) (node (lf 136352328261784) (lf 16980517101) (lf 16912859260) (lf 136352328261784)) (node (lf 15638012103) (lf 136904768684216) (lf 133057014022256) (lf 15638012103))) (node (node (lf 12550643867) (lf 123709622509781) (lf 3490127) (lf 12550643867)) (node (lf 106114751783057) (lf 13060808269526108487714) (lf 85772107743256) (lf 106114751783057)) (node (lf 12953559227) (lf 62129454063665) (lf 123157785346106) (lf 12953559227)) (node (lf 14832771277) (lf 139104597409980) (lf 14832771277) (lf 14832771277))))) (node (node (node (node (lf 1597575) (lf 7583965261) (lf 1949918) (lf 1597575)) (node (lf 51131384569883) (lf 136903762043081) (lf 3424599) (lf 51131384569883)) (node (lf 132504104607889) (lf 893029) (lf 105563317338136) (lf 132504104607889)) (node (lf 139100906021021) (lf 1085498367919587536) (lf 136351925076026) (lf 139100906021021))) (node (node (lf 792721505079361672) (lf 63227757748243) (lf 3359007) (lf 792721505079361672)) (node (lf 417827) (lf 14967005339) (lf 3359079) (lf 417827)) (node (lf 7852236853) (lf 66528037642343) (lf 123155772080156) (lf 7852236853)) (node (lf 811075) (lf 134156727894194) (lf 16107724912) (lf 811075))) (node (node (lf 1237015) (lf 16443416787) (lf 3424565) (lf 1237015)) (node (lf 12550791339) (lf 16980386013) (lf 3252619) (lf 12550791339)) (node (lf 35737953542169) (lf 15906463915) (lf 12483674170) (lf 35737953542169)) (node (lf 127008023060679) (lf 138555110105300) (lf 133055940280416) (lf 127008023060679))) (node (node (lf 963853893275631750) (lf 53332287348821) (lf 3227973) (lf 963853893275631750)) (node (lf 1941645) (lf 1585320401323098192) (lf 12214992950) (lf 1941645)) (node (lf 11584825526706189451290) (lf 1941709) (lf 123157516910646) (lf 11584825526706189451290)) (node (lf 15638012041) (lf 2072701) (lf 138555109113976) (lf 15638012041)))) (node (node (node (lf 106662426919046) (lf 62128917192777) (lf 3293443) (lf 106662426919046)) (node (lf 8117414157133615890572) (lf 123709622493337) (lf 3318163) (lf 8117414157133615890572)) (node (lf 92487031319405306755432466) (lf 1612345848116297798) (lf 123155503644696) (lf 92487031319405306755432466)) (node (lf 16980091037) (lf 1085497268139327664) (lf 117660629778496) (lf 16980091037))) (node (node (lf 3422724115) (lf 16309215443) (lf 3178789) (lf 3422724115)) (node (lf 1324087979945549858) (lf 122060556353690) (lf 3539303) (lf 1324087979945549858)) (node (lf 1396146674501828630) (lf 108807751456828358694338600) (lf 136349911810076) (lf 1396146674501828630)) (node (lf 1859779) (lf 68727597867123) (lf 16644595832) (lf 1859779))) (node (node (lf 5838675991) (lf 1761367) (lf 3506487) (lf 5838675991)) (node (lf 1532075) (lf 16980353181) (lf 3506553) (lf 1532075)) (node (lf 66524816023593) (lf 130857723248810) (lf 14362722390) (lf 66524816023593)) (node (lf 963880284776317062) (lf 1693419988130267192) (lf 16241279077) (lf 963880284776317062))) (node (node (lf 7969822190145161576584) (lf 66526963769431) (lf 3162443) (lf 7969822190145161576584)) (node (lf 130853696299174) (lf 1585320401323098192) (lf 1597584) (lf 130853696299174)) (node (lf 103366643826842) (lf 16175194343) (lf 133053121708086) (lf 103366643826842)) (node (lf 1663115) (lf 8389369917) (lf 1663115) (lf 1663115)))) (node (node (node (lf 110511187370119) (lf 132506252353737) (lf 3482023) (lf 110511187370119)) (node (lf 106113677893785) (lf 136904298930329) (lf 3473761) (lf 106113677893785)) (node (lf 133603213598867) (lf 128108608643239) (lf 136349643374616) (lf 133603213598867)) (node (lf 106115490054320) (lf 7852679219) (lf 136352327729216) (lf 106115490054320))) (node (node (lf 10403111059) (lf 1744981) (lf 3326245) (lf 10403111059)) (node (lf 127005875298439) (lf 1810525) (lf 3285391) (lf 127005875298439)) (node (lf 101167352135830) (lf 136905372803273) (lf 12482723875) (lf 101167352135830)) (node (lf 1679561) (lf 112434676543674628493180980) (lf 14362124374) (lf 1679561))) (node (node (lf 5838921751) (lf 1540278906820018198) (lf 3375425) (lf 5838921751)) (node (lf 11745452171) (lf 139103053717661) (lf 3309947) (lf 11745452171)) (node (lf 136902151184537) (lf 1941613) (lf 16107552880) (lf 136902151184537)) (node (lf 7047159881) (lf 136905574121688) (lf 133056342933606) (lf 7047159881))) (node (node (lf 3959644179) (lf 66526963769429) (lf 3359055) (lf 3959644179)) (node (lf 12953460911) (lf 1013431976714698912) (lf 16107307120) (lf 12953460911)) (node (lf 35738222026805) (lf 16040911023) (lf 12482797626) (lf 35738222026805)) (node (lf 6241787981) (lf 139104664395965) (lf 6241787981) (lf 6241787981)))) (node (node (node (lf 13624500363) (lf 1008921229187940496) (lf 3522841) (lf 13624500363)) (node (lf 123705863905425) (lf 14967087307) (lf 3162467) (lf 123705863905425)) (node (lf 133053390676114) (lf 1071984270166999206) (lf 100066027552796) (lf 133053390676114)) (node (lf 1597507) (lf 134706483716307) (lf 15033172035) (lf 1597507))) (node (node (lf 14161436819) (lf 5973385237) (lf 3309863) (lf 14161436819)) (node (lf 3288670217) (lf 53332555702301) (lf 3506545) (lf 3288670217)) (node (lf 35737953558581) (lf 16040960227) (lf 16107044899) (lf 35737953558581)) (node (lf 1630279) (lf 139104933028053) (lf 136353804124246) (lf 1630279))) (node (node (lf 118207768879239) (lf 999917878962176150) (lf 3506497) (lf 118207768879239)) (node (lf 1941675) (lf 15101321431) (lf 3383707) (lf 1941675)) (node (lf 1531963) (lf 16175177933) (lf 102266795671606) (lf 1531963)) (node (lf 13490512009) (lf 1024115) (lf 136355548954736) (lf 13490512009))) (node (node (lf 12550627475) (lf 136903762043093) (lf 3539279) (lf 12550627475)) (node (lf 132504104607919) (lf 16309346531) (lf 10200834072) (lf 132504104607919)) (node (lf 106115557187741) (lf 1657386792527921232) (lf 12483076154) (lf 106115557187741)) (node (lf 8707854109071898132620) (lf 139104597278908) (lf 8707854109071898132620) (lf 8707854109071898132620))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd6a2f4c22f04b5 0x82c1014307860e 0x17b60f081bc8bd7 0x109a2f7c4df094d) (w 0x17c622b842789be 0x17ce2e183270b91 0x5ba230c41b08c1 0x133426545f580e2)) (q (w 0xc722fcc45b0bef 0xa240de45fb85fe 0x17fe26684948bfb 0x180e17686018996) (w 0xc9c1e6460587a2 0x182621384908c0f 0xf42305c4df0991 0x1242306c4150996))) (q (q (w 0x17bc264460f89be 0xc9c303830f0c23 0x114e26f84528c27 0x112230ac4170955) (w 0x137c25c46178c16 0x186e30083d08c33 0x12ca20dc41b0859 0x6cc1ad8467098e)) (q (w 0x10b606a80f086b7 0x12ce02e80b10271 0xd3230ec39f0699 0x98230fc1ab035e) (w 0xf2c1c1462180be 0x124425c819505da 0x45c00743cb88ae 0x4b60a1812c822f)))) (q (q (q (w 0x17d230cc619094d 0xd741c345f582ea 0xcc4059831e8c47 0xcdc1eb462586de) (w 0x18a62ce800e8c4f 0x117c315c49b0931 0x11ea317c2eb0c5b 0x126c23e447b897a)) (q (w 0x105620a844a88fb 0x64a225c60905d5 0x16cc00746318c5e 0x16362c6800e8c67) (w 0x3a31ac5a1001d 0x3840ce46378af2 0xb440de46398332 0xa042fe42d185aa))) (q (q (w 0xb5626f84488503 0x115a2fec5f907a1 0x1064227463b85aa 0x18fe26684868c7b) (w 0x190e12a86418852 0x1324322c4df0909 0x10a2324c2550c8f 0x18fc23c464b882a)) (q (w 0x193e06480ec8c9b 0x163c2b281430b7d 0x194e16681bc8ca3 0x136a32ac6450921) (w 0x106421544db89ba 0x16440a185c88833 0x11940d9442b8ace 0x2ac20984368caf))))) (q (q (q (q (w 0x10de1dc83da8827 0x98a32cc62d0325 0xd3a32dc1a9035a 0x137c23b465d85fe) (w 0x1222330c4910cbf 0x133423c46638c2a 0x2cc1bb83208ccb 0x19a605980f08ccf)) (q (w 0x19ae28e817b0ab9 0x19b60d481af0645 0x19be20280d301e1 0xcea338c54d001d) (w 0x19ce1c5838903c6 0x19d602c8111026d 0x156a20bc4170975 0xd4225dc54f04de))) (q (q (w 0x130a33bc0dd01ca 0x180417744c389be 0x19e606380ec85df 0x10bc33dc4d30811) (w 0xf3a33ec0ab0002 0x9ec1e8467f864a 0x102c20480008d03 0x4c430b83d28813)) (q (w 0x5040a185168817 0x1a0e0a185488c2f 0x5141e846858a8a 0xbbc0a286808d0f) (w 0xd741a742ef84f6 0x1a261d683fa8d03 0x1a2e1d6817507fd 0x194a346c35d07f5)))) (q (q (q (w 0x1a3e15686538596 0x64431dc63b025d 0xa0402d825c8d23 0x3840764693801a) (w 0x91c11a469581ba 0x1a5e1268400846b 0x11ba34cc325061d 0x5142cb446f89a6)) (q (w 0x1a7611782b48d37 0x6f234fc4cd0951 0x5413146a1858a 0x9240de46a38022) (w 0x182e30584768d4b 0x6f219dc33b070d 0x6f2353c27d0506 0x9d41e846a98526))) (q (q (w 0x1ab619c83d68d57 0x3a357c1ef0569 0x105409746b18a16 0x433d84648d67) (w 0xfdc1e3467b8366 0x85e10b81bc8d6b 0x5ca35bc1130275 0x78417a46b98226)) (q (w 0x50428046bb85ee 0x196417446bd8a8a 0x1afe24d84be8cb3 0x1b0616681ed0561) (w 0xba2310c2810c41 0xb1c1ff46c384e2 0x19761b9865c8d8b 0x1b1e049864104a5)))))) (q (q (q (q (q (w 0x1b261fd83430749 0x24c365c60905d1 0x1a741568071056e 0xaba366c22f05c2) (w 0x24a0fdc2b503f6 0x44c1d546cf809e 0x1b4e17f83a48da3 0x6420bdc17b0321)) (q (w 0x26c11045fd8bfa 0x6ec0dc82f305ea 0xc941d683cc8dab 0xbb236bc31d074a) (w 0x1b6e12a86d98caa 0x1b7614a828f0379 0xf4c07983250719 0x1aa236fc151032a))) (q (q (w 0x84410b428d851a 0x85e30482ec8423 0xf4a304c0750125 0x180e193827b0c06) (w 0x1b3c02782710c85 0x1b861b1834c8d53 0xdfa35fc6bf0931 0xbaa194c329041e)) (q (w 0x8bc2ac46e38416 0xd8419e46e587be 0x7bc1aa46e78776 0x1bae17f84050dd3) (w 0x1bac1d580d90231 0x80a004c00905fe 0x122a376c2ed0cc2 0x4ba31ec12f0c7a)))) (q (q (q (w 0xd84356464b8c96 0xf6409e812e8ddf 0x113c256830f064a 0x1bc612a848b0936) (w 0x1402379c1090a8a 0x714379829100a2 0x1bbc132827f0a9e 0xeec1d283a905f6)) (q (w 0xba2379c5550a8a 0x9542ffc4870bfe 0x71425d86f580ae 0xacc2a78551056e) (w 0x155437982e105ba 0x24a379c5450012 0x9fc3774217842e 0x14437846f78776))) (q (q (w 0x1bbc13282910a02 0x15541dd83a90212 0x190c04946f18a8a 0x1c437dc0570df3) (w 0x154237ec54f0976 0x1bc437e86ff85ba 0x1514170854f038a 0x1bcc00d835505f6)) (q (w 0x260048555080a 0x1bc61dd86d30ded 0x1baa379c0d90d71 0xf842ae46f781a2) (w 0x1c0615982cb0dfb 0x2437987038a8e 0x154435485008e0b 0xeec377828d0522))))) (q (q (q (q (w 0x71403881bb0a9a 0x2ba383c6f70aaa 0x12b418a830f0176 0x8a4128848b0936) (w 0x123c22a843f0906 0x154000840f0822 0x1c437c85330a96 0x1bfc25d854f038a)) (q (w 0xbec09582370722 0x1554202801b06aa 0x153c38287070dee 0x260f7800905c2) (w 0x45c1d5834502e5 0x151a05dc54d0e06 0x157403f823787c2 0x2ec01d83a9077a))) (q (q (w 0x2ee2a68009001e 0x15741d58117046d 0x15341a183a5077a 0x1aa2004c0090176) (w 0x7142a882b300e2 0xa4412485010a9e 0xeec37886ef051a 0x2ee2aa81bb0a9a)) (q (w 0x44c1a2867702d9 0x11b40d942378da2 0x11b61de86fc887f 0x25433b80e7011d) (w 0x1aa428084e50086 0x1c0403880830542 0x151c0028003080a 0x7142028545046e)))) (q (q (q (w 0x1c404940038a9e 0x23e15b82e88087 0x10a404780430565 0x121c26f84cd0922) (w 0xc02b8255090a 0x1bfc2a781c50976 0x155400480bb05c2 0x1b4423685468007)) (q (w 0x5fc28e408f874a 0xf441f986850582 0x121426f84c909b2 0x15c0b8825502ea) (w 0x12ec04785450232 0xaa42a78551038a 0x156c2ae82e105ba 0xeac1d683bb077a))) (q (q (w 0xc1a18347074a 0x2400283570aaa 0xc7400a831e8007 0xc17f83a50dce) (w 0x1522001c4050012 0x184280400982a2 0xc3c30883d280c3 0x23e2aa8557064e)) (q (w 0x101a05dc60f0891 0xc3a0bfc3a5067e 0xc9c105837f0c32 0xcfe24d848a846f) (w 0xbd4224c09f0441 0xbe2236c36d05e6 0x74412d44d9813e 0xd061a084068c23))))))) (q (q (q (q (q (q (w 0x186624e846102f5 0x97a228c46308a1 0x5fa009c25b0026 0xd0400182ad049a) (w 0x1afc17340038006 0xd06105817f86fe 0x1842373c4510265 0xa1435646118026)) (q (w 0x4dc00880b88ddf 0xd9c0de40b9826a 0xe2a680030de3 0x94237bc2470d59) (w 0x8b43784701838a 0x24a001c0030a9a 0x1c436746f180ae 0xa3437b47038562))) (q (q (w 0x27c280428d837a 0x127c26984648def 0x8b40de44658366 0x1c1e1b684068e0b) (w 0xb9a384c327061d 0xdcc203470b8416 0x119e23381b28e1b 0xc7418f8015039d)) (q (w 0x1c3e19e831c802b 0x642388c3c7074d 0xee41fd47138cd6 0x98c02386cc8e2b) (w 0x1534308826503a2 0x1c660bd85488e2f 0x11c02686b70a89 0xf8435185470d9a)))) (q (q (q (w 0x153430882650e2e 0x1534308828b0a02 0x7b415686530aba 0x1842351c54d037a) (w 0x15343518551050a 0x112c021428585c2 0xab415b820b00ae 0x15340de81fb03da)) (q (w 0x1a8e2a2854f0aae 0x1ade0f682c50559 0x6f435186cd8aa2 0x1c52351c2850a9a) (w 0x1c6e2ae87178ca6 0x14040aa805d026d 0x1fc089800f0d52 0x153c1f085470102))) (q (q (w 0x15340de81fb00e2 0x1554142854f038a 0x15340de86cd0d46 0xa16001854d0e36) (w 0x954351c04f0a01 0x95432a82e68d9b 0x1c7e06785468e3b 0x6f40f6835107c2)) (q (w 0xa1420280030a9a 0xa162a680030e36 0x70c235c46b0365 0xbec21a830f091e) (w 0xed405e83a50156 0xf4c1c183ad0766 0x133c25684bf0c0e 0xc9c17384990936))))) (q (q (q (q (w 0x7b415641c38416 0x184413281c3056e 0x154c299854b0aa2 0x15340de81f10aaa) (w 0xed6142855b0aae 0xe9224cc1510a01 0x1adc1da471b878e 0x70a1dac54d037a)) (q (w 0xadc16285510976 0x152c1da81ed055a 0x7c42aa85530a66 0x156c2ab854d037a) (w 0xadc1fd43b5850a 0xeb426f849105ce 0xc9c1878613094e 0x1c862ab820b0aaa))) (q (q (w 0xb9c30382b70d11 0x642344c4910992 0x7b4347472382a2 0x15340de83b50aba) (w 0x9e413b835a876b 0x152c25c868906fe 0x1a262ae83270aa6 0xb9c347c6010799)) (q (w 0x10041fe82b7075a 0x1a241f882e68e4b 0x184c25384df0922 0x714105830f046e) (w 0x15441a684bb05f6 0xb842a782dd03da 0x156c19383b5080a 0x15540018557050a)))) (q (q (q (w 0xa162a681bd03e2 0x9ec12f805b0a01 0x1984175405b84ca 0x198606d838a876b) (w 0xd44330821509c9 0x6f4142836d03da 0xab2142c0030a9a 0xdb41a486ad0492)) (q (w 0x1a2616587148cc3 0xeec1d28661080d 0x62c2a44661850a 0x1ca602786da8e4f) (w 0x994148872b8a02 0x7142ab86ad0416 0x12b434c472d8aaa 0x122c102849b070e))) (q (q (w 0x140402782550db6 0x4ba245c2650522 0x44c2a2869980ae 0x113408483e10a8e) (w 0x4f418784ab097a 0x122c1eb83db064a 0x153c2a881c50e5a 0x1a2417082dd0aba)) (q (w 0xea417d8661080a 0x155400183bb074a 0x182c303444d850a 0x814376448b8bd6) (w 0x122c2ab836d0676 0x18442a784bb038a 0xc2a682ad03d2 0xeb42aa844d0ab6)))))) (q (q (q (q (q (w 0x182e142824d0496 0xf32330c54d0c21 0xc9c13a804f0c92 0x11b42ab8501038a) (w 0x19842a7840706da 0x156c0dd860b0aa2 0x92c1d68555089a 0x5fa236c285049a)) (q (w 0xd24156460b86b2 0xa142038249074a 0x12ec385464988da 0xab415b82c30aa2) (w 0xc3c25384df0922 0x155c2a78327038a 0x15341b683490c22 0x11342ad82850aaa))) (q (q (w 0x192423683a505f6 0x184616583fa88db 0xba2236c46d080d 0x1c242ab46198c32) (w 0x82c30546498aaa 0x1820e1c3270386 0x1862a4868502a2 0x70c11b83f10c25)) (q (w 0x199425441c3838a 0x8de2ab86490bd6 0x155c0e187210ab9 0xbec2a985330a96) (w 0x12a62aa81c5074a 0x129a305c3fb0ab9 0xc9418782ed0c1e 0x129e08285550712)))) (q (q (q (w 0x12a419d8205043e 0x71416e85510976 0x10142ad85550376 0x11b41d282fb0a9e) (w 0x12a60018285089a 0x122c17d81e90699 0x1bb20e1c1c50386 0x1014307c34d03d2)) (q (w 0x184c17d84a68c27 0x155c19d8205043e 0x14cc2a581c50386 0x12ec20285550aa6) (w 0xef42ae82dd0aa2 0x11b42a784a9075a 0xc14281bb0ab6 0x70e23682e1089a))) (q (q (w 0x17aa142c2d107f5 0xb74203444d838a 0x129e0f681bc88db 0x12a60e1837308d9) (w 0x5425d83250799 0x3a309c55b0a9a 0x97c00986618072 0x137c264861305c2)) (q (w 0x7a42a685eb08ee 0x7c38781bf0aae 0xe2c10282ec803f 0x132c26680db092a) (w 0x101c17084bb0c26 0x154412583bb003e 0x19741d583a5075a 0xdcc00182ff069a))))) (q (q (q (q (w 0x153425384a90386 0xdcc00182ff069a 0x70e116801f8386 0x139223bc54d0d42) (w 0x994253c2f30426 0x12ac25e848904a2 0x8bc2a781c50c92 0x88c0e181bd08ee)) (q (w 0x7c17d84050aaa 0x1c0a0e1c36d0a9a 0x121c2668429058a 0x153c28081c504a2) (w 0x1bbc1468265052e 0xd240e1855b0d5a 0x7c111854d073e 0x70e1b684050aaa))) (q (q (w 0x17f2146c64704a1 0x1bf42a3439f82a2 0x15341d1816b050a 0xa1616284a682d7) (w 0x156c14b86cf0a01 0x133426484290c0e 0x944242848709be 0xe9c1d6828504ca)) (q (w 0xd4c158807102d6 0x6f40e281ed058a 0x1534117822d0a9e 0x155400f82230006) (w 0x70c1b68557080a 0x70e0d7830082d7 0x73a142c0350089 0x6a40e841cf8352)))) (q (q (q (w 0x746170869c8353 0x1ad211ac1ad0469 0x29406242c5849a 0x31618483b6814b) (w 0xcba0f5c1a303d5 0x29c0874301860a 0x28e05180ae814f 0xbf2057c1a50451)) (q (w 0xb4c36a40a98152 0x8a62078000821f 0x2169c4110001 0x10bc0554001881a) (w 0xcbe21880aa85fb 0x2aa1dbc4330155 0x111c09440ab886a 0x6ce23481b28253))) (q (q (w 0x10921f2c4d707c9 0x1334094440d89ba 0x103e24d841c8253 0x127a208c463083d) (w 0x134c21c441d89a6 0xcbe26a832e883f 0x10f2212c4c70941 0x131c000442f898e)) (q (w 0xede26383b68003 0x6ca218c4c708cd 0x123c23941b3896e 0x8a624782288867) (w 0x108a21ac48f08d5 0x1154220442388aa 0x10f622a84448873 0x2a2169c45505a5)))))))) (q (q (q (q (q (q (q (w 0x3a054c303034e 0x67c0074303835e 0x11162d5800e8883 0x3a223c5a7001d) (w 0x1c1400f44558b5e 0x9a421a44638a9a 0xa34303426984e6 0x5ae0b5846c84e7)) (q (w 0x5aa146c1ed0699 0x94a0b5c2dd0e1a 0x4ba233c3d10c8e 0x91c1d5446988a2) (w 0xdbc2034247874e 0x6260c4819a88d7 0x1292239c0b70271 0x17e41e9447785a6))) (q (q (w 0xe1c0798325032a 0x2b419044858716 0x123e05b8670890f 0x94c0388223055d) (w 0x127e02786c68937 0x80a0e6c1cd04c5 0x118438944a1837e 0x119e0288466894f)) (q (w 0xb0e2a682c30379 0x96a254c3570699 0x37c1aa44a18942 0x12de1ab837e8957) (w 0x12c2233c14508cd 0x1a2c1e844b1886a 0x191423084c90322 0x112428044bd891a)))) (q (q (q (w 0xdc338444984ea 0x74263c25f0026 0x8ac00ec2ad055e 0xb742a681bd0997) (w 0xe5430644cd8586 0x127e367849f0852 0x94c24684bd094d 0x127c03882af0446)) (q (w 0x1524280804f02a2 0x88408780a1013e 0x5ac2ac854d037a 0xbcc266854f0892) (w 0x156c16182dd05ea 0x4bc1cc83d0821f 0x11261b6846c8443 0x876179821d09c9))) (q (q (w 0x1562253c2dd0586 0xf8c2a344cd87be 0x43e253810e89a7 0x1574362818109a5) (w 0x54424f44a787be 0x129c2a444d380e2 0x99416e82af09a6 0x134e1ef855c894f)) (q (w 0x92c2a784a70a01 0x43c13e8245051e 0x156c161854d037a 0x19c2087c16b0ab2) (w 0xfea13ec69300be 0x134c1df84a786ca 0x15340de82c3021e 0xfea087c16b0ab2))))) (q (q (q (q (w 0xebc30542c3877e 0x26c27243bf875a 0x134e19283868137 0x152226ac3c307f5) (w 0xb640de44d78322 0x2f41e742d785ae 0xc7216cc32d0706 0x41c0cd432d8666)) (q (w 0x7740ec838689bb 0xe2c0f1838889bf 0x17ee1b985fa8bf3 0x1c6a305c1070719) (w 0xbfc1a6460d85fe 0x312323c3730c27 0x19961e683d30246 0x1a260fb81f30405))) (q (q (w 0xe1c1c48105043d 0x13540dc81bb06da 0xfec1d683cd064a 0xc4057421f8ab6) (w 0x120a349c25104aa 0x95401880af05a6 0xccc2fd403184a2 0x37432e469d8006)) (q (w 0x6ca350c35d0802 0x88c240801f03a6 0x152c2a982510d26 0x72c33841b38ab2) (w 0x1ab62fd82330903 0x8141c5810509c9 0x133c31582ed0d6b 0xb8c2ae835d043e)))) (q (q (q (w 0xf32267c4bb056e 0x131a1f8c37f07e2 0xabc0f781ed0502 0xa06170854d055a) (w 0x132a146c35f0519 0xd7434684d50496 0x7ac101435f85c2 0x188e1b686228997)) (q (w 0xd6a032c0650399 0x736193837f03f2 0xd7420080dd069d 0x154c0e6855706da) (w 0x157415b855b0a96 0x720fcc30b0386 0x118a00ec2e1045e 0xccc309835b83da))) (q (q (w 0x94234ec5fb0d3a 0x17fe0df82230bfe 0x1b560e8807b05b5 0x18b60c8862d05d1) (w 0x1bbe30681b9003d 0x71c2fd81e504b5 0x6e436a46fd803e 0x8bc00f81ef036e)) (q (w 0x9f613e825c8dab 0x96c14081c70ca5 0x742140c2e10a9a 0x70433d407b80f6) (w 0xafc10b86ed00aa 0x1c403e851d0576 0xadc15682af03d2 0x1c0e299854b0aa6)))))) (q (q (q (q (q (w 0x1aba247c675091d 0x1abe1f185470102 0x4f4192848f0641 0x4b2382c3d1079a) (w 0xf4c1cb8325090e 0x121e2a2868507a2 0x1c2e04081ef0561 0x121e2a48373090d)) (q (w 0x17dc12883950c0d 0x1c3e24884950c8a 0x12241c986150c91 0x1c0c111825104e6) (w 0x155c105870f05ce 0x1c342aa81c50e0e 0x151c25d854f0ab6 0x1ad2139c55907c6))) (q (q (w 0x133a35ac35d080a 0x133e2ac83df080a 0xa7c381c0cf06a1 0x12542fb821f0e27) (w 0xd7435a84cf05ce 0xf7c2ae84bb05c6 0x10142ac83e30a8e 0xd941df421f84e6)) (q (w 0xaca1dfc3df0aba 0x1c12267c08103de 0x1ad61f18547077e 0x1004159834702e1) (w 0x121c02b81810086 0xf7c2ae86b50a8a 0xd1e1f18547099e 0x132c243c2d308e9)))) (q (q (q (w 0x94434482270d6b 0x19142fb8347037e 0x125420d84510cbe 0xadc176849d0922) (w 0x1c8610585330a96 0xf4409e848f0271 0x11c02b83950a8a 0xd1c0df871d04a2)) (q (w 0x106c1f18547099e 0x1244322849d08a2 0xd1e17384950bee 0x5c419283450639) (w 0xfe61ab83f906fe 0xfe41a883e30e3d 0xf8c2a383df0aba 0xa14036448f8ab2))) (q (q (w 0x15141e8813d026e 0x9440238057072a 0x6fc0ed81df0e3a 0xb3c14f82a1091e) (w 0x17dc1a382cb0ca6 0x125c24a8645082e 0x153439082e70922 0x157425d854f0ab6)) (q (w 0x9cc202855907be 0x77e10f85570416 0xb641e8814b05f9 0x94c1ca82270812) (w 0x125432284170bee 0x13c1768491092e 0x4241ce414b8416 0x3641aa817305f6))))) (q (q (q (q (w 0x6fc2a283bf0e0a 0x17dc129825100ae 0x124424a86450986 0xa7415282a705da) (w 0x52c28081df0446 0x154c10f85570416 0x153c2ad85330a96 0x15641f185470976)) (q (w 0x13520a5c273080a 0xcec1a681b9053e 0x814105855706ba 0x183a0efc1c3080a) (w 0x1c3c176421f86ba 0x7140ef821f0aae 0x10140a585550386 0x12ec2a7855b04e6))) (q (q (w 0x52e2ac83df0aba 0x12020efc39504a5 0x184c1aa800301b2 0x118a10fc37305fe) (w 0x87c0f681ef0902 0x1bbc1f082330a8e 0xdcc34e86a10aba 0xbfc2558612843f)) (q (w 0x72c191427386e6 0xa9e19285fa850b 0x19c4142c0b70509 0xb2e1b982ff022a) (w 0x17dc2f581bf0dad 0xbb424884950cbe 0xdcc01d82b303d2 0xb6617f83ab0416)))) (q (q (q (w 0x1bac0f7801b0565 0xeac16c81190596 0xa9a165c2ff003e 0x105c128837f037e) (w 0xbb424884970c8a 0x88c152861306ae 0xdcc38682cb054f 0x2b437342cb8416)) (q (w 0x15c36b832309a2 0x42408b85450396 0x7c1d586d1099e 0xa9c1b982ff0a9a) (w 0x82c1b982cb0e1a 0x153c2ad821f0aae 0x9ca0e5c14b0976 0xc7a10fc6ef0546))) (q (q (w 0x101a153c32303ba 0xe941fa8613053e 0x155a165c2ff06e6 0x1a741ab83250682) (w 0xa8c2ff86130bf6 0x72c15b821f0596 0x52c25d854f06e6 0x152434284bc8397)) (q (w 0x4f430d82e6843f 0x155c1d681350416 0x1b4423583a90632 0x5ba16cc4070226) (w 0x122a18cc3a907ee 0xdb42ab86c9075a 0x155419dc1e9080e 0x155419d82ac8683))))))) (q (q (q (q (q (q (w 0x100407085f88677 0xd1e105855706ba 0xc423a81b103d5 0x124402a864505a6) (w 0xd1c37682ed0db6 0x7c19d8405073b 0x152c2a383e10aba 0x15540e283910a66)) (q (w 0xd040dc83c68677 0x156c08983a9003e 0xd0437d85448683 0x71415782ad00e2) (w 0x52c0e5833b0aaa 0xd062ad854f0976 0x7c0dc839d078d 0x14cc2a581130752))) (q (q (w 0xcec2aa81c50722 0x153c25d814b0396 0xe761a084050ab6 0xbec1a184d3061d) (w 0xefe00f81b90e36 0x6041fbc35d0801 0x155c10283bf043e 0xacc0f4844d0406)) (q (w 0x106c23d86150086 0x15c12a848d0912 0xd04202839d0a8a 0x52c25d855b0676) (w 0x153c0e58555038a 0x94411d8606843f 0x125432285f70062 0x71410582e70922)))) (q (q (q (w 0xb1403e816e8677 0x6dc0dc83a905b6 0xf842a3801f0226 0x1c1c2ab43418aba) (w 0x155415b839d8676 0x153c25d83910396 0x52c2a585330ab6 0x5e432c4409843e)) (q (w 0x11ac081854888d7 0xdb41ae85f901e6 0xd0437a854488d7 0xadc25d854f05c6) (w 0x151402b82548903 0xc6424881130c8a 0x1474235854705d2 0xa842408653059e))) (q (q (w 0xadc19d85570812 0x14cc2a5854d043e 0x52c1c884bb0ab6 0x153c0e58555038a) (w 0x5cc1a58710843f 0xba218cc1130562 0x1f428e84098582 0xf441f581908903)) (q (w 0x123423085490d0a 0x17e2245c6450992 0x1394245810706c2 0x1134231855706da) (w 0xac418c81e903da 0x11ec0a5822d0ab6 0xf842a384810912 0x94431f84950aba))))) (q (q (q (q (w 0x15540e2821f0446 0xc6625d854f0396 0xc941768205070d 0xbec1a28649061e) (w 0x44c1e38173074e 0xd1620285550ab6 0x139434283250c15 0xfa410283d1079a)) (q (w 0x18fc24a82e905da 0x10142ad86450992 0xc9c1f8833a8917 0xd1424585570416) (w 0xf842a384810632 0x156c299854b0aba 0x18540a5822d0722 0x18fc24a8489082e))) (q (q (w 0x88c12886450992 0x15540e284bb043e 0xd1a18cc54f0396 0x1134101855706da) (w 0xac436081e908c6 0x18743464345838a 0x132a1a3c36d06ba 0x2a434484a30866)) (q (w 0x155c324820b0676 0x152c1a282ab068e 0x185423d83910a66 0x71411182510912) (w 0x12a41bf42ab8aaa 0x1924105832705f6 0xa942aa83470aae 0x156c18c82ab080a)))) (q (q (q (w 0x122420b86150296 0x12ec10f822304a2 0x153c0e58555038a 0xadc14e839c854b) (w 0x72c2aa821f054a 0x14cc2a5814b0722 0x52e25d854f0ab6 0x85c0df804704c5)) (q (w 0xab403881e90dda 0xbb20e5c2e1055e 0xd5c1bf84bf0c56 0x1554193820b09aa) (w 0x8ac386855b0aae 0xd7c2ab820b0396 0x15641ef855d05c2 0x7e4175421f8296))) (q (q (w 0x11ec32f84970972 0x17c12e81bf0406 0x1fc0f485550ce2 0x82c15782ad0502) (w 0xb84385835f0aae 0x72413041f98aba 0x15742a68363037a 0x1c2c338826507be)) (q (w 0x156417083e30a8e 0x8ac338805f09aa 0x9ec28081f90462 0x87c132827904ee) (w 0xf8c2ae85470e16 0xb842ad855907be 0x82c10b405f8296 0x98c31180470aae)))))) (q (q (q (q (q (w 0x7c0ed81e103ca 0x1c413283e10aba 0x109c248848083f3 0x11c31180930aba) (w 0x79410582630aae 0x7c0e581db03c2 0xabc038801d04ca 0x7e42a382e1045e)) (q (w 0x17c117801d055e 0x96a02fc14b05c2 0xd7413281cb89be 0xf842ae836d08d6) (w 0xc1c0d8866483f3 0x48c20984b5098a 0xe0c30383d3017a 0x125c24a84170bee))) (q (q (w 0x48e19382e702fe 0x1d410fc44b0125 0x48c132825f008e 0x14740fc85570416) (w 0xb2c32982cf0aaa 0xf842ac855d045e 0x14cc2a9854d07c6 0x188a0fcc2b705c2)) (q (w 0x1c1a115c1e103ca 0x9860a5825d85c2 0x107c0c086830145 0xd5c05e82fd0e4a) (w 0xe0c1bf83d30622 0x181c19383930762 0x14cc2a9870d0aaa 0x155c10583df0aba)))) (q (q (q (w 0x12542f784170bee 0x2f61738491092e 0x17aa140c5570416 0x1fc15a81e9076a) (w 0x9f40df81c90ce2 0xa04132827b0a02 0x155c10582e10d5e 0x156415b80bc84fb)) (q (w 0x19c205ec5570416 0xd5c1a980d90c42 0x15540e1832706fe 0x125c20b854d0e1a) (w 0xd4a140c2b705d6 0x70c06c8327096e 0x7240e386710aaa 0xbac24b84170502))) (q (q (w 0xa8c05e827b0a02 0x155c105827d0462 0x157432982cd04c2 0xb842a6855907be) (w 0x17c0fc8547056e 0x5ca05ec55b0296 0xe1a06cc1c9022e 0x36412d81e103ca)) (q (w 0x1f40e8834b0686 0x6dc0dc871b05b6 0x153400f836d0daa 0x98611782e105c6) (w 0xdb41ae822b0395 0x15140a2812e8397 0x194a13ec1090226 0xb842a682610396))))) (q (q (q (q (w 0x51430141cb845e 0x6fc12d82890a02 0x1f40e881e9046e 0x155438d82db05f6) (w 0x7c37e81b70372 0xb8c2ad83410a8a 0x155c105822f05c2 0x155416c8544836f)) (q (w 0xea41d6860705de 0x125422885f704fa 0x11c1738501093a 0x96c13182650512) (w 0x48a11bc20b056e 0x155410585330aa6 0x7bc0e841238aae 0x48c02d86710102))) (q (q (w 0x194c11b81c9038e 0x72c2ab81b707ce 0x151c05e8391045e 0xb8402f82b703f2) (w 0x16e0a5855b0a9a 0x17e13282950d99 0x1c8a05ec22304a1 0x139437b81238cd6)) (q (w 0x17ec2aa414b8a92 0x72610c84e4836f 0x26c0a541cb82d6 0x16c22485508137) (w 0x9cc151860c8297 0x1344230812283f3 0x99414a83d30a02 0xbe414a84990247)))) (q (q (q (w 0x7e42aa83270392 0xb742ad86bb0592 0x15242ab816b0372 0x6e4356860c846f) (w 0x2f632280bc84c3 0xf4c03e84c9055e 0xa5428081510246 0x1c6a091c2dd04ca)) (q (w 0xf4c17d84c9017a 0x155c2aa8327011e 0x8dc2ac408f8ab6 0x16c2a8855d07be) (w 0x33c0b840bd8296 0xb740e482f8846f 0x18e213ec05b0aa2 0x9f4132808f027a))) (q (q (w 0x1aec0fc8555038a 0x6e416e854f017a 0x15741ef855902d6 0x23e0a5805b0aa2) (w 0x9840e581e505e5 0xbca05ec16b05ba 0xc9c09182618392 0x153c05e8555038a)) (q (w 0x15241ef855902d6 0x1c2c2ad814b0aae 0x151c02d855105ba 0xdfa05ec55d07c2) (w 0x181a091c20706b2 0x48c13481b30766 0xc9c32480a90946 0x2f40fc8555038a))))))))) (q (q (q (q (q (q (q (q (w 0x19142f785f7082e 0x26c22b845b08ba 0x153c2ad854b0aa6 0xf7c2ac816b0372) (w 0x155c02d85510aba 0x139205ec08f0296 0x23c05e814b8142 0x1572047c05b0aa2)) (q (w 0xa0c00e40bd899a 0x154404780bd02d6 0x1b9412d41f980b6 0x5ac14182df03b2) (w 0xb7c0b5828305f2 0x16c2a8808f017a 0x20426342698aba 0xf840e8854704fb))) (q (q (w 0x115c1b685ef077e 0x71c030817b0aaa 0x96c12f851d037e 0x15742ad822f0592) (w 0x5ac141854905be 0x9a4178808f017a 0x18602d855103f2 0xbec0df81c70c91)) (q (w 0x156c117871b04b6 0x26c22b85ef0372 0x5ac141826900c2 0x23c16f855b017a) (w 0x9a2030c05b0aa2 0x16c2a880610296 0x1841b184d480c3 0x16c2a8810f0376)))) (q (q (q (w 0x6041e186c4811f 0x16c13085508137 0x126c24f40bd811e 0x15240a884bd009e) (w 0x23c14a850100c2 0x2f4132805b0aa2 0x151c04d85590ab6 0x16c2a8806107c6)) (q (w 0x153c04781b90ab2 0x26c14182608137 0xb1c02d8551011e 0xb7402d855100c2) (w 0x1aea047c05b0aa2 0x1544047816b058e 0x4d204dc06100b6 0xb7404d40bd8226))) (q (q (w 0x1bfa04dc05b0aa2 0x1a2c0c8418180b6 0x604115821c838f 0x1544047816b00c2) (w 0x72c047418180b6 0xb74179805b0aa2 0x220e5c05b0aa2 0x132427283d30142)) (q (w 0xc9c0e2805f0c8a 0x26c0c0855704ca 0x1404141854f0ab6 0x23c0b581cb052a) (w 0x7940db805b0aa2 0x23c0b581cb03b6 0x184163805b0aa2 0xd32004c05b0aa2))))) (q (q (q (q (w 0x11bc32b405b8956 0x7cc030c4cb00bf 0x82c226826d038a 0xcdc311408f847a) (w 0x26e102820b0aae 0xe2a0c0c4b10601 0x15412b4107820e 0xcdc0de4055844e)) (q (w 0xa1c13f81bc8397 0xae413382e683f3 0xc740ed8014843b 0xa6414881bc802b) (w 0x9240fe85ec844f 0x7a415184a083fb 0x9a6170870c847b 0x60213fc15707b9))) (q (q (w 0xdfc1c081d70182 0x6060f686e08183 0x75e1b281850801 0xfd41b987130e19) (w 0x75c329833507ae 0x472140c0090a9a 0x4760b681710076 0x15741f181d70a8d)) (q (w 0x155a141c55907be 0xa26192833706fe 0xfd4148c0cf06a5 0x7d414482a387ae) (w 0x7a416984750996 0x152c0e2820300aa 0x197c14085550a66 0x125c20b84910c8a)))) (q (q (q (w 0x1534329809b05d6 0xa42152c2b70012 0xa8c004828906ae 0xa942a782e1047a) (w 0x124424b865f082e 0xadc329809b05d6 0x153414081c30506 0x15741f185470aa2)) (q (w 0xa06004855907be 0xdcc38683f90e25 0x105c0e280430aaa 0x125c02787290836) (w 0x155c280854f093a 0x76c14c828705ce 0xadc329809b0456 0x151c140826503ae))) (q (q (w 0x15441ef83e30aba 0x10e2ac80090a9a 0x1560e280550d69 0x15742a382c703ad) (w 0x10c2ac83df07c6 0xd940c784008087 0x6e40dd810e8503 0x5412c801e821f)) (q (w 0x17ec17f837303b6 0x77412d40158a9a 0x8bc170801f0377 0xcd41ad827283bb) (w 0xa0e11983aa84b3 0xa262a680030e2d 0xbaa151c0e507fd 0x13404942a58d7e)))))) (q (q (q (q (q (w 0xad602e84728557 0x194a165c11302dd 0x7411782e10376 0xa1c00f41bb8a9a) (w 0xb660218009045e 0x10cc2ab820b0995 0x2a41a684a306da 0x11ec30a830f05f6)) (q (w 0x15540e282510912 0x88c0f881ed0c8e 0xe4400f800308c6 0x9942a8832503ca) (w 0xb6e16c854f0086 0x99400f82990e55 0x132c194805e85bf 0xb9c10e81f307da))) (q (q (w 0x11ec20b8495089a 0x88c12884890c7e 0x152c2a9820b05be 0x15540e282650aa2) (w 0x10c00482db002a 0x1a8a02fc2d90a9e 0x954111801f0532 0xbb20f9c26504a2)) (q (w 0xd841c342df84ca 0x125416f820505df 0x155c1b681f30c7e 0x542aa81c500be) (w 0x153c02185510012 0xc202fc2db05b2 0x17c2ae41f3843a 0x24143828880bf)))) (q (q (q (w 0x132a10ec04300be 0xb4c01884750362 0x1244025865f0c8a 0x1c52025c2e70e3a) (w 0x12c15b82d986ca 0x140400a8555038a 0xa2414c81e50136 0x14cc2a5821d0a9e)) (q (w 0x2413285510722 0x6da00ac04300be 0x10c2025c1bf038a 0x132c0d9847104da) (w 0xe442a585530096 0x17c17281b280bf 0x121a02fc3910096 0x6cc2658251044a))) (q (q (w 0x12441ac865f0c8a 0x14cc2a582e702fe 0xa94091409b8416 0x119405441b780c2) (w 0x1a7c25c830f0246 0x99c0db84790cbe 0x15540e2809b04da 0x152c2a9820b04b2)) (q (w 0x153c192855d0722 0x7b4381409b83ba 0xcdc1b684630006 0x18ac04781f28007) (w 0x12e425f865f0c8a 0x15541f681c506fe 0x155c12c820b0136 0xc940ee854f0006))))) (q (q (q (q (w 0xe44299854b0aa6 0xe2ae83e10a8e 0x7441d5834b01b1 0x7c12d84c7022e) (w 0x8bc17086d50026 0x7aa00fc54d003a 0x9440d88225090e 0x197c32285eb0062)) (q (w 0x23e10582e70922 0x6404a8023004d 0x55c2a484e50cd6 0xeb41f983dd01e6) (w 0x105c26d838107ae 0xbac2ae84970926 0x1840f8835908c6 0x99c136820b0aa6))) (q (q (w 0x12c04782710a02 0x153c2a585330722 0x15741f08547003e 0x10c00a85510006) (w 0x154410583b50012 0x7e1b682ee8033 0xe241d080e102d9 0xf5c1b080cf069e)) (q (w 0x151c00c855706da 0x54001855d07c2 0x6600480430aa2 0x7a419482730aa9) (w 0x11ec20b85eb00c2 0x8e105854b0aa6 0x4f409f80bd0a89 0xc540c880ad0826)))) (q (q (q (w 0x30405485490656 0x12e4251827f06fe 0x10fc21a85010d3e 0x9b413884790cbe) (w 0x117424481b300be 0x152c2a9820b0046 0x151c1c883c90a66 0xae41f683ef07c2)) (q (w 0x742a7804b057a 0xc2ae8019056e 0x10c0048551002a 0x9e36c81b28047) (w 0x11fc13f846109ad 0x9b413880610a02 0x4f400f8205004e 0x12c011855707ba))) (q (q (w 0xae415e801d0a9e 0xc00c82b707de 0xe442a585530aba 0x542a880090086) (w 0x5d40c887268007 0x12741ab846107fa 0x6609e82e702fe 0x4f40ba862f0321)) (q (w 0xd5c152837e8047 0x55c2a4802307fa 0x153c00c82710a02 0xf6c2a8820b0376) (w 0x541dc83d7064a 0x6600480030086 0xa22011c36907f9 0x541dc83d7066e))))))) (q (q (q (q (q (q (w 0x155c00480030086 0xa8c38a40158032 0xc1dc8015056e 0xa42001c0090086) (w 0x80c18781e905f6 0x12da00ac65f0bde 0x115c22e8015082e 0x4f40a5854902f6)) (q (w 0x10c0b5829307b6 0xd4a00ac0090006 0x80c18781e905f6 0x65a00cc65f0bde) (w 0x44c05c402782fa 0x5ec04f86bc80bf 0x3cc013854909ca 0x157422b84b90706))) (q (q (w 0xa4272408f8a3a 0x23c00c80e301ce 0x541ea80cf00be 0xbe40f383250aba) (w 0x15540ee854f038a 0xbcc164851d066a 0x5ac14981e305ba 0x5600180090086)) (q (w 0x954039826b0cf5 0x13c21386450d9e 0x4f402f86bc8033 0x140400c845702f6) (w 0x1394050809f0a92 0x71428e8015040e 0xbe4179854f0592 0xf842a382dd03ba)))) (q (q (q (w 0x154c19a81e30aaa 0xa4c0e985330a96 0x24001804302d6 0x9f40e840158aba) (w 0x5ec22b865f047a 0x147417c814b0a92 0x742f482c903b2 0x4f40b58293045e)) (q (w 0x42c094401d85ba 0xedc05182d30082 0x2a418783150656 0x11c423a8425085e) (w 0xfcc1ac84cb00c2 0x5ec22c845b09b6 0x14740a585490cd6 0x154c17c82f30592))) (q (q (w 0x74c1c885330a96 0x155409e83d7075a 0x197c2f782dd0e1a 0x151c00e854f0096) (w 0x5ac14983dd07c2 0x542ae80090006 0xc0b581c90086 0x52c38c401d8086)) (q (w 0xbe417982c90a3a 0x115c0e482dd027a 0xa4c00a83dd003a 0x1574004804302d6) (w 0x1cc23b401d8006 0x11c18780930152 0x8bc2f4825f037e 0x12c00c40298722))))) (q (q (q (q (w 0xfcc1bd80290a9e 0x116421385ef09b6 0x1524335817b08ae 0x27c050851d0a02) (w 0xbe417984e50592 0x155400e8205040e 0xeb409e82dd0e1a 0x154c00a83d707ba)) (q (w 0xa4c0e985330a96 0x24001804302d6 0xcdc00f40158aba 0x153400a85570422) (w 0xc021816b021e 0xb7413040158012 0x5ac1498015056e 0x5600480430006))) (q (q (w 0x66054841d05f9 0x78c00ec2c705e5 0x5ac14983b907ae 0x5400180090086) (w 0x2416e80028013 0xd84082838a8007 0x194c16181bc8013 0x7e3228250802b)) (q (w 0x104a014c60105d1 0xe64097404181ea 0x12e04c81988087 0x1bca02fc3250641) (w 0xeec1d240618102 0x25634782ec811f 0x2661fd81fd07ad 0x5c204dc62b0dc5)))) (q (q (q (w 0xb0430c40a181a6 0x3060a885708173 0xd5206cc0d502e5 0xf842af410b85fe) (w 0x9ec0a8862c821f 0x5dc0a38190822f 0x4a603e81708247 0x4fe12582450749)) (q (w 0x4fa0a3c0d502e1 0x3ec076413f85fe 0xac401e82ac8297 0x5f608080ee82d7) (w 0x81c10181f506fd 0x17bc25c84ad08fa 0xc94056840a82ff 0x19ca0ccc31d0646))) (q (q (w 0x4641d541b381f6 0x97c0ed81a88233 0x6de11881a984c6 0x4620ddc22f0755) (w 0x2cc09c41c9845e 0x74e167852483a3 0x14aa0ecc1e50671 0x172a0eec58300ea)) (q (w 0xd3a0f1c57d07c2 0xf0a0f3c36d06c2 0x4ea0f5c3fd049a 0x6ca09dc0b100ba) (w 0x91c1e341b386e2 0xdc407441f1874e 0xa601483d083e7 0x7d60b980dd02dd)))))) (q (q (q (q (q (w 0x75a0fec2ff063d 0x7ae0c2836503d6 0x3c2103c6970785 0x71400f40f18196) (w 0x6ce1b481b2803f 0xdd40658365069d 0x81e10383c08423 0xe2210ec20b05d9)) (q (w 0xee41fe423186ba 0x9161ba842c847b 0x3ba123c0d506a9 0x8640de424b816a) (w 0x4407742138426 0x4e409a8661080a 0x96e329840084b3 0x79a0a5c3750295))) (q (q (w 0x98608a81c30196 0x99e128864d0405 0xe22094c1870251 0x17e20c3c33106de) (w 0x86c0de426b86da 0x7940ed85fa84fb 0xa2613a846684ff 0x100a148c2b70801)) (q (w 0x143a149c2d7031e 0x1722151c26f04ea 0xa96151851704e2 0xae62da827b0a19) (w 0xfe1d1803f023d 0xa9615282b90b7d 0x171a15ec3770cd1 0x47a161c51504e2)))) (q (q (q (w 0x47e09c81350072 0x18c2164c375080d 0xb842f442d782f2 0xa361b6828c85b7) (w 0x1842151c2a30571 0x32c0a542b9877a 0x8c61b682308297 0x1ca216fc3750c9d)) (q (w 0xb7435b42e584e2 0xbbe05680ee85cf 0x176a178c3e10b81 0x2cc33942f9838a) (w 0x32400742fb86e2 0xc7c153833c8193 0xc060df8666854f 0xc1e2ed83270bcd))) (q (q (w 0x8a18cc03702dd 0x3b2011c369040e 0x4a103c0d506ea 0x1cc169431d845e) (w 0xc7e19f825680e7 0x5b2190c18302e1 0x4409b43238226 0x1a92008c113017a)) (q (w 0x97c131865b03b6 0x76e071834e817b 0xaca09ac0b30269 0x71401842638696) (w 0x9d4028840a8063 0x43409742b3828a 0x73e17081ce8653 0xcae0c58103032d))))) (q (q (q (q (w 0x1a02198c3b907b1 0xf54118433986da 0x62c081832b07fa 0x134286410386ba) (w 0x13c2b2432b80ae 0xaba195c32b0a06 0xb8411781fb017a 0x7ee03a82aa817b)) (q (w 0x64219dc0cf0645 0x10f4262433d8282 0xd0e08983a88683 0x41e1b6835d020d) (w 0xbaa00cc3e30031 0x10fc0e6c20d039a 0x10d21a2c27704f2 0xe4c05484a3039a))) (q (q (w 0xf4c1e7827704f2 0x117c2fb84170c56 0xc9c0c8845b08ba 0x13120e6c14902ee) (w 0x9dc09380c50082 0x9de0c883d3079e 0xc4213cc0b3054d 0xd12051c3270146)) (q (w 0x18ac05183d30872 0x117c2f785f7082e 0xc9c22b845b08ba 0x17bc20f80a28623) (w 0x9dc0bb84c905fa 0xc9c07a83110322 0x12e41a282ec82ef 0x28c25685ef0c56)))) (q (q (q (w 0x52402082fd083e 0x15ea07ac0f502ee 0x25c0c4417787c2 0x18ec19e409781ee) (w 0x1594286832b0282 0x9de0c785c08313 0xe0417583570521 0x117422f84170c56)) (q (w 0xbf61d6867e8523 0x1002188c17704ed 0x1b7417a433d81c6 0x10021a2c36305ba) (w 0x5dc2e0834786ca 0x170418882cf0697 0x8fc33d431182ee 0x83432c8053041e))) (q (q (w 0x166c2da86090522 0x115c213853b0b6e 0x116420680750112 0xadc16381790326) (w 0x38407d85bb067a 0x163c0bb85c10aca 0x3cc2bd83110a4a 0x8362fc86528113)) (q (w 0x1a52107c20b05ad 0x27c278423f86ea 0xfdc1ae820c85af 0xea2106c59d06e2) (w 0xd1c203829d853a 0x64404d845e867b 0x16d419e83b90ca2 0x14940bc8347056e)))))))) (q (q (q (q (q (q (q (w 0x8342dd83750b1e 0x170411f82d70137 0x2242bd831102ee 0x10042ce8344841b) (w 0x83411f809b058e 0x17042bd83110112 0x594049408982ee 0x115c0c4809b884e)) (q (w 0x14340a0832b0322 0x58435941898aca 0x6240b180930852 0x143419585650282) (w 0x2262bd858f0112 0x15ec0b0c3e30b79 0x15ec04481608313 0x170413b8346841b))) (q (q (w 0x8a422180a484ef 0x14e0b3860900a6 0x114c13b852500ea 0x166c0c98457084e) (w 0x3cc2c785650a76 0xdd417740a58212 0x64422b82d5025a 0x163c2b285bf0ca2)) (q (w 0x63c1ff42778212 0x17040c482770772 0x15ec0bb820d014a 0x30c1ba80ea8313) (w 0x114c0968167015a 0x19440c8845705aa 0x1d42c785650b7e 0x624292816105b2)))) (q (q (q (w 0x83405281090b82 0x232052c57b02ee 0x46401d803501ce 0xffc20083a1007e) (w 0x5d40bc85250236 0x17042bd820d014a 0x16f201ac58f02ee 0x15ec084810d0112)) (q (w 0xb74157403f8aca 0x109c22980528113 0x89a029c07508ae 0x16741dc83db059a) (w 0x64409e865102c2 0xb3c29280530b1e 0x14e2b2853b0b36 0x163c029817903a5))) (q (q (w 0x14940bc869080a7 0x14341958141059e 0x15ec01f803500a6 0x163c0bb85c10aca) (w 0xbdc1478212806b 0x82c301403f85ea 0x106c0fd81d280a7 0x143415282e9093a)) (q (w 0x2362da82b70aca 0xd2c052c18b0b81 0x13c2061c177006a 0x2340c5819b013a) (w 0x170401a80c301ee 0xb2416e857b02ee 0xd40bb80a4811b 0x39e07e84f0814b))))) (q (q (q (q (w 0x149403a820b043d 0x65c0ab832b059e 0x15ec2da80e7014a 0xd404681030b76) (w 0x5dc2e080c3056e 0x30c0bb85c1058e 0x236178857a806b 0x19ca01ac0350a9d)) (q (w 0xe2a052c35d06da 0xd42061c35d06da 0x38c1a840e78196 0xdac0e5410381b6) (w 0x9f2086c38b071a 0x436086811b842a 0x7ca096c0b301dd 0xd7407d80cb05f6))) (q (q (w 0x55e04685bb006a 0x18ac17582b7094d 0x14940bc819108be 0x17e41ea82050526) (w 0x3ec1b483890716 0x59e2bd859d027a 0x10dc0e1828d0029 0x4dc023821704ca)) (q (w 0x18a4292826100ea 0x96412d80b1031e 0x30c16f85f9040a 0x1c1c1ae80fb025a) (w 0x59c01a857b0b3a 0x163c2da81570b76 0xbfc0b04157811a 0x5de06580e882cf)))) (q (q (q (w 0xcbc00c843b0145 0x11840ca814f0292 0xf2c1c185ef0982 0x15ec29d85b70416) (w 0x6619380350256 0x2a425281cd0081 0x641f1820b01ea 0x14ec2db859b0b72)) (q (w 0x16fc01a812b0af6 0x640b382788033 0xd42a785b50af6 0x2342c783e706f2) (w 0x1c5200cc54f02ae 0xd940658351053e 0x65410582908147 0x2cc07480f301c2))) (q (q (w 0x32c1a780a30386 0xd4203813d06ca 0x10dc0ec83308153 0x3d61bc857b02c2) (w 0x3d20a4c0cb01d9 0x28c20340f58152 0x2a407a80b3023e 0x55c00c80350b6a)) (q (w 0x66046858f0a9e 0xc4a046c0dd0045 0x86c1c640a3815a 0xa641ee40a98666) (w 0x153a07ac155066a 0x6600c811f86ea 0x620a7c1150505 0xfa00cc11f08da)))))) (q (q (q (q (q (w 0x50c0c8403f813e 0x47e1f485fc813f 0x9120abc07d0641 0x108403c4167815a) (w 0x3e407640018002 0x626111834282f3 0x5c20c5c11303e9 0x3a0c7c0e501be)) (q (w 0x5d411b41978102 0x1e421184828337 0x95a019c033015e 0xa03cc1a1034a) (w 0x3bc00140af81aa 0x1f40c182368397 0x7361b383508307 0x70413682090db5))) (q (q (w 0x74e0f682268383 0x13da086c1050219 0x2ec09741d98416 0x9240f2829a8177) (w 0x140a0f9c3db07b2 0x141a060c6170182 0x79a0fdc6170d36 0xf7c28c41e7819e)) (q (w 0x2ae0a680aa8413 0x37c25382a102e1 0x61411b40df830a 0xee414e8714829b) (w 0x10140f78350841b 0x85610585928427 0x86e15f82bb087d 0x13ea10fc2cf0501)))) (q (q (q (w 0xc141e6423787c2 0x41406142498612 0x47e1f7811e820b 0x10140c780cf069d) (w 0x17841f0858284b3 0x8de11b84e884c3 0x3431b83e10c65 0x1612003c0070016)) (q (w 0x1014004400b87be 0xc632280308013 0x9b60a1826f07a5 0x113a13bc1c50b01) (w 0xa7c2004279863e 0xa061f0857484fb 0x1792141c3e30ae9 0x1622147c3e307c2))) (q (q (w 0xffa005c28f0016 0x7142ea41f383e6 0xa46160852e851f 0x1702004c0090bc1) (w 0x179a149c51904e2 0x63402542918522 0x6361f185e28097 0xa6628283e10a31)) (q (w 0xc720c6c18d0b0d 0xdcc085429d85c2 0x2a61b780a88217 0x4b2160c0390631) (w 0xf8c2be412d86ee 0xb7e1f184e885af 0xe92175c3e30a09 0xb5c2e342ef835a))))) (q (q (q (q (w 0x1e603c859a85e3 0x15f217ac111001d 0xa17bc57b04de 0xdd41a743058592) (w 0x172c13785c08613 0xc6611782ac8623 0x161a18ec3e30b01 0x58417b431f87c6)) (q (w 0x586178818d04de 0x6362c681510d61 0x111a0b7c2f502dd 0x1242178c08100fe) (w 0xd24203401f803e 0x35e06b86e885ef 0x4440b9432186ea 0x18c0db432f81aa))) (q (q (w 0xd540d5800e80c7 0xce20dbc32f01aa 0x2840b7408d811a 0xbe41f082768143) (w 0x1244322825102df 0xec01e83aa84ef 0xf606981728077 0x6bc0d6800d0231)) (q (w 0x34e0fd8560801b 0x13620fdc1450331 0x40405442198432 0x9ae1ae826a8153) (w 0x1244197c09b08d1 0x3cc0764331893a 0x6c1914333832a 0x2b4075401b8596)))) (q (q (q (w 0x11440ca813101e6 0x3b400140eb88c2 0xbbe0d782ee8597 0x64c079812d0005) (w 0x5de07c81768327 0x19ea031c2e100c5 0x24a120c241005a 0xb60248069005a)) (q (w 0x17dc22b81c70d55 0x1260a88429084e 0x29a0e3c1ed03f1 0x16f2053c0c50682) (w 0xaf42eb40c585c2 0x12443228255038a 0x10240ab852c83f3 0xb0c02781f90647))) (q (q (w 0xce606a85c70a2a 0xf9c00580d50645 0xf1412684ce8647 0x12cc33a8235088a) (w 0x9bc2f1815507b6 0x8d617085bd04ca 0x74422281c301ad 0x93620284b30cea)) (q (w 0x4f40a9817b0b29 0x11c0ab852d049a 0xc8c24e81f908c2 0x3542de8339046a) (w 0xb8c1f3800b05c2 0x55e0aa81ea82a7 0x111406b82bd0385 0x10140ab84b30cea))))))) (q (q (q (q (w 0xaec21a40d781aa 0x7e40e086c3057e 0x35c28a82c3009e 0x4a41f285bd0a5a) (w 0xb8c2d485cf05c2 0x3540af81530bca 0x4a6150814c81af 0x35e16e80d70b8d)) (q (w 0x3a418480b30385 0x2c20280cb06ca 0x38413e415381ae 0x55e20283650206) (w 0x35e06b800b02a6 0x4dc088803702e5 0xeb40c441118222 0x34e06080d282a7))) (q (q (w 0x96a0b9c36d0c3d 0x19e20bdc35d0c3e 0x94a0c4c37101f6 0x5e20fcc275009e) (w 0x17d436741798196 0x8d6230841b0322 0xe14074c31701d1 0x6541be82ec849b)) (q (w 0x17dc22b849107a6 0x3b212dc429084e 0x81a063c0c701ee 0xaa40a3427d81c6) (w 0xd420280e10206 0x101401a80d501da 0xb4414a8218806b 0xd4164403f807e)))) (q (w 0x3541ba8332806b 0xd601a854e8433 0xa01fc2dd007d 0x132436f429581f6) (w 0xe5434942bb88ae 0xafe24182510476 0x157a161c27105d9 0x2d187c6))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2435231445201625243666),(1,174),(3,16913031354),(4,9298163430225458724976),(5,16913416378),(6,133603750527158),(8,1094477526137757831),(9,999917878962176135),(10,9335174027360312295618),(12,117660630597718),(13,1094478076094898315),(14,1139534415682797776),(15,1589827299216908370),(17,1139547061408899260),(19,106115422945456),(20,4464634536726975152184),(22,10552798666439797186579),(24,1022572930636008767783925465122),(25,4206235996808101986331),(26,14362787926),(29,133605830647955),(30,842270998598467723),(31,1139534413803233425),(32,123616834470152191827386402),(33,93696068076206599713513494),(36,86749762600709384632279065),(37,1139516820946133137),(41,4464621029226963206169),(42,6937411063155531654070518642393122),(45,15973761226),(47,1071983718196101225),(48,133603213631627),(49,1035946124077326470),(50,8523395679382683443335),(57,1842008533760188443),(60,188030850195478),(61,1094492920508293259),(68,123709823795354),(70,1139547061408899298),(71,1121529913046376658),(74,4464634540575601393744),(75,106114617417881),(76,76473745668182069678317762),(77,227053110976534),(79,1441218405574606903),(80,58639839069354977142194310),(81,1612380482799722566),(82,1139547061341700272),(83,307044495029234019142147137554),(84,1085494517279613073),(85,122105197422657603906060313),(87,1532075),(92,4612122915974116999197),(93,1589801458478759958),(94,133605092442262),(96,1116992773347090489),(97,139104395854000),(98,133055873171542),(99,130854837248175),(100,873794546454118534),(105,1116998272919207993),(107,1089993717652512882),(108,102816284008602),(111,1139544862049951931),(115,130857723052207),(116,71939683490265104851001514),(117,1072128011564532461971419095062),(120,15973343398),(122,1121523314298642585),(129,15973564593),(130,139104395853969),(131,1139543210836107409),(133,133606166577322),(134,9187564047073665368209),(135,102266796220470),(136,842274297670353043),(139,4464548965583463874585),(140,8966135548799832473746),(141,1085484072456175761),(142,1089974476467519658),(143,4612231005115496538168),(145,1441187618846318617),(148,139103188000955),(150,127005875372207),(154,1040432681274720431),(157,824256600088977543),(159,133606166700245),(163,103366643802266),(164,15973351599),(165,1974447),(166,16980074650),(167,133605830877331),(169,1094477526070108243),(171,16980369585),(176,9150675054829426393177),(179,12550791207),(181,122060556288147),(183,1135033562417520711),(185,16175169731),(187,130853629116561),(188,15973343377),(189,1139543212849430716),(190,1085498363825406097),(191,1616854395612930118),(192,139104194674893),(193,1532061),(195,1121528814205984944),(196,16174768303),(197,133603213631642),(198,58034047809302028981575737),(199,15906332826),(201,1441278886633021500),(203,873801142450143366),(204,4827785482278861670450123736801302),(205,12550619197),(212,8486502191235264069766),(217,1139547061341700271),(219,589327769908555775917138460806),(221,133605831139506),(224,53332153016342),(225,16242229475),(227,1121515618656936130),(228,8966135551548611543186),(229,15973351590),(230,130855642677418),(231,122608969900166),(232,1040432681274695830),(233,1121515617851555993),(235,16980345019),(236,131951059804241),(237,130857051758762),(238,1080966175620202523),(239,12618099930801560543254),(241,138553499009120),(243,16175087803),(245,139104865894587),(248,1135043461848514738),(249,626472924513693461712236642456),(250,12550815898),(252,1540297598853333017),(253,4827785482278861670450123669446678),(254,1094505566905884838),(259,12550799535),(260,138548666589208),(262,9335174031210750664882),(263,34155733486830477644267549),(264,16980394159),(265,129757338747019),(266,1080969470195408960),(267,436897547735482390),(268,1441254696840339512),(269,123314123386407213708361757),(270,193521630584920),(271,2072733),(272,7626953570371634206016490371997718),(275,1121515617918664857),(276,222655534088210),(277,139104395927753),(280,139104396050608),(282,130873119857255742324539417),(283,16912957584),(286,1139547611231781052),(287,1548463),(288,247616118186611489771324923925),(290,12550791334),(291,1071980969685639343),(292,206716307021912),(293,1071983716719779975),(294,596759038619043557608443469994),(300,124259780747418),(301,86744892178375571109584952),(302,1974487),(304,138554572750960),(305,1022438075786420378),(307,3247018815225808371782),(308,1892567),(309,139104395796656),(310,113643491624268673533354039),(313,16309346506),(315,106697001775934349064724562),(316,1400667318371532822),(318,15906332847),(319,133606166700233),(320,105565599539264),(321,105565599457344),(322,8781690634857973473415),(324,4464634531228745654297),(326,16175087821),(327,1080990361923018823),(328,9298275991627162722397),(329,9298122867041077305433),(330,1974449),(332,138550948593688),(334,133605160050823),(337,1008923974476701785),(338,1117015867252736089),(339,9150666055327894225062),(341,157233853972505),(345,4464580488031405129753),(346,1040432681274515591),(348,139104530301141),(349,1020135438933372122259253633049),(350,127005875364010),(351,15054083459546891345990),(352,103366643605651),(353,1585320400987488281),(354,136355885326525),(356,1818799),(357,15973351594),(360,102266796138550),(361,224854557343762),(362,3383607),(363,123157785501792),(364,139104933011676),(365,133605160050886),(367,12483428467),(370,436896997980028953),(371,15101214925),(373,102264782872600),(375,16376553667),(376,1080966725309087856),(378,7158178974346951868550),(379,15235530955),(380,1135033558256771143),(381,74962293209700666021634215),(382,1693488165703065656),(384,1044962119425318983),(385,124804368777350),(386,222),(387,9298276032309361516649),(388,129757540114602),(392,9298167937122211668057),(396,1094496770007425226),(398,126456320385126),(399,136351925076083),(400,15168037003),(404,11437499272096421175318),(405,117659959230487),(406,8892402627248079315142),(407,15976740386917927280662),(408,1589803107813351446),(413,133603280773303),(415,3514711),(417,1099011913835569335),(463,4464634531777360658457),(516,1585335794821431325),(519,3514649),(520,3547417),(522,3449143),(523,3481969),(524,3514655),(525,3547423),(531,3383583),(533,9150593972441799458873),(534,130854434496678),(544,80273610948675),(552,3547447),(554,1116972981198831736),(560,3547457),(573,3481935),(574,3514703),(578,596759038729620380977033912376),(601,828762948495417479),(606,103674724075314193145274424),(622,1085473625686147217),(623,1085498367919333575),(757,1504264404458881094),(759,3383655),(760,2629919),(761,9150621011627119288416),(763,3449209),(764,1085498367919333552),(765,133606233923782),(770,4464634536726706651192),(771,13872496542763753201752),(772,157234122432534),(778,3481959),(785,139104396050640),(786,9187564043226314105007),(787,1121530463808848073),(789,3514721),(794,1008886590141939808),(795,837749804301860922),(798,1544765462205054998),(799,3449175),(800,2810143),(801,1292581477405999126),(802,3383639),(805,1292563883072307222),(809,139103053611202),(810,2892119),(814,133606502359210),(815,3383631),(816,873796744135131270),(817,2941271),(822,130857387450534),(823,1004405532986228875),(825,9150670558927857172656),(827,15973564605),(828,130854434504879),(830,3689646080907303731218),(835,13872496542762075086873),(842,15973458095),(844,1396163716999209010),(847,3449191),(851,1013429227600052418),(852,436896997308579865),(853,13872496542762007986201),(856,684627416971264024),(858,100948257759185388632817682),(860,1094477526070542490),(867,396364601467551766),(869,157786428899416),(871,157236001456153),(872,1094498968359362743),(873,134156727935186),(877,3579064714900986707990),(886,436897547735875654),(888,157236001693722),(892,396364600662245398),(893,396364600662482970),(896,1540287703315832914),(899,1974494),(900,13208413754460270772294),(902,1892574),(907,9335174031210750476482)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2108206,get4 s2108206 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2108206 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x9440d882250d69 0x124432f86450062 0x19f20d8c1c505da 0xb403480bf024a) (w 0x28205fc06b032a 0xbc411f80b10b4e 0x101406340a18162 0x28421640c7860a)) (q (w 0x2fc0c840a186ea 0x1b600b806c817f 0xa22092c1df0d55 0x91a0efc3970736) (w 0x764279422586ea 0x2040c7821283b3 0x35418440cd819a 0x15e41f185aa831f))) (q (q (w 0x3dc20281488427 0x91e2028694847f 0xa262c083e10bb5 0x3c211fc23f0005) (w 0x672078c0b306ee 0x14412a419d81fa 0x1b42178c27105c7 0x6b60078303035a)) (q (w 0x89c03642c18582 0x5a4076406d82aa 0xc26137860682d3 0x19a00dc01b0581) (w 0x2033c233045e 0x58c04285370aee 0x10440c8802d00d2 0x94c24684610836)))) (q (q (q (w 0xa042c04f0d8e 0xb8418c4135826a 0x7f61b981fc8467 0x92a002c00500c5) (w 0x9f40c7406386ee 0x6de1ba81b6831f 0x1b2125c36f0499 0x29a036c05d036a)) (q (w 0x4bc0908243005e 0x1440a2868700d2 0x1234228841104ea 0xa2017c6450992) (w 0x9d404240a784de 0xf6040803c810b 0x3ba022c08b0089 0x8fc182408181e6))) (q (q (w 0x48616e83048117 0x3b2121c1490005 0x9e409941db83b6 0x9e6248821c849b) (w 0x90a13ec0cb0005 0xb06005840502ae 0xa18cc39b04a5 0x1c32191c1c30422)) (q (w 0xb0600583230582 0x432087c10f0ae5 0x4361b681b9036a 0x15fa00cc08b0031) (w 0xb6a0dac5d307c2 0x17ec0b78019050e 0x1ea0dcc2c1037e 0x82c130407b83de))))) (q (q (q (q (w 0x3b608180ec850f 0xb6e20280030196 0xb6a14fc305053e 0x82c172829903a6) (w 0xb7400c816f03c6 0xbb20e9c00705c2 0x84041427784ee 0x9dc10281ff004a)) (q (w 0xd9c160827303c6 0xac4156822302d6 0x6413281ed053e 0x1c11382970516) (w 0xc06581cc8043 0x89c0f68021080a 0x52c1304021800e 0x78c14c82e50416))) (q (q (w 0x48414d813f02de 0xc1608021049e 0x9fc0e982c88043 0x9600180210582) (w 0x9413080fb0719 0x7940f0800306ea 0x71c11940218042 0xa7c16080210032)) (q (w 0xc0c1d54021800e 0x97c1578661006e 0x8cc117801303de 0x114037401385c2) (w 0x4341434017802e 0x814179823703c6 0x7a4010829f0406 0x1740aa8016804b)))) (q (q (q (w 0x106c367401780da 0x4c00c802508fe 0xb0414f80070042 0x6e2022c29900e2) (w 0x4c00c816f066a 0xb0414f80070042 0x3c00b804500bb 0xbdc0478119037a)) (q (w 0x7b416080070042 0x5e14f82af03de 0xabc00b82f70075 0x95a00bc2c1053e) (w 0x9423c863f009e 0xa7c01080130032 0x8b40de805d0446 0x7b400382c1002e))) (q (q (w 0xc9405140458532 0xf7409c828900db 0x1be010815501ea 0x11c0378057021d) (w 0x11e431f869f04ae 0x6f402e8045004a 0x6400b8223045a 0xa7c00380210026)) (q (w 0x8da003c1ed0582 0x1014001824301f2 0xdd40764007800e 0xb6413e80070006) (w 0x872003c2c1053e 0xb741644017803e 0x8620282ca803f 0x94a012c2750575)))))) (q (q (q (q (q (w 0x10e32282d50086 0x2022c1670ae9 0x1144049802d0652 0xf44268841b0822) (w 0x188c2cc83af0812 0x14e42c582ed040a 0x11202ec04d04f6 0x13422881310652)) (q (w 0xc9402e8214808b 0x127426882ed07a6 0x15842cb827b008a 0x902022c50701a6) (w 0x114001405d83aa 0x4fc13f81bc808b 0x20e137825080df 0xbc2047c2a3073d))) (q (q (w 0x2d415340a3837e 0x3b61378408816b 0x13415581450c95 0x714137825481eb) (w 0x4661b8817c821b 0xb8a090c1450261 0x9ac0bd413f84ea 0x84406e824a82cf)) (q (w 0x8c406181670ce6 0x1c1ae855906e2 0x17940af855901f6 0x83c29640c387c2) (w 0xadc16382cf0b8e 0x30c2ee83e10bca 0x38407184010b2a 0x3dc07983e10bca)))) (q (q (q (w 0x55409b40e38ab2 0x1794108855881ef 0x8720b5c1c307c2 0x2cc0b5417b82c2) (w 0x1564378856f01de 0x1c0bd40e381c6 0x93c07184270922 0x177416e85c7080a)) (q (w 0x30e06285850186 0x472062c55901aa 0x35c20285590d2a 0x30e06180c50ab2) (w 0x1562062c1470015 0x87c06240d7848e 0x19e42c280750a5a 0x30c03884050ab2))) (q (q (w 0x55c2f240c581ae 0x36c0b8858507c2 0x30c03880d7018a 0x912061c5590592) (w 0x3c42a440c58166 0x3ec09640d78116 0x24e000809281b7 0x892071c1bb0185)) (q (w 0xa078c1af0356 0xb1c04440fb818e 0x5c407082068113 0x70410d411d81aa) (w 0x13aa039c09100e6 0x246001840502f2 0x1aaa096c4050395 0x123426881f902a6))))) (q (q (q (q (w 0x54e0618113046a 0x30a0abc65d0185 0xe9c061416b845e 0x5ee17f80c282e3) (w 0x30a0bec3b90185 0x44c06141ab877a 0x45608a80c28227 0x30a0d7c3910385)) (q (w 0xae406141b98da2 0x7060e480c28377 0x30a0e1c39103d5 0xa7406141c783e2) (w 0x8e1c880228393 0x30a008c0110185 0xd0c06141cb847a 0x74e38b80c2839b))) (q (q (w 0x30a0eac33b0185 0x42c06140bd817a 0x78610680c28217 0x2a0f2c6d30185) (w 0x53c061400b8722 0x2361c8808c829f 0x30a0b0c39102c1 0x34061403b8076)) (q (w 0x7a635c80c2801b 0x30a0f5c2ef0185 0x6b406141ed83fa 0x62e0c580c2835b) (w 0x30a00dc01b0185 0xb64061406780ce 0x4e00980c283e3 0x84a03dc07b0185)))) (q (q (q (w 0x1bc06141fd8722 0x18603080c280df 0x672061c36d02cd 0x82c3764167813a) (w 0x7fe10c8002833b 0x17e2106c17b031d 0x194c1b4836d052a 0x292107c36902e6)) (q (w 0xda4107840101c2 0x83c20080dd02ae 0x2641c740a586d2 0x7ac0708015066e) (w 0x7c40be81cb059a 0x1a00ac369014a 0x26600a81af03ce 0xda404c8295030d))) (q (q (w 0x2640d7808c8133 0x3a41a7408d802a 0xdbc1b4838901ba 0x26401180e1011a) (w 0xcb200ac003002a 0x8ec380402389be 0x2f2018c6450062 0x704071803b0072)) (q (w 0x6ec01181bc8073 0x8e0bd828d06ba 0x74c0be822b0c4d 0x19b4064403b86ba) (w 0x26618885e6811b 0xc6c126810902e1 0x482052c0ad037e 0x17403540bd80a2))))))) (q (q (q (q (q (q (w 0xb2202ec1f700d2 0x15c03c406985c2 0x52c2a5406b8b36 0x3cc0ba80c28193) (w 0x27e0a18195013e 0x188c2bb83e10b61 0x2b41028325048a 0x18541018315061e)) (q (w 0x68c0d0848908f6 0x1c2d640c3834e 0x167c01f850881bb 0x68404140e389da) (w 0x198c0354083834a 0x68400385ad0e12 0x3a606485a5034e 0xb9c16386a70025))) (q (q (w 0x5ac23e85eb0b3e 0x16c438480e9095a 0xf8c00383e10b5a 0x67c0d181a10aee) (w 0x3242d285a3034e 0xb84164854a8027 0x3a419f806a81d3 0x4c122854a81d3)) (q (w 0x3a42568315015a 0x4e2d181a1034e 0x11ec0a085eb01c5 0x15c246848901d6) (w 0x166c063858b00d6 0x16940cf81a30342 0x152c00983770192 0xf7c2d8801304d2)))) (q (q (q (w 0x152c1f1857701aa 0x81416e801c818f 0x6842f582030b3e 0x1bc244847b0346) (w 0x16c401c818100d6 0x5ec106857707c2 0x3242d2812b033e 0x4c063854b06ee)) (q (w 0x7600f854a8027 0x14242d6804701ed 0x18fc138826f00f2 0x17ac105847904ce) (w 0x158c0d281a30342 0x158c089859b0026 0xe600e859f0026 0x82c133826f01b9))) (q (q (w 0x167c0d281a30342 0x16942cd8039003a 0x11040f7805a8073 0x1941b9817b029e) (w 0x4c2b1816b05c2 0x15dc304852280b7 0x1104023806100f6 0x140b582e10352)) (q (w 0x672032c0130ac6 0x68c0d081c904ca 0x169401c801d0b3e 0x106c032803880d7) (w 0x742cf85eb08fe 0x1ac0d085a50346 0x97401cc03900b6 0x196383803880b7))))) (q (q (q (q (w 0x1ae202836101cd 0x1102037c17b0c49 0x55407b84b3022a 0x1e413880470a12) (w 0x168c0f780c304a2 0x6940d0806f00d6 0x4c2b180650a96 0x166c01c801d0b3e)) (q (w 0x30c2d1406580b6 0x166c041803901b6 0x158c00e859f00b6 0x16b200ec54b0026) (w 0x15da00ec01d00ca 0x6bc00e83e3031e 0x65201cc54b003a 0xe202dc4610102))) (q (q (w 0x741f18577018a 0x4e2a580130ac6 0x3c40db807f001d 0xb5a007c0b10642) (w 0x1b3c1058505007e 0xf8c29b807100aa 0x106c0bf81fd0016 0x12b419f847d095e)) (q (w 0x2b40e2831305be 0x4c003831f064e 0x141411181f8803b 0x2c1f1803f0112) (w 0xe6003831f03fa 0x58418482d3057d 0xb7c00e803905ae 0x12b42f7833f0992)))) (q (q (q (w 0x6419381c50626 0x1c0158005063e 0x2c400785370c6e 0x6bc19083e3015a) (w 0x252002c0130616 0x82c1938017072a 0xc7c16b8161002f 0x1a400f8019000e)) (q (w 0x82002c005048a 0x2842c1401d81f2 0xf8c06284e8803f 0x84002831c8043) (w 0x3e00782448057 0x7c01081af0056 0x1400f402187c6 0x3ba002c31d07c6))) (q (q (w 0x40416f402b85f6 0x2c002835d0056 0xdd40d7800f000e 0x2cc1ba8176800b) (w 0xc00280db0042 0xba41cb80ba800b 0x9ec0a2804d0052 0x11c09c832a801f)) (q (w 0xae0bd81c68043 0x5ec0f682fd02e1 0x4bc0988109015a 0x1a01cc4150bee) (w 0x40c07082a9028e 0xfe00184050292 0x10141ae80230ce5 0x19616e84f280ab)))))) (q (q (q (q (q (w 0x10140bd80cb03b5 0x138c13781b080d3 0x6400984f909ea 0x1a416e81d905c2) (w 0x19616f80650006 0x101416f8023046d 0x6cc11b406989de 0x1c032800300d2)) (q (w 0x2fc11480aa80cb 0x85c06b80770246 0x148428d851f009e 0x118417080190a52) (w 0xbb424e84110836 0x1c408e40698026 0x42a037c6f100d7 0x164a03bc70d0552))) (q (q (w 0xa3c354407981fa 0x206162826280f7 0x2fa000c0130001 0x4c0d840838026) (w 0x24e00980928113 0xc2039c01300e5 0x4c02e40318026 0x17603e81e88027)) (q (w 0x2d204ac37502f1 0xec02a40a186ee 0x81410580088077 0x172c1f185430112) (w 0x57c170801905ba 0xb8416e831109f6 0x191410082548013 0x81402785e7004a)))) (q (q (q (w 0x82c2f08007004b 0xa4c0458599080a 0x179a02ac0190a32 0x10440418151000e) (w 0xbb424e84610836 0x1464149804f00aa 0x57c00c85430ba6 0xe0a02ac08b0b32)) (q (w 0x3cc20b81bf00be 0x82c096849705ca 0x16a02fc405043a 0xb0c17c849d0166) (w 0x2ae045859905ca 0x2ac1058025003d 0x101428c805502a2 0x22c2cc85e70b82))) (q (q (w 0xc1c18082be804b 0xf4c0938041064a 0x174c3028191032a 0x22c2cc85e70a86) (w 0x19bc0b185888083 0x4d40238661042e 0x16cc059819303a2 0x17dc020813d0966)) (q (w 0x11842488645092a 0x1704105821d093a 0x22c2cc8003004a 0xb742e5803f0132) (w 0x5c018402585c2 0x17dc01285db0612 0x150c10e8491092a 0xfc04c85e70b82))))) (q (q (q (q (w 0x5e16e85cb05c2 0x179c00481890b11 0xc2ed80170bc2 0x5c2f080db007e) (w 0x16c26840098006 0xc940cc826d062e 0x2a4031838d039e 0x101410284fb0202)) (q (w 0xb842e080570132 0x15cc0a182dd0b96 0x5e01f85e70012 0x124424a80430071) (w 0x5c012c2ed0c0a 0x2642f385cb0286 0x15cc02b82dd007e 0x5e17085c10012))) (q (q (w 0x17042b980570049 0x27407284dc804b 0x10610284fb0716 0x1d409e80270b11) (w 0x14c40208217004a 0x15c2e58405012e 0x9e07f85c10ae6 0xc9415980ad0231)) (q (w 0x9410284fb071a 0x3fc0138519028a 0x170420280170b32 0xfc04c85e70b96) (w 0x242b982dd05c2 0x14640b384fa802f 0x4f40a181450b32 0x5c2f0820b004a)))) (q (q (q (w 0x2642f385cb0006 0x242b982e1007e 0x1b41c6401785ba 0x178400181010232) (w 0x13ec102820b0c2a 0xbe408686db0912 0x15cc02b80170bb6 0xfc2f380990012)) (q (w 0xb8416e85c10b96 0x5140094009880a 0x3640708168802f 0xc1ba80d502da) (w 0x4da012c5890226 0x6e08980110036 0x882012c15f0049 0xb404940278286))) (q (q (w 0x1a64227840f0832 0xb40004041809a 0xb608080788003 0x10e289828f027d) (w 0x136102862b0585 0x1a02ac4910811 0x33417a406383ae 0xaa433b81d480db)) (q (w 0xfc152407983ea 0x1fc0cb409385c2 0x22036c06d03ea 0xb74049409787be) (w 0xa840cd81168127 0x35400e409d856e 0xb8400c800309e2 0xf7c0e185c08153)))))))) (q (q (q (q (q (q (q (w 0xa055c2e10032 0x492035c6cf00d6 0x7fa058c5f70c7e 0x24c0a880b108b6) (w 0x1ac0e286428163 0x4ba05ac5870bb2 0x34c20a863f0632 0x15c4035808b0852)) (q (w 0xf8c19580350b0e 0x10403980f48177 0x15fc0ef800f028a 0xf8c16b82d10a6e) (w 0x2c40228590801f 0xcac05d800f0116 0xb840498005006a 0x106c2088082800b))) (q (q (w 0x3e161849d08c2 0x117a009c01305d1 0xd7404f8485009a 0x4240204045880a) (w 0xd9406881568083 0x1ce0a88152809b 0x1154041c0a10005 0x5ec0268023029e)) (q (w 0xea050c5af080a 0xc10585df0202 0x17640e282e509f2 0xb842df85af0142) (w 0x22050c0050077 0x2862c380a107c2 0xa4402ec0af00b9 0x1ac213849105d2)))) (q (q (q (w 0x28401d82e10b7e 0xca01dc0050126 0x106c3678163010e 0x23c01484d10472) (w 0x88c0f283ad07a2 0x35c014c151010a 0x192019c09305c2 0x5cc0dd84850236)) (q (w 0x3a043c40506ba 0x14c10585cd0a7a 0x12f2029c04f02a2 0x1ec0ee8255059e) (w 0x1ee0278151051e 0x21c019805380a6 0x1401d80a902a2 0xce04580910126))) (q (q (w 0x47c08b83eb014d 0x24140808f82a2 0xec04580930066 0x1cc04840338152) (w 0xec04580050066 0xa140de40338152 0x53c0c081ab0c6a 0x10140bd804d03ca)) (q (w 0xb3c293403b8b42 0x95437c84bd00ea 0x170a050c2e10b6a 0x88c05081c50076) (w 0x1cc2be81e3010a 0x16d40028093009e 0x16442e4815105c2 0x18f2019c08b0066))))) (q (q (q (q (w 0x6fc37882f102ca 0x5ec01c81fb0852 0xee0a28051080a 0x13e268832f0991) (w 0xba2039c17b0331 0x19142088491002e 0xbc437d82e5091a 0x1ce2028072802f)) (q (w 0x6fc084863d05e1 0x1440bd8073038e 0x82c03d4051828a 0x43c0078029010e) (w 0xd400280930182 0x15a429a82e10656 0x139a03dc0330ae2 0x85c03a80690096))) (q (q (w 0x1014011856d0416 0x15b2025c55f001a 0x139c102820b020e 0x12a034c1c505ca) (w 0x1584034856b02b6 0xcac087800500f6 0x24c01982e1006a 0x13e408285de8097)) (q (w 0xf84102820b0012 0x17442a08587001e 0xb840148052801f 0x24c0478009008a) (w 0x1404980c1001e 0xcc170832b006a 0x26c099400f8096 0x127424880ad08a2)))) (q (q (q (w 0x8c2ef821d00be 0xa61f08009080a 0x81410581070bbd 0x17640e282e509f2) (w 0x161c1f080090052 0xbc05140298b2e 0xee0a2803b00e6 0x14e017810d0b01)) (q (w 0x5e147853f002d 0x5400b83310439 0xec029804f0492 0x200bc3e7028a) (w 0x1bec076848d0822 0x6fc214849505e2 0xf840a280730072 0x104424880128003))) (q (q (w 0x1bec172848d0c8a 0x14dc000816f05e2 0x5c00481b507c2 0x24c0078029028a) (w 0x34170832b006a 0x60258033000a 0x12436780710299 0x24c04e808f0012)) (q (w 0x362b882e1006a 0x81a007c20d0005 0x139c001820b005a 0x3c2b581c505ca) (w 0xd40008005001a 0x81a006c2e10066 0x9e42ef400f81f2 0x16bc0358023084e)))))) (q (q (q (q (q (w 0x4e20283e70076 0xac05c85410081 0x57c009800900a2 0x5e03780028027) (w 0xbc022804304b6 0x4c05a808f0012 0xd400280930182 0x57c01982e10656)) (q (w 0x242006c00d0002 0x6000800d01f6 0x7940f682230149 0x542e2400d80e6) (w 0xeb4192800d0be6 0x78c027868707a6 0x362e481450afa 0x2f409f830d0b85))) (q (q (w 0x105431f803907a6 0x32009c1450bee 0x17240098429002e 0x24c19580010ace) (w 0xb840198035000a 0x70c175400185ba 0x9c12940058002 0x362fb84150c7e)) (q (w 0x4e00080050411 0x81410581050a25 0x71436d801589c2 0x53c04186b0804f) (w 0xa60bd8023009a 0x24c20280270a22 0x143c170850d0a16 0x442016c00105ba)))) (q (q (q (w 0x6e40e680370102 0x6c09b80670d62 0x18408980010022 0xba432a810c8037) (w 0x4f4015811f0a22 0x2414c81130036 0x143428b8093005a 0x416e850f05c2)) (q (w 0x874289402b8026 0x144401c8023092a 0x5a011c50b004e 0x2414c811f0d96) (w 0xac28180d30046 0x145c04984050026 0xb7428782e10a1a 0x632009c0010a0e))) (q (q (w 0x222011c04d016e 0x4540118511002a 0x24c09e8021026e 0x143c28b850d09fe) (w 0xcac023800105ba 0x5600282e10026 0x428584050051 0x21c0ae801a8043)) (q (w 0x428385170126 0x1417080130656 0xc43024023802a 0x144c10e820b0922) (w 0x5401085110046 0x145c27f8093000a 0x416e850f0a1a 0x1617080130656))))) (q (q (q (q (w 0xa6200ac0010411 0xcac00a813d0036 0xa6200dc00105c2 0x6c05c84fd00ba) (w 0xcac0028009002a 0x24c16e850f0026 0x22c000850705c2 0x4f405c85248003)) (q (w 0x4e0038000800b 0x400ac12900c5 0x78200dc0970026 0x44c000817d01be) (w 0x8617080350032 0x7d4008807d0009 0x16d4010802500da 0x44c2ce809305ba))) (q (q (w 0x163c17080350032 0x1e2002c01b05c2 0x6c20280130226 0x5f40c281f28023) (w 0x147a009c00105c2 0x1ac0c1842700aa 0x5040ff40198126 0x1ac213809108ae)) (q (w 0x4c00480190043 0x4416e800702b2 0x4e00d8001000a 0x1c00980210acd) (w 0x4002801105ba 0xf7c00a8008800b 0x22c0024013800e 0x33c03b8258800b)))) (q (q (q (w 0x6c000800702f6 0x123420d8016802b 0x140c1958255000e 0x5428881c50022) (w 0xb8428680010126 0x1640464001800a 0x4f415e82b503a2 0x2cc000840500b6)) (q (w 0xf7c0e18098800b 0x1272003c2e102c2 0x7c16b821d000a 0xc06b80db0386) (w 0x161ef800907c6 0x125404f821d0b05 0xc7c141800d08b6 0x139a008c3e305a2))) (q (q (w 0x5606a8017003a 0xf7c00481c30021 0x15c0e182d08023 0x261ef80090022) (w 0x86402b800d08b5 0x164421585670afa 0xc00280090b92 0x4c05583e3000e)) (q (w 0x542f88218800b 0x2a003c2e1006a 0x6bc001818f0422 0x1604582dd000a) (w 0x2603280950005 0x62a005c0050359 0xf409d800b00fe 0x400180050226))))))) (q (q (w 0xc002820c8003 0x190400a40058012 0x401a8003021a 0x3c001400b85c2) (w 0x36004800109ce 0x3c27c800b09e9 0x3402b80050006 0xb840048001006a)) (q (w 0x16442158006800b 0x240008003000a 0xb2416e823f007e 0x6) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2936 := (m.lowC 56 0 [57, 58, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h15 h16 h39 h55 h59 h61 h79 h86 h90 h95 h109 h117 h123 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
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
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u8 := (R u39 (R u15 (R u7 Z309 7) 15) 39)
  have u5 := (R u39 (R u15 (R u7 Z315 7) 15) 39)
  have u3 := (R u39 (R u15 (R u7 Z318 7) 15) 39)
  have u23 := (R u39 (R u15 (R u7 Z320 7) 15) 39)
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
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2108206 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u39 (R u7 Z1965 7) 39),(R (R Z3227 u125 125) u128 128),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R u109 Z664 109),Z2253,Z3703,(R u109 Z664 109)⟩,⟨Z1218,(R (R Z2538 u81 81) u114 114),(R Z3922 u23 23),Z1218⟩,⟨Z1530,(R (R Z2883 u55 55) u64 64),Z4059,Z1530⟩⟩,⟨⟨(R u86 Z283 86),(R Z2060 u103 103),Z3445,(R u86 Z283 86)⟩,⟨Z823,(R u109 Z2306 109),Z3769,Z823⟩,⟨(R u18 Z1297 18),(R Z2645 u123 123),Z3945,(R u18 Z1297 18)⟩,⟨(R u34 (R u1 Z1663 1) 34),Z2947,Z4086,(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨Z478,(R u34 Z2135 34),Z3506,Z478⟩,⟨(R u18 Z983 18),Z2345,Z3832,(R u18 Z983 18)⟩,⟨Z1400,(R u117 Z2729 117),Z4013,Z1400⟩,⟨(R u39 Z1751 39),(R (R Z3013 u90 90) u114 114),Z4123,(R u39 Z1751 39)⟩⟩,⟨⟨Z548,(R Z2221 u123 123),Z3619,Z548⟩,⟨(R u86 (R u82 Z1113 82) 86),(R u127 (R u109 Z2420 109) 127),(R Z3895 u8 8),(R u86 (R u82 Z1113 82) 86)⟩,⟨(R u61 Z1454 61),(R u117 (R u86 Z2783 86) 117),Z4035,(R u61 Z1454 61)⟩,⟨(R u98 Z1836 98),(R u63 (R u61 Z3128 61) 63),Z4164,(R u98 Z1836 98)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u39 Z2016 39),Z3317,(R u65 Z28 65)⟩,⟨(R Z694 u16 16),Z2258,Z3721,(R Z694 u16 16)⟩,⟨Z1235,(R u34 (R u18 Z2561 18) 34),Z3926,Z1235⟩,⟨(R u86 Z1540 86),(R Z2907 u128 128),Z4064,(R u86 Z1540 86)⟩⟩,⟨⟨(R Z402 u71 71),(R Z2089 u45 45),Z3463,(R Z402 u71 71)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u109 Z2317 109),Z3787,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1311,Z2653,Z3953,Z1311⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R Z2961 u123 123) u125 125),Z4097,(R u98 (R u65 Z1689 65) 98)⟩⟩,⟨⟨(R u15 Z513 15),(R u98 Z2154 98),Z3572,(R u15 Z513 15)⟩,⟨(R u86 Z1052 86),(R u109 Z2359 109),Z3858,(R u86 Z1052 86)⟩,⟨Z1407,(R u117 Z2738 117),(R Z4019 u23 23),Z1407⟩,⟨Z1781,Z3071,Z4139,Z1781⟩⟩,⟨⟨(R Z588 u16 16),Z2226,Z3637,(R Z588 u16 16)⟩,⟨(R Z1177 u95 95),(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z3902 u8 8),(R Z1177 u95 95)⟩,⟨Z1481,(R u86 Z2794 86),Z4042,Z1481⟩,⟨Z1852,(R u61 Z3183 61),Z1852,Z1852⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2051,Z3327,(R u65 Z128 65)⟩,⟨(R u15 (R u7 Z735 7) 15),Z2265,Z3758,(R u15 (R u7 Z735 7) 15)⟩,⟨Z1273,(R (R Z2616 u55 55) u59 59),Z3934,Z1273⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),Z2912,Z4070,(R (R (R Z1629 u16 16) u31 31) u64 64)⟩⟩,⟨⟨(R u1 Z421 1),(R u109 Z2103 109),Z3489,(R u1 Z421 1)⟩,⟨Z960,(R (R u109 Z2326 109) u125 125),Z3799,Z960⟩,⟨(R (R Z1366 u31 31) u59 59),Z2678,Z3960,(R (R Z1366 u31 31) u59 59)⟩,⟨(R u34 Z1723 34),Z2969,Z4101,(R u34 Z1723 34)⟩⟩,⟨⟨Z522,(R (R Z2191 u47 47) u59 59),Z3579,Z522⟩,⟨(R u117 (R u86 Z1059 86) 117),Z2367,Z3864,(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1413,(R (R u117 Z2750 117) u125 125),(R Z4025 u23 23),Z1413⟩,⟨(R Z1795 u103 103),(R (R Z3094 u59 59) u64 64),Z4149,(R Z1795 u103 103)⟩⟩,⟨⟨Z618,Z2230,Z3665,Z618⟩,⟨(R (R Z1181 u71 71) u95 95),Z2476,(R Z3907 u8 8),(R (R Z1181 u71 71) u95 95)⟩,⟨(R (R Z1497 u95 95) u125 125),(R u127 Z2841 127),Z4048,(R (R Z1497 u95 95) u125 125)⟩,⟨Z1905,Z3194,Z1905,Z1905⟩⟩⟩,⟨⟨⟨Z185,Z2055,Z3337,Z185⟩,⟨Z817,Z2269,Z3762,Z817⟩,⟨(R (R Z1282 u81 81) u90 90),Z2633,Z3939,(R (R Z1282 u81 81) u90 90)⟩,⟨(R (R Z1655 u95 95) u128 128),Z2922,Z4078,(R (R Z1655 u95 95) u128 128)⟩⟩,⟨⟨(R u65 Z446 65),(R u34 Z2122 34),Z3498,(R u65 Z446 65)⟩,⟨(R (R Z966 u81 81) u84 84),Z2341,Z3826,(R (R Z966 u81 81) u84 84)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2696 u84 84) u114 114),Z3987,(R (R Z1392 u95 95) u123 123)⟩,⟨(R u98 Z1736 98),Z2992,Z4118,(R u98 Z1736 98)⟩⟩,⟨⟨Z541,Z2198,Z3615,Z541⟩,⟨(R u117 Z1069 117),Z2375,Z3873,(R u117 Z1069 117)⟩,⟨(R (R Z1441 u84 84) u90 90),Z2767,(R Z4031 u23 23),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u98 Z1826 98),(R (R Z3119 u123 123) u128 128),Z4156,(R u98 Z1826 98)⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z2240,Z3683,(R (R Z643 u5 5) u45 45)⟩,⟨(R u86 Z1211 86),(R Z2486 u128 128),(R Z3916 u8 8),(R u86 Z1211 86)⟩,⟨Z1503,Z2859,Z4052,Z1503⟩,⟨(R u34 Z1922 34),Z3223,(R u34 Z1922 34),(R u34 Z1922 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R u39 Z1979 39) u47 47) u55 55),(R Z3229 u128 128),(R u65 Z24 65)⟩,⟨(R Z665 u79 79),Z2254,Z3706,(R Z665 u79 79)⟩,⟨(R u86 Z1223 86),(R u34 (R u18 Z2551 18) 34),Z3923,(R u86 Z1223 86)⟩,⟨(R u86 Z1534 86),(R (R Z2884 u55 55) u64 64),Z4061,(R u86 Z1534 86)⟩⟩,⟨⟨(R u86 Z287 86),Z2064,Z3449,(R u86 Z287 86)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u109 Z2307 109),Z3773,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u18 Z1303 18),(R Z2646 u123 123),Z3947,(R u18 Z1303 18)⟩,⟨(R u34 (R u1 Z1666 1) 34),Z2948,Z4091,(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨Z498,(R u34 Z2137 34),Z3524,Z498⟩,⟨Z1023,(R u109 Z2356 109),Z3833,Z1023⟩,⟨Z1401,(R u117 Z2732 117),Z4015,Z1401⟩,⟨(R u39 Z1752 39),(R (R Z3015 u90 90) u114 114),Z4135,(R u39 Z1752 39)⟩⟩,⟨⟨Z554,(R Z2222 u123 123),Z3620,Z554⟩,⟨(R u86 (R u82 Z1115 82) 86),Z2435,(R Z3898 u8 8),(R u86 (R u82 Z1115 82) 86)⟩,⟨(R u61 Z1457 61),(R u117 Z2787 117),Z4036,(R u61 Z1457 61)⟩,⟨(R u98 Z1837 98),(R u63 (R u61 Z3137 61) 63),Z4165,(R u98 Z1837 98)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u39 Z2019 39),Z3318,(R u65 Z30 65)⟩,⟨Z698,Z2259,Z3722,Z698⟩,⟨Z1238,Z2594,Z3927,Z1238⟩,⟨(R u86 Z1541 86),(R Z2909 u128 128),Z4065,(R u86 Z1541 86)⟩⟩,⟨⟨Z406,(R u109 Z2091 109),Z3465,Z406⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),(R u109 Z2320 109),Z3789,(R (R u18 (R Z900 u2 2) 18) u22 22)⟩,⟨Z1341,Z2654,Z3957,Z1341⟩,⟨(R u98 (R u65 Z1692 65) 98),(R (R Z2964 u123 123) u125 125),Z4098,(R u98 (R u65 Z1692 65) 98)⟩⟩,⟨⟨Z516,(R u98 Z2157 98),Z3575,Z516⟩,⟨(R u117 (R u86 Z1053 86) 117),(R u109 Z2361 109),Z3860,(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1410,(R u117 Z2745 117),(R Z4020 u23 23),Z1410⟩,⟨Z1782,Z3091,Z4140,Z1782⟩⟩,⟨⟨(R Z590 u16 16),Z2227,Z3639,(R Z590 u16 16)⟩,⟨(R Z1178 u71 71),(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z3903 u8 8),(R Z1178 u71 71)⟩,⟨Z1490,(R u86 Z2795 86),Z4044,Z1490⟩,⟨(R (R (R Z1877 u5 5) u45 45) u53 53),(R u61 Z3184 61),(R (R (R Z1877 u5 5) u45 45) u53 53),(R (R (R Z1877 u5 5) u45 45) u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2052,Z3328,(R u65 Z129 65)⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),Z2266,Z3759,(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47)⟩,⟨Z1274,(R (R Z2619 u55 55) u59 59),Z3936,Z1274⟩,⟨(R (R (R Z1630 u16 16) u31 31) u64 64),(R u61 Z2917 61),Z4075,(R (R (R Z1630 u16 16) u31 31) u64 64)⟩⟩,⟨⟨(R u1 Z424 1),(R u109 Z2109 109),Z3491,(R u1 Z424 1)⟩,⟨Z961,(R (R u109 Z2327 109) u125 125),Z3813,Z961⟩,⟨(R (R Z1367 u31 31) u59 59),Z2679,(R Z3981 u23 23),(R (R Z1367 u31 31) u59 59)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z2977,Z4102,(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z2193 u47 47) u59 59),Z3589,(R u15 Z524 15)⟩,⟨Z1063,Z2368,Z3866,Z1063⟩,⟨Z1426,(R (R u117 Z2751 117) u125 125),(R Z4026 u23 23),Z1426⟩,⟨Z1799,(R (R Z3096 u59 59) u64 64),Z4151,Z1799⟩⟩,⟨⟨(R u15 Z619 15),Z2231,Z3668,(R u15 Z619 15)⟩,⟨Z1182,(R Z2482 u128 128),(R Z3909 u8 8),Z1182⟩,⟨(R (R Z1499 u95 95) u125 125),(R u127 (R u117 Z2843 117) 127),Z4049,(R (R Z1499 u95 95) u125 125)⟩,⟨(R u34 Z1910 34),(R Z3203 u64 64),(R u34 Z1910 34),(R u34 Z1910 34)⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z2056,Z3339,(R u65 Z237 65)⟩,⟨Z818,Z2271,Z3763,Z818⟩,⟨(R (R Z1283 u81 81) u90 90),Z2636,Z3941,(R (R Z1283 u81 81) u90 90)⟩,⟨(R (R Z1656 u95 95) u128 128),(R u61 Z2931 61),Z4081,(R (R Z1656 u95 95) u128 128)⟩⟩,⟨⟨(R u65 Z449 65),(R u34 Z2125 34),Z3500,(R u65 Z449 65)⟩,⟨(R u18 Z974 18),Z2342,Z3829,(R u18 Z974 18)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2697 u84 84) u114 114),Z3995,(R (R Z1393 u95 95) u123 123)⟩,⟨(R u98 Z1739 98),Z2994,Z4120,(R u98 Z1739 98)⟩⟩,⟨⟨Z542,(R Z2217 u123 123),Z3616,Z542⟩,⟨(R u86 (R u82 Z1103 82) 86),Z2381,Z3874,(R u86 (R u82 Z1103 82) 86)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z2778 u22 22) u53 53),(R Z4032 u23 23),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u98 Z1827 98),(R (R Z3120 u123 123) u128 128),Z4157,(R u98 Z1827 98)⟩⟩,⟨⟨(R u109 Z653 109),Z2242,Z3684,(R u109 Z653 109)⟩,⟨(R u86 Z1212 86),Z2488,(R Z3917 u8 8),(R u86 Z1212 86)⟩,⟨Z1516,Z2871,Z4054,Z1516⟩,⟨(R u98 Z1936 98),(R (R Z3224 u125 125) u128 128),(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2011,(R u127 Z3260 127),(R u65 Z25 65)⟩,⟨Z677,Z2255,Z3716,Z677⟩,⟨(R u86 Z1224 86),(R u34 (R u18 Z2557 18) 34),Z3924,(R u86 Z1224 86)⟩,⟨(R u86 Z1535 86),Z2904,Z4062,(R u86 Z1535 86)⟩⟩,⟨⟨(R u86 Z293 86),Z2068,Z3452,(R u86 Z293 86)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u109 Z2313 109),Z3774,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u18 Z1305 18),Z2647,Z3950,(R u18 Z1305 18)⟩,⟨(R u34 (R u1 Z1668 1) 34),(R (R Z2959 u123 123) u125 125),Z4095,(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R u98 Z2145 98),Z3561,(R (R Z510 u66 66) u90 90)⟩,⟨(R (R (R (R Z1046 u5 5) u22 22) u23 23) u53 53),(R u109 Z2357 109),Z3849,(R (R (R (R Z1046 u5 5) u22 22) u23 23) u53 53)⟩,⟨Z1404,(R u117 Z2733 117),(R Z4017 u23 23),Z1404⟩,⟨(R u39 Z1763 39),(R (R Z3016 u90 90) u114 114),Z4137,(R u39 Z1763 39)⟩⟩,⟨⟨Z558,Z2223,Z3632,Z558⟩,⟨(R u86 (R u82 Z1120 82) 86),Z2446,(R (R Z3900 u8 8) u23 23),(R u86 (R u82 Z1120 82) 86)⟩,⟨(R u61 Z1466 61),(R u117 (R u86 Z2788 86) 117),Z4039,(R u61 Z1466 61)⟩,⟨(R u98 Z1839 98),(R u61 (R (R Z3149 u45 45) u53 53) 61),Z4166,(R u98 Z1839 98)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2025,Z3321,(R u65 Z32 65)⟩,⟨Z722,Z2261,Z3724,Z722⟩,⟨Z1248,Z2604,Z3929,Z1248⟩,⟨Z1542,(R Z2910 u128 128),Z4066,Z1542⟩⟩,⟨⟨(R u1 Z411 1),(R u109 Z2096 109),Z3467,(R u1 Z411 1)⟩,⟨Z917,(R (R u109 Z2323 109) u125 125),Z3791,Z917⟩,⟨(R (R Z1363 u31 31) u59 59),Z2665,Z3958,(R (R Z1363 u31 31) u59 59)⟩,⟨(R u98 (R u65 Z1694 65) 98),Z2965,Z4099,(R u98 (R u65 Z1694 65) 98)⟩⟩,⟨⟨(R u15 Z518 15),(R u98 Z2160 98),Z3577,(R u15 Z518 15)⟩,⟨(R u86 Z1057 86),(R u109 Z2363 109),Z3861,(R u86 Z1057 86)⟩,⟨Z1411,(R (R u117 Z2747 117) u125 125),(R Z4021 u23 23),Z1411⟩,⟨Z1792,(R (R Z3092 u59 59) u64 64),Z4141,Z1792⟩⟩,⟨⟨Z615,Z2228,Z3641,Z615⟩,⟨(R (R Z1179 u71 71) u95 95),(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z3904 u8 8),(R (R Z1179 u71 71) u95 95)⟩,⟨(R (R Z1495 u95 95) u125 125),(R u127 (R u117 Z2834 117) 127),Z4046,(R (R Z1495 u95 95) u125 125)⟩,⟨(R u117 (R u109 Z1886 109) 117),(R u61 Z3185 61),(R u117 (R u109 Z1886 109) 117),(R u117 (R u109 Z1886 109) 117)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2053,Z3333,(R u65 Z130 65)⟩,⟨Z814,Z2267,Z3760,Z814⟩,⟨Z1277,(R (R Z2620 u55 55) u59 59),Z3937,Z1277⟩,⟨(R (R (R Z1631 u16 16) u31 31) u64 64),(R u61 Z2918 61),Z4076,(R (R (R Z1631 u16 16) u31 31) u64 64)⟩⟩,⟨⟨(R u65 Z440 65),Z2114,Z3495,(R u65 Z440 65)⟩,⟨Z962,(R (R u109 Z2328 109) u125 125),Z3817,Z962⟩,⟨(R (R Z1389 u95 95) u123 123),Z2681,Z3983,(R (R Z1389 u95 95) u123 123)⟩,⟨(R u98 Z1730 98),Z2978,Z4115,(R u98 Z1730 98)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z2195 u47 47) u59 59),Z3613,(R u15 Z525 15)⟩,⟨(R u117 Z1064 117),Z2369,Z3868,(R u117 Z1064 117)⟩,⟨Z1430,(R (R u117 Z2752 117) u125 125),(R Z4028 u23 23),Z1430⟩,⟨(R u34 Z1812 34),Z3112,Z4154,(R u34 Z1812 34)⟩⟩,⟨⟨(R u15 Z621 15),Z2233,Z3670,(R u15 Z621 15)⟩,⟨Z1200,(R Z2484 u128 128),(R Z3912 u8 8),Z1200⟩,⟨Z1500,(R u127 (R u117 Z2847 117) 127),Z4050,Z1500⟩,⟨(R u34 Z1911 34),Z3220,(R u34 Z1911 34),(R u34 Z1911 34)⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z2057,Z3437,(R u65 Z238 65)⟩,⟨Z820,(R u109 Z2303 109),Z3764,Z820⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z2641 u123 123),(R Z3943 u23 23),(R (R Z1285 u81 81) u90 90)⟩,⟨(R (R Z1657 u95 95) u128 128),(R Z2936 u59 59),Z4082,(R (R Z1657 u95 95) u128 128)⟩⟩,⟨⟨(R u65 Z450 65),(R u34 Z2128 34),Z3501,(R u65 Z450 65)⟩,⟨(R u18 Z981 18),Z2343,Z3830,(R u18 Z981 18)⟩,⟨Z1394,(R (R Z2699 u84 84) u114 114),Z4005,Z1394⟩,⟨(R (R u98 (R Z1745 u66 66) 98) u114 114),Z2997,Z4121,(R (R u98 (R Z1745 u66 66) 98) u114 114)⟩⟩,⟨⟨Z546,Z2218,Z3617,Z546⟩,⟨(R u86 (R u82 Z1107 82) 86),(R u127 (R u109 Z2411 109) 127),Z3875,(R u86 (R u82 Z1107 82) 86)⟩,⟨(R (R Z1446 u84 84) u90 90),(R u117 Z2781 117),(R Z4033 u23 23),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u98 Z1828 98),(R (R Z3122 u123 123) u128 128),Z4162,(R u98 Z1828 98)⟩⟩,⟨⟨(R u109 Z654 109),Z2250,Z3686,(R u109 Z654 109)⟩,⟨Z1216,(R Z2513 u53 53),Z3918,Z1216⟩,⟨(R u86 Z1528 86),Z2878,Z4056,(R u86 Z1528 86)⟩,⟨(R u98 Z1942 98),(R (R Z3225 u125 125) u128 128),(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u39 Z2014 39),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R u65 Z27 65)⟩,⟨Z681,Z2257,Z3719,Z681⟩,⟨Z1228,(R u34 (R u18 Z2560 18) 34),Z3925,Z1228⟩,⟨Z1536,(R Z2906 u128 128),Z4063,Z1536⟩⟩,⟨⟨(R Z400 u71 71),Z2080,Z3460,(R Z400 u71 71)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u109 Z2315 109),Z3784,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u18 Z1306 18),Z2652,Z3952,(R u18 Z1306 18)⟩,⟨(R u34 (R u1 Z1669 1) 34),(R (R Z2960 u123 123) u125 125),Z4096,(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨Z512,(R u98 Z2151 98),Z3566,Z512⟩,⟨(R u86 Z1051 86),(R u109 Z2358 109),Z3854,(R u86 Z1051 86)⟩,⟨Z1406,(R u117 Z2736 117),(R Z4018 u23 23),Z1406⟩,⟨Z1780,(R (R Z3017 u90 90) u114 114),Z4138,Z1780⟩⟩,⟨⟨(R Z560 u79 79),Z2224,Z3635,(R Z560 u79 79)⟩,⟨(R u86 (R u82 Z1121 82) 86),(R (R Z2456 u47 47) u64 64),(R Z3901 u8 8),(R u86 (R u82 Z1121 82) 86)⟩,⟨(R Z1468 u31 31),(R u117 (R u86 Z2789 86) 117),Z4041,(R Z1468 u31 31)⟩,⟨(R u98 Z1841 98),Z3177,Z4167,(R u98 Z1841 98)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z2028,Z3325,(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z723,Z2262,Z3756,Z723⟩,⟨Z1260,(R (R Z2615 u55 55) u59 59),Z3931,Z1260⟩,⟨(R u86 Z1546 86),(R Z2911 u128 128),Z4068,(R u86 Z1546 86)⟩⟩,⟨⟨(R u1 Z414 1),(R u109 Z2102 109),Z3488,(R u1 Z414 1)⟩,⟨(R (R Z938 u3 3) u23 23),(R (R u109 Z2325 109) u125 125),Z3792,(R (R Z938 u3 3) u23 23)⟩,⟨(R (R Z1364 u31 31) u59 59),Z2671,Z3959,(R (R Z1364 u31 31) u59 59)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z2966,Z4100,(R u98 (R u65 Z1695 65) 98)⟩⟩,⟨⟨(R u15 Z519 15),Z2170,Z3578,(R u15 Z519 15)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R u109 Z2365 109),Z3863,(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1412,(R (R u117 Z2748 117) u125 125),(R Z4023 u23 23),Z1412⟩,⟨(R Z1794 u103 103),(R (R Z3093 u59 59) u64 64),Z4147,(R Z1794 u103 103)⟩⟩,⟨⟨Z616,Z2229,Z3661,Z616⟩,⟨(R (R Z1180 u71 71) u95 95),(R (R Z2461 u16 16) u64 64),(R Z3905 u8 8),(R (R Z1180 u71 71) u95 95)⟩,⟨(R (R Z1496 u95 95) u125 125),(R u127 Z2837 127),Z4047,(R (R Z1496 u95 95) u125 125)⟩,⟨(R u117 (R u109 Z1898 109) 117),(R u61 Z3187 61),(R u117 (R u109 Z1898 109) 117),(R u117 (R u109 Z1898 109) 117)⟩⟩⟩,⟨⟨⟨Z176,Z2054,Z3335,Z176⟩,⟨Z815,Z2268,Z3761,Z815⟩,⟨Z1280,Z2624,Z3938,Z1280⟩,⟨(R (R Z1654 u95 95) u128 128),(R u61 Z2919 61),Z4077,(R (R Z1654 u95 95) u128 128)⟩⟩,⟨⟨(R u65 Z443 65),Z2117,Z3496,(R u65 Z443 65)⟩,⟨Z963,Z2329,Z3823,Z963⟩,⟨(R (R Z1390 u95 95) u123 123),Z2690,Z3985,(R (R Z1390 u95 95) u123 123)⟩,⟨(R u98 Z1735 98),Z2990,Z4116,(R u98 Z1735 98)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z2196 u47 47) u59 59),Z3614,(R u15 Z531 15)⟩,⟨(R u117 Z1065 117),Z2374,Z3871,(R u117 Z1065 117)⟩,⟨Z1439,Z2753,(R Z4030 u23 23),Z1439⟩,⟨(R u34 Z1813 34),(R (R Z3118 u123 123) u128 128),Z4155,(R u34 Z1813 34)⟩⟩,⟨⟨(R u15 Z630 15),Z2235,Z3680,(R u15 Z630 15)⟩,⟨(R u86 Z1210 86),(R Z2485 u128 128),(R Z3914 u8 8),(R u86 Z1210 86)⟩,⟨Z1501,(R u127 Z2850 127),Z4051,Z1501⟩,⟨(R u34 Z1916 34),Z3222,(R u34 Z1916 34),(R u34 Z1916 34)⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z2059 u103 103),Z3439,(R u65 Z239 65)⟩,⟨Z821,(R u109 Z2304 109),Z3765,Z821⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z2642 u123 123),Z3944,(R (R Z1286 u81 81) u90 90)⟩,⟨Z1659,Z2946,Z4085,Z1659⟩⟩,⟨⟨(R u65 Z452 65),(R u34 Z2132 34),Z3505,(R u65 Z452 65)⟩,⟨(R u18 Z982 18),Z2344,Z3831,(R u18 Z982 18)⟩,⟨Z1395,(R u117 Z2727 117),Z4009,Z1395⟩,⟨Z1746,Z3003,Z4122,Z1746⟩⟩,⟨⟨Z547,(R Z2219 u123 123),Z3618,Z547⟩,⟨(R u86 (R u82 Z1109 82) 86),(R u127 Z2414 127),Z3881,(R u86 (R u82 Z1109 82) 86)⟩,⟨Z1447,(R u117 Z2782 117),Z4034,Z1447⟩,⟨(R u98 Z1829 98),(R u63 (R u61 Z3125 61) 63),Z4163,(R u98 Z1829 98)⟩⟩,⟨⟨(R u109 Z663 109),Z2252,Z3688,(R u109 Z663 109)⟩,⟨Z1217,(R u117 Z2525 117),Z3920,Z1217⟩,⟨Z1529,(R (R Z2880 u55 55) u64 64),Z4057,Z1529⟩,⟨Z1955,(R (R Z3226 u125 125) u128 128),Z1955,Z1955⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
