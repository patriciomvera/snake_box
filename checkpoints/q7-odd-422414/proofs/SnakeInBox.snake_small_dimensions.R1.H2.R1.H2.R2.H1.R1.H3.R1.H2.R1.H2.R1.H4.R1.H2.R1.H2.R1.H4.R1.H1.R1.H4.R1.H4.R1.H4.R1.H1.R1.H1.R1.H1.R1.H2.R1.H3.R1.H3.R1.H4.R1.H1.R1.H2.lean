import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s2575554 : Store4 := (node (node (node (node (node (lf 90119) (lf 32439284424723) (lf 123709622509781) (lf 3522863)) (node (lf 114910844559503) (lf 4094124059) (lf 193520556802136) (lf 3309929)) (node (lf 102814874558603) (lf 1630279) (lf 1958063) (lf 13087506460)) (node (lf 126455515504774) (lf 663569) (lf 8389500989) (lf 1597541))) (node (node (lf 4765048839) (lf 2007219) (lf 9150593986187843240136) (lf 3440961)) (node (lf 14161207443) (lf 68723839311931) (lf 860261) (lf 3375481)) (node (lf 121508719763613) (lf 5973286983) (lf 7718199347) (lf 16643981347)) (node (lf 11745452171) (lf 16309215443) (lf 1949918) (lf 133055940280416))) (node (node (lf 110511187370119) (lf 101717107957911) (lf 122060556288154) (lf 3440975)) (node (lf 100615582834835) (lf 1581121) (lf 1071983720075411622) (lf 95667175669776)) (node (lf 106113677893777) (lf 5167996939) (lf 13724936101522781798484) (lf 12214362166)) (node (lf 166029477404714) (lf 14832803989) (lf 3326217) (lf 166029477404714))) (node (node (lf 7453250302387237781643) (lf 66524816023577) (lf 16980353229) (lf 3375457)) (node (lf 119307817394327) (lf 614467) (lf 16040878283) (lf 102264782405656)) (node (lf 1368103) (lf 14832771277) (lf 1693419988130136120) (lf 133053390143546)) (node (lf 3288719401) (lf 999917328870719638) (lf 3309861) (lf 3288719401)))) (node (node (node (lf 1138823) (lf 12282388627) (lf 136904298930391) (lf 3359031)) (node (lf 7674638247921714299016) (lf 11584825526706189451290) (lf 123710025179297) (lf 3285391)) (node (lf 12550627467) (lf 5839052807) (lf 202317388120144) (lf 126454307012636)) (node (lf 3825606697) (lf 5436416017) (lf 68726792364093) (lf 16241942642))) (node (node (lf 13355786375) (lf 1548437) (lf 14967087315) (lf 3547567)) (node (lf 86321931657363) (lf 68723839311901) (lf 57731273252903) (lf 3506553)) (node (lf 8117414157133615939724) (lf 7047028745) (lf 134706483716275) (lf 105564793733166)) (node (lf 4094009387) (lf 8929188018558074372242) (lf 3227907) (lf 16241279077))) (node (node (lf 2885902347) (lf 101167352135830) (lf 68725987057749) (lf 3162451)) (node (lf 118209782161559) (lf 175926223011888) (lf 8121032777) (lf 13087408144)) (node (lf 123705863905425) (lf 1679437) (lf 139104664576213) (lf 12214640694)) (node (lf 97318524510351) (lf 1540279456911474710) (lf 3244315) (lf 97318524510351))) (node (node (lf 112159850864778) (lf 12416639129) (lf 123709890928797) (lf 3514795)) (node (lf 7969822186296669536392) (lf 1663171) (lf 130857723248842) (lf 117657945423896)) (node (lf 30239724199943) (lf 15906480269) (lf 136905574121656) (lf 13087801408)) (node (lf 35737416605713) (lf 48934106603545) (lf 3309863) (lf 35737416605713)))) (node (node (node (lf 1597579) (lf 16308920467) (lf 136903762043033) (lf 3522871)) (node (lf 1204243) (lf 103366643826858) (lf 1013431976714764448) (lf 3482023)) (node (lf 51129237069837) (lf 118210990497927) (lf 202317119488048) (lf 11677319203)) (node (lf 7046766601) (lf 123159329734856) (lf 139104127525053) (lf 16913031292))) (node (node (lf 11208417415) (lf 1499191) (lf 14832787611) (lf 3260741)) (node (lf 3691192343) (lf 139101174472891) (lf 1612345298024710182) (lf 3277179)) (node (lf 19193348118) (lf 13490512009) (lf 134156727894194) (lf 123156980039726)) (node (lf 3288702989) (lf 6241853525) (lf 3350935) (lf 136354877866086))) (node (node (lf 11476770955) (lf 35737953558569) (lf 68725987057693) (lf 3359063)) (node (lf 963853893275631750) (lf 106115557105825) (lf 15638249672) (lf 126453501706256)) (node (lf 1008894837687255184) (lf 7315529805) (lf 16980582645) (lf 138550679928886)) (node (lf 1071953480082866318) (lf 119311441748167) (lf 3440927) (lf 1071953480082866318))) (node (node (lf 95667109314694) (lf 136901614297241) (lf 139103053717661) (lf 3309923)) (node (lf 1946378259) (lf 11953940565911115726914) (lf 130857051963562) (lf 133051108442136)) (node (lf 88859811084653856798556166) (lf 22415016006) (lf 1024115) (lf 126456722931776)) (node (lf 3288670225) (lf 66526426882121) (lf 3244331) (lf 3288670225)))) (node (node (node (lf 1543577607) (lf 133603213598867) (lf 136904298930377) (lf 3277117)) (node (lf 10134659219) (lf 102816283967642) (lf 13060808269526108487714) (lf 3277173)) (node (lf 103914654638235) (lf 1035937878814244998) (lf 7852679219) (lf 1597475)) (node (lf 10994466657705893576714) (lf 12470512450370236071954) (lf 139104060407996) (lf 133055269191766))) (node (node (lf 1122313) (lf 1396146674501828646) (lf 14966939803) (lf 3162443)) (node (lf 5838659603) (lf 12953559197) (lf 1071984270166999238) (lf 3416479)) (node (lf 19193348118) (lf 15638143177) (lf 2007157) (lf 136351119769646)) (node (lf 90673421238059478307651596) (lf 16443416787) (lf 3547567) (lf 138555109113976))) (node (node (lf 13624270987) (lf 66524279136297) (lf 16980386013) (lf 3539287)) (node (lf 1253401) (lf 106115489988768) (lf 16040960171) (lf 85772107743256)) (node (lf 417827) (lf 14027432139) (lf 66528306077753) (lf 117660227125306)) (node (lf 35737416622125) (lf 999917878962176198) (lf 3178789) (lf 35737416622125))) (node (node (lf 1225023082331250696) (lf 136902151184537) (lf 15101321431) (lf 3457383)) (node (lf 3959644171) (lf 1679561) (lf 13429788191944442740780) (lf 95667980976156)) (node (lf 127005338427527) (lf 663629) (lf 2072701) (lf 14362001475)) (node (lf 12886352046) (lf 66526963769417) (lf 3408175) (lf 12886352046))))) (node (node (node (node (lf 155659) (lf 63225878470707) (lf 136903762043093) (lf 3162419)) (node (lf 97316510998665) (lf 3959840811) (lf 193520556802128) (lf 3342697)) (node (lf 10537361547) (lf 5839069255) (lf 16040911023) (lf 117658213859356)) (node (lf 126456052375686) (lf 6510223437) (lf 8389369917) (lf 15435874371))) (node (node (lf 9597689991) (lf 1548473) (lf 8265118743802991411352) (lf 3473729)) (node (lf 12013756563) (lf 68723570860061) (lf 893029) (lf 3424633)) (node (lf 6936696433977169445004) (lf 7047028807) (lf 63228563054643) (lf 16912449571)) (node (lf 12550758539) (lf 14430134419) (lf 3162371) (lf 136354475212896))) (node (node (lf 110511187435657) (lf 100617327796375) (lf 120960373571738) (lf 3457359)) (node (lf 118207768879251) (lf 35738222010417) (lf 1908841) (lf 100065222246416)) (node (lf 123705863938193) (lf 1486229663507824650) (lf 139104933028083) (lf 13087719478)) (node (lf 166029477404710) (lf 1761367) (lf 3457297) (lf 166029477404710))) (node (node (lf 1155085) (lf 66524279021593) (lf 14832738461) (lf 3440993)) (node (lf 6789122479188201341064) (lf 680003) (lf 16040878251) (lf 105563317338136)) (node (lf 30239724216359) (lf 15906513101) (lf 1693419987324829752) (lf 136351925076026)) (node (lf 35737416622097) (lf 1777753) (lf 3326245) (lf 35737416622097)))) (node (node (node (lf 1204359) (lf 16308953267) (lf 123709622509721) (lf 3424567)) (node (lf 7674638256168252850316) (lf 103916399648923) (lf 123709890961569) (lf 3375473)) (node (lf 837755303000948874) (lf 6912794631) (lf 202317388120112) (lf 133051376877596)) (node (lf 7046832169) (lf 6510223377) (lf 14020088509751603462204) (lf 16643981379))) (node (node (lf 10134610055) (lf 2007229) (lf 14967087307) (lf 3178821)) (node (lf 10537345173) (lf 11658900734477227884572) (lf 1612345848116297798) (lf 3539321)) (node (lf 8117414155484147122316) (lf 14027399367) (lf 134706483585203) (lf 11677491246)) (node (lf 3020251149) (lf 1744981) (lf 3285391) (lf 16643981413))) (node (node (lf 5033385995) (lf 101167352037526) (lf 53332555767837) (lf 3277139)) (node (lf 118209782145171) (lf 175926222979120) (lf 108807751456828358694338600) (lf 117657408552976)) (node (lf 123708011454617) (lf 5436448843) (lf 16980549875) (lf 126456051843126)) (node (lf 97318524477583) (lf 1540279456911376406) (lf 3391773) (lf 97318524477583))) (node (node (lf 96216999387275) (lf 16711622839) (lf 139103322218701) (lf 3539297)) (node (lf 7969822190145161576584) (lf 1728707) (lf 130857723248810) (lf 123155503644696)) (node (lf 56628540203047) (lf 5436432455) (lf 136905573990584) (lf 117660629778496)) (node (lf 4362477613) (lf 53332287348809) (lf 3326247) (lf 4362477613)))) (node (node (node (lf 1597587) (lf 102816619585683) (lf 136904298930389) (lf 3211577)) (node (lf 1812127763) (lf 103366643826842) (lf 1013431976714698912) (lf 3506545)) (node (lf 51131384569883) (lf 127007083520135) (lf 1990771) (lf 12214255651)) (node (lf 1400875) (lf 114912656949392) (lf 139104597410012) (lf 123159664394326))) (node (node (lf 13355901063) (lf 31339772796951) (lf 14832722075) (lf 3293509)) (node (lf 5838675991) (lf 12685107357) (lf 131407277777123) (lf 3309947)) (node (lf 19193348118) (lf 14564335817) (lf 134156727763122) (lf 11677769774)) (node (lf 7315267629) (lf 7852499029) (lf 3449251) (lf 138553901154406))) (node (node (lf 13624254603) (lf 35737953558553) (lf 12839492372788570325020) (lf 3424599)) (node (lf 963870386017198226) (lf 106115288670369) (lf 16644907208) (lf 133050571571216)) (node (lf 1008911880453062800) (lf 5436448781) (lf 16712114389) (lf 105565599039546)) (node (lf 1071953480082833550) (lf 122610110881943) (lf 3473695) (lf 1071953480082833550))) (node (node (lf 1187857) (lf 12953526425) (lf 139103053652125) (lf 3342691)) (node (lf 1946378251) (lf 1646787) (lf 1941613) (lf 136349643374616)) (node (lf 88859811120682653817520134) (lf 22414966854) (lf 1024059) (lf 133053792796736)) (node (lf 4362477585) (lf 66526426882073) (lf 3309867) (lf 4362477585)))) (node (node (node (lf 4764803079) (lf 1515699) (lf 123709622395033) (lf 3350935)) (node (lf 10403094675) (lf 1548349) (lf 16309346531) (lf 3309941)) (node (lf 121506840682651) (lf 1035945575395639430) (lf 64329148424243) (lf 14362001443)) (node (lf 10994520700901422022666) (lf 14430150867) (lf 1139544861982818492) (lf 136353804124246))) (node (node (lf 9740205152083657170950) (lf 1396146674501828630) (lf 14161633435) (lf 3244363)) (node (lf 3691175943) (lf 16980123837) (lf 1071984270166999206) (lf 3383707)) (node (lf 88521223381137) (lf 15638012041) (lf 68727597867123) (lf 138550143057966)) (node (lf 1433647) (lf 14832836821) (lf 3383707) (lf 1433647))) (node (node (lf 11476885643) (lf 66524279136281) (lf 15101304989) (lf 3211609)) (node (lf 31337759301641) (lf 106115221553312) (lf 15906660555) (lf 10200834072)) (node (lf 811043) (lf 14832738507) (lf 66527500640313) (lf 123157785346106)) (node (lf 26941189365777) (lf 8191327264458147414166) (lf 3195173) (lf 26941189365777))) (node (node (lf 79724190736521) (lf 1531963) (lf 1827031) (lf 3506535)) (node (lf 10404224881745549475850) (lf 1745097) (lf 16980484301) (lf 100066027552796)) (node (lf 127005875298439) (lf 6510223433) (lf 8389566557) (lf 14362894422)) (node (lf 11879694480) (lf 53332287234073) (lf 3440943) (lf 11879694480))))) (node (node (node (node (lf 286739) (lf 11289920815357025861650) (lf 119311441764505) (lf 3277107)) (node (lf 114910844559501) (lf 3959840795) (lf 193520556769360) (lf 3244397)) (node (lf 12550643867) (lf 6912811079) (lf 7315529777) (lf 123155772080156)) (node (lf 3288670247) (lf 53331750395921) (lf 68727329366109) (lf 15436636262))) (node (node (lf 10134560903) (lf 1515669) (lf 9150562459341049888920) (lf 3506497)) (node (lf 14161240211) (lf 35738221912093) (lf 958565) (lf 3449251)) (node (lf 8117288054694580748428) (lf 7047094345) (lf 13651113095330339110962) (lf 100067235512366)) (node (lf 102266259726474) (lf 133605092909203) (lf 3187075) (lf 138553498501216))) (node (node (lf 1812045835) (lf 828762948696850582) (lf 122059885199514) (lf 3490127)) (node (lf 100615582834823) (lf 1441187618913452080) (lf 8121032807) (lf 102264245534736)) (node (lf 123708011454621) (lf 1679563) (lf 136905641320661) (lf 117659958689846)) (node (lf 166029410254886) (lf 48934106488855) (lf 3490065) (lf 166029410254886))) (node (node (lf 86321394720907) (lf 11511308765289750265880) (lf 16980353181) (lf 3473761)) (node (lf 7969714099905612644488) (lf 811075) (lf 16040681643) (lf 10201096216)) (node (lf 56628003282983) (lf 15906611405) (lf 136905641238713) (lf 138550948364346)) (node (lf 4362477615) (lf 53332287348821) (lf 3162407) (lf 4362477615)))) (node (node (node (lf 1597575) (lf 12550824083) (lf 136903762043081) (lf 3473719)) (node (lf 7674638256168252850312) (lf 103916399583387) (lf 123709890896033) (lf 3441009)) (node (lf 1286173) (lf 98531217821732469624815622) (lf 1657384043480219696) (lf 136349911810076)) (node (lf 3825541129) (lf 123709085556881) (lf 139104664527069) (lf 16644595832))) (node (node (lf 11208351879) (lf 2007189) (lf 14967087259) (lf 3195205)) (node (lf 954848893111279762) (lf 12953559227) (lf 1612345848116297766) (lf 3187075)) (node (lf 8117414157133615890572) (lf 14564270279) (lf 133605898215603) (lf 13087653934)) (node (lf 7315234859) (lf 5973385299) (lf 3293443) (lf 16912449637))) (node (node (lf 5033517067) (lf 100617260679318) (lf 68725987057741) (lf 3293523)) (node (lf 118209782145159) (lf 106115557171377) (lf 136904835915977) (lf 123154966773776)) (node (lf 123708011454609) (lf 6241755211) (lf 16443662549) (lf 133053121708086)) (node (lf 96218744414351) (lf 1540278906820018198) (lf 3359007) (lf 96218744414351))) (node (node (lf 96216999387271) (lf 106115288719513) (lf 123709890863261) (lf 3162467)) (node (lf 7969822190145161560200) (lf 1859779) (lf 130857723052202) (lf 10201374744)) (node (lf 56628540137479) (lf 183623811153990) (lf 136904768684216) (lf 123158187999296)) (node (lf 35737416572945) (lf 66526963769431) (lf 3162411) (lf 35737416572945)))) (node (node (node (lf 106662426919046) (lf 133603213631667) (lf 123709622493337) (lf 3359035)) (node (lf 5570224147) (lf 103366643761306) (lf 1013431976446263456) (lf 3539313)) (node (lf 51131384569869) (lf 127008023044231) (lf 7852679267) (lf 12482723875)) (node (lf 32438747504683) (lf 1728595) (lf 139104597409980) (lf 14362124374))) (node (node (lf 13356032135) (lf 31339772698647) (lf 14967005387) (lf 3342661)) (node (lf 47832447000599) (lf 16980091067) (lf 128108608643239) (lf 3342715)) (node (lf 2342938) (lf 15638077641) (lf 1099011914909499570) (lf 126455514972206)) (node (lf 4094009357) (lf 14564368595) (lf 3482023) (lf 136355683172466))) (node (node (lf 10403045515) (lf 66524816023607) (lf 15101305045) (lf 3473751)) (node (lf 963870386017198214) (lf 106115490054320) (lf 16040960227) (lf 136349106503696)) (node (lf 319523) (lf 7315628109) (lf 16980549845) (lf 12482797626)) (node (lf 1071952929991475342) (lf 122609976631495) (lf 3490079) (lf 1071952929991475342))) (node (node (lf 1225005488064790536) (lf 16711688377) (lf 9298167940976408625308) (lf 3359079)) (node (lf 3959660571) (lf 1679555) (lf 8389501005) (lf 138548666662936)) (node (lf 100617059360903) (lf 1712209) (lf 942139) (lf 136352327729216)) (node (lf 106114751783057) (lf 66526963769429) (lf 3375405) (lf 106114751783057)))) (node (node (node (lf 2617434119) (lf 1548467) (lf 136904298930329) (lf 3375425)) (node (lf 10403111059) (lf 35738222026797) (lf 133056343859394) (lf 3342709)) (node (lf 86322065875085) (lf 1646665) (lf 7718330451) (lf 15435874339)) (node (lf 102816082649227) (lf 133605092925651) (lf 1139544861982818492) (lf 138552827412566))) (node (node (lf 84122371432583) (lf 1396146674501730326) (lf 122060556353738) (lf 3342667)) (node (lf 5838659591) (lf 139101174472861) (lf 8781695141208057757862) (lf 83572547584016)) (node (lf 106113677893785) (lf 8560262142083443769480) (lf 68727597867093) (lf 102266795671606)) (node (lf 1360113478899417126) (lf 16443449557) (lf 3178761) (lf 1360113478899417126))) (node (node (lf 13624369291) (lf 35737953443865) (lf 16980353237) (lf 3244381)) (node (lf 48929945346057) (lf 1597507) (lf 15906660523) (lf 95667712540696)) (node (lf 368681) (lf 15906480331) (lf 1693419988130267224) (lf 12483076154)) (node (lf 3288719405) (lf 999917878962176150) (lf 3227941) (lf 3288719405))) (node (node (lf 97316511015053) (lf 4094124083) (lf 1843297) (lf 3539303)) (node (lf 102814874558611) (lf 1745101) (lf 16913375436) (lf 102265050841116)) (node (lf 100067236438150) (lf 794705) (lf 8389566525) (lf 15033172035)) (node (lf 12886352016) (lf 66526963769369) (lf 3457327) (lf 12886352016))))) (node (node (node (node (lf 9518817198302440800262) (lf 12550856883) (lf 123709622509769) (lf 3309875)) (node (lf 97317584773257) (lf 3959775259) (lf 1585320401323098192) (lf 3342701)) (node (lf 12550627475) (lf 6912925767) (lf 7047094321) (lf 10469810204)) (node (lf 3825541159) (lf 6510223433) (lf 68727329235005) (lf 16241279043))) (node (node (lf 11208302727) (lf 2007225) (lf 9150593986187708924056) (lf 3522881)) (node (lf 14161436819) (lf 68723839311917) (lf 1892455) (lf 3473785)) (node (lf 8117414157133615939732) (lf 5973286921) (lf 134706483716307) (lf 102266258800686)) (node (lf 3288703019) (lf 16309182611) (lf 3195139) (lf 15435874405))) (node (node (lf 2885787659) (lf 101167352135846) (lf 1810525) (lf 3539279)) (node (lf 118207768879239) (lf 175926223011896) (lf 7047274537) (lf 105562780467216)) (node (lf 106113677861009) (lf 1663115) (lf 16712114419) (lf 123157516910646)) (node (lf 97318524510375) (lf 1540279456911474758) (lf 3522833) (lf 97318524510375))) (node (node (lf 112710479126669) (lf 12953526455) (lf 139103322218709) (lf 3490145)) (node (lf 7969822190145161576596) (lf 1630403) (lf 15235375275) (lf 13087473688)) (node (lf 56628540153895) (lf 14832738445) (lf 136905574121688) (lf 12885450816)) (node (lf 3288719377) (lf 66526426882133) (lf 3211559) (lf 3288719377)))) (node (node (node (lf 1204363) (lf 16308986035) (lf 119311441666201) (lf 3506487)) (node (lf 7674638256168252833928) (lf 102816351084699) (lf 1013431976714764496) (lf 3457393)) (node (lf 33537051025421) (lf 127008023060679) (lf 202317387923504) (lf 138548935098396)) (node (lf 7046897705) (lf 123709085524113) (lf 139104664527037) (lf 16912449603))) (node (node (lf 13355835527) (lf 1098981675520901268) (lf 14832787659) (lf 3227973)) (node (lf 1237015) (lf 106115557187741) (lf 1612345848116068390) (lf 3219847)) (node (lf 19193348118) (lf 15638012103) (lf 134156727894226) (lf 117659421818926)) (node (lf 4094042157) (lf 7852433491) (lf 3326211) (lf 133056342933606))) (node (node (lf 10403029131) (lf 1515577) (lf 53332555702301) (lf 3342675)) (node (lf 819738705199775878) (lf 106115557171361) (lf 16644907238) (lf 9664503824)) (node (lf 864779649611399312) (lf 7315497035) (lf 139104933028053) (lf 136351656640566)) (node (lf 1071953480082866342) (lf 122610110882003) (lf 3408159) (lf 1071953480082866342))) (node (node (lf 79174434898054) (lf 136902151184567) (lf 139103322218653) (lf 3260771)) (node (lf 1269787) (lf 696397) (lf 129757540335786) (lf 126454038577176)) (node (lf 88858040197222780681601030) (lf 22415016010) (lf 1121530463204868280) (lf 12885729344)) (node (lf 4362477609) (lf 53332287348761) (lf 3195179) (lf 4362477609)))) (node (node (node (lf 1105927) (lf 133602945163411) (lf 136903762026649) (lf 3391803)) (node (lf 5570453523) (lf 846779546229620890) (lf 1859683) (lf 3359091)) (node (lf 10478164998020038606860) (lf 963880284776317062) (lf 7852679251) (lf 12885426211)) (node (lf 32438747488267) (lf 63227757748243) (lf 139104597278908) (lf 126458199326806))) (node (node (lf 7305658333200028598407) (lf 30239992635415) (lf 14967005339) (lf 3162439)) (node (lf 3691175955) (lf 139100906021021) (lf 131407143526567) (lf 3391869)) (node (lf 2342934) (lf 14027399305) (lf 133605831098546) (lf 133052584837166)) (node (lf 7315365933) (lf 14832804051) (lf 3514795) (lf 138554706460786))) (node (node (lf 11476787339) (lf 31339772715033) (lf 15101305037) (lf 3490135)) (node (lf 963870385950048390) (lf 106115490054304) (lf 16040960203) (lf 138548129792016)) (node (lf 352291) (lf 6241755149) (lf 2039929) (lf 13087752250)) (node (lf 1450033) (lf 122609976533143) (lf 3522847) (lf 1450033))) (node (node (lf 1225023082331250700) (lf 16711622809) (lf 1843423) (lf 3424615)) (node (lf 3959644179) (lf 1745091) (lf 8389500973) (lf 10469269532)) (node (lf 127005875364007) (lf 6510223437) (lf 207816020082746) (lf 138551351017536)) (node (lf 105564995960976) (lf 53332287332377) (lf 3359023) (lf 105564995960976)))) (node (node (node (lf 4764917767) (lf 1466517) (lf 136903761928345) (lf 3408193)) (node (lf 12013723795) (lf 35738222026781) (lf 827491) (lf 3252619)) (node (lf 121506840682645) (lf 5436416071) (lf 7718330419) (lf 16241279011)) (node (lf 12550791339) (lf 16309199059) (lf 1958111) (lf 126458870415456))) (node (node (lf 110510650499207) (lf 1396146124410372118) (lf 122060556353690) (lf 3359055)) (node (lf 5838921751) (lf 16980091037) (lf 1071984270166769830) (lf 85771570872336)) (node (lf 123705863938201) (lf 1663051) (lf 13724918087124272316500) (lf 105565330604086)) (node (lf 1360113478899417126) (lf 16443482325) (lf 3211529) (lf 1360113478899417126))) (node (node (lf 13624500363) (lf 66524816023593) (lf 14832803997) (lf 3318163)) (node (lf 88520954929301) (lf 581699) (lf 15906463915) (lf 100065759117336)) (node (lf 1315106069726691362) (lf 13758980237) (lf 1693419988130267192) (lf 126456320278586)) (node (lf 35737416622121) (lf 999917878962077846) (lf 3260709) (lf 35737416622121))) (node (node (lf 97317584773263) (lf 4094124075) (lf 1585320401323098192) (lf 3211625)) (node (lf 10537361555) (lf 116561924391106) (lf 1958119) (lf 105563585773596)) (node (lf 126456052433063) (lf 6510223377) (lf 8389501021) (lf 15033983072)) (node (lf 1466419) (lf 103972048106303450790821912) (lf 3506479) (lf 1466419))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cc23ddc3a107b1 0x13e23dec6cd03ce 0x7cc39447bf8946 0x79436347c183ce) (w 0xdb23e0c7c10d82 0xccc17f47c386fa 0x1f1e3e085108f8b 0x18743e4c6bb0ce9)) (q (w 0x17323e6c4b10f97 0x1f4630e87cf8d76 0x1a942fd47d38266 0x1e7c26287a28fab) (w 0x1f661fe86ee8faf 0x189a3edc6bb0c39 0x1f7616586278b72 0x1f663d887d90f3d))) (q (q (w 0x175416585b70c49 0x1f8607782928fbf 0x18843f1c6a50d45 0x1a323f3c55f0fcb) (w 0x1fae35187e98d4a 0xbfa3f6c49b0971 0x1aec2fb47ef881e 0x1a8c35286628fe3)) (q (w 0x15843fac4850fe7 0x1fe6262855c8fef 0x4dc3fdc7cf0cc1 0x1ffe35d86a08ffb) (w 0x1a8e2d986a30ac1 0x1a82400c6bb0cc1 0x1fe425588038f92 0x1aec30a4805898a)))) (q (q (q (w 0x201e2da86788c2b 0x18223edc7db0bed 0xd643e248098ffe 0x203635d868a9017) (w 0x1212407c7f30ac1 0x16e42eb48118cc2 0x1a12409c1350baf 0xbc427c862f0d3e)) (q (w 0x171633485c489f3 0xa52342c19f03a9 0x70407788158326 0x16ec2e685f7026a) (w 0x3140ba824a8b77 0x205e3f8868a8bef 0x174a40cc1e50595 0x13a240dc5fd0d22))) (q (q (w 0xf7a40ec2e905da 0x13143e3481f818e 0x12142ad85108f8f 0x1874330868b0596) (w 0x208e10c80149043 0x8e2301c6ad0c05 0xccc1ef482584aa 0x203433a48278656)) (q (w 0x158c3f5850a9053 0x20b640d81349057 0x9fc140882f838a 0x1f8614d87e09063) (w 0x1db2419c0b1026d 0x1dda41ac13d027e 0x202a41bc76d08b2 0x10fc2488493076a))))) (q (q (q (q (w 0x14ca41cc4770882 0x1f4409b483b8a86 0x5241fc2c9107b 0x19a433348418ef6) (w 0x120c422c6251087 0x21263488642908f 0x17fc322c6690c89 0x16ce2d9860a9097)) (q (w 0x52426c7fb0905 0x185a427c0ff0206 0x1d5c42746178d72 0x211c1644851820a) (w 0x214e3c88014908f 0x5242ac7690029 0x1d5c00a48578efe 0x11ac23382fe90b3))) (q (q (w 0x101620287ee88d7 0x17f23f7c177039d 0x188c0e185fd8b6a 0x44009810a90b7) (w 0xba4175843c90bb 0x218635d860890bf 0x1872431c7e50ac1 0x219e11e886590c2)) (q (w 0x8f4434c5b70c1d 0x202c21e486b8baa 0x21b623b84590926 0x1744437c6a50ca5) (w 0x1942439c3cb10e3 0x21de35088758d76 0x20342e648798796 0x21ee2d985d08b9b)))) (q (q (q (w 0x21f628885b90d29 0x21a62ea8869047d 0x5243fc09d01ad 0x16e430048818e86) (w 0x220e43786408b73 0x1e6a442c3710796 0x221e3b5874504aa 0xbfa444c1770499)) (q (w 0xfb43a7488b88c2 0x1982446c7470e8a 0x1ae435b488f90ea 0x16de2db85d48d6f) (w 0x1d1c3b682550f45 0x184c35785da8bab 0xab43ac461382be 0x4c643981309123))) (q (q (w 0x177c10285ab0c09 0x181631582f08b57 0x16c60af85b10bc5 0x7522f1c2f10c6a) (w 0x150c2b5489380aa 0x225e23c85a0912b 0x15aa44cc1090529 0xac4149489b8a8e)) (q (w 0xa4c02d8290913b 0x22863f88660913f 0x215a451c8450591 0xf72452c731033a) (w 0xbac1f048a78746 0x67c27648a985ce 0x22b62a185309157 0xb22457c49b09d5)))))) (q (q (q (q (q (w 0x1aec31f48b190b6 0xdc445ac6611167 0x4be43d812e916f 0x174a45cc5430acd) (w 0x22f61b888bb9092 0x182a45fc8070ca9 0x8ac2b5460b8faa 0x9b40a582d7083a)) (q (w 0x22f645e81368fab 0x4da460c21d048d 0x231639788c390e6 0x2302463c6a50c81) (w 0x140c25f48c182ee 0x5dc0ea48c982ee 0xa8414f870e9197 0x1d7c14f8708919b))) (q (q (w 0x1c2c14f8760919f 0x1be4154873a91a3 0xb9c17684c091a7 0x235e26284ae91ab) (w 0x99246cc7df026d 0x224c14a42658c26 0x52309c59f033a 0x22a400a48938e5a)) (q (w 0x2216442876a91b7 0x4da46ec19d03a1 0x1c2246fc1c31036 0x922470c75f01ea) (w 0x1a3a471c0c10426 0xfb439c48e58b6a 0xd8c27e48e78e5e 0x23ae0f182ca91d3)))) (q (q (q (w 0x1a5a476c3950889 0x7fc14846978d76 0x121a478c19311df 0x88c14944878fe6) (w 0x187416348f38436 0x23de30581c491eb 0x176447cc6ad0b45 0x157a47dc15f000e)) (q (w 0xff42b048fd8986 0x240630e82c891ff 0x240e0e087db0591 0x168e2d285a3000d) (w 0x169611e88090ac5 0x202612982550de5 0x1c94482c2550e51 0x205614d8814920f))) (q (q (w 0x23fa484c25b0ac1 0xff424388ff84b6 0x242e0b584b0890f 0x13c2486c5b50c19) (w 0x70a487c05b00ba 0x13142b14817902e 0x2036406863e9223 0x164a2dac5b50c45)) (q (w 0x16d434749138a72 0x14e414d85968b6b 0x222e22e888a8d1f 0xe8c2224915887a) (w 0x219411d4917820e 0x8ea48cc2c710cb 0x96c058812f825e 0x101406183da9237))))) (q (q (q (q (w 0x8842cb491d8026 0x24862798912923f 0x111c491c5390b2d 0x249e083843e924b) (w 0x24a62cc822b0b25 0xea2486c90d0cf1 0x13cc2cc492b8772 0x8e2497c29b125b)) (q (w 0xbac222493182d6 0x1ab4324493385d2 0x18e635686388c93 0x143a49ac2b10b2d) (w 0x21d4345493783ae 0x24ee12d87749273 0x19da49ec3a10889 0x115c17f493f8d4a))) (q (q (w 0xa8e15186fe9283 0x250e018803507c1 0x18fa4a2c3bb05fd 0x101c17f463f8ffe) (w 0x251e1ee87ff8802 0x93c12d824b0e7d 0x182e30581be9293 0x15b24a5c41905fd)) (q (w 0x25024a6c567044e 0xfcc2b0494f88aa 0x254e430868a92a3 0x2436257890d0479) (w 0x93c4aac4c30ad9 0x2566268856692af 0x11124adc1a103a9 0x17f40e0495d868e)))) (q (q (q (w 0x180643e860092bf 0x5243ec1810499 0x16cc11d49618dce 0xb6c11182d892c7) (w 0x1c47c862a92cb 0x87416b48f985e2 0x25a610088fa92cf 0x15a24b5c2150499)) (q (w 0x85414c496d8986 0x124c199849092df 0x25ce14d859892e3 0x12024bac32d062d) (w 0xe2c24248a39146 0x25e6334869292ef 0x11024bdc3a107b9 0x207a4bec461068a))) (q (q (w 0xfbc240481f880a 0x260622c859692ff 0x260e1f0832d07b9 0x14642d5c5ab02bd) (w 0x22be27f88ae930b 0x261e09988710791 0x4cc4c4c7fb0901 0x24f421e80ef088e)) (q (w 0x10fa4c5c3a108f6 0x42a4c6c44506b6 0x4ca4c7c0a30516 0x85429b49918166) (w 0x265610482489327 0x265e0a6838d0925 0x4da4ccc49b0a5d 0x15aa4cdc23b10f6))))))) (q (q (q (q (q (q (w 0xaa4163499d8446 0x218e43182c6933f 0x123c24881430725 0x12124d0c2fd05f6) (w 0x26961e589a3911e 0xbfa4d3c13d05ad 0x252a4d4c41b082a 0x8ac148494b8826)) (q (w 0x1fec24249ab8442 0xdfc4d6c1350ff7 0x26c607a8132935f 0x13141fe87f50ac5) (w 0x2cc1f788728feb 0x1f0416549b39322 0x26de27d84e8936b 0x14c24bcc9790ccd))) (q (q (w 0xdf428749b9842a 0x26f61be84829377 0x26fe2b883a10e6d 0x14ba4e0c34709e1) (w 0x271624d89c38a9a 0x271e24288b506d9 0x8ea4e4c29b0529 0x86c2b549cb90f6)) (q (w 0x273e4388136939b 0x1fec09949d18792 0x274e4e685328ff7 0x14224eac5450806) (w 0x2fc09849d786fa 0x276e23b873093b3 0x25ba4eec06500c1 0xdec24249df8346)))) (q (q (q (w 0x278e2b9873a93c3 0x1c9a4f2c12b0df1 0x3bc4d949e78ae6 0x1cbc18387310886) (w 0x252c20b83bb0dba 0x15144ea8533139a 0x275639a82fd0e5a 0x14ca4d3c2af134d)) (q (w 0xbc24f4c2150a9a 0x27ae1bb86358c6a 0x14ca4f6c54913c5 0x1c9c4f689ef8416) (w 0x4ca4f4c72513d2 0x111c24049ed81de 0x27c44f6844293e3 0x1aec35286610ba2))) (q (q (w 0x2fc1e586510ca6 0x1cbc18388e713d2 0x1cd44ea847b13b6 0x275426d89c293ab) (w 0x275601a84ba9387 0x13c24e1c9c51385 0x200c2b149c5892e 0x200e39a84c50956)) (q (w 0x8ec24088010c11 0x14bc26a85a08c13 0x142441484aa9003 0x195a414c4c506fa) (w 0x5241c946578cd2 0x27c6247849113d3 0xb6a4f9c1490929 0xc641ec49f584e6))))) (q (q (q (q (w 0x27e626b85a093ef 0x27ee3358627133d 0xf72308c6290c21 0x15aa4fec3d90066) (w 0xefc40049ff84e2 0x270c4fc89c3087a 0xf2c34886549003 0x14244bc847e9387)) (q (w 0x280e0a582d69403 0x27da502c28f0349 0xcc12549f793fa 0x10244ac4a07806a) (w 0x282e204848e9413 0x91c12480310301 0x270e4e18678941b 0x14dc278805b1409))) (q (q (w 0x283e08286f8940b 0x284607780bf0ff5 0x2844392821513cd 0x1cc4294895907c6) (w 0x151c29945298e5e 0x20a439c85291423 0xc1c1be8a05092e 0x11ec23b872f0e62)) (q (w 0x13cc21e84430b3e 0x13ec39d836506ba 0x1cb440082ff0e6a 0x14bc11085368a53) (w 0x14a4502c49b1003 0x284e1dc89588a53 0xc1c2848939078d 0x1ce447384c506fa)))) (q (q (q (w 0x285618383c69273 0x268e1be89a3078d 0xf8c50bc54712b1 0xe5418389a31433) (w 0xe8439787350a52 0x4ca50dc7310a52 0x286c49c4a1d817e 0x13cc39883a10e5e)) (q (w 0x24e639a8529072a 0xbfc1b28363091d 0x264250dc39d0812 0x174450fc44101de) (w 0xf1c36e86530d4a 0xd8c24783e3083a 0x135c397839506ca 0xbfc4a58a129443))) (q (q (w 0x1cbc1838a209427 0x24e450d8a130b42 0x286e39a872d0a52 0x14324dfc9bf0e75) (w 0x1f0432983810fd2 0x52c0a483c70d82 0x26fc3978425060e 0x13cc249848f07c6)) (q (w 0x1ce42628529072a 0xd8c1b284fb05fa 0x28860a486dc8fd3 0xbc433686ad0c55) (w 0x286c3f489388c57 0xe7c17f47e98e6a 0x14a439687e91273 0xbfc27d89be8fd3)))))) (q (q (q (q (q (w 0xe76294872d073a 0x268c1f18a1711cd 0x1cd42948395060e 0x12aa1cec39d0e5e) (w 0xe744ed49bf898a 0x21bc1e4439d8fd2 0xcc12647e98cc6 0x82c29849db8982)) (q (w 0x26742cb4a178a8e 0xbfc1da83b71437 0x11fa511c4fb0a86 0x13fc2d04a2586fa) (w 0xbc2514c39d144f 0x8744f2462f8c5e 0x151c2288531043e 0xc0425c84c31402))) (q (q (w 0x126c1ca84f31346 0x288c39d839d09fe 0x27961be872d0a52 0xfbc44d82770db9) (w 0x1cc41b489e507c6 0x10a423b872f05fe 0x28a421b83a1073e 0xc5a4f2c5290e5a)) (q (w 0x288e25c84bb006a 0x1422515c4d30971 0x1a2c511837d0986 0x239c1e386510d76) (w 0x1cb451483d50e5e 0xc04294839509e6 0x126c27f89e51456 0x134c4ea43d5873a)))) (q (q (q (w 0x13c4220805b002a 0x11dc17f835d06ca 0xf54398839f074e 0x14a439689e51456) (w 0xe761ce84ff0936 0x164a1eac8d3058d 0x2bc4c545298a86 0x27dc1f1831907c2)) (q (w 0x267c39449d58e5a 0x2c44b5872493cb 0x250c393898b015e 0x27dc1f189d50ae6) (w 0x27dc20886dd0e5a 0x10f4445873b0e5a 0x250e39682ff068a 0x250c398840913ed))) (q (q (w 0x27b24a1c47b0e5a 0x111c1be80bf109a 0xbfc4c68345087a 0x262e392872f0e5a) (w 0x27561a284570879 0xbfc4c58a298e62 0x14a24c5c9430e5a 0x28be39d8a2d9116)) (q (w 0x1b7413880c50491 0x41c10a80151366 0x1cbc2b987270212 0x1cb417f898d01de) (w 0x1cd44a1872f060e 0x151c4f7498b9316 0xbfc4c58a2893df 0xe743968a2f0e5a))))) (q (q (q (q (w 0xf2c447847e9317 0x110a50cca191453 0x28642238451141e 0xdf405f85730e4e) (w 0x2842507c735060e 0x283c39289e7042a 0xbfc23b83450e62 0x262c4a1872f0e5a)) (q (w 0x250e396839d145e 0xf641f080c9084d 0x18ce31982f09317 0x1784255865f060a) (w 0x624297815f092e 0x158c28885390a7a 0x1aa433d86930ff2 0x11fc27b86670cd2))) (q (q (w 0x199e1be84c51402 0x111c334c3450879 0x1cc44fb83e30cce 0x1cd439987110e56) (w 0x1ce439682ff0692 0x98436e46a99286 0xbfc4ea86a893cf 0x239c33346a98e5a)) (q (w 0x10f422384570e62 0x1c4439586a9068a 0xbfc1a487350e66 0x1aa64a187390e5a) (w 0x198423f84470b25 0x201433a85390d76 0xdf439a84c50956 0x1fe42238912941f)))) (q (q (q (w 0x244e33086a108fe 0x2452508c261058d 0xbfc354873b068a 0x6cc27c46a98e5a) (w 0x14441fc83f51433 0x1cac34589130a12 0x244e39d84c50e66 0x11fc517c7f30ab9)) (q (w 0x16642ca84470a72 0x244c2c2847e9463 0x201433a86bb0cc2 0xc1c1be84ab1052) (w 0x1cc427488e7092e 0x11ec3978477068a 0x1ce426286a90b3e 0xd2439a839d1286))) (q (q (w 0x1b72354c72d05fe 0xf8c1fe83dd0186 0x250e10e85949227 0xdbc519c8b50905) (w 0x1a442e98134946b 0x28de1b886438c86 0xc1c51cc8b70909 0x10f251ec3ed1477)) (q (w 0x13844ac8a3f8776 0x290e08484449483 0x15142978a410b41 0x2cc4d24a418d52) (w 0x105c523c6dd148b 0xc1c4ac837d07c6 0x2fc11d4a498e6a 0x1cbc52487309497)))))))) (q (q (q (q (q (q (q (w 0x1514520847b08ee 0x18fc3fc4a418d52 0x1cbc47383070f86 0x1cb421e833f13ee) (w 0x14e439a8a410e72 0x18fe35483bf077a 0x1572524c72d13ed 0x13141f980b310f2)) (q (w 0x1cbc4f886dd060e 0xbf431f87311492 0x14e439a8a410e72 0xefe35483bf077a) (w 0x10f231fc4f51401 0xeec297887989c2 0x27c61df86a90b42 0x115439888e71449))) (q (q (w 0x1aec330843d088e 0x131418384ab0cea 0x1cb427089f70e5e 0x290439c86a90e6a) (w 0x27c41df852f092e 0x27ec24043bf8b42 0x27ee4df873493e3 0x1314333837d0c7d)) (q (w 0x20a42c288048c7f 0x19da2c2c3070c7e 0x27ec3e1863f918e 0x152423385928ccf) (w 0x1614507873a88cf 0x125c39987110e56 0x239c39a83070a5e 0x1cbc39c84770e62)))) (q (q (q (w 0x15341ce8a41077e 0xefe1df847b0d52 0x164a2a6c2af0525 0xc1c3e1458588d6) (w 0x1aa623b85a08cef 0x1aa2402c34505fd 0x27c00a482989fe 0xefe50283be918f)) (q (w 0x1cb44a08a0f873e 0x29060a587c6944b 0x124436e8375071a 0xf1c1f183f3091e) (w 0x1aec348868b0caa 0xc1c4fd86750cf2 0xbfc51283a10e5e 0x167c39a8395141e))) (q (q (w 0x19d639683bf092e 0x1a942e88457143d 0x1b7418383c70ca6 0x284c1f1841d0e5e) (w 0x19d439c89591412 0xe54396852709c2 0x19d62cf8735077e 0xb2a33cc877078d)) (q (w 0x278c393495984a6 0x1cb4295828f0b0a 0x924018824693c7 0x123c1ba8a369413) (w 0x3bc22b8735060e 0x10744c886dc941f 0x1a842e887f90e72 0x194432986bb0d4a))))) (q (q (q (q (w 0x14e450783e3078e 0x110407789e30a62 0xc1c1a2845709de 0xe841cf872f05fe) (w 0xefc1ca839d0e5a 0x194633a859f0e6a 0x1272329c26f0ad5 0xb9c18d449d85da)) (q (w 0xc5e17383168637 0xc621d4c2eb0751 0xba4405431985ce 0x1a9623d893c8ceb) (w 0x24aa35dc2c10f81 0xb9c4ba480b85d6 0x24f623c8a0a9257 0x15020ccc1570331))) (q (q (w 0xb7c1864541894a 0xd0e1708342861b 0x132a0cdc1570335 0x129429f44cb8942) (w 0x8160ac82048a7f 0xe620b7c15502dd 0x5540b9439985c6 0x5c60aa817082e7)) (q (w 0x230224cc15b0931 0x9844a448c1859a 0x25d623489a09293 0x1a4c2c4a51309) (w 0x16bc00345ad8b5a 0x169e2d380068b5f 0x57a003c5a9000d 0x176c0af45a98bb2)))) (q (q (q (w 0x176e2ee815e8bb3 0x57a2eec5df02bd 0x17d40dc415f8bc2 0x177e31682f08373) (w 0x15da178c63105e1 0x1acc2bb45e18d62 0x15de35a85768beb 0x170a2e5c6b90b95)) (q (w 0x18a42e345c38d22 0x18a6356866c8b8f 0x1792316c6ad0c6d 0x1ab42f645e58d5a) (w 0x17be35785ee8bdb 0x17622d3c6af0b4d 0x1abc2ef45d98d5e 0x1e34f80068bbf))) (q (q (w 0x18ba2edc69f0bb5 0x1a24337462f8d3e 0x177634485dc8c63 0x1932178c68905e1) (w 0x197c2d646378cbe 0x18ce32f86328b5b 0x17aa2e0c61b0b81 0x186c2d745eb8c36)) (q (w 0x127c17284988b5f 0x127e17680148933 0x5230dc7190029 0x1e0400a464d85ba) (w 0x19b63c280148cbf 0x52337c7890029 0x1e3400a46898e02 0x1a7e36480148d23)))))) (q (q (q (q (q (w 0x12aa356c1591309 0x24e41df46af917e 0xf9c31946b18e5a 0x19e43fc46b387e2) (w 0x289c32886a88cf3 0xb0c2af465188ee 0x1ae614f82c68d6b 0x21f2364c2610595)) (q (w 0xf22380c00b0142 0xdca38cc56110ee 0x2fc4cd47819106 0x22fe321837290ef) (w 0x4dc05e80b90b5d 0x261615385b09273 0x26863e088d30591 0x92a4f1c8e50a1d))) (q (q (w 0x16bc3394a0b82f6 0xe340a18492941f 0x1f942b14a1388da 0x4da512c2cb143f) (w 0x58425f4a498bae 0x293e1c0850e949b 0xe04321c64306dd 0x294e0bd889294a3)) (q (w 0xf2252ac2b10b31 0xe5421f4a57872a 0x261a52cc3c901de 0xc541f04a5b8166) (w 0x297e180836c94bb 0x1c621eac62707a9 0x115417f4719816a 0x1f441634a618e5a)))) (q (q (q (w 0x24de27989368fa3 0x165a531c4f309d1 0x297c1ec4a658772 0x299e05783de94bf) (w 0x52534c4f30a11 0x96c38c4a6b805a 0x1a0631986808e33 0x29b61f980b313a1)) (q (w 0x29be163868f0ac1 0x196443a86270d42 0xfcc4f486dc94e3 0x27f404e889293d3) (w 0x10fc02e8a7387ba 0xbfc1cd8a75887a 0x29de53084770e5a 0x296c2e885170d45))) (q (q (w 0x29c41ea46a39322 0x10fc1ca83c90cb2 0x2cc13086a301de 0x5340a487290dba) (w 0x1cb417f839312ea 0x1cbc4f486510e6e 0x11dc248848f14ee 0x15821eac73914c2)) (q (w 0x1b7228dc23b0a36 0x1cda4f4c14b14da 0x15d43934a5b8ae2 0x1cec4c082b114ef) (w 0x9843514a798ae2 0x29e43944a7b81de 0xf8c23b843f14f6 0x29ee2b8873a94f3))))) (q (q (q (q (w 0xef43978a790db9 0xf5420083b5082a 0x1ce4530872d05fe 0xb521eac6510e6e) (w 0x31c4494a7983f6 0x13d42f1491d923a 0x75c28844f789ee 0x1566127855905b6)) (q (w 0x158a53ec1fb05b5 0x157434586a10ab2 0x11dc24845598d42 0x2a06111859694ff) (w 0x267a541c54f1435 0x2a0c53d4a85849e 0xbfc53083d50826 0xf5632887370e5a))) (q (q (w 0x10f2530c0ef0881 0x287253dc395067e 0x29c3804a8381de 0x1f0436486dc8e03) (w 0x50c0a2813f0e52 0x2a1e0ff82928d93 0x2a26238847305fd 0x1fb2545c2210525)) (q (w 0x126c27447ed89fe 0x1572547c4ff151b 0x152c2984a918a82 0xf2c04a83989527) (w 0xc741784095878e 0x2541ca864b077e 0x1cdc3958733078e 0xe9c1898892952b)))) (q (q (q (w 0xaec16b4a978fda 0x18bc32e84529533 0xd142028a7288a7 0x1cb421e843f068e) (w 0x11ec2d0465d88f6 0x29760668a5c9537 0x142428883551431 0x1cac3998a19898a)) (q (w 0xe8453a4a9d8e72 0x16c43414a7588f6 0x2a7e1a286b08d07 0x2a8616388450901) (w 0xc3c3f6833907b1 0x24741ed4aa3877e 0x1974187888a923b 0x197623d872d07b2))) (q (q (w 0x25ea552c1030d49 0x204c3354aa78192 0x10fc07789ac9553 0x238c5294aab888e) (w 0x2576084895c94a7 0x12fa556c5750e4e 0x157412784c314a6 0x29344124aaf8ac2)) (q (w 0x15842b185190986 0x1102483c725120e 0x241a526c109068e 0x1fe2483c72909fe) (w 0x21d43f183c70a2e 0x27ea558c6610cc6 0x19e432a8515100e 0x11fc5558395078e))))))) (q (q (q (q (q (q (w 0x1cd4183837d1562 0x239c3978739144e 0x2a2c2ca46798e6e 0x2ace15a85969557) (w 0x1c9c2b8873b0a72 0xd1c2214ab58aea 0x2ad45574ab78212 0xa5255cc5750e4e)) (q (w 0x27b42cc844309be 0x1c9448380bf0562 0x2adc2b8873b1572 0xdc255cc5750e4e) (w 0x22cc3f18ab90602 0x198433185d70c22 0xdf422384850cd6 0x93c529824a9577))) (q (q (w 0x2fc28b87250ac2 0xc0451483c7015e 0x15d43938ab71572 0x21d433586110bae) (w 0x11fc33187e30cc2 0x130c26e84b894a7 0x13cc2c88509052a 0x2af615a85949573)) (q (w 0x15c439d8aaf0a72 0x2afe2ba87270346 0x2afc48382b11555 0x1cec39c8ab909da) (w 0x1cdc2ba87270ae2 0x92410f80e8920f 0x145c3928561049e 0x28a41e380af017e)))) (q (q (q (w 0x241c180832d0662 0x294c445842b085a 0x184443a88e50fc6 0x19ac33086650cc6) (w 0x1ce43968abb08fe 0x15c439d88e70e5e 0xdf433c859f0e6e 0x241e3fe84848663)) (q (w 0x1492514c37d0166 0x13c414c849703fe 0x1c9455a8aaf0346 0xf241e380bf0602) (w 0x198c43a86970fc6 0x10d421b84850cc2 0x1b7419883950852 0x1cbc39c837d1452))) (q (q (w 0x1cdc2ba872711ce 0x1212198c6790b3e 0x1496183837d1562 0x1cbc39c83310e6a) (w 0xf22198c73711ce 0x10cc14946798a2e 0xe7417c84fc8d2f 0x1fb2529c4ff151a)) (q (w 0xf1c28483010986 0x1984332887511ca 0x10d454684f3090a 0x13fc5138a05072a) (w 0xcc4473872f06fa 0x28142178a528663 0x130419784ba9557 0x2a3421585a0955f))))) (q (q (q (q (w 0x126c27f852f0b1a 0x2ac61588294951b 0xdf4127880f08fd 0x14cc25b8539048e) (w 0x203e2d082151326 0x4d23f4c7e90901 0x110c2eb8ab581de 0x271c242833f0cd6)) (q (w 0xcc439a830706fa 0xdc255cc72f11ce 0x22dc23f4abb9166 0x2b061838abf86fa) (w 0x11d411581050525 0x85417c82fb0a66 0x1cec2b98727077e 0x2b1614f88a29587))) (q (q (w 0x2b02563c2bb0b29 0x1cd44738ab9088e 0x14c255cc72f0662 0x11442404ac18456) (w 0x2b2e1be83709593 0x1cd418383951345 0x1cbc19888e71572 0xc0405783e08663)) (q (w 0x3bc19f89c70ff6 0x239e23d843f087a 0x271e34988430909 0x24a42798ab98a12) (w 0x1ce439a84c506fa 0x15c439d847b144e 0x120a566c3310e6e 0x22cc332868b153a)))) (q (q (q (w 0xf6c180836d1092 0xcfc39a8893018e 0x10fc21e865d020e 0x1cec23d8a4d06fa) (w 0x2a7618a83de8cbb 0xa64567c21d0529 0x2b4e18883de95a3 0x1cec39684fb05fe)) (q (w 0x293444983e30ae2 0x1cdc23d85750e4e 0xe6c44980c71252 0xff436e865d0746) (w 0x2b341f183f907ea 0x15d439d8727149a 0x11ec39c87370ae2 0xdf43fd465d8662))) (q (q (w 0xf8c1be88e6959b 0xcc432e83a114ea 0x1efc1778a908cbb 0x6242d886870d3a) (w 0x1f8c28885630366 0x2804332866311ca 0x4ca177c4c508fe 0x2bc07a884d909a)) (q (w 0xdf417783e307ba 0x2a3423287350df2 0x15cc39b873b0742 0x11ec38887330aea) (w 0x24140b748e7888e 0x16a451885e50562 0x6cc27981890616 0x14242b189fb095a)))))) (q (q (q (q (q (w 0x1fe426285150a22 0x1c443998a270e6a 0x1f8c1be85710e76 0x199433187c911ca) (w 0xdf4185c47f0cc2 0xcfc51987c2920b 0xc444498107088a 0xff436e891d0602)) (q (w 0x11ec556890507c6 0x111c185490586fa 0x224a185c37d0e6e 0x13cc27781a3103e) (w 0x1cd424e84c50a12 0x1994472872d144e 0x13ba48ec4470906 0x12740d184c514d2))) (q (q (w 0xc4418788930e6a 0x120c33288e5123a 0x10bc18583fd0dba 0x11841be89050746) (w 0x1cdc2b8873b1116 0x1c9c223847b0e5a 0x1ce4198865d11ce 0x1c9412d823a8617)) (q (w 0x1fd2482c1ff042a 0xf6420786dd04b6 0x1a9419f86670602 0x200423a8497020a) (w 0x2a8c17c82fb0e6a 0x1ce45618725077e 0xdf41d0847b08fa 0x1cd440787248ccf)))) (q (q (q (w 0x14cc29c87f9090e 0x198c30887e3120a 0x2bc23f86dd0cd6 0xf641f083e3081e) (w 0xbba243c37d088e 0x1cd41be87110e66 0x1c461a386a485df 0xbbc48988930212)) (q (w 0x222c2438311061e 0x144c1d086670af2 0x111c47387270616 0x1ce4396847b0cba) (w 0x83c29842ef8662 0x2941d4430b8a96 0xd144ea83318882 0x121e23b82fd08ae))) (q (q (w 0x1ca232ec395078d 0x234c50846679342 0x1ca43338a21101f 0x239e3f6873491a7) (w 0xe3c19a832b0f8e 0x234a482c65106ea 0x189c40746c98d92 0x106c2b186dd0d56)) (q (w 0x16d43e3480f87c6 0x16d61ba838f0cce 0x125420d89e7101d 0x2aac39a84c50b6a) (w 0x11dc39c897108b6 0x28122dac7290ca2 0x21d432e48d3952e 0x414350843f0cbb))))) (q (q (q (q (w 0x1b74130880f0ac6 0x203e23b83e30836 0x125c350865d1001 0x1cd426288030ac6) (w 0x13f4274465d8e72 0x15c42da87369007 0x16d617787310e76 0x9cc16b822901d9)) (q (w 0xfcc55d85589227 0xdd419b89130dba 0x1cc423b8739092a 0xab416b433785de) (w 0xf8c32e824f0ab3 0x1cd418384c5066e 0x1ce42da89711556 0x11dc2b987270e5e))) (q (q (w 0x1cec2b887370ca2 0x123a19bc2ef0e62 0x1ce446989050672 0x1f1a2dac65108ee) (w 0x203c2478375071e 0x16d439a8307098a 0x15c439b86510e5e 0x1b2431188e50e52)) (q (w 0x11dc5268739066e 0x15cc39382ef0e62 0x13d428445b58e76 0x14f43fc465d86f2) (w 0x19c432e86b3152a 0xc1c26289fb0932 0x23942da8aab0e6a 0x188c43a87c90fc6)))) (q (q (q (w 0x1ccc364861d0c42 0x1cdc39787390e56 0xbbc398873b0ae2 0x281439a45b5866e) (w 0x27a445e8395060e 0x1b7436080b30702 0xcdc2da814b029a 0x1ce439785710e6e)) (q (w 0xcde39d82ef0e62 0x29ca2daca5b0e75 0xc3c4fd46718212 0x20041ec84970602) (w 0x1102359c7390742 0x24fc35946c9867e 0xf7405781370ba2 0x16d432884070742))) (q (q (w 0xbbc398833708f2 0x16d61b18928866f 0x11644b8849307aa 0x1ace1778731066e) (w 0xcdc407c4fb1251 0xf56177873107aa 0x26041108ab50525 0x189c2eb82c90536)) (q (w 0x1ca43e0850f0d2a 0x234e19b82ef0e62 0x260421e84df1355 0x24164f482b1072a) (w 0xe3c2ba872711a6 0x1ce439b848f06ea 0xcdc49484f30d66 0x244e1ea82ef0e62))))))))) (q (q (q (q (q (q (q (q (w 0x29c40598a590d45 0x1b7419b872904c2 0xbbc39883d50836 0x1cdc39c891307c6) (w 0x24a42ba8727120a 0x1cdc1778731066e 0x1a8e39786b30e72 0x234e39b88d314ed)) (q (w 0xac44c0822714f1 0x13cc46985750e4e 0xe3c1ba87371252 0xcdc3518407091e) (w 0x1164177873107aa 0x11dc1778731066e 0x91a1eac2ef0e62 0x11dc35946a3842a))) (q (q (w 0xb1a359c2ef0e62 0x1a2c520468f8d1e 0xdc405988b30dba 0x1fb439a8307117a) (w 0xcd41ba86b30e72 0xf54328838f0656 0x11dc24782ef0e62 0x1cba359c2ef0e62)) (q (w 0x1ace1ea86b314ea 0xf8c05983071189 0x106c36e84070e5e 0x1cc41ea86510d66) (w 0xcb419c88e705de 0x1cc41ea86510d66 0x1cc419b845905de 0x114424142ef85de)))) (q (q (q (w 0x118c22f82fe866f 0x13a41b284fc87ab 0x231631c86048d67 0xdf4469c30706e1) (w 0x1a0634084ca920b 0x12ec25c803502f9 0x93410d824a9227 0x26862c88294923b)) (q (w 0xe5e1cb80b90799 0x100e206840305fd 0x288a4f3c05b0349 0xbfa4f4c4b9065a) (w 0xb6a4fdc41f082e 0xd843e24a0184f2 0x10bc52f43618776 0xcc421e47c5867e))) (q (q (w 0x288623d8a268663 0x28c62cc84fb05fd 0x4da519c2790ad9 0x166206ec07901ba) (w 0x9ac2b44a41857a 0xd144db4a598aa2 0x296e2a88ab2936f 0x296c44584cd1299)) (q (w 0x13ba52fc2ef0e5a 0x25f427d8599051a 0x296c1774a73868a 0x2a362ba872714ef) (w 0x2a4639b85710e76 0x1cd254ac5510acd 0x19844598a5f11a6 0x297e223837d0906))))) (q (q (q (q (w 0xf7c54bc0af026d 0x1cbc23d8a95065e 0x120c33585d714be 0x2a44223888b06fa) (w 0x15d439387310e5a 0xbbc39b85710e76 0x26dc2cf8a7294bf 0x2a4627f849c94e7)) (q (w 0x2a8e5398a958b42 0x58411f8a590e49 0x148439a84ff097e 0x184443a83c9060e) (w 0x19ac33080b3148a 0x103423f86dd0e5e 0xdf4196841f0672 0xf8c53b84471116))) (q (q (w 0x15d439d872714be 0xbbc39687310ae2 0xcd44a6447f8e6e 0x1cec22c8a8c94bf) (w 0x11fe23f87370ae2 0x15aa53bc2130499 0x81c1494a8d84d6 0x1ca2556c2b31557)) (q (w 0xf441df49b5936a 0x126c27f832d13d2 0xf621e8c72d0fda 0x2a32396c3bf065e) (w 0x11ec3964a8d8a8e 0x2a7c529472d8742 0xe9c29b4a53899a 0x2b0e4bc8482953f)))) (q (q (q (w 0x10f256ac0b10265 0x14a256bc36506ba 0x3145054ad988c2 0x11ec56b84029417) (w 0x8541494ad78742 0xe8420683be95b7 0x268a56ec47f05de 0xd145478735060e)) (q (w 0xefc1ce86b1072a 0x11fc1f187310672 0x291a1cecadd0e5e 0xefe1f183bf083e) (w 0xf1c32a884906e1 0x1cc41be83bf072a 0xf4439a830707c6 0x1cbc23f82ef073a))) (q (q (w 0x83c299439d95ba 0x111c54043bf8a8e 0x100c56b8ad887a3 0xc0418388e68d63) (w 0x1974315849891cf 0x22cc49f868b0956 0xfac1f283710c82 0x294c39a8307157e)) (q (w 0x144c395873306fa 0x1cb439784c30e76 0x197613b856a8c57 0xc1c2848abb0d15) (w 0xdf431587350afe 0x130c396872f14a6 0x151c2b3462b8e76 0xe74398862b0e67)))))) (q (q (q (q (q (w 0x1652315c2ef08fe 0x2b0c28449a38446 0xdf4111859509e6 0x159c261856b0e62) (w 0x18ac23f839d0a86 0x150c2b583d105de 0xbbc23f839d0c56 0x125c10d8530873b)) (q (w 0x267c30e87c90956 0x15ac12782750e52 0xe7423f86510832 0x85450643d185de) (w 0x1cec2a383d08c57 0x1cb439783070986 0x116c37c84cd0e6a 0x106419a8477091e))) (q (q (w 0xe74177847f0ca2 0x1cb63e7813687a3 0x19c435247358166 0x267c30e88b30f8a) (w 0x116c37c82750e52 0x194420c83a114ea 0x2aea338c477049e 0x1c9c338872f11ce)) (q (w 0x194420c856d0ae6 0xf4439d82ef073a 0x9d44f2467188fe 0x93c247845b0df2) (w 0x9d4333472788ee 0x12440a289b48ccf 0x1c9c1c7866708b6 0x15b412786710c3a)))) (q (q (q (w 0x11fc328841907a2 0xe7439d847705de 0xe8454b83dc8ccf 0x19c439a872e8ce3) (w 0x1ca44cf861d0f9e 0x5240a686f90dba 0x125424786c108b6 0x11dc33383750702)) (q (w 0x10641e8856d049e 0xbbc1ce847f0ca2 0x18a42d443d18e76 0x116424746298932) (w 0x10642a18567066a 0xe74177847f0ca2 0x11dc1ce42ef87a2 0x3cc49c42ef85de))) (q (q (w 0x25e4287439d826a 0x11fe40782fe87a3 0x16c2328c7f30901 0x4da333c1eb03de) (w 0x9bc16b4671817e 0x18cc34d853e8d83 0x1c9e13982d68df3 0xf7239ac10913bd)) (q (w 0x14ba39dc3a50196 0x86414c47c5873e 0x14d4145843e8433 0x1fce2a4839f0b2e) (w 0x1212473c3ed0909 0x25e42884939945e 0x27961c58977136b 0xcc229dc53b10c5))))) (q (q (q (q (w 0x28be4a5840908ae 0x15aa23fc46b08fd 0x2c44cd4a478aa2 0x29d62a5859694a7) (w 0xea255dc54b0b29 0x8ac16b4abf814e 0x75c16a4ac38ad6 0x2b664da848495af)) (q (w 0x14c256ec8e51375 0xdf42884adf8936 0x1a2571c8e515c3 0x126c515435f86be) (w 0xc4050801495cb 0x2ba60d1829495cf 0x27c2575c40b07bd 0x114445149f188a2))) (q (q (w 0x9843a74aed8552 0x2bc6335848295df 0x13c2579c19f0531 0xdfc2414af58936) (w 0x2be62b9873c95ef 0x2a861fe82611541 0x16a257dc7db0381 0xbfa57ec1d903be)) (q (w 0x57a57fc46d08d2 0xa62580c1d903be 0xdfc3614b03843a 0x2c1e0828294960b) (w 0x2c261de83b50a5d 0x2c22585c19f0529 0x8742cb4b0d8936 0x25061dd8940961f)))) (q (q (q (w 0x2c4622080a50879 0xa42461c0b31185 0x22d41b74b13841e 0x2c5e15c8726962b) (w 0x289258cc2b905ad 0xbfa512c1e5098a 0x2c344f48b1b8672 0x2a7a58ec49b09fe)) (q (w 0x2c7e3a188811046 0x2c8610785470a61 0x2c8e14a80a30521 0x1502592c6610901) (w 0x181c34d82050ae6 0x1d6c10a87a08c0f 0x1baa34dc5730ae2 0x2c9e12985d50822))) (q (q (w 0x70a594c88b087d 0x13444a64b2b82c2 0x2cbe2dc8b2a965b 0x10fa300c6010385) (w 0xb2a598c2ff0776 0xcb418c486790ce 0xe8c18cc3e107ba 0x2cd61d085369667)) (q (w 0x23ea59bc3a11001 0x26345984b398352 0x2cee0bb824a9663 0x1302433c25310cd) (w 0x2c9c3a3417d82fa 0x2cf61568294964f 0x13c259fc16b0385 0x11943814b41834a))))))) (q (q (q (q (q (q (w 0x2d160c0891c9687 0x25625a3c1e70d89 0x1f6c0df495983ca 0xce419783de8fb7) (w 0x187443082389693 0x28fe2708a3e9697 0xd14220836509dd 0xf741878b30969b)) (q (w 0x1102187c8a907c2 0x290e52183a9076e 0x23ee0ca819711f5 0x1e7a598c3b70751) (w 0x29945944b4f82d6 0x299649982fb08ba 0x15a25a8c2a70bc5 0x250a58dc21b1636))) (q (q (w 0x86c2b4494389f6 0x250c1758b1a96a7 0x2c242a185310a5e 0x250e2a18531139a) (w 0x2c6e275835d09e1 0x14425aac381146d 0xce42684b578702 0x2ae61be8ab896b3)) (q (w 0x1b325a7cb4f0e8d 0x2c542424b5b8702 0x79446c4b1586fa 0x2d7e18388c296bb) (w 0x11025b0c0bf0791 0x2d8e23b834508ae 0x2d4e2988b5916a5 0x1e92498c93105dd)))) (q (q (q (w 0x2d9e3ad8b658ae6 0x13cc10784c31572 0x10d423b8a8f13d2 0x250c51384ff079e) (w 0xf8c298852f05d6 0x2c446c43cf96a6 0x14c41e789cc93d3 0x27361d0852e879f)) (q (w 0xdca5a9c37d06dd 0x13f42754b69860e 0x14742554b1b9636 0xc1c43a87c9078e) (w 0x256e280895a8a3b 0x1dca5b5c5ad0be5 0x29aa5b6c6d303ea 0x29ae0e881cf00aa))) (q (q (w 0x14c25b7c2951646 0x19442b04b71844e 0xc5e55783168ca3 0x1daa5b9c49b0981) (w 0x12ea5bac771060e 0x88c1484b778936 0x2dee18084c096f3 0x2de245ac8b50909)) (q (w 0xdf42424b798436 0x2dfe1d2831896fb 0x16525c0c4ff097d 0xc1c3a54b838a86) (w 0x2e1e0cf8b78970b 0xb5a342c5010d09 0x13c25c4c2ad16f2 0x14cc3b94b8b833e))))) (q (q (q (q (w 0xab45c382d6971b 0xf744fe80ce971f 0xb165a582c49723 0xe361c6838f05fd) (w 0x2d2e015803103a5 0x92c12388c70b3e 0x2e565ac856a9727 0x40c2204b978ad2)) (q (w 0x16c1494b99868e 0x2e6e110822b1356 0x7945cec4c50a15 0xf1c441836c973f) (w 0x2c1e15b8b069107 0x143a5d0c2b105a9 0x189c47282c9125e 0x24be242866b0cca))) (q (q (w 0xdc4193801b0075 0x6e1bf8079090a 0x42a575c47915d5 0x154455e4ba380ba) (w 0x2e964458596957b 0x10fa3eec1d70fb9 0xce42694ba7820a 0xce419687ec9753)) (q (w 0xc3e23d830e9757 0x1c62425c84b0385 0x126c4a1471987e6 0x2ebe2238598975b) (w 0x1b825d8c26f048d 0x1b7a5d9c76307e6 0x15b25dac74f07e6 0xfcc3754bb784de)))) (q (q (q (w 0xfbc3d14bb987da 0x1ba25ddcbb90de6 0x12ba5dec79307fa 0x23945ab4bbf860e) (w 0x2eec5de879a9783 0x236e46d88409777 0x27da465c5031195 0x1e825e1c3d9065e)) (q (w 0x73a5e2c6f107de 0x14042d0405780ae 0x15e02b81d2978f 0x13c0e9c36900d1) (w 0x13e093812d0b32 0x4b61ec832f0ad9 0x2eea5e4c20d0525 0x231a5e5c3e30ada))) (q (q (w 0x2f361498295033a 0x1a025e7c5030b41 0x1a0625082df0606 0x2f4613c82af05ad) (w 0x16625e9c19f1355 0x154c17f4bd589f6 0x2f5e22d88388aa7 0x3b25ecc7ff0929)) (q (w 0xa7c4234bdb8156 0x27ec13b8bda908f 0x2506203894097bb 0xd7a573c2eb15cd) (w 0x11ec3dd405380a6 0x1eee28088aa86bf 0x2ef2455c13d162d 0x4f45e84b179772)))))) (q (q (q (q (q (w 0x181e28c86069773 0x4b2593c2c1164d 0x3440f412d881a 0x129625286f8903f) (w 0x1a0237cc3ef1489 0x128c27b4681860e 0x117622e87f289ef 0x3523f9c413145d)) (q (w 0x2752069c0d30016 0x118453940d588ee 0x28be27f8ae493ab 0x1fca522c4611545) (w 0xdfc1b847f388ee 0x2c0854a73860e 0x840b7410b8012 0x5be15d82d48043))) (q (q (w 0xdfc36b4aa384ce 0x2ef61bf86be95cb 0x194a5e8c26705a9 0x15cc3ce4bdf9296) (w 0x2f8e18387b297c3 0x12ee25d8aaf09a5 0x1ee25f2c3011191 0x6925f3c7b3098a)) (q (w 0x2fa627584e900be 0x14c2341c6830995 0x8ac2b44beb896e 0x1ebc26287b497db) (w 0xc5e18b84c097df 0x11025f8c09d019d 0x2741494bf388ee 0x2fde064824897eb)))) (q (q (q (w 0x16625b8c21516e1 0xe2427b4bf988b2 0x2fee0c982908713 0x18625fec3810da5) (w 0x2ed43a246198bba 0x3006262855e97ff 0x300e0cf850116dd 0x16ba602c3a113f9)) (q (w 0x1102603c0f301e2 0x81c14c4c09820a 0x303603681d49817 0x2a462768a9109dd) (w 0x922607c2150521 0x304610a86a30062 0xc4609c2070491 0x22a41968944982b))) (q (q (w 0x15aa4a2c3dd07c2 0x2df260bc54f0776 0x5d40ea4c199086 0x307628084f09837) (w 0x91a60fc0cb0491 0x41c5354c2182ee 0x309618384b09847 0x96c1f980b50b49)) (q (w 0x309e15a82928b4b 0x17e02d805f0d49 0xd5c0da818d0bc5 0x1e416482cb0906) (w 0x170c30e866100ee 0x174c3e783eb07ca 0x30a61bf8135135e 0x63419383e50bc5))))) (q (q (q (q (w 0x12142418357036a 0x1dc03c82c90596 0x1f3c2e1861d0cc2 0xba45a043278ba6) (w 0x8241234c2b8022 0x30be2a18568985b 0x19bc618c57510b1 0x30d615882909867)) (q (w 0x1eba61bc2b10b29 0x30ee3af8c398aea 0x30f605f80b10dd1 0x1d62486c16b1219) (w 0x1d1261fc6e10166 0x310661e86df0166 0x310e0b580b10ddd 0x1ec2622c16b11bd))) (q (q (w 0x10fa623c74f02d6 0x11ec1d0898d128a 0xcbc19c835e9893 0xcac199835e865f) (w 0x312e3fe89bc8667 0x3136006885110b9 0x2b52627c0bf0479 0x14542564c5181ea)) (q (w 0x12c419f89c48a2b 0x4d2629c30716d2 0x315e30e8c558f9e 0xb1a62cc1e50591) (w 0x80411f4c5b84a6 0xda427e42018126 0x1e942a587a098bb 0x317e3ad85730aea)))) (q (q (q (w 0x8ac5cd8bf50029 0x89c12382490062 0x1dfc62f8c618442 0x31962b887a098c7) (w 0x15442a38c678f4a 0x31ae3088c4e98d3 0x7040c9829118bd 0x2fc09b85d30bfa)) (q (w 0x1cc4110847b0f26 0xb540eb8c630e8e 0x1cc262fc22b044e 0x175462f876d16ba) (w 0x1cc66348c5f18c6 0x1e4a62fc1e311b1 0x1cc4634c47b017e 0x165a398cc630e8e))) (q (q (w 0x1e743818c6388ca 0x22e0fc808a98db 0x7e617682eb1001 0x13bc4ea850113cd) (w 0x85429949e789d2 0x31c61de842498df 0x188a639c4490c65 0x67c5834ae395c6)) (q (w 0x15d414e862898eb 0xe0c50c84828c53 0x31de1fa83f90c6a 0x31e622684490c69) (w 0x31ca4f0c3f913c1 0x5dc25d4c73889a 0x12e41958a2298f7 0x31f612c85b09447)))))))) (q (q (q (q (q (q (q (w 0x188a07ec0fd1081 0x15fc2414c7f95ba 0x210c31188e50a1e 0x68c44c4c818c4a) (w 0x26fc01084ac9133 0xd5427c4021898a 0x320e0d081d089f3 0x210c3458c770909)) (q (w 0x1794010867b0f92 0x7940f586670b52 0x1ac46e4c7783de 0x3216228870291bb) (w 0x168a643c3a70a65 0x3d43814c8981f2 0x1244234838c9917 0x284c4d48469892a))) (q (q (w 0x323e0f98b56991b 0x8fa648c5730eb1 0x51441c4c9382c2 0x3d43818c9588b6) (w 0x15aa64bc77b01de 0x316a64cc54704ea 0x1ba4620825310ca 0x2ec2d148658e8a)) (q (w 0x327615f879c9937 0x2eba64fc54b18c5 0x210c287848309e6 0x2ebe311862511ca) (w 0x32443ce8c9d193d 0x23f629c88fc993f 0x1e5a650c9a90921 0x142456fc4c515be)))) (q (q (q (w 0xb1c31188e506fa 0x14263b5879b110e 0x328627d84771941 0xb22651c3f50c69) (w 0x126c2684ca598ae 0x9dc617856b0672 0x164c2798509115a 0x1c0c14f8c910f3a)) (q (w 0x1e72284c76b0eb2 0x211a456cc910a96 0x2aa42414ca786fa 0x111c07a837d1953) (w 0x1c0c3c988ad0a12 0x32ae64f85098eb2 0x52436581f31949 0x1c0c14f80f51956))) (q (q (w 0x32ae3ac876b193e 0x3282656c4290a65 0x1e742c98ca18ef6 0x1e7445684591922) (w 0x32ac64f85091922 0x157c490850a8a13 0xa1409948ad898a 0x187443289218f9e)) (q (w 0x1ba41298c41058e 0x9f44b148658e8a 0xa044b1c1330ba2 0x1d141298865193f) (w 0x1dac28486e91882 0xd8c4d445098eb2 0x32ae15f8a7490cb 0x1d64657c5750f31))))) (q (q (q (q (w 0x1d642848cae9963 0x1e7464e8a749967 0x32d607a8134993b 0x324464e4cb78e06) (w 0x315c1634c9d9962 0x32e607a876b110e 0x32bc65c8543161d 0x32cc3ce8c9d0e06)) (q (w 0x247a64ec7591922 0x1e746598c9d0536 0x14243cc4c9d9922 0x1d143ac81ff0406) (w 0x32ce23b843e8a13 0x66405b80bb16d5 0x45c0d580471362 0x1f3c30a85cb0512))) (q (q (w 0x11e07a861d0c3e 0x15ac0ccc46113f5 0x221c657877b0a86 0x11c3b582c7049e) (w 0x1c6c3bc84650e06 0x11e22381bb0e8a 0x1dac023829f1685 0x1c0c14f8918808f)) (q (w 0x1ba4620825308ca 0x1d642848c9d008e 0x1dac648879d0e8a 0x124c20a838c808f) (w 0x150c2cb45098922 0x165c2a58cae8c2b 0x119465b4c9d8576 0x32de241866b0bae)))) (q (q (q (w 0x1fd2501c2731405 0xdd45344cb986fa 0xf8c29c848f0b26 0x175c6288b4294d3) (w 0x1ba45dd84810cd6 0x2d0e3c984470e8a 0x11a65dc2bb0f39 0x1d64648879d193a)) (q (w 0x1c0c2eb8cb4993b 0x2d0c24188ab0cd6 0x1b2c3c9838b088e 0xb5265ec47703ea) (w 0x32f45a182bb04e6 0x1e740238bc7193a 0x2f1c23b87591922 0x11c6488cba9687))) (q (q (w 0x1b2c1c58cb69977 0x32de3c9844703ea 0x225461783391115 0x32fe1be884c997b) (w 0x3104232870301ea 0x32dc65d82d504f2 0x11c5a187590f26 0x32443ce8c9d088e)) (q (w 0x3274648879d08b2 0x2d0e11a8136808f 0x324612c81630471 0x4e264ec16b0389) (w 0x322211bc1c5046e 0x2dc64d4c8981ee 0x32de2fe81c49937 0x25a265dc4990959)))))) (q (q (q (q (q (w 0x6540cb816902c6 0x330613a82d692d3 0x124c24a846d1295 0x2f865f0875888db) (w 0x218441282831939 0x5ac163861d0fe2 0x1d143b5879b110e 0x11c417872e9987)) (q (w 0x5ac417c2850506 0x1d64023872f0e8a 0x27ec27d8a2c998b 0x22543748cc7883e) (w 0x794162824f04a6 0x330c2ba8799198a 0x1d143ac877b02d6 0x1dac5f080470e5e))) (q (q (w 0x20944178758858b 0xb1c30e88610e8a 0x20be3b588870f36 0x2abc17f85490f89) (w 0x26dc41787c582c2 0x15d43cc84ff0936 0x1e5c5f087590ef6 0x2eb43cc482f858a)) (q (w 0xb143cb882f0aea 0x2092162cbe10eb2 0x20be0b58b9f12a6 0x2abc0b0860b1049) (w 0x20bc3cb84ff0936 0x13cc27d82ff03ca 0x11942cb85990a92 0x15d413e827f0f32)))) (q (q (q (w 0x1cbc3a2877b0f36 0x1c0c14d8be1008e 0x1dac3ac82c5053e 0x31b42a187988c17) (w 0xa6c14f860b0aea 0x15e43ac876b058a 0x7c50742c597c2 0x7e25684af0932)) (q (w 0xfd431886990a81 0x12b42af85630932 0x157e3f1893f0a83 0x218440386a10a81) (w 0x17ec64e45418c1a 0x5ac3cd85790abe 0x17fc2db81388abf 0xa140b581c50c17))) (q (q (w 0x1314141855f0466 0x1cbc5f087930aea 0x1d143cd8759008e 0x15062a082388467) (w 0x1d140b587930af2 0x15d426280470e5e 0x8cc5f0879b0eb2 0x80407c801e8abf)) (q (w 0x16cc49f8289047e 0x32742fc85fb0c2e 0x7e0b5871b0ef2 0x19f43088c9b047d) (w 0x16a43398499095a 0x7c0cb819518fa 0x1314119855f04b2 0x1c6c3ca877902d6))))) (q (q (q (q (w 0x1e6c023872f0e8a 0x2a4a00fc7590aea 0x2f843cb849b03fe 0x8063ac85750f32) (w 0x175c09c8c9b0b51 0xcfc0f08b530c8e 0x64c0cb828715ea 0x1de40e181c503ba)) (q (w 0x13fc3c9871b0f2a 0x6e20cbc5750f32 0x166409484f300c6 0xaf4232813d03ba) (w 0x3d464487030b52 0x1e543bc828901de 0x310405b88fb0e36 0x16cc648823f0176))) (q (q (w 0x17e42fd87f10c2e 0x1e543bc8201032e 0x2f8439787450e36 0x7c3cb82c50f36) (w 0x26dc3e280470eb2 0x7c3cb84ff0936 0x1d643bd85750f32 0x1a2c4eb401f97c2)) (q (w 0x12b451687c909e6 0x225461784c30672 0x125c3cb816b04ea 0x15d43cc8943175a) (w 0x1d143ac877b003e 0x1e4c5f080470e5e 0x6540df401f858a 0x131465d4063835e)))) (q (q (q (w 0x15242cb41298a26 0x65e44582ff032b 0x18c3f8868b0a15 0x712031c1af036e) (w 0x19cc094867d0b72 0x1314031854118fa 0x1d1438d879502d6 0x65a031c7990af2)) (q (w 0x26dc4188161155e 0x18c3cb84ff0936 0x2f84023872f0ef6 0x9fc13e829b0f26) (w 0x1d642ba8799003e 0x9d465e861480c7 0x15d43cc80630f36 0x1dec162801f0536))) (q (q (w 0x24a200fcbe10eb2 0x1164249849110ca 0x4a6513879680c7 0x31440cbc81b0381) (w 0x1b2c374870303ce 0x6e60a6814b028a 0x15842b1853915bd 0x175c11b42018f32)) (q (w 0xf8c10086ab0b72 0x7fc14181b90922 0x1164023872f0e8a 0x325c3cd857508ee) (w 0x1d645f0801f058a 0x52c48d86e88373 0x14e415d89808403 0x2f8400f82c50ac2))))))) (q (q (q (q (q (q (w 0x126c27f89b68467 0x24c462087971352 0x8cc35586110476 0x6e4100849107c6) (w 0x1e6402387450ef6 0x1e6c23b84590aea 0x2f8400f82c5192e 0x149c4f340478eb2)) (q (w 0x16144d4867510da 0x12444b8849308ce 0x1dec0a58ca11072 0x11dc22c85750f32) (w 0x1e6c12d80468373 0xb140dc86e90e8a 0x11e3ac8be1003e 0x14a444a84fb1295))) (q (q (w 0x1164162804704ea 0x2f8400f85750f32 0x1e62023c7590ef6 0x196c1ff41b98ae2) (w 0x2cac12542018bbe 0x20fc30e80af0fe2 0x82c50642338592 0x15c5a588c6846f)) (q (w 0x9660bb8b3b048e 0x268a144c221172d 0x152c65642c5844e 0x15c5c943ff8416) (w 0x149e135804688cf 0x21022a0c49b195d 0x179c010455f8182 0x97c14e85d90c52)))) (q (q (q (w 0x1a5431382cb0592 0xdf441085110f92 0x8c43ac871b0f2a 0x19ca010c4c5008e) (w 0xdf463b84990cce 0x1de43cb80210aea 0x8c43ac871b0f2a 0x31ea010c79b008e)) (q (w 0x1e4c3ac80210a82 0x1dac2bc80470e5e 0x2d64617402197c2 0xce4544429d912a) (w 0x150644a8c2f0c2a 0x17662938551172d 0x8742efc4cd1749 0x17646108a590aa2))) (q (q (w 0x149e023877b0a4e 0x2e522ecc3390ad5 0x25522f3ca590aa2 0x149c01045f987c6) (w 0x2a4a010cbe10e5e 0x185e24d85278416 0x1e4c14d8ae30591 0x1314010876b03ca)) (q (w 0x119465387028c53 0x196e3c98599088e 0xb24339c27f0381 0x1a5431385b90d33) (w 0x18a432d84f3173e 0x1e6c3cb875903ca 0x18a6010876b17c2 0x11a32dc161095d))))) (q (q (q (q (w 0x1d643148caf0c2e 0x13cc294462997c2 0x130c451850b088e 0x1a8644a8c2f07c6) (w 0x11c2ba879904d6 0xa6c164862311ca 0x18a40f287930eb2 0x1f165f080210ed6)) (q (w 0x15d447286a10f31 0x32ba350c2c90c46 0xa7c38188258a82 0x1d643bd826b0d42) (w 0x1f140f280470f26 0x843b58be10c52 0x133420f856c8043 0x189c34c462984e2))) (q (q (w 0x208428887f10d2a 0x13fc3cb879b098a 0xdf4280872f03ca 0x1d6413586a08d33) (w 0x93c41246a1808e 0xa7c5d787030596 0xdf434c86a10536 0x1dec280872f03ca)) (q (w 0x2f843b587930eb2 0x88c12340218042 0x13ec1c94699843a 0x16642498971191a) (w 0x1c0c374846f027e 0xb2c14d829f04c2 0x2a7a350c77b0592 0x79435047c5842e)))) (q (q (q (w 0x9ac4a588948d43 0x1ad45ce482589f6 0x1aa401046b5898a 0x20be4a584908d53) (w 0x20c60b080af0495 0x5243744865826e 0x1b2c1ba82610926 0x23945ab8511115a)) (q (w 0x188431184c50fc6 0x167c27f86a10f2e 0x1d64280872f0f36 0x2f8401084590d52) (w 0x52428446a18ed6 0x14040f2872e8a13 0x1a86354876b0d42 0x15d43cc88250a51))) (q (q (w 0x116402387590ef6 0x860108be10d42 0x1a863bb81e30381 0x1d44354c255058d) (w 0x95437d48258eee 0x218e2bd886290db 0x742408c37f1021 0xacc14a48ad833e)) (q (w 0x1f3c40848fb833e 0x23ea498c6711023 0x74c09548fb820a 0x9440f4815e83a7) (w 0xc9a0f4c2c70592 0x7a415385b103da 0x18742418c7918e6 0x7a633887cf0cc2)))))) (q (q (q (q (q (w 0x70247dc8fb02a5 0x189c2dc82c9102a 0x78c1bf84850cd6 0x205649881050e7e) (w 0x20fc1c2825116a1 0x78c05f81e911b2 0x1eac39087750f72 0xfac1f2888d0f16)) (q (w 0x23ec177881507da 0x304a1c2c1530786 0x254e09b88fb815e 0x92c0c981610379) (w 0xa6c07780af052a 0x175c1648135026e 0x254a0dec6270b72 0x5d423348119022))) (q (q (w 0x4046054955801a 0x15c43b949a3833a 0x268e4d18690941f 0x160c41f4a8992aa) (w 0xdfc2418371078a 0x78c0de86470cd6 0x2a261f68a8905de 0x7dc47185f71345)) (q (w 0xfb43ba87b91512 0x54c1c288e31022 0xb1c2c3848083ef 0x1f8c30e86610ac2) (w 0x19c42c3c5d10f9e 0x1b0c4d1c2551023 0xfb43638a898dae 0x2b7e2b886d2953f)))) (q (q (q (w 0x2ab2571c2b30525 0x2a7c0a98b2b820a 0x313a0fbc1f70daa 0x2a7c36a487b90f6) (w 0x4146054385870a 0x7dc1348384953f 0x120408982c683ef 0x16dc421861d143a)) (q (w 0x1d321c2c60f10c2 0x83c579460f8ae2 0x15c43a68ab51697 0x1144240866b0bae) (w 0x2d461f682550df6 0xaa45a5853b0e99 0xfb42c386710df6 0x161c4f886fb1506))) (q (q (w 0xb2a29dc3ed16a2 0x1f8c30e85630a0e 0x4cc3fd85d10f9e 0x18743e786709507) (w 0xa4c14d88251697 0x8ec0ff8a8301de 0x1c3c12a80bf070a 0x14ee1f6853b0ea2)) (q (w 0x19ac5a8c5d70ce1 0x1d3c5cac4811727 0x2bca5d2c7b908a2 0x1b40358691041a) (w 0xe0c25248ad915a 0x210c2c584830ae2 0x187c31284f70d6e 0x1c843c581d70592))))) (q (q (q (q (w 0x4ec29d88ac89ef 0xd4c2f1461f83ee 0x187c07781170362 0x187433082c90906) (w 0x19c42e787cf0b96 0x1eac3c5825109ee 0xaa4228874f0e42 0x2e941f283eb0f72)) (q (w 0x7dc09d853b0e1a 0x13de5a5899e8363 0x1ee4386874f0362 0x6c60fb813b0a76) (w 0x2dd42b88a050ee5 0x21d45b083cb072a 0x114405f84810cc2 0x1dd437f873f07da))) (q (q (w 0x16b22f1c3c30eee 0x4d405e80b901e6 0x57c30fc5d7026e 0x12040ef81d90cd6) (w 0x1bec2288aed115b 0xfb43a487130e82 0x1c2e480fa974b 0xfb44d18ba481f7)) (q (w 0x16b458088d88b93 0x313c07980f102d2 0x95405f83851506 0x1eb43a887230e1e) (w 0xe161f685c90f1e 0x14fa4d1c4511729 0x1a741a8858b0ae2 0x94458085b10c66)))) (q (w 0x120c4cf835183b2 0x1adc30e86610592 0xf9433885cf0f9e 0x114415489a307d6) (w 0x1c843dc870d0e9e 0xbbc1c2878b0f56 0x7dc09d85e30362 0x363))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14647012050793696149510),(13,7140235206648326674794322409488401),(15,1008923976758902870),(16,117660630597718),(35,117660227911766),(39,76472675504782428916056208),(41,13624279181),(43,1071953480082833547),(47,133605092581515),(49,9335065933272002592921),(69,62871226953399327377178764),(74,103375628089503363965288518),(105,117659959230615),(106,15101214925),(110,86448231532086434510086161),(125,163425615864559321056148537350),(126,64684431138816591129526358),(133,102265051635847),(148,122060152815702),(150,9187478466036227449016),(151,252231819058167830),(152,396364600662245398),(175,1819509227992186914),(183,139101174431920),(184,10847144907794660253702),(185,10847144912192706764806),(190,71939609680754869359984774),(202,1139544311153205436),(203,157783140196394),(204,9335174019114847453337),(205,1342104577746755594),(216,2810231494671920773321014223550622117351137367),(220,133055269281878),(222,130873119884330116646830127),(233,586850076478031976435410927754),(244,170157800778025700482319309307364327571473),(251,2810231494671920773321014223456042126525866071),(252,1990851),(256,2434136767347830231678982132613144),(258,1378164162030886930),(268,1094477525197996179),(281,6789226013595078623279),(283,1094501165637755054),(300,71939609536631984769859759),(306,297135834677153674679864803352),(324,136904634204339),(334,1139547611231731896),(337,7084252354570109820987),(354,16980476089),(375,1425454),(376,14794739153262386675778),(389,139104530219195),(390,12027736550504451858438),(391,1040449725516693654),(395,8781690634858845749382),(396,8486502191235264069766),(397,126458200121478),(403,47688082829930886817183189633950040081),(407,133606300901577),(408,8929224051753341321418),(409,133605092892873),(411,1585335794821365789),(417,181424519471114),(424,19083155613149738475282599925326104287671187353715767102529570),(431,133605160050886),(432,121510599205058),(450,623976791680553264061052624943),(452,309517956149347399609381830673),(454,1013426478418247825),(459,1540294300318351379),(460,1522279351851835410),(462,15090724729621026455581),(468,1089988771796639890),(479,136905506832571),(487,136905574211810),(488,194071050715184),(490,121509458231453),(511,1139544311354597559),(513,1121515618656944322),(514,977399330331181209),(553,307039356319737415769300418588),(558,9335147000266197999803),(563,589326863472449989976341733542),(564,68010268680575800996765841),(565,1139534415615557826),(566,75263934305757314929655965),(575,1139534415011578050),(579,133056008208589),(588,23757471843),(590,16242229475),(591,124804368777350),(594,36272091640008665385730114),(605,1117023564975587494),(613,13282196222757367775272),(635,4612077867332855586845),(636,307042076661126502511570075692),(644,8302034753245873905809),(650,13208395741161340067878),(653,7626953570371634206016490371997718),(654,15237528576022754820183),(658,4464630036426218209367),(659,139104530219191),(660,1139547611231781084),(669,41874576552913338391779062577975976001),(672,76473745663655377353769117),(678,869297544366366874),(681,1121531011081502914),(684,106115422945440),(687,64684283546847403920375894),(699,224308694499386),(706,9335151509363584729282),(707,86745039788356957804961848),(721,14351864145614343323654),(722,4464580488031405129753),(723,14499438098204019736582),(724,1747451633954258978),(725,282280554242609088729612304402),(726,14942159955973048975366),(727,15089733908562725388294),(728,1842027226129039394),(729,3449143),(730,139102986576077),(731,3514655),(732,3547439),(733,1860090012746776623),(736,3350793),(737,3481873),(738,3514641),(739,3547409),(740,450657327019074397915547443247),(741,3416349),(742,3023135),(746,9150593972441799458873),(747,3547423),(748,1121530463271854264),(749,1787984030600593442),(750,1805998429110075426),(751,76473745668180420343644348),(752,219910647988282),(753,623996740285017230763056881728),(754,3186983),(755,1139547610358939831),(757,3350823),(758,3186987),(759,3219755),(762,222109671243834),(763,828762948495417479),(764,136901546549337),(766,3481903),(768,468418344933253158),(769,3186995),(770,14315123807345938333762),(771,1819518576525467666),(772,29319845722911877269700630),(773,20334198806),(775,133053121798198),(776,3547447),(777,8228094636420488282251),(778,1139547611231649980),(779,139104530260151),(780,1427696060410953762),(781,80273610948643),(783,15976704373514742022173),(787,3547457),(788,1121523314298642585),(789,8966153550553824026798),(790,3187015),(791,14647165200672710262850),(792,3285347),(793,14942313105852063088706),(794,15052993570294320398402),(795,3318099),(796,3187019),(799,2941263),(801,5369315354),(802,3514703),(804,3187027),(806,80273610948675),(808,4464634536726975152184),(809,1121530462130938039),(811,3514711),(813,1612380482799722566),(814,136905573990553),(815,80273610948709),(819,1842027227538399266),(820,122060556353741),(822,1035908187906162790),(823,1089951383434608754),(824,19193847863),(825,1360120626530353199),(826,119311240405195),(827,1504258906900848714),(828,12618099930801560543254),(832,36271648796553706417479720),(833,297137347494842340576483147810),(834,102816082608270),(836,702641815480746012),(839,11807055738833969094712),(840,1116972981198831736),(843,995407130697097394),(844,12685074598),(845,1008906933858443360),(847,657604719695413264),(848,91283197404676953634848785),(849,1094477526137757862),(850,133605092835482),(852,1441218405574606903),(854,4316799350066922192914),(855,1544791853705740358),(856,9335174031209475530946),(857,1135037963149484234),(858,931042135182645055383241498685),(859,3416445),(860,1441187618846343197),(861,95667175825457),(864,1121502422705299616),(868,122060555894859),(892,436896997980028953),(896,1035943925054292115),(904,133605092442251),(908,4464634531228745654297),(915,106115489857689),(918,3383318),(920,1103505068974784608),(921,136905507012824),(922,133603213631627),(925,8966117537701804040339),(960,23018946630),(989,129755929600175),(990,1008901983707070513),(991,1639378441399271468),(992,105564794388529),(993,183624952004678),(994,133605830877331),(995,111228259737975696661471312),(996,3383655),(997,2941249),(998,1445712111812001830),(999,3383583),(1000,157784281153592),(1001,21542158358),(1002,1121520015226888345),(1003,1117019166458323040),(1004,9150621011629736509529),(1005,1445681871819456550),(1006,238056146214968),(1007,157784281120816),(1008,102816283074587),(1009,3449209),(1010,3088705),(1011,1445722008624889912),(1012,3579082729849721864214),(1013,3088753),(1014,133606233923782),(1015,8781690611216795689130),(1016,3383599),(1017,9187568543526802768066),(1018,4464575989931013767193),(1019,4464634536726706651192),(1020,1693419988130259032),(1021,436897547735482390),(1022,2891798),(1023,1013429227600052418),(1024,16309305554),(1025,1135037963149344970),(1026,116561857282242),(1027,3481959),(1028,1116976274834137143),(1029,1103514963975757970),(1030,3023183),(1031,16980345037),(1032,309521583406453126157295878199),(1033,3547162),(1034,3894685688487730960623004973129745),(1035,202863116935206),(1036,175926222979119),(1037,2482463),(1038,15973843139),(1039,8191322754810400415879),(1040,15200662105623265550384),(1041,8965991420966902775942),(1042,96723363592974675926261820),(1043,999917328803635350),(1044,1892577),(1045,4464598511777978187824),(1046,2482202),(1047,75263934305763912670789792),(1048,101167350997015),(1049,19193585689),(1050,725165861937872960),(1051,995401079087431744),(1052,1013430875457847450),(1053,1139547611231568050),(1054,2629654),(1055,35738154827798),(1056,963850593868234838),(1057,3514721),(1058,2892097),(1059,29319845686888028321480733),(1060,3481935),(1061,184171419263014),(1062,436899746758737942),(1063,106663165255814),(1064,86322065752122),(1065,1134987379708313724),(1066,864771402066083904),(1067,1008886590141939808),(1068,837749804301860922),(1069,176474837868582),(1070,107214867234971),(1071,14899970243),(1072,3383607),(1073,37783396393906147640705080),(1074,157242512302119),(1075,2398324453952576495638),(1076,1292563332980850710),(1077,1292563883072208918),(1078,6715317470896962609180),(1079,3449175),(1080,2810143),(1081,1292581477405999126),(1082,3383639),(1083,47832514355250),(1084,1076485120411271378),(1085,1292580925569687590),(1086,8486326530506415587462),(1087,963870386218524806),(1088,819735405792378934),(1089,3247018815225808371782),(1090,64684615295467717686460438),(1091,9150548936445525671993),(1092,1040432131183337622),(1093,139103053611202),(1094,9150593984536427307062),(1095,2892119),(1096,963876435813646394),(1097,783706608773414958),(1098,1139547611231617208),(1099,15973753047),(1100,12617998475),(1101,136905506881720),(1102,1139516821147631770),(1103,103366643826827),(1104,2892079),(1105,3579082729848245289008),(1106,67706745750898610778406958),(1107,999917878961684627),(1108,122060220686486),(1109,12953297049),(1110,136129065524023864769748547161673726967837),(1111,133606502359210),(1112,292766964349526054),(1113,3383631),(1114,184174707933264),(1115,23690084422),(1116,1139547611231748312),(1117,2744607),(1118,5369282582),(1119,4966629402),(1120,8523265060698026549423),(1121,48384350666777),(1122,12212194982943049449538),(1123,873796744135131270),(1124,1044962120432017583),(1125,1040432130981970062),(1126,1134992872366907451),(1127,8486340029205837258813),(1128,8929061886975671803965),(1129,183625354764368),(1130,130857387450534),(1131,1612355193964904486),(1132,35737886392342),(1133,8191029988944757440598),(1134,8781492448984833335435),(1135,26391433494550),(1136,1035930179346415643),(1137,842274297670213779),(1138,3481969),(1139,1585333595798167632),(1140,16913375441),(1141,1441187618644942865),(1142,122059347935315),(1143,103366643761203),(1144,103366642786347),(1145,12550873242),(1146,226503757889592),(1147,170977212579878),(1148,2028448957264014187361744988487686),(1149,102816686727191),(1150,1693488165703065656),(1151,13872496542762679066649),(1152,226503757889584),(1153,292766964349526058),(1154,183625354846295),(1155,53332220182550),(1156,13872496542762075086873),(1157,13208332681418425950255),(1158,31435871654542306642878486),(1159,130857051578507),(1160,1693419987257720888),(1161,8781695141208057626798),(1162,9335052415876587913410),(1163,999917328333758611),(1164,2398346976349900914710),(1165,544965794837250073),(1166,12282282134),(1167,139102986404019),(1168,227053110976534),(1169,139102986403957),(1170,139100838338653),(1171,999920077649698963),(1172,16980476124),(1173,119311374540934),(1174,139102986403949),(1175,76472675094915275238678576),(1176,436897548205482001),(1177,14899765402),(1178,1139544860908855483),(1179,202326045761616),(1180,4464634540575601393744),(1181,9150449786876590481433),(1182,1121520017039089872),(1183,3449191),(1184,1013431426757615810),(1185,139104933011682),(1186,8191349782456284315798),(1187,68010268676081000415510678),(1188,7084297404314104045593),(1189,1121520016837673154),(1190,16712007896),(1191,123709890822338),(1192,13872496542762007986201),(1193,157242713637047),(1194,71939314343690258917744775),(1195,136903694032953),(1196,1441187618577834009),(1197,96218408665227),(1198,122059885076619),(1199,233649442512938),(1200,684627416971264024),(1201,2250768520160596934678),(1202,12953452704),(1203,106115221577888),(1204,2028404386284037923464322595741730),(1205,1094477526070509718),(1206,136905573728361),(1207,1094477526070542490),(1208,1013431976714641568),(1209,139104060407869),(1210,1013431976446304413),(1211,193520556769297),(1212,3023201),(1213,1094496769738989718),(1214,139103120760986),(1215,1585320401323089945),(1216,139104597319868),(1217,999917328870744214),(1218,123617277192009961460531234),(1219,396364601467551766),(1220,157786428899416),(1221,5030592245946530158944270576828599),(1222,122059885224090),(1223,851278746333962378),(1224,157236001456153),(1225,1094498968359362743),(1226,101167351906451),(1227,8302034753246612430993),(1228,134156727935186),(1229,30790016974870),(1230,136905573990589),(1231,1441220604597829661),(1232,9335119975917305544858),(1233,4612122915975593386013),(1234,3579064714900986707990),(1235,869297544769020057),(1236,1013429226861772953),(1237,16443203754),(1238,53332220182554),(1239,53332219740177),(1240,157234122432534),(1241,436896997308579865),(1242,194070782279728),(1243,139104194674893),(1244,1099011914909311159),(1245,202317388062768),(1246,23623114844),(1247,1612355193965133894),(1248,130857051701387),(1249,1616840650576674838),(1250,130855441088611),(1251,202866405605456),(1252,102815746965565),(1253,1292563883072307222),(1254,134156727894231),(1255,2809878),(1256,48384350765078),(1257,1121530463943065810),(1258,139103389196475),(1259,202317388120161),(1260,396364600662482970),(1261,71939609680746622754275463),(1262,61057026490673648194666635),(1263,1094477526070411403),(1264,193522167455817),(1265,233653469315120),(1266,468427693466451985),(1267,9335115475067665465499),(1268,292764765796040729),(1269,123314123386402266510065730),(1270,19194404886),(1271,136905506832567),(1272,4612122915974116999197),(1273,8302034751047790174353),(1274,106114684551321),(1275,69521425955105635693035714),(1276,15906619595),(1277,1121515617918664857),(1278,999917878962176135),(1279,1121530462130856089),(1280,1121502421899804825),(1281,123708011675801),(1282,16309346514),(1283,109413756493959),(1284,101167352135815),(1285,1040432681274515591),(1286,1035929081647349934),(1287,133053792886848),(1288,1441218405574606873),(1289,1013431975707648145),(1290,1540287703315832914),(1291,136905506963639),(1292,61147003124509605997392493151005507650),(1293,1139547611298758872),(1294,157236001693722),(1295,1445722007819452472),(1296,1892567),(1297,71939646596776410226499778),(1298,4464575984982204809263),(1299,1892574),(1300,53332220239897),(1301,9150657044280013029574),(1302,9335174031210750476482),(1303,1117026313754443974),(1304,9335043409776710533308),(1305,1121523865061171353),(1306,53332488618058),(1307,5369282586),(1308,53332220182598),(1309,463924093839401040),(1310,544992186270933072),(1311,8818566106408933826770),(1312,1139540462862344349),(1313,599230082293228958457462407307),(1314,1139543761531543739),(1315,139104932790456),(1316,3547158),(1317,1396163716999209010),(1318,122060556165259),(1319,202317387661329),(1320,4966268945),(1321,30790016974873),(1322,1139540462862344379),(1323,1540347076943732758),(1324,139104932921527),(1325,139104932823227),(1326,8523395679382683443335),(1327,136903694885065),(1328,122060556288027),(1329,130857051963501),(1330,1139532765811146906),(1331,999917878962077719),(1332,911200341774165260861761716313),(1333,71938244396500788295458962),(1334,66526292623385),(1335,931027632943218496799532130360),(1336,103674724075314193145274424),(1337,1504258906900848657),(1338,139104530170044),(1339,842273746773524627),(1340,869298094524973200),(1341,122060555313227),(1342,869295894830514320),(1343,123709823844512),(1344,139104597278905),(1345,36573585108045337282691094),(1346,1441253593973268509),(1347,103366643630131),(1348,5111617873820314880344806811770896),(1349,134702792401050),(1350,136905506881719),(1351,133606502359242),(1352,133056746307754),(1353,139104530219186),(1354,16242204894),(1355,2343063),(1356,139101174431904),(1357,1949911),(1358,8523395679932774531207),(1359,102816619511965),(1360,4464548965583463874585),(1361,139101174423728),(1362,1094492920508293259),(1363,8966117537701804040345),(1364,2891802),(1365,103366643867802),(1366,102816619405466),(1367,1071983720075436198),(1368,1139516821147566234),(1369,139104597278907),(1370,2343067),(1371,120960373448843),(1372,59380608016472),(1373,139104530301116),(1374,139104932954299),(1375,1089988771796639923),(1376,133605830926514),(1377,1121515067424571552),(1378,29319845722916825340444701),(1379,139104597409985),(1380,1585335794821431325),(1381,22415155270),(1382,53332219740182),(1383,102816351076506),(1384,12550750362),(1385,8191327264457543041159),(1386,157233853972505),(1387,106115490054193),(1388,468427693466714160),(1389,1094478076094898330),(1390,233653469454384),(1391,133050571661328),(1392,202317119627312),(1393,102816283861146),(1394,1134986279256858705),(1395,116009685147786),(1396,103366643630219),(1397,1013428126947156118),(1398,4612122915974116933661),(1399,9150404751430072582169),(1400,237501021913168),(1401,102816284008602),(1402,1094505566838538410),(1403,193520556802065),(1404,102266796220470),(1405,176474837868586),(1406,14315123796898765725730),(1407,1013431425616593053),(1408,14905419607257471377442),(1409,103916399575194),(1410,819734303528853558),(1411,139100771664029),(1412,133605831155925),(1413,103366643802266),(1414,133606166700245),(1415,139104597278899),(1416,122060556288147),(1417,133603280773290),(1418,6510280778),(1419,1008923974476701785),(1420,106115221422237),(1421,138554438860970),(1422,8966158070648139251906),(1423,73450582312183234219262006),(1424,136905506963643),(1425,103366643761299),(1426,226505905635416),(1427,67707852753721205614714937),(1428,9335052415876453646490),(1429,12550856861),(1430,136904634466504),(1431,238055474987055),(1432,1089992620221554834),(1433,8486502191231237513350),(1434,133605831139506),(1435,16309305559),(1436,2028404386888058061867123749240838),(1437,1040432681274695830),(1438,106115422830746),(1439,1360143716006101039),(1440,8781668103664690380938),(1441,157233988427815),(1442,1035928531287326854),(1443,837748699420827695),(1444,1049460773398061206),(1445,21542658103),(1446,1017935575335125146),(1447,8486511180284925698087),(1448,29058850871),(1449,22415155274),(1450,4697833489),(1451,202317119225873),(1452,15638249689),(1453,123154966773841),(1454,35737886384150),(1455,56630755123225),(1456,1540279456911474743),(1457,15101173914),(1458,138553498271803),(1459,138553499009120),(1460,183625354764362),(1461,11031450212346624032774),(1462,8929021365024385925136),(1463,71938244450550581296488618),(1464,1094498966815842487),(1465,1094505566838505638),(1466,1035945574924869696),(1467,1094505566905884838),(1468,12550873258),(1469,1071983720075149383),(1470,23623114840),(1471,73450730043779953600913542),(1472,127558852591782),(1473,1139547611231781052),(1474,1035927975692394550),(1475,12550873263),(1476,106115422830752),(1477,1071980969685639343),(1478,9002956969457071571008),(1479,106115422871712),(1480,67103352950441142543122578),(1481,23690141751),(1482,436899747296108599),(1483,136905574105272),(1484,122060555919499),(1485,16443203723),(1486,1657391190574424112),(1487,13577348633185682464815),(1488,1139516821147680944),(1489,914332989407846546),(1491,999920077649698973),(1492,16644907225),(1493,133606166700233),(1494,139104933011687),(1495,11843949209387860099120),(1496,1121502422369714342),(1497,9150422813659485626426),(1498,9150404799260976144438),(1499,1121523865061171383),(1500,1121502422637977753),(1501,1117015867252736089),(1502,702640713217220636),(1503,1612345848116207654),(1504,233653200617489),(1505,70428415494743934782554306),(1506,8929233021562488823895),(1507,1818799),(1508,103366643630227),(1509,8560298174177856389209),(1510,58639839069350577686372486),(1511,15503966383),(1512,106115490046128),(1513,16443203759),(1514,139102986543292),(1515,1013416579524960410),(1516,68010268676079900903882912),(1517,7969822190145430036616),(1518,75263159416379038799962248),(1519,75264635295540715751743671),(1520,138552827920470),(1521,1135033558256771143),(1522,1044962119425318983),(1523,1135043460975263849),(1524,1071986468854382766),(1525,9003105614086855344295),(1526,136904768463032),(1527,1117025763930816617),(1528,819740354534367366),(1529,123709823729818),(1530,846779546229465235),(1531,968375087236792473),(1532,139104060448956),(1533,103366643826731),(1534,133050571571281),(1535,9150548930945954291766),(1536,1693419988130259000),(1537,873801694353686703),(1538,1094496769738989703),(1539,15089733908563463725062),(1540,999920077112828061),(1542,8781438402490166026375),(1543,1094478076094898346),(1544,1094477526137757831),(1545,102816686727318),(1546,842274297670328455),(1547,1139547609755197624),(1548,28790497368),(1549,8781474434036232470663),(1550,124258371362986),(1551,968375087236792467),(1552,1040432681274720431),(1553,71938244446040934288015515),(1554,1612345298024849446),(1555,139100771729562),(1556,2028481147029360245764336109436945),(1557,1071980969215869102),(1558,101167352037523),(1559,1139547611231748280),(1560,837749804301860979),(1561,1089973374204067974),(1562,1139516821147631786),(1563,1139544861982597307),(1564,133056342835259),(1565,133056343523430),(1566,117657945169943),(1567,963872585039691799),(1568,117659959230487),(1569,8486186851289478258711),(1570,463901001410535446),(1571,9150620988537844391975),(1572,133605092442262),(1573,6510313494),(1574,107214867226682),(1575,1396163716999208998),(1577,108211184352500725832146982),(1578,3383322),(1579,2629658),(1580,175926223011887),(1581,1441187618913443865),(1582,16913375373),(1583,292764765258956817),(1584,134703195054263),(1585,139104597016733),(1586,133055940370528),(1587,138554707279968),(1588,1008928918520389655),(1589,1950106471165780006),(1591,1099011913835569335),(1592,9150688561780017922200),(1593,122408351372412926619615298),(1594,139100771704989),(1596,123315045737123898500644930),(1598,123617129618052973334986786),(1599,176478864810032),(1600,1445724206372880432),(1601,1071953480082636939),(1602,7895909093815544946774),(1603,134156727500947),(1605,963856087936098331),(1606,68010268581477917295583377),(1607,202317119365137),(1609,1396207697397170198),(1610,1013416581739552922),(1612,136905506881729),(1613,14351864157160289263626),(1614,1360143716006092842),(1615,274752016621166614),(1617,1010195645752699359689353789506),(1618,35738154827802),(1620,53332488618010),(1621,139104530170013),(1623,133055268962363),(1624,133055269781590),(1625,123709823795354),(1626,19193618461),(1627,233649375363110),(1628,544992186270679065),(1631,53332488175638),(1632,136902151209120),(1635,9335174031209475358873)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575554,get4 s2575554 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575554 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x67410381090531 0x2bca34ec6890a7f 0x19ac2eb8ab5040e 0x238c34e84510902) (w 0x14fc429469d8bee 0x17dc47183ed0d3a 0x2e9605789ec8d3b 0x187412482990f9e)) (q (w 0x7440eb82c9040e 0x1a44154819d00d6 0x17dc34e87b90e1a 0x15c4385419d91c6) (w 0x712605c2150d3b 0x314609b881b9036 0x5840578c6d8326 0x31de12382490532))) (q (q (w 0x1a72605c2ef1816 0x302c08486891822 0x254a34ec19d11c6 0x1144240866b0bae) (w 0x31ba34ec3ed0d3a 0xdec45b4953872a 0x31da45bc30313c2 0x31ee1778c0b840e)) (q (w 0x12742784c89833a 0x924125828f02f6 0x10e44298c11018a 0x238c34e8c890212) (w 0xbbc10a8c768d3b 0x32462b887b49913 0x1a743dc819d1912 0x42400a419d8276)))) (q (q (q (w 0x674648878d1822 0x238c09d869d0f72 0x15c41ca8b8c833b 0xa4c057822b0792) (w 0x283a5c6c7770492 0x2e945c64c89842a 0x19ac2eb8c890492 0xfb4240866110ea)) (q (w 0x1dd43bb86ff08a2 0x4ec0d8819d833a 0x19c437d41b183ee 0x93c1f689f10b0e) (w 0x9a42f1458784d2 0x3bc47945878b0e 0xfb412780bf1506 0x9a43a84a838eee))) (q (q (w 0x1d3a2c3c5871506 0x1f3c1348a838ce2 0x1ee4386899f0c3a 0x6c412785870eea) (w 0xb1a0d8c1f70276 0x7fc149829b1696 0x1d1c2ea810510ee 0x1a6c57141f78eda)) (q (w 0x6c43d281f7020a 0x175427b41f782a6 0x1e943b687050e8e 0x31463b88a489ef) (w 0x229647182990492 0x2b8e13487a50d36 0x924062810910ad 0x9a43d2869b11c6))))) (q (q (q (q (w 0x4ec27b8ae395c6 0xf320d8c1b103ee 0x8fa0fbc2df05c6 0xbba27bc15902aa) (w 0x78c4814b4b833e 0x1b0c0cf82ef171b 0x31de3388ba58326 0x1b3c0cf81e305dd)) (q (w 0x145808b4a8d9f 0x31cc30286490732 0x12142268449063e 0x7dc2408b610796) (w 0x1616486cf017e 0xc7e2c585050905 0x16c2282c1d91695 0xc7c63c850509ee))) (q (q (w 0xf8c1f5856b0a72 0xb1c0c486cf000a 0x187433081f70592 0x1f3c35b85b310de) (w 0x2fc63b85cf0ba2 0xa4c14d8571174a 0xea422140058532 0x15ac029841709ef)) (q (w 0x83c110820d0256 0x141e182b30156 0x1f3c1f18b24800b 0x6c409d800480a7) (w 0x9440f682ca800b 0x16082800483db 0x141605f89cb1439 0x160d882770009)))) (q (q (q (w 0x323a155c6190555 0xf8c2b6858b8986 0x1f3c4728661090a 0x6c457286710ba6) (w 0x143a8813b0dae 0x1659581b104ee 0x2ae230cc49f09e1 0xf8c2618a9109e6)) (q (w 0x242a367c56b0ad2 0x26ac36749cb860e 0xb241f283508d9f 0x1adc30e89a3133e) (w 0x173c3e782ef06f6 0x2fc50e819f109a 0x1c7c3d484510552 0x15c4385874d0f0e))) (q (q (w 0x10e421b83bf0d9e 0x1407781b10aae 0x1b3e0f282ee86a3 0x2b324d1c6330be9) (w 0x8845a5c56b07c6 0x7940e04ba581de 0x64c0cf82ef18ef 0x174c2fe8b4b1356)) (q (w 0xd443a880bf143a 0x6c413b80ef0362 0xe541f187e886a3 0x325e2a383bf0ad6) (w 0xb0e2e982c312bd 0x67c17781371336 0x257e14d82950326 0x12961f284a5063d)))))) (q (q (q (q (q (w 0x120c240837b06ee 0x1adc30e86610592 0x1292650c5cf0f9e 0xb24240835307d6) (w 0x1874330811703ee 0x1f3c2e586b710de 0x287442685cf0ba2 0xc7a08bc2a9017e)) (q (w 0x12041f1856b0a72 0x1adc30e86610592 0x325a18fc5cf0f9e 0x67c5684353817e) (w 0x19c22e5c2ef094b 0x15c438582a9063e 0x67c606435386a6 0x126c20f84d08b9f))) (q (q (w 0x151c590856b0ad2 0x11442b8870b0d6f 0xd4e0d8800506a6 0x1d32606c31f026d) (w 0x6c41a985710d6e 0x19c21a9c1b104ee 0xb0e05f899b0586 0x1ade14d8a8712bd)) (q (w 0x14e2b580530ce1 0x8ac029495f8442 0x2692029c95f0526 0x2a1e18183eb06f6) (w 0x67c1778b01107d 0x7fc1288504994f 0xa94089829302be 0xd144fd4cad8536)))) (q (q (q (w 0x105c1d4844305d2 0x83c110820d0ad6 0x105c6538298882f 0x113c5438633195a) (w 0x1e3c1e180530896 0x2fc38787230f5a 0xd4c3a88277082f 0xd460d8800506a2)) (q (w 0x85412480e11519 0x3842b5435384e2 0x9c414982490456 0x1c2c60886888887) (w 0x4cc228831e994f 0xaa41038249015e 0x238c0778109194e 0x110a653c57104e2))) (q (q (w 0x329e6538cad840e 0x924062810910a5 0x32ee653827111c6 0x13c44298a0b0939) (w 0x85414781090872 0x329c13888e31976 0x6c40028351195a 0xdfc5c98482800b)) (q (w 0x1dc424d8b2086a3 0x19c42e9884911a6 0x1b1c2b8877306fe 0x2e4e39f87770276) (w 0x325a653c437077d 0x2fc2b8877304ee 0x1cfc5c986ff08a2 0x2e4e00287770362))))) (q (q (q (q (w 0x15ac64bcb9b10a9 0x238c12480e1018a 0x1ddc0d88c8904e2 0x324a002c0051726) (w 0x78c41f4b938b66 0x73c0ff8c929913 0xbbc2d9819f0532 0x20fc64485d103ae)) (q (w 0x54c08286b70ce2 0x1d1c3b686cd18d2 0x79441f46b7800a 0x32b605f82a918d3) (w 0x1e942b8820f0f41 0x32ec65382989977 0x1e8465682ef033e 0x1adc09d87050ae2))) (q (q (w 0x1e943b681b10e8e 0x304442b46b7800a 0x1a6c45287a10212 0x238c00287a50ae2) (w 0x1635b81b104e2 0x1b520d8cb930ba1 0x1ade57b848107da 0x22963868bbd11cd)) (q (w 0x11443dc8ae511cd 0x2dea35bc6b7114a 0x1c241b888a58936 0x26f42288bbd0e16) (w 0x198411f816102d6 0x174c3e785b31092 0x2dee05f86710ba2 0x2dec5c9c20f0e99)))) (q (q (q (w 0xcfc57a4b7b83fe 0x234c0cf836f0e96 0x22cc3388b050e9a 0x329e33586610bae) (w 0x26f4228820f0e15 0x15c45bd82ef194e 0x6c0f3817096f7 0x234c1b881870612)) (q (w 0x170c4248661047e 0x1f3c2e085eb0b66 0x113c31a85d10ba6 0x2a1c33888770896) (w 0x1b5c57280bf06a2 0x1e3c3d6870f0ea2 0x6e06c81ff16f6 0x19c43e786611379))) (q (q (w 0x17ae15682928b83 0x175c09a8b7b81de 0x170458284830cd6 0x1d441a886d68b83) (w 0x12141f1889a994f 0x1c2c33887cf0cc2 0x15c422886fb177a 0x6cc0f885b0977b)) (q (w 0x28cc26189d70a22 0x2394330848507c6 0x19c431a85d30f9e 0x112c22780bf150e) (w 0x1c3c3a886d715ca 0x2ef43c787ad0e46 0x51c09e801b0b82 0x19c45c9401b84f2))))))) (q (q (q (q (q (q (w 0x19c43a841f18ae2 0x1b0c5bd89ae8b83 0x17040f88671111a 0xf0c35b866b0bae) (w 0x6e0a3813d0036 0x28ce00281f1840e 0x2dee42985710cdd 0x314329889b1736)) (q (w 0x238c519824901c2 0x28ce002801b04da 0x2bc5cdc7fd0d6d 0x4f451982070492) (w 0x1400d826d028e 0xf341ca8a048037 0x28ce24d84c10602 0x31925decb5b11a5))) (q (q (w 0x5845de879f1466 0x16cc4378849047e 0x1e9433885d10ba6 0x28ce0ff8747017e) (w 0x12c419f81931389 0x5ac1838b69038a 0x14dc21b85ea938b 0x21245de879f0936)) (q (w 0x1e9463286710ba6 0x51c00d8a330e8e 0x1a6c3d24a33800a 0x215c156889e977b) (w 0x9b44718249018a 0x1400d8a33177a 0x83c1a8874c800b 0x1b4a00dc4470ae2)))) (q (q (q (w 0x329c00d8571041e 0x182200dc005088e 0x1ee405f83ed04aa 0x3032304c7770ea2) (w 0x111c107870b0552 0x1dca519c0bf0ae2 0x2e4c2b88a33041e 0x1400d813b0ae2)) (q (w 0x2e4e02987509467 0x1421684471466 0x172429d82ee9467 0x83c3da45c98bc6) (w 0x28cc30485c90ae2 0x14223801b0276 0x46c149401b83fe 0x111c5ca41218242))) (q (q (w 0x15ac1f18b930c1e 0x8ac2148447077e 0x1400d842d0526 0x17262e48c908c13) (w 0x1ee429d838505dd 0x14cc30485e30b92 0x10a421682930456 0x6e002801b0242)) (q (w 0x6c29dc42d11e5 0x1726103801b800a 0x6722f1cc910f71 0x14ec0a9842d0886) (w 0x6c00285c90242 0x10b42f581f10037 0x32ec00dc0050036 0x8ac2998c648243))))) (q (q (q (q (w 0x484214842d0526 0x16002801b0f4a 0x6e12980b51231 0xeec090c3390845) (w 0x1b7a0cec56b0ad2 0x1b8a0f8c80915de 0x1bd2221c8091276 0x15c437845c98ae2)) (q (w 0x182605981368bd7 0x1972404c5eb0de9 0x6a40e0465d8aa2 0x158449284809277) (w 0x188431287e31086 0x57e152815e924b 0x79440c82c904be 0x6f412788ea9467))) (q (q (w 0x922577c1e30c4e 0xc1c45e4b9384d2 0x22041be866d017e 0xb9c008801302fa) (w 0x19744fd82ed001a 0x22f62cf800509f6 0x2e5629782ed13f5 0x2af25dec37d125d)) (q (w 0x22f62cf8005117a 0x31960f28c7f0591 0x13ec63fc9fb0cb9 0x14648cabd0efe) (w 0x2ef245ec8bd0b3e 0x66432e4bbd83ca 0x954361419994b6 0x2a2c2cb4ca78daa)))) (q (q (q (w 0x32ee23282b7020a 0xdf44f1c9e30ba5 0x2ef2541ca8303ca 0x206265ec42d07da) (w 0x330e0f2837d175e 0xdf441087f10381 0x331614a819303ca 0x32f466285911779)) (q (w 0xbbc2798a8307da 0x20fc22389729507 0x1d3c05f81e51896 0x228c223892e92e7) (w 0x331414d81e506fa 0x2a0c4b983ed197a 0x2df24b9c2ef125f 0x32f63e78a838cc2))) (q (q (w 0x1cfc662c67107da 0x2d724b9c9730eea 0x1db43a385d5017e 0x167c00288bd12e6) (w 0x7944dd48bd85de 0x25cc0de869492e7 0xd1c27649bb83ca 0x14442fc84849993)) (q (w 0x189447288430bf3 0x7941be82c90c46 0x333644c88569997 0x10b42cc84f31375) (w 0x18624ddc2ef1556 0x10e4146828b1412 0x26ea30cc59f0212 0x2aae2cf8005056a)))))) (q (q (q (q (q (w 0x2154667c2071411 0x2aac15a88e31132 0x2aae45e859f000a 0x1cc412480df045d) (w 0x22f455582b5040e 0x22f4134859f000a 0x25cc4bc89bc800b 0x26f44bc89d6917b)) (q (w 0xdf44da89bc92f3 0x1e4a555c1e5136b 0x211440c4cd188f6 0xacc5454845937a) (w 0x23ac5a181c29517 0x78c31385b90bae 0x80619082009687 0x120c242834d0892))) (q (q (w 0x191c335836f06e2 0x1e74365837f1686 0x1de43ca876b0e8a 0x155c00280d908f6) (w 0xc860028cd105de 0x334e2b585470371 0x334c1f181e515d9 0x1dac38182770f3a)) (q (w 0x4ec6688cd388f6 0xc8617780050642 0x16ba66ac6331601 0x160c63c8b8d009a) (w 0x2ec1b789e10906 0x317c323866b016e 0x1e6c4438b4306fe 0x1dac3a2879d0d96)))) (q (q (q (w 0x1de43ca871b0f26 0xddc47c4cd788f6 0x120c07880f30176 0x1f3c4218135026e) (w 0x187431283f507f2 0x1c0c4cf845113e2 0x1d143ce879b110e 0x1de43ca871b0ed6)) (q (w 0x1c1c37b8cd491f3 0x334423d88f88def 0x141908cd70276 0x2d0c578432185de) (w 0x6a41554af186fe 0x23ac16481c104be 0x54a668c6270b72 0x33661908cd79976))) (q (q (w 0x6622ddc5bb0c39 0x16e40e14cdb8ef6 0x312c335823519bb 0x278a11ac37d0906) (w 0x44c2cc813509e6 0x2ebc1648235088e 0x8d60f2837d1986 0xb2a5d7c47b19b5)) (q (w 0xddc65145bb8b76 0x120c2408c071947 0x1f3c421813513c2 0x1d12661c61d0c4a) (w 0x18d266fc2ef046a 0x1202670c44f0896 0x3384651c4831946 0x4d44f080bb180e))))) (q (q (q (q (w 0x18943e78843026e 0x337c14d82c70c3a 0x1d143cd88870e06 0x1e5438d87930ed6) (w 0x2ebc23d8cdf8ef2 0x141908cd90276 0x2ebe22384828643 0x336c3ce83530371)) (q (w 0xd4e23d8321000a 0x97c0c989851719 0xacc0f185bb052a 0x19ac4f0848318f2) (w 0x1e543bc810515de 0x54c3c9837f0e36 0x92a4c2c6cb0ed6 0x1e72577c66b165e))) (q (q (w 0x1e6c190898519ae 0x261600282ef06a6 0x16c433589e11945 0x16ec127825f037a) (w 0x70a0dec29b054a 0x187466187f1003a 0x1b3c0de82c9107e 0x1c0c38d87950ef2)) (q (w 0x33820dec2ef0276 0x1f3c2d8866113c2 0x44c2dd813504be 0x3382597c29b054a) (w 0x24c079801d0b5e 0x210c09a81c313c2 0x187431287cf0fe2 0x79459782c9107e)))) (q (q (q (w 0x261409d8703037a 0x1c6c3c9876b0f36 0xbbc19087790f2a 0x3342002c353000a) (w 0x81c5c941bd83c6 0x1623d80048643 0xa841a9c0bf1911 0x1e943a386cd0eb6)) (q (w 0xdfc54381e8930b 0x1b143b281e9817e 0x1cf438a87550eba 0x1a8413f8c88965f) (w 0x174c2b985fd0dae 0x1d42350c0bf0ce2 0x2cbc3508ca38ae6 0xc9a350c021130a))) (q (q (w 0x19c41bf832783c6 0x1c543aa875d0d8a 0x32224c2c73d0eb6 0x1b42597c1e30ce6) (w 0x2cbc36989c5175a 0x15d449f85fd1092 0x2fc33885d10ba6 0x13cc6324cc38b3e)) (q (w 0x1d3430a85290536 0x14a62328cc30aea 0x26142948cc30e8d 0x1a8401081530a53) (w 0x234a661c00505de 0x2a12425c16b1096 0x4dc3e7831f0c3a 0x1bf405f84510552)))))))) (q (q (q (q (q (q (q (w 0x31a2542c73d0eca 0x328c4668cd1817e 0xa6c11a4a85950a 0x120c1f289ea846b) (w 0x77c2d88ce10902 0x198411a883f03b2 0x2fc3388a870f9e 0x1c543aa875d0dfa)) (q (w 0x9f416142358e7a 0x167c4e2427d84fe 0x335e13e8c6893d7 0xdd44694cd9817e) (w 0x1f3c30e8c5899c7 0x3d4673c13519cb 0x8d466c86fb053e 0x33a609d82ef150a))) (q (q (w 0x1d6c382829f19a1 0x4ec1778ce90e8e 0x330e00280211986 0x2cbc36a827d0d51) (w 0x174c3e785fd0c3a 0x2e32597c0bf0ce2 0x22344d782870502 0x261459787470d86)) (q (w 0x330c00282ef0042 0x2d8404b86ac930b 0x77c3f1886f0ac2 0x236443b85d103b2) (w 0x1d8c1f682550ce2 0x2fc66b86ad817e 0x327c49088f4965f 0x2cbc2ea875b10ee)))) (q (q (q (w 0x16c467048f5817e 0xb24240825f03b2 0x1f3c30e8661058e 0xa7c07a88b7026a) (w 0x1cf43a7888d0df6 0x1d2438987410e8e 0x4ec47ac02111ea 0x141778cc3130a)) (q (w 0x2eb44e28770930b 0x24fc2fe8849138b 0x17442e987770ee6 0x167c33885730aea) (w 0xfb44984b2f8e7e 0x1cfc1778b2f0eea 0x1db401086c70ea6 0x1dca498c005130a))) (q (q (w 0x15cc2ba8777138a 0x17f42e8893f0b3e 0x3d450e85d31092 0xfb456649c58e7e) (w 0x3d405f89c50eea 0x24c409d873f0dfe 0xbbc4c2876d0ea6 0x1d82498c0050042)) (q (w 0x12124c2c571151a 0x27161f180e115de 0x27144c2865d0ec9 0x24c41bf81e304e2) (w 0x271600282ef0d8a 0x4d40248b6b0335 0x5842dc85d7038a 0x2f405c81d90cd6))))) (q (q (q (q (w 0x303457684810496 0xaa44c283e301c2 0x1d5438a827108a2 0xf8c32e498585de) (w 0x12041bd8ce0959b 0x16dc421839d090a 0xa940c38264873b 0x189416482cb0386)) (q (w 0x2cbe0f28aef8bfe 0x1d94566cacd073a 0x155c11880d9130a 0x1bf43ae87550e2a) (w 0x844e282ef0276 0x30a24c2c931000a 0x1c8c36b89c58502 0x8cc150878f0f5a))) (q (q (w 0x15cc36b4b6184e2 0x2d865b081e316d7 0x4ec0f288cd0465 0x2d86177827116c2) (w 0x1c7c3c387a91389 0x15d414d86150da6 0x54c23286bb0466 0x26145b082ef04e2)) (q (w 0x271600280211262 0x150c21484611729 0xa6c4688615112a 0x2e3613882330aea) (w 0x2e325cac20b0491 0x271409d8b8d83ca 0x1401082ef16c2 0x1e824c2c9851262)))) (q (q (q (w 0x8cc2ba829b0a82 0x1dfc366815303c6 0xa7c0f282328a83 0x1e942a0813b0e0a) (w 0x24c413882ef0ae6 0x150600289850eb6 0x240c30e828718a9 0x93c41849858592)) (q (w 0x175c47581c3026e 0x121433586270b72 0x1bf409d86c506fe 0x1144456483195da) (w 0x1b1409d86fd115b 0x1d5438a883103c6 0x19aa418c3ed0eba 0xdfc0868485037a))) (q (q (w 0x1d7438a86c502a6 0x6f63fe848082a7 0x92c67088eb815e 0x93c12f81610b62) (w 0xb2416581c3054a 0x120430f866a938b 0x77c58085b119c2 0x18942ff89c503b2)) (q (w 0x54c09d86fd073a 0x1d741f688b71062 0x843b187150eaa 0x174c2fe867282a7) (w 0x19ce14081348c3f 0x79430fc9850c3e 0x1417781531063 0x7020a9c5411262)))))) (q (q (q (q (q (w 0x20c43ad4541905a 0x54e00282ef02a6 0x1dcc416ccc71129 0x9c42b985750eee) (w 0x54c3a987691262 0x22943b84931800a 0x714539837102c2 0x19843b985b91166)) (q (w 0x121414385750cd6 0xfb42cf837f135e 0x261665e8134914b 0x4ec37f8a7381ea) (w 0x1dd41f688a50d8e 0x1db401082ef1262 0x1600281530ea6 0xb2c0b0824f0495))) (q (q (w 0x17f430e81538386 0x12452c5d30f9e 0x1d24132400588f6 0x168c0c685a89263) (w 0xbb417384b8831b 0x168e49d82aa8973 0x48c2b5836713f5 0x9dc1598a8b024e)) (q (w 0x160c431493b8156 0x2a2e1038a0c90c7 0x38a07ec10101f9 0x81c6134101843e) (w 0x21040f4885296c3 0x2204326861b0cbe 0x3449d41e98d3e 0x121234fc005020a)))) (q (q (q (w 0x24ea100c3710402 0x7a608281e90026 0x1a7c0f480111275 0x1b520f4c105000a) (w 0x2a221a9c74f06a6 0x2bc234fc3ed102a 0x1b543dc83530b06 0x16ea1a9c69f0e9e)) (q (w 0x1b2c44381e30566 0x32ec17781e906a6 0x111c4af888083d3 0x49c00680110026) (w 0xacc055893b0526 0x4d402480fa86a7 0x2f405c861d0f9e 0x1a7e481883f0592))) (q (q (w 0x24ea1a9c10506a5 0x23cc08283530ef6 0xf8c4754353820a 0x20560558bdb01c6) (w 0xf421080d701cd 0x111c22f88150086 0x2ac1498127041a 0x2da2210c1050566)) (q (w 0x5cc04980fb0096 0x22cc0e28135026e 0x19ac33085b90bae 0x2bf463985e50902) (w 0x31cc65041739602 0x1c843dc8b010ae2 0x7dc16382550f56 0x17443e7886f0c3a))))) (q (q (q (q (w 0x2fc3388a87107e 0x19ac024881288bf 0x31cc2f684810336 0x7645808afd02e6) (w 0x31cc05e81bc82e7 0x10820b9cb0102e6 0x23cc00281e906a6 0xba427841e9820a)) (q (w 0x108656f86d686a7 0x7a60828aad03d1 0x61c4988af10d7d 0x55c0d482a90b06) (w 0x16ec0e082c90386 0x1144154831e8b77 0xa6c2dd45e58d7e 0x155c2f281e30592))) (q (q (w 0x1f3c30e85d30bfa 0x1c8c3d683268b77 0xc9e36b8ae50f1e 0x10b409a85bb14b6) (w 0x210c57745e581de 0x2c1422881e30906 0x1d2438986fb0d86 0x16ee2ab85bb0ce2)) (q (w 0x2c1403b81150905 0x171442186fb0d86 0x70448185ff0586 0x296c223895e822b) (w 0x78c36186d7102b 0xa540ff8193022a 0x2c0a08ac2ef0526 0x23ae14d89030326)))) (q (q (q (w 0x23ac0f182b50dad 0xbbc2dd85e5022a 0x80208ac27701b2 0x191c335844f0896) (w 0x1c0c1bf8b4315e2 0x1de43ca86cb0e8a 0x7a417780d9022a 0x114408b41158aae)) (q (w 0xefc2b8870b0e9a 0x70208bc0ef0aae 0x64c227844b19aa 0x2e945438291137a) (w 0x1e3c39187ad017e 0x10b452d87510e1e 0x1f3c33085d30bfa 0x2d2a100c0ef026a))) (q (q (w 0x3bc3a880bf1356 0xbbc10082b5051a 0x45e0f48437022e 0x257c2b884510e15) (w 0x806149820f0c1e 0x114422684490ded 0x1744437831f03ee 0x2fc3388a87107e)) (q (w 0x68c01e8014863f 0xa6464382ed01c6 0x874590822b0452 0x11443a68c0d015e) (w 0xa6c18f86fb0ae2 0x111c02942018402 0xa4c40a8053882e 0x340088880863f))))))) (q (q (q (q (q (q (w 0xc7c3a88199041a 0x14c3a8431f8526 0x45c100831f056a 0x4540f482ef000a) (w 0x336c669405384ee 0x14e0f482ef00a6 0x117c38682a90f71 0x456177892f070a)) (q (w 0x4543a7892f0709 0x45602981e905de 0x14c08a8cdf11f1 0x9c080405383d2) (w 0x4060628a090496 0x197c08ac5b7165d 0x42409a86890c36 0x238c11880d901de))) (q (q (w 0x9c40808c0b022f 0x7a417780050aae 0x40408b420180a6 0x1ee208bc59f0d3a) (w 0x93c2c3870d133e 0x198430e86b7022e 0x45e07781350f9e 0x9a408386191375)) (q (w 0x31ec1778005022e 0x9a40f480530402 0xe74312411780a6 0x8060dc879c83d3) (w 0x41c42080c50641 0x45c1348c0b0212 0x15aa029c2ef00a6 0x2f744fd80430aa6)))) (q (q (q (w 0x45c2398596822f 0xc7e13b8551057e 0x214c44082a119a1 0x1d92150c00d189a) (w 0xb24240827f0b06 0x3ac0eb83e30382 0x1c401e802b011e 0x21fa038c2ef0116)) (q (w 0x27ec07380ed004a 0x13b2012c067023a 0x142cf807111d2 0x174c2fe84390d42) (w 0x4d43e786610c3a 0x14c0d282ef01de 0x3fc15080250206 0x14c01086a10206))) (q (q (w 0x9613b800505de 0x167c038c2ed1855 0x23e05581248117 0x39e0478067022d) (w 0x27ec2b684c31555 0x9dc073844708c6 0xbbc00286a1004a 0x14a2012c0530116)) (q (w 0x140458025063e 0x96029802105de 0x38a045c271022d 0x90c07540e78156) (w 0xbfc314833b141a 0x27ec2b6856b0a9e 0xafc02740ed84e2 0x2aac177404f8156))))) (q (q (q (q (w 0x4762b986c4822f 0x214a092cb6b0d89 0x4400988590ae6 0x9c0734011801a) (w 0x19ca009c0c50496 0x45c2c18765064e 0x15b43e084c30466 0x9c400882ef13f6)) (q (w 0xa6c0558126804f 0x9c23187c10466 0x44009884f05de 0x118c047402784e2) (w 0x213c013808b00ce 0x4e13880110026 0x1c4232831f009d 0x142cf80250026))) (q (q (w 0xbba009c0530042 0x4d2012c021150a 0x1c4c37d80f5022a 0x9411a8cd90e92) (w 0x14c01082ef01b2 0x1d82012c0130aae 0xaa466540278ae2 0x9c417787650dfa)) (q (w 0x13c4668cca809f 0x1bf2027c27105de 0x1c543aa875d159a 0xbbc118855701b2) (w 0x4c012804f171a 0x4e029802105de 0x2092012c6ad0e79 0x15cc30e87b904fa)))) (q (q (q (w 0x9465186710f9e 0x2ef2027c02105de 0x942328cd9111a 0x23d4027802105de) (w 0x2494165402585de 0x175c54b8152809f 0x120433586270b72 0x19e576869f0b06)) (q (w 0x19c0ef88ad02e5 0x19e45b83ed0462 0x189c2dc89c50b45 0x1c43358b7c80e3) (w 0x1c5414d804f04be 0x13e3b2875d0eaa 0x13c34f81e90591 0x1d7403388b707da))) (q (q (w 0x1d8c0f287150eaa 0x1b3c30f82ee809f 0x94177804f00cf 0x4e02980210026) (w 0x9c45fb82210ad5 0xa1c09a40258822 0x4a027c8a51206 0x9a4506401388f6)) (q (w 0xb0c6344053840e 0x1c60c981ff017e 0x1d1c34d8cbb0f49 0xbbc149829500e2) (w 0x1d1a038c1050f26 0xacc038408b99a2 0x175440c40718026 0x1f3c30e82ef1922)))))) (q (q (q (q (q (w 0x23e00987470ce2 0x1d1c0478cad0f49 0x23e009870505de 0x3332073c10916c1) (w 0x23c13488e30202 0x1e92047c013000a 0x4063a38cad056a 0x23c08082b515c5)) (q (w 0x1e4c17780710e0a 0x23dc11f40718026 0x4062cf8c52811f 0x22e3a3827d0115) (w 0x4d42e985fd18ed 0x20fa08ac28104fe 0x79408a804f015e 0x1e4c038875b0116))) (q (q (w 0x4e23d801305de 0x234a027c2771135 0x5ac5df40719166 0x45610782928117) (w 0x1d7a08bc86d0e19 0x1c43454173860e 0x8ce262851103d3 0xcfc5a9423586fa)) (q (w 0x31fa12fc59f09e2 0x201c4f5427d8ed2 0x196432a85b91092 0x167c4db827c8543) (w 0x19f41278c6a84fb 0x125c24e89cb112a 0xf8c1f6877504fa 0x1db45ba82a10796)))) (q (q (q (w 0x2fc1e1877102d6 0x11ec3b5427d8e7e 0x40213ec27d0587 0x18340c98849100e) (w 0x2fc0b5823f011e 0xddc32288d28203 0x192c4e582f10cf6 0x25c29b8399092e)) (q (w 0xf941ca810103fe 0x2dd41e583cd07d6 0x11ec3b582a1017e 0x9f43bb85710ee6) (w 0x1ca43b687670ede 0x406009873f0ee2 0x15a213ec1ff047d 0x9f414842a18a8e))) (q (q (w 0x1d4c0cc877684fb 0x1da40ccc5750ae2 0xc7e2a383ce85e3 0xbc600982f10ee6) (w 0xbc424d81990ee5 0x40600981010ed2 0x1daa0ccccbd0ce1 0xbc63ba847b198a)) (q (w 0x1cfa193c1610975 0x4c080876d05e2 0x15d402987528203 0x14e00981010ee6) (w 0x3044471873510a9 0x20b43bb85730ea6 0x40400982710ed2 0xcee1be888485e3))))) (q (q (q (q (w 0x64c12f4385815e 0x97e2fe8849038a 0xe5429785390ff1 0x97c3538655078e) (w 0xf0c1c2824b02c2 0x97e1f68771060e 0x1dc418383c30675 0x19ec32289048677)) (q (w 0x2bc12581610962 0xc1c12f84970676 0x1db413483ed0ee2 0x40402982f10eea) (w 0x4c16180130e52 0x26dc076831680a7 0x3b61388a0b0b3e 0x31fc27d821d0b31))) (q (q (w 0x18a44458271048e 0x12d452c425f8ed2 0x1da401280ed04be 0x3b65078776804b) (w 0x285a12fc5730ea5 0x4c01280ed0936 0x160808053000a 0x174455b886f14ad)) (q (w 0x2bc54881370b22 0x304c1a388990346 0x1d4c3bb88e310aa 0x40450585750ae2) (w 0x1dac1f6877300a6 0x4c3b680050eea 0x962ba8752800b 0x11ec08082690009)))) (q (q (q (w 0x238c64b89b8800b 0x185c3bb85730ea6 0x126c08080131416 0x97a076c053000a) (w 0x3b430b877716e2 0x1424d80130202 0x30043b1400580a6 0x9cc54c40138ebe)) (q (w 0x3b610e8ac080a7 0x165a080c2ad0e4d 0x312a178c54b07fe 0x1e74381831788a2) (w 0x1c1219dc0af0192 0xd421c2c13d196a 0x1b1437e876508a2 0x2a64002439d8e7a))) (q (q (w 0x3b424d87b287d7 0x15d43a887b71096 0xc5a1ffc37d0ae6 0x1cf437e8765017e) (w 0xb5c00f88ab07fe 0x1417782db03ae 0xfac5b3847b07d6 0x174c0b58cb6862f)) (q (w 0x28dc24d8be287d7 0x1c3c3db80f501da 0xe742b9857515ca 0x121ffc47b003e) (w 0x51c0fd441782de 0xc5c20b80050893 0xfb43408510882f 0x1fec51b88e502c6))))))))) (q (q (q (q (q (q (q (q (w 0x112c22785d311be 0x170405f835101ea 0x15cc5b587510e1e 0x11ec00f839d06fa) (w 0x105c1ff82d503ae 0xbbc18b8147027a 0x130c286401f800a 0x13b43cf84f31702)) (q (w 0x64c0b0816b0602 0x7040e18a37067e 0x17f43de8b5b14a2 0xe1407a85d311ca) (w 0x1d1c3ad87050d9a 0xc5c09e8147003e 0x7e00282ef0b3e 0xc5e2ba85730f6d))) (q (q (w 0x9e18b80270ec9 0x14421a8c5730eb5 0x3d452843858b9a 0xe762b986d70e1e) (w 0x7e0028273003d 0xb52080c1470201 0xab41ffc2d70892 0x14139801f000a)) (q (w 0x75c46f82ee803f 0x182c0e14417815e 0x105c124445f81ea 0x9b434c821d02c2) (w 0x2e6a20bc005003e 0x2bc070833b0ca6 0x9b4115821d0492 0x1afa239c147027a)))) (q (q (q (w 0x14360f386c501ea 0xaec20b847305b5 0x2d9c002801f04da 0x1d6220bc0050576) (w 0x4d435b84739916 0xffa294c5b71086 0x1400f826d082e 0x58446f889287ff)) (q (w 0x91c504889f015e 0x75c10384178492 0xffc47182ad05aa 0x16002801f04da) (w 0x154400fc19d0b2d 0x1b6453986e087ff 0x154e23981348a9f 0x105a2c3ca290a9d))) (q (q (w 0x75c103824917ea 0x161c658441785aa 0x2eec15d82f1082e 0x168e23e81bb000a) (w 0x142d182bb07fd 0x11ec133847d0376 0x168e1fe876287ff 0x16e42eb88650385)) (q (w 0x17060dd81fa8b77 0xaf416a82d70282 0xffe1ff82670b9b 0x27922f2c26705ad) (w 0x171c06e460b898a 0x182416140dd8bae 0x6ec00286e3197a 0x291a161c3ff08fa))))) (q (q (q (q (w 0xff43ba860d84d6 0xffc37182c307c6 0xb0e23e81bb000a 0x1ee21ffc4c50ee1) (w 0x1b82307c6f507fa 0x182437a45a38b46 0x11f423d8bba8c33 0x192e23d85528c3f)) (q (w 0x1a7623d8c850f39 0x120433585d70c95 0x1824370464b8d3a 0x19ac2eb86190ae6) (w 0x1430f864b0c33 0x1c3234fc47d0376 0x16ec33546a188a2 0x11ec36546a783ae))) (q (q (w 0xdfc08e46ad86fe 0x2b9416b8141023b 0x6ec002861f090a 0x1bde16b814108fa) (w 0x16ec35686950bf1 0x47457245f983ae 0x130c570411d890a 0x16ec34a811d1796)) (q (w 0x75c23e81bb000a 0x1a9c37b85f90786 0x99c16a82d70282 0x16ee2ba86f0823b) (w 0xfbc54685f98dc2 0x6ec002858707c6 0xf0c2c38bbb08fa 0x161e23e81bb000a)))) (q (q (q (w 0x1a9c2c3869d1379 0x47613382d5023a 0x47608e81bb082d 0x105e37a83ef0f39) (w 0x4722c3c6a10f71 0x13f45f4411d84ce 0x13341e9842305fa 0x28343298569096a)) (q (w 0x87411586990492 0x11f40dd80050b3e 0x114437e469d823a 0x28429983170eca) (w 0x192c24083c301a2 0x11f40dd80050c3e 0x8ac1248a090d3e 0x1a7408e82b9043a))) (q (q (w 0x476133811d055a 0x1dda30fc5730ec5 0xb0c08e825f84be 0x114459586fe8c97) (w 0xfbc4c486088d3b 0x14371847b0ed6 0x1ddc34e847d0376 0x47632582c3023a)) (q (w 0x1852161c37d120d 0x12dc50b464b8576 0x168413786a30c56 0x1a7e27189928d3b) (w 0x344380809d0432 0x150c0ce864a8433 0xb0408e8a268d43 0x1ab61f78a288d4f)))))) (q (q (q (q (q (w 0x2afa37bc26f1515 0x11945d3829314ca 0xd418c47bd820a 0x32fa40ac24b07c2) (w 0x111421e80ef088e 0x20b61138532904b 0x109c1ea88791611 0xf7418c810b0622)) (q (w 0x20b41208c4907c2 0xe842d081f9144e 0x21b6513823690cb 0x21e60dd82c1023a) (w 0x2f84137847d10c9 0x364160811d10f2 0x289c31548658d5a 0x6ec432887984ce))) (q (q (w 0x183a432c2c1023a 0x1b4a43fc5a30ae6 0x15cc3dc488586fe 0x2d1244dc7631133) (w 0x22b648e88a5806a 0x2a2a432c865004d 0x23a613388b78376 0x2832432c6a710ca)) (q (w 0x1e72475c26f0512 0xe8440a48f58ae2 0x10fc02e88c6902b 0xe8442f8a0d104a) (w 0x23de22380cd015e 0x2e5447cc0af0585 0xf841968426920f 0x99c483442787ba)))) (q (q (q (w 0x23de47b8c4a924b 0x11f40dd88951776 0x2bc1f182c1023a 0x20545dd492f84ce) (w 0x24c61f1847d112a 0x2494353892f04ce 0x219406c82c1023a 0x247e15d891e924b)) (q (w 0x19842408447141a 0x6ec05781370f9e 0x120466e866a925f 0xaec5e8844703ae) (w 0x9241258161123e 0x24be133891f925e 0x168c49dc5750f69 0x257c1378a4692bf))) (q (q (w 0x36449783e307fa 0x2196353892510ca 0xac460784e30a4d 0x23a635388e889c7) (w 0x2192492c4471499 0x1474330486591d2 0x1bd228ec37d090a 0x2194474c6e10ae6)) (q (w 0x257e0608994925f 0x584286c50d0385 0x16e42eb824b026a 0x1214161866b015e) (w 0x1a9c0dd88ea9313 0xe2c0f3851091d7 0x22941254995898a 0x29f2452c0c907be))))) (q (q (q (q (w 0x8d43d949b98376 0x26e211ac5730f72 0x26224dcc92f027a 0x26524c4c9b906fa) (w 0x14a436587970d26 0xcec1258181180a 0x4740dd889b07da 0x24bc1f186a70582)) (q (w 0x9c4c489b911d6 0x51c4b38a0c8677 0xcec35381bb125e 0xcec13688e88677) (w 0x99c2e6833b90ca 0x22541f1854e8a53 0x173629488650676 0x2eec49880af11ed))) (q (q (w 0x11f40dd8a270a9e 0x14a419d82c1023a 0x1b842dd85cd10ca 0xa722a7c26710ca) (w 0x32440a429d84da 0xbac445864a8b77 0xa7426684b30a5e 0xa761368c2f0a86)) (q (w 0xc043cd83e306bd 0x19841b888d3090a 0x4d42e987cf1092 0x3d451387b106fa) (w 0x14a414e87630e1a 0xb0408e85a10a9e 0x9b448344b38676 0x239450c45cd8a9e)))) (q (q (q (w 0x2aa409a89bd0ba6 0x1de43ca879706fa 0xfd41fc83ed08e6 0x12cc29485790b9a) (w 0x16ea239c33b0d4e 0xb0408e847304da 0x1eba239c6a70a9e 0x24143af44b3920a)) (q (w 0x4d2259c4b30aea 0x58454c81470a1a 0x175c09b80af0496 0x32c2286c26d0b72) (w 0x1a9c28686470966 0xcec294854f08e6 0x22941f1891e88e7 0xb0408e81bb08e6))) (q (q (w 0xcec353854f04da 0x11ce49d87628677 0x17aa14ec29d0b41 0x4740dd86f510f2) (w 0x12ce19d88650582 0x1b02286c1bb0ded 0x2cc44ae4529855a 0x1a9c45b454f949a)) (q (w 0x12ce19d84b304da 0x16ee0c980ef0a81 0x75c1038c350526 0x12cc19d82b11742) (w 0x7ec5d0433b84ce 0x1b841f787588967 0x109c51f8b088b9b 0x3012325c3a1180a))))))) (q (q (q (q (q (q (w 0x6ec3e0469388f6 0x205627f8af48d4f 0x2fd2432c59f12a9 0x140c12c48a5813e) (w 0x119e2cf846684b3 0x1a0a2a7c00f0a9d 0x128c27c46838942 0x13e60ac89688947)) (q (w 0x1ef245bc13b1919 0x10cc14a47bd856e 0x18e23b806291d7 0x9a2e7c5010b9d) (w 0x13ec4f3454f8a9e 0x241e2a78b7a91ef 0x168248fc37f06dd 0x7ec5e8492f89b2))) (q (q (w 0xc0419e49318576 0x25561338a989277 0x192e1d0864b0631 0x144429e82630711) (w 0x98e2ae85630a16 0x319a1c4c5750eb5 0x2f8c46149678676 0x25a62b88a270dea)) (q (w 0x23945138bef04c5 0x4dc2e885d30fc6 0x1c7c37881e70166 0x25a43c387b70da6) (w 0x2022131c5e30402 0x178c131820107e6 0x98e4b3814d0296 0x28322a6c1050a99)))) (q (q (q (w 0x1e9434d8a2704ce 0x5ca4b4c33b0376 0xf2c5f1857310f2 0x13fc09b85d110de) (w 0x30fa4c4c5a10376 0x2cc37a857310f2 0x1ee41f986f4932b 0x262443c8bb30ae6)) (q (w 0x25a40a581bb132a 0x21e43ac496984c6 0x6ec4b4879d0ae6 0x6ec498426384c6) (w 0x7a60f48b5690f3 0x12ca3dec7bd02a1 0x98c0dd87bd04da 0x25a65af86ea8f7b))) (q (q (w 0x1e7c3de81471776 0xe2419d8793144e 0x98a3dec33b0f42 0x1ef63de814d10f2) (w 0x1b4c43cc5750d89 0x26e62ba86e09313 0x1baa4ddca270f3d 0x27163c98bbb1186)) (q (w 0x2d6c38280f5146d 0x1d6c4e28147106a 0x1e4c4dd84e3060e 0x1ef42d0833b0582) (w 0x85c5d1483584c6 0x138429b843f087a 0x26ee1ca8459087a 0x29b41e683070f61))))) (q (q (q (q (w 0x4dc2e8886f1376 0xc1c5aa49bb8166 0x1af437786e101ea 0x2f024ddc9bb0db2) (w 0x174c26289c583ce 0x1e6c36585530f2e 0x52c51384e31376 0x168441a8145029a)) (q (w 0x1bda131c2630f7a 0x15d42d0875b09fe 0xcec13181bb0f42 0x154e05989b089c7) (w 0x6ec3d2869d06a1 0xd4619d826309c6 0x138c1a8829d0d41 0x98a14ec26304de))) (q (q (w 0xd4651380270a1a 0xd4414e814d1261 0x212446943518376 0x14441c086c489c7) (w 0x130c222833f073a 0x252c5ef8bb70a56 0x344006810b16c6 0x5845d8824b042e)) (q (w 0x1a740a2826f11be 0x265409b85d311ca 0x53413181bb0faa 0x79c36b400d853a) (w 0x2f821cecb470ae6 0x1a740a6839d001a 0x6ec131829d06a2 0xe76175852e801b)))) (q (q (q (w 0x164c27d84d51296 0x168444a85430916 0x98c1378351001a 0x99c2ac400d853a) (w 0xcc214ec00d04c7 0x9a1a8c4930cea 0x26a424a429d853a 0x14ae1c487a08a1b)) (q (w 0xa7600689550539 0x179234ec38111a5 0xe040f445e5801a 0x7de0fb877883d3) (w 0xa740dd82cd10d9 0x3600689650bca 0x1fe214ec4590925 0x52166cb9d0fd6))) (q (q (w 0xfb43ad45e58426 0x2f1c17746a18eb2 0x13aa006c00d0f7b 0xfb43ce47eb8a02) (w 0x292435548358f4a 0x1e406d856290db 0x171c06e87e3026e 0x2d5c34a868d0bae)) (q (w 0x1b4c5f780db8702 0x36c36b40dd8de2 0x3742b886f517ce 0x3762b887b881b7) (w 0x319c0a680db0bc5 0x15640eb80db8676 0x5340f384208bc7 0x178c16d80db18ce)))))) (q (q (q (q (q (w 0x36e17782670676 0x52210c1e70da1 0x99c6088c1f0e6a 0x3406d821503f2) (w 0xb9c17b898a81b7 0x1a361808a668bc7 0xbba06dcbc701b5 0x60401a8aeb12ce)) (q (w 0x2f1c13680c90496 0x36c1368bf7042a 0x24c601380db801a 0x259e4988bc7046d) (w 0x262e36b89c50ba5 0x20b406a8241128d 0x9060fc875b0742 0x20b620383330929))) (q (q (w 0xe8406a87ff13ed 0x259c2b98240928f 0x2f1c177833b001a 0x32d2120c0db1262) (w 0x251a4b3c14d1316 0x1c3c3d28967105a 0xcec1208be70eca 0x24c45e382ef03f2)) (q (w 0x2c62006c0db001a 0x99c19d87a5028a 0x345e382ef0482 0xe8421e400d944e) (w 0x90607a8b5481b7 0x2a2a416c2671631 0x341588bd105a6 0x14aa131cbc704c6)))) (q (q (q (w 0xbbc19d81fb029a 0x344aa826317a2 0x99c11b800d0576 0x8de2ba875e801b) (w 0x1a82131c5750ec5 0x14ac23983ed195e 0x259e35087629263 0x10f2006cbc70019)) (q (w 0x289c006498b88b2 0x91c0e38290801b 0xbcc17585e2932b 0x265610389948bc7) (w 0x26ee1d083471049 0x109a4e2c06b1905 0x85c0658533077a 0x229a10bc3a50e76))) (q (q (w 0x98451243a58196 0x109e336885512c2 0x11f45dd82ef0a9e 0x111c62549e5801a) (w 0x2bc050892713cf 0x27ae60c85fe924f 0x249c1228161038a 0x84c08382990326)) (q (w 0x11f45dd89e505de 0x20641ff8562924f 0x19ac33186270fc6 0x93c177837d090a) (w 0x2eec0068027124e 0x41c57943ff88fa 0x9c1ff89070426 0x241e0c0896a87ff))))) (q (q (q (q (w 0xffc2d085010432 0x8430c8b7c8433 0x11f45dd8219001a 0x2a445a684fc8433) (w 0x127408483470346 0x84c065887c87ff 0xbbc1ff84268c33 0xff42f5860e90fb)) (q (w 0x864006861910fa 0x1cd421345eb978e 0xff439a89608c1f 0x140410b82ef0c1e) (w 0x3423e85eb0b42 0x306431245eb8432 0xd1c05788248c1f 0xe8410b84270c96))) (q (q (w 0x9c006847d1536 0x2f1c2f582ef0432 0x29da10bc5eb10fe 0xffc5bd42198302) (w 0x306060821887ff 0xb2210cc21707fe 0xa4c1ffc29b0c1e 0x8665e382188bd7)) (q (w 0x15ee2be857b1145 0x30439a81f90029 0x85c10c85a10a02 0xc62325c0270433) (w 0x15fc45148258742 0x15ec3af82cd0b02 0x8d4010457b8ae6 0x1d9400680c9046b)))) (q (q (q (w 0x2094006823490fb 0x7942bd876510fa 0x192c00682ef04be 0x8d65e38219042e) (w 0xf8c1f68aa70041 0x85c10c864b046a 0xd1c5214217801a 0x2bc4928c4a8433)) (q (w 0x1ab43b5423590aa 0x8d637182350196 0x29341a389a11521 0x8d442a89070346) (w 0x1daa12fc8550212 0x1dcc12f86190a3a 0x1dc42628235120e 0x215211ac6e307fa))) (q (q (w 0x3411a80c101ce 0x1cb441040c1842e 0x2bc073c1e506fa 0x79449288a2846b) (w 0x97c14d8ae884bf 0x17aa12fc0c105de 0x3412f84270426 0x15ee17780c103ca)) (q (w 0x15ec0848107084d 0x2402213c2ef001a 0x22cc410457b8536 0xc040f2837d06e2) (w 0xf8c23e8bbb07be 0x3041778427046a 0x64c14d8902846b 0x862213c2990526)))))))) (q (q (q (q (q (q (w 0xa4a10cc9df001e 0x97c49983ff0bca 0x97e17780c103ca 0xecc31943ff8212) (w 0x19843fc8a330902 0xe0c1c387e30c3a 0x4cc3fd85d10f9e 0x236c28e866e8707)) (q (w 0x13141c180af120e 0x197c30d864d0d12 0xffc08381050cda 0xbbc060825f01de) (w 0x97e5b082168183 0x236a1c1c0c90abd 0x97c0848383020e 0x30611a80c107da))) (q (q (w 0xb0a11ac7db0591 0x2bc371825f87fa 0x2bc177800d01ce 0xe5422387e881cf) (w 0xfb41a384450882 0x2bc07380c90042 0x2b62073c0c1001a 0xe1e26281e506fa)) (q (w 0x120437f80f51551 0xd1c220844708ca 0xffe2ba87728767 0xecc1f680211892) (w 0x111c4da43b38ea6 0x79426283470882 0x233c451451d85de 0x2c522afc44708ca)))) (q (q (q (w 0x157c22085eb867e 0xe8461c461b83ca 0xf8c1f6802107ba 0xecc28e875f0c36) (w 0xbbc10b800d01ce 0x32445340e78182 0xfb41fe80210dc6 0xe9c3b943b387c6)) (q (w 0x2c5419f8575088a 0x3442a87530766 0x38a1d9c0e70182 0xe1c177451d8276) (w 0x178c1d280148c37 0x186c1f183ed0042 0x822f1c47d001a 0x157c1f183ed0e76))) (q (q (w 0x15d43d783a7087e 0x342f1875f0cda 0x79407380c1042e 0x1b8a073c2ef0766) (w 0xfb41fe8021154e 0x15d43b9898507c6 0x821d9c75301de 0x178e1f183ed07ba)) (q (w 0xbbc06083870765 0x329230dc0e7001a 0x794077861b119e 0xbbc06083b30206) (w 0x17e230dc0e7001a 0x192e05780c91376 0x8432588ad07bd 0x186c1f183ed07fa))))) (q (q (q (q (w 0x2c4230dc00d0182 0xe1c336855f0bd6 0x25822afc2ef03ca 0x30ca2f5c09d0706) (w 0x17ac2f180a50742 0x157c1f683fd0042 0x30407383b30c36 0x1682060c00d042e)) (q (w 0x6844e040e789c2 0x3021d9c501042f 0x84c14c40c1978e 0x22cc33b455f833e) (w 0x32c59945e38cc2 0x186e232843e8bd7 0x2712325c3070f99 0x1b5439c865f8a02))) (q (q (w 0x211c0eb81f303ca 0x111c232870d06fa 0x15cc1a387b90882 0x8663ba82190ec6) (w 0x157c39c81e5084d 0x1dd410c86910426 0x26f233bc0c1001a 0x1114223833f0bc6)) (q (w 0x19dc23983a7087e 0x1ec43cd82190d22 0x1ce210cc00d0182 0x189c16481e5178e) (w 0x293422389bd0cd6 0x11ca2f1cae90536 0x18622f1c5e30e22 0x312423946198abe)))) (q (q (q (w 0x178c34880cb0c32 0x3406087750432 0x41c08486908433 0x2bba2f1c2190182) (w 0x18660f288d30c8a 0x75c25887cb0591 0x7540e8849702c2 0x186439c8501183a)) (q (w 0x1e6c1be83070df2 0x1ec43d587210462 0x251405789ba8c33 0xe8448a843d05f2) (w 0x40c386829f0c32 0x1e3402e805500b6 0xb1a081c00d0eea 0x93412781610c96))) (q (q (w 0x343ba879b0492 0x125c14f83190f62 0x29407f85370e1a 0x40c34880a3013a) (w 0x1d8c23985730f72 0x3043ba82190bc6 0xba400a40c1801a 0x3fe2af819f09e2)) (q (w 0x2c3a081c7010631 0x15cc0b942198442 0x114437f429f97c6 0x1f74335455f8eee) (w 0x28c05285368bc7 0x18661dd89f6814b 0x22fa1ffc3ff0ea5 0x88c122464b867e)))))) (q (q (q (q (q (w 0xbac17383d8848b 0xbf41ae83308cef 0x20640f2885a86bb 0x1c461a3843c8d13) (w 0x11fa2dac5b50ffd 0x189c35c47398802 0x1f2e0f98a4e8e77 0x18523e6cc8f0d85)) (q (w 0xf623edc543133a 0x3174276432b8656 0x39411280ea8fbb 0x896221873e81d7) (w 0x1fa63b88c450e7d 0x2086017802b07bd 0x53a412c5730eed 0x2c43e948478192))) (q (q (w 0xdfc654485b98b6 0x21fe1c7849490fb 0x27ca453c0b11895 0xc4440f48ad871e) (w 0x236e4358132919f 0xda480c0cd15a5 0x53443f492582c2 0x249e203846a90ff)) (q (w 0x2d5a4cec1f10595 0xa6c5b749a18d2a 0x1eea4ddc2c703ae 0x18621adc36506b6) (w 0x22844de43b7876e 0x205e40b8b568c33 0x205a435c86b026d 0x21aa450c6c70d4e)))) (q (q (q (w 0x26ec16549c18162 0x277e0b589c09377 0x2796058825b10d5 0x27ce56d805b181d) (w 0x20fa3e8c2610fa1 0x2de41244a0f8536 0xac0ea4a25840e 0x28ce1098243002a)) (q (w 0xe7251bc02b1835 0x1abc1e3439d85da 0x28fe0b5808e8d5f 0x24ca438c8710799) (w 0xb40c1485d90ba 0x290e244856a805b 0x293e3a28c450f2d 0x18d2346c68d06e1))) (q (q (w 0x229a52bc3f707f6 0x9641774a7388a2 0x3164163824f03ae 0x2a5c1254a778592) (w 0x180434a81610bae 0xe2c03c4a8596ae 0x2a2e45d8b529513 0x17aa54ccb4909a1)) (q (w 0x65c09b45eb88f6 0x6d400c818c832f 0x1e409a8093008a 0x2ce200cc13700ee) (w 0x24c024801d030e 0x4dc09a81c30382 0x16ba0c6c5d70b72 0x704049801d0092))))) (q (q (q (q (w 0x1fc409b81350386 0x2c08141b58f9e 0x16be0c786828207 0x13cc2c485990f6d) (w 0xb222c4c4470536 0x63631382cb031a 0x2a9e31385b902a5 0x9a554c45b0925)) (q (w 0x2edc0064aab974e 0xd8e1b18a90955b 0xaf44c887d10ee5 0x1bc43da87990536) (w 0x105420984011302 0x2c543d04413877a 0x186c19f80ef0826 0xbec1f18789122a))) (q (q (w 0x2842209c3b51556 0x1bc43d087b50c1e 0x1e2420287ff0806 0xf8c58a461b87c6) (w 0xdba3e8c7a1067e 0x4dc2e9884917fa 0x1a3c4a84a118166 0x17443e787e30c3a)) (q (w 0x2844378468f84c2 0x1f442498143027e 0x104c33a833f0f32 0x1f8c30e8a6e8ceb) (w 0x20ca508c5d10f9e 0xd142014a6f8bae 0xd143ff87d09557 0x9a33ac7890cea)))) (q (q (w 0x183c40c47d19812 0x2ade05882c28c1f 0x1bc43d0800d0e9a 0x13ec20287ff0806) (w 0xf8c3c482bd0b32 0x104c33a83310fa2 0xa6c49187f6957f 0x1ed4130861b06fa)) (q (w 0x1ffc20186f10f42 0x186e1f18789080a 0x1dcc30d82bf17a9 0x19d43e88331157e) (w 0x23dc17f44138826 0x11ec21e84410736 0x1e8230dc7891116 0x19d61ba837d091e))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,123160269013145),(3,14647012050793696149510),(6,136354341593271),(8,16913031354),(9,113648177664765879021682744),(12,47525417912335124519379732266924392465),(13,3210026235790281293849),(15,626472924513693461712236642456),(16,117660630597718),(18,105565599457344),(19,16913416378),(22,126456052375695),(35,117660227911766),(39,136905506881689),(41,139101174235289),(43,1071953480082833547),(47,133605092581515),(49,1139534413803290777),(51,11677474875),(56,227056064061520),(69,13208337187767973240879),(71,2029367053930761338902),(74,103375628089503363965288518),(82,133605830647955),(96,9150621010532305518689),(105,117659959230615),(106,15101214925),(109,1094496770007425226),(110,138555109081203),(115,15235530955),(117,972865490711134344),(118,16309305533),(125,163425615864559321056148537350),(126,7896048723000072126550),(127,589327769908555775917138460806),(128,106115422691473),(129,69521425950584441463292051),(133,102265051635847),(138,133603280773274),(139,9150404801458388541468),(142,1004403328727646255),(144,8597191663976556691608),(146,138550948528144),(148,122060152815702),(150,9187478466036227449016),(151,252231819058167830),(152,396364600662245398),(169,96725208226832054089023535),(175,122105197422659802124009501),(183,139101174431920),(184,10847144907794660253702),(185,1035930174715650106),(190,71939609680754869359984774),(198,130869909619371662828232738),(202,1139544311153205436),(203,26391433527318),(204,53332220239927),(205,1342104577746755594),(206,75264635291046463315312792),(216,1292624905967648790),(218,15238852613418789494818),(220,133055269281878),(222,53332488683542),(233,586850076478031976435410927754),(244,468430991934226449),(246,1441187618577784849),(248,1116992773347090489),(251,188030850195478),(252,1990851),(256,138554707198038),(258,1378164162030886930),(267,130857051742347),(268,16980345011),(274,9150449851754151936057),(281,544992185599787056),(282,2398346971951317467174),(283,126456320385126),(288,38486866632721),(290,851280946833703062),(300,8523269561548874842287),(303,66526963245078),(305,136351925076083),(306,297135834677153674679864803352),(318,93698687838172068329078806),(324,136904634204339),(334,1139534415682732192),(335,1135033562417520711),(336,136905507012792),(337,7084252354570109820987),(341,307039355139028683867243692060),(353,6510280726),(354,16980476089),(358,4464634542775027302448),(375,1425454),(376,1139544311354327223),(389,139104530219195),(390,12027736550504451858438),(391,1040449725516693654),(395,16913416251),(396,8486502191235264069766),(397,126458200121478),(399,16712098018),(400,102816619372694),(403,1117023564975587367),(405,8191327264458147504329),(407,133606300901577),(408,8929224051753341321418),(409,133605092892873),(411,1585335794821365789),(413,106115153797167),(417,181424519471114),(424,599230989282822655898690420896),(425,130857051906218),(429,121509793718447),(430,8929291606847666176205),(431,133605160050886),(432,121510599205058),(433,1089986022547734698),(449,6752197464743073595478),(450,157786898563120),(451,4464575989931550711855),(452,123157785501792),(454,1013426478418247825),(459,1540294300318351379),(460,1522279351851835410),(462,16376553667),(466,999917878961954963),(468,1089988771796639890),(473,15168037003),(475,69521425977623634031214786),(479,136905506832571),(487,136905574211810),(488,194071050715184),(490,121509458231453),(501,1292589721595535402),(511,133053793386560),(513,1121515618656944322),(514,977399330331181209),(521,8929224051753542197362),(523,9298122867041077305433),(528,1035907085977919535),(531,6899884008967802060847),(545,1116998270905163831),(548,869292046539825305),(553,307039356319737415769300418588),(558,9335147000266197999803),(559,2176931999320914501654),(563,67404772608979124358602918),(564,68010268680575800996765841),(565,1139534415615557826),(566,75263934305757314929655965),(569,136355683713144),(575,1139534415011578050),(579,133056008208589),(588,23757471843),(590,16242229475),(591,124804368777350),(593,37480722217142522764345388),(594,12550791322),(601,9334921798841802277008),(604,130857454854339),(605,1117023564975587494),(613,13282196222757367775272),(625,233653133828176),(635,73148129617964379319517330),(636,247607957310063223079140941863),(642,391843957598208026),(644,8302034753245873905809),(646,68010268644552503817666713),(650,13208395741161340067878),(653,7626953570371634206016490371997718),(654,55616380669045303128760456),(658,4464630036426218209367),(659,139104530219191),(660,1121502422638190752),(661,133055940870240),(669,122610379088057),(671,102816619552907),(672,26391433527322),(678,106115422896285),(679,1135040161904246923),(681,1288077326143430681),(684,106115422945440),(687,9298023790046486437952),(699,224308694499386),(701,226512079429680),(706,9335151509363584729282),(707,9298275991627162722397),(708,1089933789302071357),(709,202325776408593),(721,9150422813660022513722),(722,4464580488031405129753),(723,14499438098204019736582),(724,1747451633954258978),(725,282280554242609088729612304402),(726,14942159955973048975366),(727,36271648864101102482980898),(728,1842027226129039394),(729,3449143),(730,76472860116369694061633730),(731,3514655),(732,3547439),(733,94018646442031),(736,11879448623),(737,3481873),(738,3514641),(739,3547409),(740,138548666589208),(741,12550619182),(742,7896044216647773003834),(743,842269348726972551),(746,9150593972441799458873),(747,3547423),(748,1121530463271854264),(749,1787984030600593442),(750,1805998429110075426),(751,76473745668180420343644348),(752,219910647988282),(753,194075681103928),(754,7158178974346951868550),(755,1139547610358939831),(757,1035946124077326470),(758,3186987),(759,3219755),(762,222109671243834),(763,828762948495417479),(764,133053390454808),(766,3481903),(768,468418344933253158),(769,3186995),(770,14315123807345938333762),(771,1819518576525467666),(772,19193847833),(773,4464575989931550572561),(774,139104932790455),(775,436897546729095215),(776,3547447),(777,8228094636420488282251),(778,1139547611231649980),(779,139104530260151),(780,20334780508),(781,76473487332688697566494834),(783,136351925117048),(787,3547457),(788,1121523314298642585),(789,8966153550553824026798),(790,3187015),(791,14647165200672710262850),(792,3285347),(793,14942313105852063088706),(794,15052993570294320398402),(795,3318099),(796,3187019),(799,2941263),(801,5369315354),(802,3514703),(804,3187027),(805,13623672858),(806,80273610948675),(808,4464634536726975152184),(809,1121530462130938039),(811,3514711),(813,1612380482799722566),(814,139104932790425),(815,96768768483467),(819,1842027227538399266),(820,122060556353741),(822,1035908187906162790),(823,1089951383434608754),(824,19193847863),(825,19193634875),(826,8929224051753474736209),(827,122060287959235),(828,12618099930801560543254),(832,36271648796553706417479720),(833,36271648864101101610532898),(834,102816082608270),(836,35737886384166),(838,12323424959116941590551),(839,86749762600709384632279065),(840,1116972981198831736),(841,133605160050823),(843,995407130697097394),(844,12685074598),(845,1008906933858443360),(846,183625354764305),(847,8966194095595055407275),(848,8265105217604838694970),(849,1094477526137757862),(850,133605092835482),(851,105562780344367),(852,1441218405574606903),(854,6510272537),(855,31435871780660690543067206),(856,9335174031209475530946),(857,1135037963149484234),(858,931042135182645055383241498685),(859,106394770402078996147478615),(860,1441187618846343197),(861,95667175825457),(864,1121502422705299616),(868,122060555894859),(871,11677474865),(891,9187514482737074856110),(892,436896997980028953),(896,1035943925054292115),(904,122060556353675),(908,4464634531228745654297),(915,106115489857689),(918,3383318),(920,1103505068974784608),(921,136905507012824),(922,133603213631627),(924,9335065930524633137346),(925,1950094376739209245),(960,23018946630),(989,129755929600175),(990,1818670),(991,1639378441399271468),(992,105564794388529),(993,183624952004678),(994,133605830877331),(995,111228259737975696661471312),(996,3383655),(997,202317387800593),(998,13577623372554228473910),(999,3383583),(1001,21542158358),(1002,1121520015226888345),(1003,1117019166458323040),(1004,9150621011629736509529),(1005,1139547611231650008),(1006,1135037961538453645),(1007,157784281120816),(1008,102816283074587),(1009,3449209),(1010,3088705),(1011,1445722008624889912),(1012,69520318997255801788555286),(1013,129757540114602),(1014,133606233923782),(1015,8781690611216795689130),(1016,3383599),(1017,9187568543526802768066),(1018,4464575989931013767193),(1019,4464634536726706651192),(1020,1693419988130259032),(1021,436897547735482390),(1022,2891798),(1023,1013429227600052418),(1024,16309305554),(1025,1135037963149344970),(1026,116561857282242),(1027,3481959),(1028,138554706690072),(1029,1103514963975757970),(1030,3023183),(1031,16980345037),(1032,309521583406453126157295878199),(1033,3547162),(1034,133606166577322),(1035,468400752680026129),(1036,175926222979119),(1037,157783073046566),(1038,15973843139),(1039,8191322754810400415879),(1040,999917878961627271),(1041,8965991420966902775942),(1042,138551350526011),(1043,999917328803635350),(1044,1892577),(1045,4464598511777978187824),(1046,106115154313373),(1047,75263934305763912670789792),(1048,4362559535),(1049,19193585689),(1050,9298167937122211668057),(1051,995401079087431744),(1052,1013430875457847450),(1053,1139547611231568050),(1054,2629654),(1055,35738154827798),(1056,963850593868234838),(1057,3514721),(1058,436899745752350767),(1059,64986847178257875573334160),(1060,3481935),(1061,3800421136335905357871),(1062,436899746758737942),(1063,106663165255814),(1064,86322065752122),(1065,1134987379708313724),(1066,864771402066083904),(1067,1008886590141939808),(1068,837749804301860922),(1069,292766964819116057),(1070,122058878435484),(1071,14899970243),(1072,3383607),(1073,4612231005115496538168),(1074,8228076619823022727303),(1075,2398324453952576495638),(1076,1292563332980850710),(1077,30790016876566),(1078,3088406),(1079,3449175),(1080,1292580927314640918),(1081,1292581477405999126),(1082,3383639),(1083,47832514355250),(1084,102264246001680),(1085,1292580925569687590),(1086,53332488175633),(1087,8302034751047320739985),(1088,819735405792378934),(1089,3247018815225808371782),(1090,1089950282312065105),(1091,9150548936445525671993),(1092,1040432131183337622),(1093,139103053611202),(1094,9150593984536427307062),(1095,2892119),(1096,963876435813646394),(1097,783706608773414958),(1098,1139547611231617208),(1099,15973753047),(1100,138555109081147),(1101,138555109621880),(1102,1139516821147631770),(1103,103366643826827),(1104,7084198299829709168678),(1105,3579082729848245289008),(1106,103366643605651),(1107,53332488413209),(1108,122060220686486),(1109,12953297049),(1110,8302034751047320412305),(1111,133606502359210),(1112,292766964349526054),(1113,3383631),(1114,184174707933264),(1115,8302034738949739716753),(1116,1139547611231748312),(1117,2744607),(1118,486442092244508719),(1119,4966629402),(1120,8523265060698026549423),(1121,48384350666777),(1122,12212194982943049449538),(1123,873796744135131270),(1124,1044962120432017583),(1125,1040432130981970062),(1126,1134992872366907451),(1127,8191322754810601742471),(1128,8929061886975671803965),(1129,183625354764368),(1130,130857387450534),(1131,1612355193964904486),(1132,35737886392342),(1133,252231818252861462),(1134,8781492448984833335435),(1135,26391433494550),(1136,1035930179346415643),(1137,842274297670213779),(1138,3481969),(1139,1585333595798167632),(1140,138550948593688),(1141,995407130697097386),(1142,122059347935315),(1143,103366643761203),(1144,103366642786347),(1145,12550873242),(1146,138552827338838),(1148,10134233176),(1149,102816686727191),(1150,1693488165703065656),(1151,13872496542762679066649),(1152,8191327264457543311495),(1153,292766964349526058),(1154,183625354846295),(1155,73450729886136376067539078),(1156,13872496542762075086873),(1157,13208332681418425950255),(1158,31435871654542306642878486),(1159,130857051578507),(1160,1693419987257720888),(1161,8781695141208057626798),(1162,9335052415876587913410),(1163,999917328333758611),(1164,2398346976349900914710),(1165,544965794837250073),(1166,12282282134),(1167,183624952004625),(1168,227053110976534),(1170,7305586271207541497895),(1171,9335065932723790733506),(1172,16980476124),(1173,119311374540934),(1174,139102986403949),(1175,15906619563),(1176,9150675054829426393177),(1177,14899765402),(1178,1139544860908855483),(1179,202326045761616),(1180,4464634540575601393744),(1181,8560262142083443261511),(1182,1121520017039089872),(1183,3449191),(1184,1013431426757615810),(1185,139104933011682),(1186,8191349782456284315798),(1187,73450730057294605136232642),(1188,7084297404314104045593),(1189,1121520016837673154),(1190,16712007896),(1191,123709890822338),(1192,13872496542762007986201),(1193,1099011912292032595),(1194,139101174423712),(1195,136903694032953),(1196,1441187618577834009),(1197,96218408665227),(1198,122059885076619),(1199,101167351931027),(1200,684627416971264024),(1201,2250768520160596934678),(1202,12953452704),(1203,9150593984536695742522),(1204,8264825948796531441751),(1205,1094477526070509718),(1206,136905573728361),(1207,1094477526070542490),(1208,1013431976714641568),(1209,1657384043010334767),(1210,1013431976446304413),(1211,193520556769297),(1212,59380608016476),(1213,1094496769738989718),(1214,139103120760986),(1215,1585320401323089945),(1216,139104597319868),(1217,999917328870744214),(1218,6510280730),(1219,396364601467551766),(1220,133053390389264),(1221,1139534415682748618),(1222,122059885224090),(1223,851278746333962378),(1224,157236001456153),(1225,1094498968359362743),(1226,6936818046012461818031),(1227,8302034753246612430993),(1228,134156727935186),(1229,30790016974870),(1230,11807033199947460124720),(1231,1441220604597829661),(1232,237501491314705),(1233,307043587818360484003345612858),(1234,3579064714900986707990),(1235,869297544769020057),(1236,1013429226861772953),(1237,16443203754),(1238,53332220182554),(1239,53332219740177),(1240,157234122432534),(1241,436896997308579865),(1242,57181114957872),(1243,139104194674893),(1244,102264782872600),(1245,792353563387089416319635300408),(1246,23623114844),(1247,1612355193965133894),(1248,30790016876569),(1249,1616840650576674838),(1250,1071953480082661515),(1251,202866405605456),(1252,102815746965565),(1253,13208332681419566800943),(1254,134156727894231),(1255,2809878),(1256,48384350765078),(1257,1121530463943065810),(1258,139103389196475),(1259,202317388120161),(1260,396364600662482970),(1261,71939609680746622754275463),(1262,61057026490673648194666635),(1263,463901551636111385),(1264,193522167455817),(1265,157787166998576),(1266,66524144779289),(1267,14831853590),(1268,292764765796040729),(1269,20334780504),(1270,19194404886),(1271,136905506832567),(1272,4612122915974116999197),(1273,1094478076094898315),(1274,106114684551321),(1275,69521425955105635693035714),(1276,15906619595),(1277,1121515617918664857),(1278,999917878962176135),(1279,1121530462130856089),(1280,1121502421899804825),(1281,123708011675801),(1282,16309346514),(1283,109413756493959),(1284,101167352135815),(1285,1040432681274515591),(1286,1035929081647349934),(1287,103908211294230),(1288,86749762600709384699387960),(1289,1013431975707648145),(1290,1540287703315832914),(1291,136905506963639),(1292,61147003124509605997392493151005507650),(1293,1139547611298758872),(1294,157236001693722),(1295,1445722007819452472),(1296,1892567),(1297,71939646596776410226499778),(1298,102816619511958),(1299,1892574),(1300,53332220239897),(1301,9150657044280013029574),(1302,9335174031210750476482),(1303,1117026313754443974),(1304,9335043409776710533308),(1305,4827693862928374670001550256169098),(1306,53332488618058),(1307,8781474434036232544391),(1308,53332220182598),(1309,463924093839401040),(1310,544992186270933072),(1311,3800277004654618165270),(1312,1139540462862344349),(1313,9187577550726460014753),(1314,1139543761531543739),(1315,139104932790456),(1316,3547158),(1317,1396163716999209010),(1318,122060556165259),(1319,69521130654007139636731926),(1320,4966268945),(1321,30790016974873),(1322,1139540462862344379),(1323,123314123386405014953541657),(1324,139104932921527),(1325,139104932823227),(1326,8523395679382683443335),(1327,136903694885065),(1328,122060556288027),(1329,130857051963501),(1330,1139532765811146906),(1331,999917878962077719),(1332,911200341774165260861761716313),(1333,71938244396500788295458962),(1334,66526292623385),(1335,29058588697),(1336,103674724075314193145274424),(1337,563003283426484249),(1338,139104530170044),(1339,11806956645352944967740),(1340,869298094524973200),(1341,122060555313227),(1342,869295894830514320),(1343,123709823844512),(1344,139104597278905),(1345,27649646680),(1346,55617339679022264665628689),(1347,53332153016342),(1348,1225032428180086792),(1349,19261038666),(1350,136905506881719),(1351,133606502359242),(1352,133056746307754),(1353,139104530219186),(1354,16242204894),(1355,2343063),(1356,1049465171914449046),(1357,1949911),(1358,8523395679932774531207),(1359,102816619511965),(1360,4464548965583463874585),(1361,139101174423728),(1362,1094492920508293259),(1363,15975704609032015052847),(1364,1013431975908999325),(1365,1121515618656936130),(1366,1044957173837734071),(1367,1071983720075436198),(1368,1139516821147566234),(1369,139104597278907),(1370,2343067),(1371,53332219977753),(1372,59380608016472),(1373,139104530301116),(1374,139104932954299),(1377,1121515067424571552),(1378,29319845722916825340444701),(1379,139104597409985),(1380,1585335794821431325),(1381,22415155270),(1383,102816351076506),(1384,12550750362),(1386,157233853972505),(1387,106115490054193),(1388,468427693466714160),(1389,1094478076094898330),(1390,233653469454384),(1394,1134986279256858705),(1395,116009685147786),(1401,102816284008602),(1403,193520556802065),(1404,102266796220470),(1405,176474837868586),(1407,1013431425616593053),(1411,139100771664029),(1413,103366643802266),(1414,133606166700245),(1416,122060556288147),(1417,133603280773290),(1418,6510280778),(1419,1008923974476701785),(1421,138554438860970),(1422,8966158070648139251906),(1423,73450582312183234219262006),(1425,103366643761299),(1426,226505905635416),(1427,67707852753721205614714937),(1428,9335052415876453646490),(1429,12550856861),(1430,136904634466504),(1434,133605831139506),(1435,16309305559),(1437,1040432681274695830),(1438,106115422830746),(1439,1360143716006101039),(1440,8781668103664690380938),(1443,837748699420827695),(1444,1049460773398061206),(1446,1017935575335125146),(1447,8486511180284925698087),(1448,29058850871),(1449,22415155274),(1450,4697833489),(1451,202317119225873),(1452,15638249689),(1453,123154966773841),(1454,35737886384150),(1455,56630755123225),(1457,15101173914),(1458,138553498271803),(1459,138553499009120),(1460,183625354764362),(1462,8929021365024385925136),(1463,71938244450550581296488618),(1465,1094505566838505638),(1466,1035945574924869696),(1467,1094505566905884838),(1468,12550873258),(1470,23623114840),(1471,73450730043779953600913542),(1472,127558852591782),(1473,1139547611231781052),(1474,1035927975692394550),(1475,12550873263),(1476,106115422830752),(1477,1071980969685639343),(1479,106115422871712),(1480,67103352950441142543122578),(1481,100617260572822),(1483,136905574105272),(1484,122060555919499),(1487,13577348633185682464815),(1488,1139516821147680944),(1489,914332989407846546),(1491,999920077649698973),(1492,16644907225),(1493,133606166700233),(1494,139104933011687),(1495,193528878342224),(1496,1121502422369714342),(1498,9150404799260976144438),(1500,1121502422637977753),(1501,1117015867252736089),(1505,70428415494743934782554306),(1506,8929233021562488823895),(1507,1818799),(1508,103366643630227),(1510,58639839069350577686372486),(1511,15503966383),(1513,16443203759),(1515,1013416579524960410),(1516,68010268676079900903882912),(1517,7969822190145430036616),(1518,75263159416379038799962248),(1520,138552827920470),(1521,1135033558256771143),(1522,1044962119425318983),(1523,1135043460975263849),(1525,9003105614086855344295),(1526,136904768463032),(1527,1117025763930816617),(1528,819740354534367366),(1529,123709823729818),(1532,139104060448956),(1533,103366643826731),(1534,133050571571281),(1535,9150548930945954291766),(1536,1693419988130259000),(1537,873801694353686703),(1539,15089733908563463725062),(1540,999920077112828061),(1544,1094477526137757831),(1545,102816686727318),(1546,842274297670328455),(1547,1139547609755197624),(1550,124258371362986),(1552,1040432681274720431),(1553,71938244446040934288015515),(1554,1612345298024849446),(1555,139100771729562),(1558,101167352037523),(1559,1139547611231748280),(1560,837749804301860979),(1562,1139516821147631786),(1563,1139544861982597307),(1565,133056343523430),(1566,117657945169943),(1567,963872585039691799),(1568,117659959230487),(1569,8486186851289478258711),(1570,463901001410535446),(1571,9150620988537844391975),(1572,133605092442262),(1573,6510313494),(1575,1396163716999208998),(1576,25841342136342),(1579,2629658),(1580,175926223011887),(1583,292764765258956817),(1584,134703195054263),(1585,139104597016733),(1586,486442090432528431),(1590,94011398602774),(1591,1099011913835569335),(1592,9150688561780017922200),(1594,139100771704989),(1595,166030618255402),(1596,123315045737123898500644930),(1598,123617129618052973334986786),(1600,1445724206372880432),(1604,292766964282212369),(1607,202317119365137),(1609,1396207697397170198),(1610,1013416581739552922),(1612,136905506881729),(1613,14351864157160289263626),(1614,1360143716006092842),(1618,35738154827802),(1619,9150404794861318774800),(1621,139104530170013),(1624,133055269781590),(1625,123709823795354),(1626,19193618461),(1628,544992186270679065),(1629,16980074653),(1630,19261038680),(1632,136902151209120),(1636,130857722790027),(1639,102816686727303),(1648,123314123386407213708361757),(1649,183632468435031),(1650,157784281153583),(1651,35738154819610)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2575554 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18d42cd81b50af5 0x143c19184f3069e 0x19d41b8836f0a22 0x191c1d583b50772) (w 0x1c7c0f2818d0d2a 0x1502191c7a90f0e 0xcfc548819314c2 0xa1c2bb434f89e6)) (q (w 0x175c0da81c1026a 0x143c34a868b0b72 0xdbc38f8787069e 0xeae1be8a38869f) (w 0x7022bdc2a918b1 0x19743da47d183ce 0x1e841f18bc507da 0x248e23d879891ef))) (q (q (w 0x28e65648a9f0e15 0x1bc45e280b30ffa 0x28e2530c19f0f42 0x28e62bc8027033e) (w 0x9c455fc9ab0ad5 0x67c1f183ed0f6a 0x85a560c47b0f32 0x2cec3378acd893a)) (q (w 0x2b4e2cf85f711c6 0x93c136899f0ee5 0x2bc54f870b15a6 0x28e433587fd0c4e) (w 0x67c3cc8a611582 0x11f42bc802708f6 0x1dcc0eb883e84db 0xa5455882590536)))) (q (q (q (w 0x2bc10b8109093a 0x17dc4718ad30cde 0x67c2cf8789170e 0x113c2258632842f) (w 0x2cc3fe8a8712fe 0x1e6438582170de2 0x1ea423d8b070bea 0x9ec13687b70f0e)) (q (w 0x85e23b87a1033e 0x154455c825917dd 0x16642cb84f3044e 0x1e843c482bf11ee) (w 0x11dc23d879908ca 0x2a82136c217004e 0x1bc43da8597088e 0x9a413582270446))) (q (q (w 0xc1c4d986f08beb 0x96433787af12be 0x1b4c4e285f510ca 0x1dcc46888f7135e) (w 0x1e642cf87891546 0x9c23b87a108f6 0x1d84136870b01ea 0x26bc5b6426d842e)) (q (w 0x119438580f5158a 0x143a2fac1d7088e 0x24a4279837d138e 0x9b40eb88f70bea) (w 0x11ec23b87990f42 0x85e10b8761004e 0x1a72136c8750791 0x27414c45f59176))))) (q (q (q (q (w 0x28dc06842138426 0x2196406836e8c67 0x254a447c88f0795 0x4743b648d18a72) (w 0x167c0bd89da823b 0x141607a850491ef 0x2224a9c5511435 0x70c17740298052)) (q (w 0x271e19c85688113 0x276e37180b50e7d 0x1242112c1f10449 0x260250dc46f0286) (w 0x191a51bc5510446 0x3bc3214a399492 0x298621e8b29067e 0x21241e68a7b06e5))) (q (q (w 0x2fc2e885d310de 0x3bc45f4a9f8ce2 0x1d6c35c87049583 0x15945064ac58eda) (w 0x219e05888668acb 0x2b4e2a88b790ad5 0x2b7e1f980b30791 0x2642570c59f0975)) (q (w 0x189c2eb82c70fc2 0x8ac10e85328fc3 0xab44ca82d495c7 0x2ba630486d8932b) (w 0x2bae42080fd1791 0x2bb608288ab0041 0x22da3efc7df0269 0x11a577c77b08ee)))) (q (q (q (w 0x1ff42414af1820a 0xb1c14d8127088e 0x12042f1808c95eb 0x178e22383e306c2) (w 0x2ac091806515d5 0x11c159813b15da 0x19ac3138af480cb 0x75c46c4aeb8906)) (q (w 0x1dac5758375011a 0x111c057824f04e6 0x2bb40938065007a 0x1e4c02382b30276) (w 0x221c2f1408d95de 0x2345ed89a70ed6 0x49c091836717ba 0x11c15987930ef6))) (q (q (w 0xf409d8aef15da 0x1daa046c0ab00ca 0x39412782730bc6 0x234055812701c6) (w 0x1e4c3bd8065007a 0x2bbc57680470566 0x23d4102403d8276 0x16a415586030af2)) (q (w 0x8ec11e81af030a 0x1dac44382cb058e 0x1f403d82d917ba 0x1874093812306ce) (w 0x1f3c04880a90b66 0x4dc07e80d70ba2 0x1e543bd80af0056 0x43413d87450e36)))))) (q (q (q (q (q (w 0xf402382b30276 0x62c2be82aa80cb 0xb2c1638563035e 0x19ac33186270fc6) (w 0x1e6c3b584810ca2 0x2f7413983e3049e 0xd9c03d80e501c6 0x1dec0938123088e)) (q (w 0x43413d871b0f2a 0xacc57787930276 0x2ac032803d008e 0x88c5f6403d95e2) (w 0x1ee13a82a080cb 0x206203ec14b0009 0x12046c1e515f6 0x10dc29b40a988ee))) (q (q (w 0x289c10780ed0526 0x73a06bc0470936 0x14ca016c1d1005a 0x83c4d58af3086e) (w 0x219a071c047033e 0x5342ac40e583ca 0x4d40798c9a81fb 0x1d143bc871b149e)) (q (w 0x1c0c15285a90247 0x17fc37485b7007a 0x70c458825304a2 0x1e543b581e50d12) (w 0x1d140b584a70e36 0x29cc3ce403d8e5e 0x310452781d71742 0x5040a387030dd2)))) (q (q (q (w 0xf407e85590f26 0x1cbc3a284a7008e 0x62e194803a830b 0xe2c54486010322) (w 0x79c0e185ff0b8a 0x1e4c0a58a7c8323 0x22c40f6815e835f 0x187438d87950ed6)) (q (w 0x6bc0f381c30fe2 0x3cc2de85ad0322 0x24c3bc871b0246 0x70c2ff85b7026a) (w 0x2c405d8c4102d6 0x61436581e7149e 0x48e3a284a70e5e 0x1a2445883810031))) (q (q (w 0x48c38189a70ed6 0x1e540238a4f1882 0x171425387790e36 0x79c0e185ff0b6e) (w 0x1d140b581850d96 0x35c0dc40198e5e 0x1e72091c0190f2e 0x48e02381230966)) (q (w 0x2ac40afc193032d 0xfec0d68682830b 0x143c2888163162e 0xdf446f82c3032e) (w 0x3bc09985d311ca 0x1c6c5d081d7030a 0x1e4c2ac81470dd2 0x51c620820101fa))))) (q (q (q (q (w 0x11c06b81230ab2 0x643cb872f0e8a 0x310412988d881fb 0x4a2091c7450dd2) (w 0x1409140198032 0x79400c812388ee 0x6639780fd0ed6 0xe04288818b00f1)) (q (w 0x2c40b18c9b0b7a 0x1f4434480490176 0x1de438d813518be 0x1fc43e781e50e8a) (w 0x188c2e188e50c3a 0x1cbc00c824f1032 0xb0401e40bb8d96 0x48c513403d8176))) (q (q (w 0x22b205dc72f03ca 0x142423580fd8836 0xf405d87968247 0x65c0c98b78807b) (w 0x1b2c0f380470032 0x79c40b40bb8e5e 0x616620886a8253 0x35c3cb816b04e6)) (q (w 0x64127872f0e8a 0x1e4a0c5c03d0ed6 0x1f8c16c88ff029a 0x65c28c85d103ae) (w 0x1d143cd8a53026e 0x64c3cc824f0e5e 0xac400c818b16f2 0x1ba4023803d0ed6)))) (q (q (q (w 0x6413a8c410176 0x64139803d0ed6 0x1d1201ec03d0ed6 0x35c10040bb830a) (w 0x9cc00c40d78f2e 0x1d140b580d6830b 0x2ec01ec03d0e5e 0x2ee00c824f030a)) (q (w 0x2ec3b5803d0d11 0x663978019049e 0x1e6401ec0e3178d 0x14044dd40bb8032) (w 0x61630e80d7833e 0x62e27d83450f75 0x67c0c589fb15a5 0x221c00c877b0323))) (q (q (w 0x1dac3a282530dd2 0x2ec2898201008e 0x8e40cf88ee835f 0x1dec0c241b990c2) (w 0x11c00c876b035e 0x61415a81b8830b 0x6bc02380190e8a 0x2ee05d85130402)) (q (w 0xf6100803d0031 0x11643308af70f25 0x111c07781350f9e 0x14045b781f50d96) (w 0x8640cf8b0b0ef6 0x67c1568291007a 0x2ee02380190176 0x8040c2c4f3186d))))))) (q (q (q (q (q (q (w 0x174c47283810a1e 0x26ac077820f026a 0x7d458582910d96 0x14040e781d71122) (w 0x11c00c827b033e 0x48a0d7c0bb02c2 0x13cc35a412388ee 0x296c02341b98a72)) (q (w 0x15b4189892a83db 0x305c17f84cd1702 0x67c3bd849d16f2 0x7b41ad80bb02c2) (w 0x8060238019007a 0x67c100842b09e1 0x7b400c80470a02 0x645e380e3007a))) (q (q (w 0x21042e781fc807b 0x6bc5858b2300aa 0x11c0cf81cf0d0a 0x6428080bb02c2) (w 0x2ad410e8af28177 0x35c30e87cf0176 0x6bc3b5803d110e 0x66023877b0032)) (q (w 0xf615a89ab0b29 0x14ca023c9fb0add 0x152c61389350862 0xd1460440bb841e) (w 0x6be3e6873e81c7 0x1d2a0f6c94f0921 0x252100c74f1222 0x193c1e383af0a2e)))) (q (q (q (w 0x8161f78484812b 0x19aa11cc5750e79 0x170c33242518e76 0x1ce2150c077090a) (w 0x2e8c21f42b3880e 0x2d244a642c1887a 0xd6e4a7893c8627 0x15c0ea806b03f9)) (q (w 0xd9e3e982c680af 0x90c0ea80551465 0x1d8c12a87528487 0x6fe0f281be875f) (w 0xe62235c2671329 0xeb61e583cd075a 0x1c2a259c459004d 0xa0448144f181ea))) (q (q (w 0x9fc67245178a82 0x9fe0f28517026a 0x229a28bc8650a1d 0x89c16b456f888e) (w 0x114c1a68b528b7b 0x1e1c3fd884d07ee 0x174c42485790f52 0x299c1be84538266)) (q (w 0xc7418888cf0de2 0x4343c4839b05fe 0x12443d080ef09f6 0x119460445e38826) (w 0x1e840a287728c07 0x2bc33a84531062 0x1cdc46783df0de2 0xc44513849d183a))))) (q (q (q (q (w 0x202c17f85e3063a 0x1d8442f810d0772 0x3bc21e8b110826 0x2a4427d84650882) (w 0x307419187368773 0x1dcc2f183a9152a 0xee42cb82bd0232 0x2c4433784411522)) (q (w 0x69208cc465087a 0x3a208cc119178e 0xaf43b943238082 0x1cdc26b88310b32) (w 0x1d842328bc70b42 0x25d41c841198232 0x168c13087f68723 0x217c51843b98bf2))) (q (q (w 0x15542cb441388ca 0x104e15f84650826 0x1a409d837d0771 0x114e239812b024e) (w 0x16621dcc3b908e5 0x147226bc465057e 0x26bc3fd8989015e 0x24c406380e88a3b)) (q (w 0x10428e455587c6 0x2144020855506fa 0xbe423e845301de 0x114e09f89708083) (w 0x14ac02088ab0ea5 0x4642ba846508a6 0x89c26b858f0a72 0x1cf2020c413045a)))) (q (q (q (w 0xee228ec00d156e 0x168c28e875306fa 0x14e408c85750bf2 0x3bc62b43b98082) (w 0x7cc09582610596 0x5144c480690ea6 0xee429589710286 0x11cc11680410bf2)) (q (w 0x15d4232841305f2 0x154426b858f0232 0xbe4467404198c6 0x10615f804080d3) (w 0x7944de818d0cd5 0x4ae12989e88233 0x1c7c0c68647069d 0x165a116c7a90f0e))) (q (q (w 0x3141c1434f9356 0xee610d82d68707 0x109c209c5bb0521 0x3bc14d8ce689af) (w 0x109e0f2842709ae 0x105620a841b08fd 0x120a26bc67912a1 0x148438c43d187a2)) (q (w 0x1341a1451d8a32 0xdcc1bc808d0c7a 0x13ec0234379836a 0x11e13b8abd0aa2) (w 0x1874459837906e1 0x19c21bcc1e50596 0x2e2a2aac0bf10e2 0x25a43c9458f8a02)))))) (q (q (q (q (q (w 0xfbc35e45bb8f3e 0x284c0a1882e8bc7 0xd641b1463d95fe 0x1b441548c8886b3) (w 0xd8e3b887b30e12 0xdca33ac1e50eed 0x2d6a33cc1371176 0x32ec0a8468386fa)) (q (w 0x1b2e0cf87ea8d6b 0x229442b833b1125 0x81c5048249113e 0x11ae133846b055a) (w 0x30840e3849d09d5 0xb145518221048e 0x13ae2ca859f0a96 0x13aa297c4290a5d))) (q (q (w 0xdf41e844eb8576 0x92c0578c4a87a3 0x99c1238219088e 0x1d5c2ba87888e33) (w 0xd4e17683528e37 0x16340e9472f8b3e 0x54404e8099045e 0x54104895f0492)) (q (w 0x165c2a58acc8133 0x37c0a841d38b3e 0x74c2c6822f023e 0x111c1e840df8492) (w 0x5dc0eb80df0432 0x5d40e3872f0132 0x99c55181f50e32 0x13ac15d84f312aa)))) (q (q (q (w 0x11ac3b188990133 0x47e1058b9281bf 0x1c3a0e3c3070755 0x14aa0e9c765196a) (w 0x1d6c2b987a505e2 0x15cc3d282bb08d6 0x256a104c46b0eb6 0x26401342f182ee)) (q (w 0x82423582490416 0x15cc3d943d184ce 0x182c36b44eb8ebe 0x259c305458d906a) (w 0x13ac2c685730d8a 0x11ac04c80df08f6 0x37e0fa81d70412 0x11ec1cf80e10241))) (q (q (w 0x9c4f78a8d00f6 0x38400f412188d6 0x484306855107a6 0xf4413382d101be) (w 0x198435b8be0803f 0x2b9c4e281370f9e 0x11ac2cf802715c6 0xb5415c86990412)) (q (w 0xf44057801f1546 0x2a8c1e8812104ce 0x13da00fc47b003e 0x13b427e82fd06ca) (w 0x15404c81c900b2 0x17dc064801505e2 0x96461683d10412 0x82c0bb859f11aa))))) (q (q (q (q (w 0x166133801f1842 0x130426e8595004d 0x11ac06886330066 0x82c1108c2d1182) (w 0x9641e880591842 0x7c0bb859f11aa 0x37a00fc47b04ce 0xb5c11588c1172e)) (q (w 0x7e133801f05b6 0x166177833b16cd 0x16ba04cc38106e1 0x2d41e540df864a) (w 0x862090c3ef01c3 0x7261588c3511d6 0x82664c8b5900f5 0x966133869905ad))) (q (q (w 0xae4416814114f1 0x9bc4ca42b984ce 0xd4019896a85a3 0xb6e1ca8986806b) (w 0x5424f82eb1325 0x28434f42f1914a 0x88c56d43258426 0x241a1e8c2150492)) (q (w 0xf440528501096e 0x8540058325049a 0xc963f38818849b 0xf4e08381090cdd) (w 0x2ca225bc207048d 0x2a7a276c2fb0736 0x100c48044f7860e 0x131428a458d85fe)))) (q (q (q (w 0x16d41a845158ff2 0xd46248829d077a 0x16be0f989e30269 0x342178c9f305e1) (w 0x14ca2dac3a70742 0x123a305c549073e 0x22c220dc3350836 0x12306c2ef0d76)) (q (w 0xe92319c4771842 0x11ec06d43a588f6 0x19be27f8b7681b7 0x17aa34cc26912bd) (w 0x11dc14e45eb8016 0xd761b2835c853b 0x2f0a34fc67713ed 0x140407f46778cee))) (q (q (w 0xede17d83b681ff 0x2f6235bc4b91445 0xa3c12146bb88f2 0x159626685648487) (w 0x16ba1c8c2fb0721 0x11e44a345af8702 0xc4e20683128e33 0x742397c88b14c1)) (q (w 0x3020e8c19f0a02 0x11ec27647398aae 0xbde17b83b689db 0x40a1dbc26b0bcd) (w 0xbf41c841038196 0xc4e2cf83128723 0x32922f3c40b0d25 0xc1c2aa473b83c6)))))))) (q (q (q (q (q (q (q (w 0x18741f1826c8e8b 0x1f3653883c884db 0x4da3e9c3ed0ca1 0x96c32847e79516) (w 0x1fae0a284908ca3 0x92c01983d701a1 0x1f5c0b084bf185a 0x17f428581c30986)) (q (w 0x13cc65a85d311ca 0xaec551859503ae 0x1c1400282670b3e 0xcec3ad87310572) (w 0x34235801f05de 0xbbc19d875b16ca 0x99e006846b003e 0x3613384770019))) (q (q (w 0x9a133c2bb14e9 0x1945cb84b5142e 0x9bc29482590456 0x15a212cc00d0d82) (w 0x6ec2688a0d0442 0x1ef4006841904de 0x2cb215cc2590912 0x34137856d066a)) (q (w 0x79c1c08a8487af 0x2f1c2b982ef0dae 0x130c0a6800d04de 0x964006826f0ada) (w 0x159215cc4770572 0xf5c110835b178e 0x11e42048aad0ca6 0x17d409b435b801a)))) (q (q (q (w 0x1d7c1ad8c3f0eb2 0x1f5415c87570d8a 0x20a412c814d001a 0x3416886f684b3) (w 0x3212cc82904b2 0xb4612c82b9876e 0x25542a88a43144d 0xb4412c800d04de)) (q (w 0x96400f8bc684b3 0x296415d85de84df 0x1dfc15c800d0aa2 0x96413782ef0676) (w 0x3434d8bb084df 0x964177833b0f4a 0x82401342b984de 0x11aa006c26f001a))) (q (q (w 0x36006820984b2 0x96415c801f179d 0x5dc02c401f801a 0x964137800d003e) (w 0xc1c33c400d8412 0x1f2414f84aa803f 0x1b84130876280b3 0x2c007806e8413)) (q (w 0x9661d7873c801f 0x1b8a137c2610fe9 0x1db43b887751972 0xdbc5a98b5a8573) (w 0xb4612d8cb88577 0x233437e82a90ec9 0xd6e12a89188677 0xebe1b8863f11ad))))) (q (q (q (q (w 0x9a434c85f70029 0x11ae05f874a87af 0x17e4244c37d0df1 0x1e244a589fb0a56) (w 0x13ec2308928896b 0x12d601384b50a53 0x14aa2b2c529004d 0x1ebc51384770332)) (q (w 0x12d61f184b5060e 0x103424e83450c35 0x1e2423d8a270806 0xcc410b80048bbf) (w 0x121c1a284610846 0x19a2fac2f905fa 0x343b98761042e 0x289c51d8c3a8c37))) (q (q (w 0x252c295837d0c36 0x32c425a874d0bea 0xf8c01387890bbe 0x289c4698c3a896b) (w 0x2df433088b306fa 0x15942018cb107c6 0x14ac25a85750eae 0x15d43ab85651296)) (q (w 0x2e640204565896a 0x2a42020c02708ca 0x6961a284fb034a 0xf8c4fd8c3f0585) (w 0x11ec25a85750eae 0x14a42b284770a56 0x2f1c0d244b5804e 0x13ec548897d00b6)))) (q (q (q (w 0x5c202dc345004e 0x292c11f85e9030e 0xc1c18486110b5a 0x19ac07c828501ee) (w 0x2fc24287fb134a 0x3de2ba871f0f0e 0x13cc295844712f1 0xb1451b84c30b2e)) (q (w 0x12d452385670446 0xf2207cc0270aa2 0x93c2b641718a42 0x69657c8750830f) (w 0x1aba184c54701f1 0x6225ac4eb053e 0x222a010c021001a 0x1342294c543073a))) (q (q (w 0x3e2268c065175a 0x86c41d452b8a52 0x142c5e386ce8acb 0x195c34583cd13b6) (w 0xc1c255867b0f92 0x177c4bc879e8bbf 0x9ac13b8943092e 0x159401083951932)) (q (w 0x2254261832f099a 0x2b12197c0f91172 0x21d431386610902 0x2d437745df8cb2) (w 0x177c50a83c90e96 0x1ec52c8565072a 0x93c22c844701f2 0x103419c8021033a)))))) (q (q (q (q (q (w 0xcbc1f18bab083e 0x14ac07c8543088e 0x251203dc45909e6 0x1ec5c1432f8742) (w 0x107c32e407b81f2 0x17a64e587bc8bbf 0xb1203dc46500f5 0x225203dc07b0b22)) (q (w 0x1ec61783398672 0xf2a03dc0f90a56 0x14ae33088750166 0x1d722fac8ed0799) (w 0x176230dc7ad0ae6 0x13aa2ecc0f90a8e 0x12ae24b849b0956 0xa7c010840d06bd))) (q (q (w 0x18fe07c83010fda 0x82329c3471549 0x103424088e90a56 0x2d9c2b683e3083e) (w 0x1ec2ec863f088e 0x10344a5856c881b 0x103617982f90bb2 0x26f433585d703a5)) (q (w 0x15cc3c883d50ae6 0x1ec5b3840d088e 0x3bc624802083a7 0x312c09a8671015e) (w 0x175c07c800d034a 0x14ae5b389bd0cd6 0x14ac3a981190f79 0x2d9c3aa87150c36)))) (q (q (q (w 0x1ec22381d30a57 0x1ae413a877683a7 0x15cc4de866b0c4e 0x1c3c5b381d3049e) (w 0x4422383d5129e 0xb1a0e9c07b0ae6 0x175c313824f0ce6 0x23a22ecc9bd0cd6)) (q (w 0x3413c81a5114e 0x2d9c2b985d90eee 0x1ec0e9840d088e 0x14160ff85048bb3) (w 0x8230dc8290bb1 0x19ce180829f06be 0x1ddc474833b10b5 0x2d5436b887f01fa))) (q (q (w 0x15cc22d870f01ea 0x176420c861b0ce6 0x74e07c807b03a6 0x345e380670eed) (w 0x15cc03d81d3034a 0x84057832e80cf 0x30fa0e9c671026e 0xcbe62481a504e2)) (q (w 0x1ec03384470a55 0x3bc057832e8833 0x3e409a813703a6 0x444a78457081a) (w 0x74e03d80670832 0x2645ab84c30c7d 0x21fc17786c5168e 0x18744cf8753178e))))) (q (q (q (q (w 0x174c3e788e51092 0x115c4a5876503a6 0x1034127845b0dfa 0x1ec0088419129e) (w 0x12c07d406780ce 0x4dc1b780b9017a 0x19842eb88b3026a 0x4341be84830cd6)) (q (w 0x2d9c17c82fb08ea 0x8438a875508ee 0x1ee223806708f6 0x69205cc88f12fd) (w 0x58405780bf0496 0xa7c13b84b10796 0x13a4547849709d6 0x19841b288750f92))) (q (q (w 0xeec211848105fe 0x842cf844707c6 0x1ec21580f908f6 0x19c23b8b670eae) (w 0x2fc4f781a480f7 0x74e07c847b0042 0x1ee03d83090ad5 0x8447485cd0171)) (q (w 0x11ec223807b04ee 0x10a40e9847716ce 0x126c359407b80ce 0x167c215807b053e) (w 0x3e4033847b0042 0x150c24d852e80f7 0x5cc07c806700f6 0x2e6033847b0042)))) (q (q (q (w 0xdf437c85df0dc1 0x2e422c85290eb6 0x1ec033847b0042 0x159444a407b81f2) (w 0x27ec2b2819c8173 0x150c1ce847b0172 0x19c214846108b2 0x86c0ce40b981f2)) (q (w 0x11ec214853308ee 0x2c920b9c06701f2 0x15a4261805980b2 0x111c1f1817304ee) (w 0x11dc5b3847b0042 0x2664275852f092e 0x2e4033842901f2 0x130c20b805882e7))) (q (q (w 0x5cc2b5856704ee 0x14bc4cc849709d6 0x3e423d8021088e 0x2d9c214807b0ae6) (w 0x151c05c806708ee 0x25b425a405981f2 0xa7c4e184aa80cf 0x6941e780bf0936)) (q (w 0x126c25a407b81f2 0x27bc50b8395092e 0x151c2b484c300f6 0x1044010827701f2) (w 0x17a40d2407b87c6 0x15a432a826b100e 0x12d427584c3142a 0xe5418f84970936))))))) (q (q (q (q (q (q (w 0xbf4211847701aa 0xf0c2a383e305f2 0x2a0a05cc0f900f6 0x23a41f1812110ea) (w 0x1ec1e18b1d053e 0x4405c894b16ce 0xe54033407b81f2 0x1ec0d289ef04d6)) (q (w 0x151c1f1831f092e 0xf0c07c80b9163a 0x2aac06d40678022 0x16407c80670042) (w 0x127c29b40678022 0xf7421f88c7013a 0x36c1d089fd068e 0xdf45b3407b88f6))) (q (q (w 0x1641b68375091e 0x18fa05cc33f00ce 0x1ec010829f099a 0x3e402c801100ce) (w 0x3e407388008243 0x21bc05983cc81cf 0x1ec01080b90c82 0x4841ca805900ce)) (q (w 0x3e4073839f05fe 0x5ce47483450022 0x92c27584c30cb5 0x19c13886290ada) (w 0x74c05f81a483a7 0x21bc49f83cd015e 0x4840b980b90c82 0x39c1ca839f05fe)))) (q (q (q (w 0x44033807b0042 0x2e61a280f900b2 0x39e033873301f1 0x190449f84ab063d) (w 0x48407384c30f86 0x11dc5b3833f01f2 0x15144e940e78172 0x2e421a80e705fe)) (q (w 0x3e40088067068a 0x1ec24480208173 0x3e402c801100ce 0x1c3a073c8e916ce) (w 0x492090c6fd0ae6 0x3bc1cf838d16aa 0x11dc2478bf3087a 0x164008806701ce))) (q (q (w 0xc7a05cc0b901f2 0x5e400a40e78936 0x2e4073829e82e7 0x44033807b0042) (w 0x3e205cc0f900b2 0x19e05c8067009e 0x88c032833909a1 0x3e402c80670c2a)) (q (w 0xf1c183846a80b3 0x68402b40658792 0x12141bd8c7880af 0x304448340678902) (w 0x3e623b8bc68173 0x18f20e9c10517ad 0xe3213bc46d071e 0x284c35d87ff0722))))) (q (q (q (q (w 0xc1c05f890c85f7 0xc7e0f3884a8613 0x26426180391275 0x170c4248c8f00f2) (w 0xe60f9838111ca 0xb2a197c2271501 0x47c23943399902 0x11ec3cd85530de6)) (q (w 0x1d8c07a8133015e 0x11ec010436d8e1a 0x3d41b6874f143a 0x2dfa1b6c70d0ec6) (w 0xd4a1bdc00b08f6 0xd4e28080d7033e 0x210c57b811100ed 0x652088c38b0b8a))) (q (q (w 0x138c2e9419588e2 0x2ada1c5c13706fe 0x1b8c39f877507fa 0xe7627f8b728723) (w 0x16ac2f680030335 0x208c57943bb8b52 0xf3e07e894e878f 0x2c4a206c5550e7d)) (q (w 0xc4c54d4419855a 0x182409b8797015e 0xe436881490dde 0x15ec30e86230f9e) (w 0x1c243d98477092a 0x116452f87851296 0x253c22b894b08b6 0x2eac17f41498f0a)))) (q (q (q (w 0x1e1c0c64313961a 0x11ae0f1818c886b 0x1e5c3d888e70f3d 0x11ce0f28ad888db) (w 0x9841f98a1f1031 0x12d60bc84ba8957 0x2d5a195c32b0d3d 0x13140f444bb901a)) (q (w 0x1bac2d287a283d3 0x50c17d44d18e8e 0x181c31b839885f7 0x140458d4097812e) (w 0x57c5684399833e 0x1cdc05882d503ae 0x3410d821d0e9a 0x13a61f68ac889c7))) (q (q (w 0x1f442a081110bfd 0x2b440c9811183ce 0x51c09e86d30e16 0x1bc450187a105ae) (w 0x86c10e873709c6 0x21c1808924827b 0x1bc44d988df00fe 0x34c3d0815103ae)) (q (w 0xb5403e87991882 0x1cdc5c4847b08ee 0x3bc006821b043a 0x4f41e98105051e) (w 0x21e51387ae80fb 0x17442d9823f02d6 0x343a680b115aa 0x34c22486f081a7)))))) (q (q (q (q (q (w 0x8740ff873705ae 0x1f409e80ef0436 0x1f610e821b05aa 0x2fbc0f3816b0c01) (w 0x1d345138bfd0f5e 0x40405486d3001a 0x9e42ac413d8e6e 0x2fc3cc4279827a)) (q (w 0xab45fd811087a7 0x1b4c13c814b0f42 0x4f45dc81010e16 0xeea03ec07d0e6e) (w 0x314411f81dd03c2 0x16cc3d4871f11be 0xb0a080c1370ba2 0x11dc3cc87a1178a))) (q (q (w 0x1d340588a2708f6 0x5ac3d786f1001a 0x343a680b10202 0x1cdc03e86f104f6) (w 0x25e29e809680fb 0x117a080c5bd0b2d 0x53436981e70162 0x1ed2088c00d0e9a)) (q (w 0x1d34058805904be 0x2864043413d801a 0xdf45be89bd07ea 0x1f3c472866113c2) (w 0x1ed43858cb50ba6 0x1e1c2b980590082 0x1bc400287610f52 0x21e03e847d027a)))) (q (q (q (w 0x1e240a58063004d 0xed44fc843c80c7 0x25c423f84910b26 0x11dc01384b306a2) (w 0x1f404387a10f12 0x1f4427c80d2827b 0x1d343d487870222 0x17f407a86d3001a)) (q (w 0x1c2c23b8cb50ba6 0x1bc409e814d028a 0x1cdc04387a100c6 0x402031c07d0ec2) (w 0x1f623282bd0282 0x1dcc130860f0e6d 0x21e37883fd00c6 0x6dc069c5b10aed))) (q (q (w 0x316412e88bd0b02 0x1cdc3d4871f1032 0x9ec31380630ee6 0x19ac4de410180b2) (w 0x21c3da86f10202 0x111c2c1822c8203 0x1cdc031877303ca 0x15fc0d680d28223)) (q (w 0x584088823518ca 0x1c7c127825d096e 0x79402c827b0f52 0xdf439b80630ee6) (w 0xce452d87b681a7 0x1cdc031877303ca 0x2cc46f411186fa 0x12dc23d81610f32))))) (q (q (q (q (w 0x794088824f01a6 0x111c03187730e6e 0xfec4d140d380b2 0x2df419c835507ee) (w 0x1ea43c3837d12e6 0x1cdc031877303ca 0x188c31288e51086 0x34c3a6825312b2)) (q (w 0x1ed4080805904f6 0x1dcc3788737010e 0x2d8c3ff408780c6 0x1e6418080ef14ce) (w 0x182409b8379026a 0x11dc3c487870e3e 0x1cdc40c861d0f9e 0x1dcc37880870f42))) (q (q (w 0xa2421340d380c6 0x1cdc02c8477144e 0x1ed404387a1049e 0x1dcc37880d304c2) (w 0x102c243408780c6 0xec03a40d39352 0x16fc0cd815d0356 0x3cc00385a70be2)) (q (w 0x1cec306801d0126 0x760f287d1107e 0x187431187f10b86 0x1c2c369857b0552) (w 0x253c22d831d01fa 0x3643c487870e3e 0x18c3b98477010e 0xee18b87b70e6e)))) (q (q (q (w 0x170c00e832900f1 0x144430e86230fe2 0x1c2c34a857b0552 0x1b4c09f8375086a) (w 0xec2848491091e 0x1e1c38f87b7062e 0x34c23b80d90f52 0x1dcc0f28789010e)) (q (w 0x8b200ec73700c6 0x15e422c848f06ea 0x1dcc39b81e5003a 0x21c069847700c6) (w 0x1144116401d8f12 0x1c7c1be8119088e 0x143d087a90f0e 0x1dcc0f28087003a))) (q (q (w 0x2d4a01dc73700c6 0x46432384470d92 0x1c2c0208105031a 0x1ea43c3871f0076) (w 0x21c00e80050f42 0x1cdc031877303ca 0xc1c1f683ca803b 0xcfc2238a348077)) (q (w 0x10f2031c445087e 0x1f3c19f8661175e 0x18c07781350c86 0x1a2c2c4850e80eb) (w 0x21e585876080f3 0x2bca07ec4df0b31 0xac3424101918e 0x96c11e402b8062))))))))) (q (q (q (q (q (q (q (q (w 0x3861f980e08223 0x92209ec47b0631 0x9ec02c414184e2 0x6ae4988b7c82bb) (w 0x85c23d83d30e99 0x1640d5422d803a 0xf0c09a87cf0cc2 0x6ae49184770f42)) (q (w 0x15aa11ac01d033e 0xf8c1f687b517a6 0x19845bc801d16fa 0x1e8411681330f9e) (w 0x6ac491823508ee 0xa1457987608357 0x1d342d9823f03fe 0x8b409b82170ba2))) (q (q (w 0x167c00e81cf02c2 0x1ed211ac1ab01de 0x1d8402c82810d52 0x1f3c3a6819f0c3a) (w 0x1e240e6813708ce 0x1ed20e6c1ab003a 0x164140828506b6 0x85c0e8874d0ec2)) (q (w 0x1dcc11a81cd003a 0x8b40d5813b13ea 0x49c2328026839b 0x3bc11180ab11e6) (w 0x1b4c0d5813b039a 0x7fc0d881368157 0x2fc0cf8af3039e 0x23743cc83d70e9a)))) (q (q (q (w 0x1c2c07a876108f6 0x743c486d30156 0x2ae0d580ef0b3e 0x49e1a183e51189) (w 0x120c242804b069a 0x1f3c424866106de 0x221454381370ba6 0x1cc23d822d0f32)) (q (w 0x6ac3d487870156 0x49a039c4770f42 0x120c242804506ae 0x2124330807706de) (w 0x4dc2e987cf0b86 0x1e4241404586fe 0x1cb430e86610592 0x2a1c0228b6d06fa))) (q (q (w 0x1e1c23d822d0f32 0x1e840d5801d0f52 0x1cc022c1d708ee 0x74140808680e7) (w 0x1e60d5829b01de 0x9c579821d1805 0x6ac077801d0f12 0x13c43b04045808a)) (q (w 0x1dca043c2b5057e 0x1c2c00d888500fa 0x1d8407a828501ee 0x1d343cc8bc51616) (w 0x740dd821708f6 0x11dc3d081ab01de 0x1e402280870de2 0x745e380730356))))) (q (q (q (q (w 0xdbc00083428037 0xdc43168639061a 0xfd42278a190c0a 0x210c242848313c2) (w 0x188c31288b311ca 0x7f2000c37d0c3a 0x5e42e7401d855a 0x1ce0a5850c808b)) (q (w 0x1e614e8399004d 0x67c1038b791841 0x73c00681fc80fb 0x232c035850302ee) (w 0xffa043c00d10aa 0x21c05082270a66 0x2224610800d00fa 0x89c4cc83fe810f))) (q (q (w 0x21c0d088550142 0x3084444800d00fa 0xcc1ce83fe810f 0x5dc0068889010e) (w 0x1f41ff820b00fa 0x262019c00d0e52 0x32c42a407d8976 0x1c62043c00d019a)) (q (w 0x2022050c6e7080e 0x101c05086e708fe 0x11e451340a18802 0xe6c39740a18142) (w 0x3de199894e8157 0x1b9c474845900f5 0xf1a093c5f90142 0x67c4ae85011846)))) (q (q (q (w 0x316416482ef03ae 0x2bc09987cf0c3a 0x1b9c34983a112f6 0x49c37180a108f2) (w 0xcfc33c413b9012 0x1a9418080af0357 0x284077835f12f6 0x4ee09d880908f2)) (q (w 0x4ec154845b0db1 0x4ee22c86e30dea 0xe341c786e70155 0x4ec24783750dce) (w 0x1ef2055c0a108f2 0x7cc287869508d6 0x6c415b892c8363 0x124435e814f06ea))) (q (q (w 0x1b9436d80ab091e 0x49c09d86e30dda 0x2022055c4790142 0x2ac0a7c6e700f6) (w 0x4a2055c0a10276 0x1bbc36e816b098a 0x1b7c23c8a27178e 0x4a637980ab001a)) (q (w 0x4ee0a6887f03d9 0x2ac05084790dce 0x6c409486bc8363 0x4a422c8a5a8253) (w 0x22920e6c8090363 0x25ec5c8812d059e 0x11e4373894f0742 0x2ac094800d0142)))))) (q (q (q (q (q (w 0x9d4561412d839a 0x4a405580a1025a 0x4a634681368157 0x28405581b1029d) (w 0x6a055c1270143 0x250c00d4127873a 0x53e59a801a825b 0x163a0d8c19f0831)) (q (w 0x163a0e6c2ed05d2 0x24d41588b0b0866 0xac40848b0a83db 0x88e1f189ac842f) (w 0x88c3a389e31439 0x11640a8868301d2 0xac0bc86850046 0x7b424e8217002a))) (q (q (w 0xa44591821f039a 0x2c2c0cf80ef0236 0x6461b893509e6 0x75c0d882b1001a) (w 0x2f4c5c782d303ea 0x5445c382d482a3 0x5340ce41518562 0x86c5d082d703f6)) (q (w 0x5e6158855102a2 0x26e1e0809b0159 0x46c04d8275045d 0x15440bc82931982) (w 0x1a0c18f409b8562 0x2b63a386cd0f3e 0x266a04dc09b14b5 0x1bba08dc19711e2)))) (q (q (q (w 0x46c623816b04b6 0x93c627411b91be 0x174416a816b0b66 0x46c09b81d70842) (w 0x14e40c2411b801a 0x1f8c472855d0a16 0x13140f385d10ba6 0x1d3c361874b026e)) (q (w 0xbbc620811b176a 0x26c0a882b10032 0x16cc13e411b801a 0x4dc62885d10326) (w 0x24bc5bc417982d6 0x46c0a682d7058a 0x168208dc2b108ee 0x23cc49a84d9085a))) (q (q (w 0x61611382c516f2 0x6c617784130525 0x8642238c4b0b75 0x2e840eb8c410362) (w 0x2eec00682b1030a 0x46e0a8811b0136 0x2d3c3cf84c509a1 0x11dc4c541858f46)) (q (w 0xcfc1b584850e8e 0xe041b741b1872a 0x1f3c42486610362 0x4dc4618a6d0ba6) (w 0x1d3c00c8bb51882 0x1b0c00686df0136 0x130c48941b1801a 0x13cc26e84d91056))))) (q (q (q (q (w 0x93c0eb8b79058a 0x46c15882d705b2 0x26c3a78019176a 0xb0a0f6c151001a) (w 0x7b40a687471882 0x3400c8bb50362 0x14844c341b18136 0x93c47980ef1336)) (q (w 0x72626f81c883db 0x57c14a842d069d 0x7b45d081d7144e 0xbbc05d801b0562) (w 0x6c40a68bbb1882 0x640a8809b0236 0x88434b40bb801a 0xac40e48a550b2a))) (q (q (w 0x11dc513811a82bf 0x72405d86b48393 0x12042b187a28177 0x12f43f186610986) (w 0xc042e887cf02c2 0x31044ec8a1d11b6 0x93c0d8811b0032 0x23cc26c84dd01de)) (q (w 0x24d422382c516f2 0x26c0068bbb044e 0x72415880bb05ae 0x2e840a881fa8137) (w 0xac413982d7028e 0x6240e1409b8136 0x17442d98163189e 0x28205dc5d30bfa)))) (q (q (q (w 0x3112050cc410162 0x2aa08dc7b303ce 0x116465941518162 0x6c629b801a82c7) (w 0x72623b845910bd 0xe5424b85230361 0x7ee25c878483db 0xb5210bc1e7032d)) (q (w 0x54461e42238436 0x8b62018a4682a3 0x3a434a8a6f0de5 0x12fc2618ba916ae) (w 0x1e3460181d70a02 0x1d3c5bc86d50056 0x3a6103819f043e 0x163c1cc815f03f9))) (q (q (w 0xa2c601820f093a 0x8c074878d094a 0x1a440e5806d005e 0x1e3414580a31806) (w 0x29aa011c4a500aa 0x14043c6800f003a 0x67c0118291094a 0x1b40838690801f)) (q (w 0x3e2528055001e 0x1b8a00ec37b0035 0x1dac05780b3023e 0xdf44d2402388f6) (w 0x1db43b58b750046 0x8e08e803308f6 0xf8c1f68a8d0ee9 0x11ec3b6876b0046))))))) (q (q (q (q (q (q (w 0x13c371402388ee 0xf8c1f683ef0eea 0x11ec3b584770eda 0x8c39f80bf0586) (w 0x11ec3b584770eda 0xbe0fa8a008047 0x23a074c59f0fdd 0x23e0ab815902aa)) (q (w 0x1aac56f88d112a1 0x6c10a87e10cb2 0x57e4df875e82b3 0x6a0e5c06b13b9) (w 0x13ec116422f915e 0x8d613a8abd0136 0x6a12ec3a10035 0x83c00d420b8416))) (q (q (w 0x846108801a841f 0x6a12fc5470035 0x14c400d42738a96 0x9f6299801a84f3) (w 0x6a145c5350035 0x208c00d42938936 0xafe296801a853b 0x6a162c5430035)) (q (w 0xe7c00d42cf8a92 0xb5e28983a885a7 0x6a16cc3a70035 0x1a9400d4215842a) (w 0xc5e289880a861b 0x6a18ec5130939 0x200400d431f9326 0xcce4f7801a8653)))) (q (q (q (w 0x6a19cc7ed0035 0xd7c00d434f951e 0xd56358801a86a3 0x2912198c5130661) (w 0x18ac00d43578a26 0xd7e517801a86b7 0x6a1b5c5130fe5 0x117400d4379961a)) (q (w 0xe3e59b801a86f7 0x6a1cecb1f0035 0x273400d439f8d26 0xe9e608801a8743) (w 0x6a1d4c6a30035 0x7e400d43bb9526 0xf06637801a83f3 0x6a1dfc3bf0035))) (q (q (w 0x28b400d405f80be 0xf4e624801a878f 0x2a42185c30b0035 0x185c00d43e58a26) (w 0xfee293801a87ef 0x6a1fecbad0035 0x3b400d43ff902a 0x104e4cc801a81db)) (q (w 0x6a013c513004d 0x144c2a744198e32 0x11265f5801a886b 0x6a227c9070035) (w 0x144c1ae445d8f8a 0x117e289893086bb 0x6a052c0a50035 0x45400d40db81b6))))) (q (q (q (q (w 0x119e4b7801a822b 0x6a243c5130965 0x2b6c00d449b8cde 0x12ce571801a893b) (w 0x6a25bc52f0035 0xbc400d43d187a2 0xd66289835885e3 0x6a126c24d0035)) (q (w 0x16d400d44b98c16 0xd601a801a8977 0x6a02dc51300b5 0x99c00d407b80f6) (w 0x12f6655801a84cf 0x6a020c5130081 0x2e400d44d18ca6 0x1366289871a8173))) (q (q (w 0x6a0cac1950035 0x179c00d43138626 0x34e28980d289c7 0x6a278c7db0035) (w 0x25ec00d44f98e6a 0x1e628980788a1b 0x6a07bc0f70035 0x13c00d45139576)) (q (w 0x47e08f801a809f 0x6a011c0230035 0x39c00d4523940a 0x2263e080888037) (w 0x1422073cca70d8d 0x102c24743cf879e 0x14a643481388a4f 0x142a295c14b02a1)))) (q (q (q (w 0x1d4206fc50f01be 0x100c230852d8ae2 0x35c177452f8e86 0x1d0c39f8225108a) (w 0x93c56b89b48a63 0x289c3a58201098a 0x222c20785310562 0x198c23d86270fc6)) (q (w 0xf8c22384810cd6 0x1d0c49387470e9e 0x24d2158c52f0a5a 0x103e158852d17a6) (w 0x1d443a1818b0809 0x43a3452f8ae2 0x1d043a482b301ae 0x1d443a783c30e86))) (q (q (w 0x14bc0f886fb0ae2 0x1d421e1c40f0e7e 0xf0c20185710316 0x11ec1ab43c38e86) (w 0x14b43a1840306af 0x100423f852c881f 0xb32200c743080e 0x13cc1138ba103ae)) (q (w 0x1d4449a8a550a72 0xb363a783e30ae2 0x1d1c16683870e7d 0x1d3c510874b0802) (w 0xac41e182ef081e 0x2df2158c23907c6 0x132425142cd87c6 0xb24288850f054a)))))) (q (q (q (q (q (w 0xeac1818ce0870f 0xe1c0f781eb0b62 0x1c4c3a4874f06fa 0x15e400c83e30e82) (w 0x296c04d873f0896 0x189c2ba88e50e7a 0xac4166866b0cca 0x8e20f5c6fb088e)) (q (w 0xa82166c2b10136 0x7cc43e88a3021e 0xa861f186c306fa 0x1d2c08480450029) (w 0xa6c2628b0b1646 0x23943a188a30a22 0x67c1f184810cca 0x75c15a8c02808b))) (q (q (w 0xdf408c82ef008a 0x1c4c3a489fb0e9e 0x8e415087430e82 0x1bec0f582cd0e7e) (w 0xd142308330808b 0x289c5c242a185fa 0x21d40228c410796 0x7ac15084810cc2)) (q (w 0xb361f182b10032 0x264407782b51615 0x8e40c580450dbe 0x19ac2eb82b10032) (w 0x1160f583e30902 0x11400286090dbd 0x120433585d7059a 0x11f4158801907c6)))) (q (q (q (w 0xed4198404583d6 0x34c620418b887a 0xac402287470e86 0xe544f68cb281a7) (w 0x1cfc112868f0f9a 0x116400c82390136 0xd744d486df0e9e 0x11641f187431252)) (q (w 0xac4022874708ee 0xa844a540d381a6 0x1143a3847701a6 0x11629682b10e86) (w 0x299416b80a7052d 0x30241598ba709be 0x10449482b7020a 0x15c43a8847708de))) (q (q (w 0x11a2053c743008a 0xd845d340d38286 0x11dc069838d076a 0x1f9410041eb8e86) (w 0xde439f8225058e 0x6940ca829b057a 0x22dc5ff838d03d6 0x29c17d814304ee)) (q (w 0x2aa43a1847701a6 0x62069c14308ee 0x35418941439186 0x29b418383950e96) (w 0xf8c3a180190286 0xd1406d4143814e 0x1d0c0a187ff032b 0x116c3a786df014e))))) (q (q (q (q (w 0x13cc19f85168287 0x8e415b85991812 0x1b0c39f837503e6 0x11bc50d87eb091e) (w 0x7ae053852d08ee 0x8063e788b30251 0x1d440f5846f0979 0x1d0c0e9427795f2)) (q (w 0x80430e41d384ee 0xdbc6208a388543 0x30245d3833f04ba 0xa844ce42b188ee) (w 0x1cfc0f9813f0286 0x1b0c1c081d3028a 0x6ba0a1c47901a6 0x187434582cb12ae))) (q (q (w 0x11e40a184090402 0x74c0a2873f03e6 0x50e06986c30702 0xe0413b81eb0561) (w 0x74c09f80d30d86 0x122c2468038835f 0x4dc0d785d315fe 0x4fc39f81431882)) (q (w 0x34c36181d3028a 0x59430040398e86 0x452069c1e1098e 0x11ec1ec4115855e) (w 0x6be06388568287 0xf4a038c37d00e1 0x27e0a780a5013e 0x1ffc3a383e311f1)))) (q (q (q (w 0x2961cf8743032a 0xf840cac301117d 0x3bc06d833f014a 0x29623d825d087e) (w 0x9f419683bd1009 0x27405183e10a1a 0x10fc02e80a51102 0x97423d874301b6)) (q (w 0x10cc54b83d280bb 0x1d1c240866b0bae 0x111c1f187431282 0x2ad418640a380ba) (w 0x120433585d70146 0xf8c3a189410e8e 0x1d1a051c05d088e 0x15cc3a88459137a))) (q (q (w 0x1bec4d887cf0cc2 0x22044ae84d10e7a 0xe7c02e8447013a 0x11ec051850d015e) (w 0xc0433c405d84ba 0xc3419f8351015e 0x28c23d850d00ba 0x1bec12086c280bb)) (q (w 0x28e3a18039079e 0x1741d580591119 0x11dc05140a588fa 0x310439e80a50e8e) (w 0x116420d40a380ba 0x8742ce40a588ee 0xd3c2098279085e 0x2ae449c84f30a72)))))))) (q (q (q (q (q (q (w 0xd7c052874706fa 0x31040d283fd0e9e 0xce42618293078a 0x17400c83070e96) (w 0xaaa051c0a30602 0x316423981b7031e 0x189c1be89731032 0x2df433288e50cd6)) (q (w 0x15341108934814b 0x31d439280a50e7e 0x15d42b8875108ca 0x1c4c3a483e30472) (w 0x29c3a38045021a 0xbcc26981fa808b 0x47401940a58b3e 0x4362f186cc814f))) (q (q (w 0x47619d82a30eed 0x48a0c7c1ad0335 0x20d43dc41a58392 0x47419d8752835b) (w 0x6de10b86d6823b 0x442028c0510fb9 0x14e413e40b5816a 0x74e23d8bc68223)) (q (w 0x7da0f5c26b199d 0x9f20fdc779017e 0x15cc3aa42018456 0x8862b9878e842f) (w 0x90617082df0f01 0xdca13bc0590f15 0x19ec32282e105be 0xb9416f890a8543)))) (q (q (q (w 0x19ec32283728547 0x13fc3c182a30557 0x19e2151c2e105be 0xb8416f80a91882) (w 0xabc15185a0855f 0x2a6a157c2310e56 0x2f1c39582af0546 0x21bc0fd42a388f6)) (q (w 0xa8c17083730c82 0xb3c11041fb85be 0x19340bd8aaf05fe 0x35418f87110eaa) (w 0x13fc23b82dd0826 0x7ec3a0829308ba 0xbfc1a28b408443 0x5ec0938aaf006a))) (q (q (w 0x117427f82dd0c9a 0x5ee0fd87410526 0x5ec1a3890f17e5 0xa4c27f822105a6) (w 0x5ec27c82168443 0x88422c84550f1e 0x11dc5e781fb0e82 0xb7c15589be82f7)) (q (w 0x85e3c182e505c2 0x206402c824f0751 0x1d0400687670c46 0xb841b9884903f6) (w 0x1cac15084b102c2 0x1e2c172878305be 0x5ee0bd80f9042e 0x1b943c580af0281))))) (q (q (q (q (w 0x21bc1f783ed03ee 0x1f0c1be86411106 0x1d0417182e105be 0x1d0410a877903f6) (w 0x85e0bd877d03f6 0xdf444183ed04ed 0x1df417182e105be 0x85e3bc821702f6)) (q (w 0x7ec3a0825d0665 0xd1c1ff4221842e 0xa4c22e864d00be 0x1e2c4df878314ba) (w 0x1f0c320893f0442 0x1d0417282e105be 0x11ec0bd877d03f6 0x19e202fc21704ba))) (q (q (w 0xb7c05486e50166 0x9040fb417b85c2 0x67c51241f788f6 0x7ec3a085750eaa) (w 0x17e0fb80af00be 0x17c23d817b0ef1 0xb7c057867880bf 0x794553417b85c2)) (q (w 0x2f1c39583730c8e 0x343b382e105be 0x5ec02f81fb0e82 0x3fc083801480bf) (w 0x5ee0ba83b3039a 0xdf437081230711 0x15d407788d31322 0x19f42eb84d9004e)))) (q (q (q (w 0x323c43c867b0c8a 0xc1c25787c90d16 0x16413184c502c2 0x1b841ca8ade83ef) (w 0x9c2ba812302c6 0x7ee02c826309b2 0x7dc0fd8acb0711 0x195c3458c8f10f2)) (q (w 0x12bc33d87c90c8a 0x98c01084c5060e 0x216402c87530bd6 0x15d40b0817502f6) (w 0x129c18e83b3001a 0xe2422f852482eb 0x3e4010805904c6 0x2b0407f41f783a6))) (q (q (w 0x1a0c3c9806d060e 0x75c07c851706fa 0x1a140e784f3067e 0x67c365858f1536) (w 0x14041d9817503ee 0x5f20bac4a7063a 0x11e417d417d89fe 0xef4238859a83ef)) (q (w 0xb2412189c883f7 0x93c30e82470496 0x75c09a87df0f9e 0x6ec019819f039e) (w 0x85e280817711aa 0x81c01582450521 0x67c34283b300de 0x2d4c42b402b82f6)))))) (q (q (q (q (q (w 0x1fc07f8079020e 0x212401585cf0102 0x73c19f81350ba6 0x5ec0cf86850b1e) (w 0x8da015c3b30a02 0xc74015806f82ea 0x1fec057891c8057 0x11dc1c4896706fa)) (q (w 0x15d40bb81d3144e 0xae015821700b2 0x1e608481a315a1 0x11043d2856f0b91) (w 0x214c1a28b63018e 0x11ec1cd83a305fe 0x2cf2040c5710f22 0x1724072877718da))) (q (q (w 0x1d440138853018e 0x6aa072c0af0ae2 0xe8c0a184450602 0xf8c23d80af01ca) (w 0xc741cc82ef02d6 0x1d4451087b3004e 0x11ec1ee40ff8ae2 0x18640e2414387c6)) (q (w 0x11040c987a5088e 0xbfc1a28b4d16c6 0x1e4423d83df0622 0x5ac0a1839b07c6) (w 0x9c18e839905de 0x15c43a88a210f66 0x3fc0a183a310a6 0x208401440ff8ae2)))) (q (q (q (w 0xd6436b836907be 0x64c0eb81e709de 0x174c2fe81c50386 0xc741f1847b026a) (w 0x15c451087b302d6 0xe6c18882fe8053 0x11ec01483dd07be 0xbbc2b883e30f22)) (q (w 0x9c510831d0732 0x10ec0ca83da8053 0xf8c23d8029067e 0x61c5f3402981de) (w 0x24fc256886b0986 0x4e429485d10a3e 0x41c4298029015e 0xbbc0b580ff01de))) (q (q (w 0xc741f180270732 0x15c43a88a210f66 0x13ba014c02700f2 0x68c1a38b4d09fa) (w 0xf7c4798a0680f3 0x11ec03c8853019a 0x9c510831d0ae2 0x1e61f18029074a)) (q (w 0x281c12786750fbd 0x33401583df05de 0x1e4077810910a6 0xa400683a50eee) (w 0x15c4013847b07c6 0x1ddc33a81528053 0x1f3c2fe861d001a 0xac17781350ba6))))) (w 0x41c0848853019a 0xae2b8802701de 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,794794986386184669122188034077),(2,123160269013145),(3,14647012050793696149510),(6,1581239),(7,1116995523670302840),(8,16913031354),(9,113648177664765879021682744),(12,14362787926),(13,16711999602),(14,1035946121862733938),(15,56630687907862),(16,14362820694),(17,122608432332864),(18,105565599457344),(19,16912957555),(20,138552894447705),(21,1135025315879542899),(22,8781686107067412504746),(23,9187347839653445312657),(25,127005874454574),(26,896319142465953906),(28,123707273224246),(29,12618117938603604238358),(30,139104060137642),(32,122058274218099),(34,119309226369078),(35,9335174025160617844889),(39,136903694426226),(40,1135037961538216075),(41,139101174235289),(43,1071962276175855755),(44,2039994),(45,122059549524083),(46,118209714733110),(47,67),(49,999914576332726352),(50,12618608874393092939858),(51,123323420671525002857349186),(52,999917328266371207),(55,1035930181158953075),(56,227056064143447),(57,68010268644552503817937049),(58,122059884339280),(61,990910679707304050),(62,57179302658065),(64,5111699598115330036291451738808375),(67,968374535333167168),(68,1360192652260278310),(69,13208337187767973240879),(70,35737886384170),(71,30239724167190),(74,15054083459546891345990),(75,4612231018311381049395),(76,22414934033),(77,139102583791803),(79,124259243548786),(80,8301877106365375635479),(81,837769593899892759),(82,136354408718438),(83,8523404690978776735808),(84,14966702233),(85,123709487775768),(86,69521499588920502886522927),(90,11437526309087280939033),(92,69520134538887693346193522),(93,1292580925502513193),(96,9150621010532305518689),(105,56630217924649),(106,15101214925),(107,11806790008317904691256),(109,120960709116018),(110,138555109081203),(111,911160140673584439623554531362),(112,12618117929805699014681),(113,999920077314154653),(114,41875043035946358621118966024265654310),(115,9150449851753615007760),(116,8523400165387843002538),(117,972865490711134344),(118,15168151666),(123,8302030246898474434674),(124,1843375),(125,163425615864559321056148537350),(126,1139531665628430507),(128,58639802121807689665298566),(129,8486502191233452327059),(133,102265051635847),(134,8264825971336050040848),(136,115460667252850),(138,869297542957056114),(139,9150404801458388541468),(140,30226724573083482984931362),(141,76170812696472137918234641),(142,1135012671697158205),(143,100615582826610),(144,138550948626460),(145,1139534413803233425),(146,138550948528144),(147,127006881923186),(148,12323713192791696400464),(149,35737819283481),(150,139104932872306),(151,252231819058167830),(152,396364600662245398),(157,8302034751046850977937),(158,1035946125889290374),(160,1121496924475826326),(164,75264118786715991558070319),(167,124259243802738),(168,123705259122711),(172,463044887513605116125365338137),(174,2039867),(175,108207347195519275251580986),(177,139103322128538),(183,139101174431920),(184,12618090908758831423510),(185,8523269556599998529674),(186,100617058934887),(188,6936818001473649893398),(189,1017916332405285031),(190,8523413684433464967302),(194,614087780985137541250898649135),(197,8191345279956436992115),(198,130869909619371662828232738),(199,1342132616232787978),(200,9335174004269427056793),(203,26391433527318),(204,53332220239927),(205,1342104577746755594),(206,75264635291046463315312792),(210,139103321661585),(214,9298276029016866521177),(215,67707778687504694805348448),(216,124258908258418),(218,15238852613418789494818),(219,9297807599668830748694),(220,931042139757982528364947710013),(222,53332488683542),(223,1360122824748253222),(227,56631359111255),(228,16980385987),(229,61057211016662830317445259),(230,13087760559),(232,102816149790862),(244,544992185599524881),(245,136901748514951),(246,97863179329587),(248,1116992773347090489),(251,1013428126678753425),(252,1597554),(253,9335115470120399896733),(256,115461405950066),(258,1585320400987488281),(260,9150422813657874776121),(261,12282388594),(263,12550824050),(264,12013690994),(265,842273747041968275),(266,102816619585650),(267,1040434330542137370),(268,16980345011),(273,106115490013360),(274,1116998272919207993),(278,9335174015815440154808),(279,129757875617906),(281,544992185599787056),(282,1139547607943094459),(283,126456320385126),(284,102266796138550),(294,1076463127560872050),(296,1589806406549569565),(300,9150449853955188408377),(302,14430134386),(303,16712114290),(305,136351925076083),(306,297135834677153674679864803352),(307,139102986444914),(310,1445774783236685846),(311,4464575989931013840921),(313,16980549746),(316,134155586650226),(318,134154512908402),(319,35738087710746),(324,136904634204339),(325,1099002567986659442),(329,15504007282),(334,7158178972145177116786),(335,1135033562417520711),(345,1139534415347245250),(348,74961887327292795073855544),(349,183633475403850),(351,124808731189362),(352,8191345276106266869906),(353,6510280726),(354,139104933027954),(360,544992186270670873),(361,14295916658),(364,14161174642),(365,950307905725480982),(375,1425454),(376,6936818045460558168178),(379,1035949974918717653),(388,3837386685925720252463),(389,139103389048946),(390,118211057238130),(391,1040449725516693654),(393,1040450824625995890),(395,1103499570611110003),(396,8486502191235264069766),(397,126458200121478),(398,15436898419),(400,102816619372694),(401,65289410679054060817121415),(402,4464634540573453647919),(403,1117023564975587367),(404,15168323698),(405,8486502191785355919569),(407,16980345017),(411,1585335794821365789),(417,181424519471114),(425,1441254696840339512),(426,9335174016915689980018),(427,1139528916983570547),(428,114912723812467),(429,8486344548204064129138),(433,623991300118711864744724520982),(435,292766964886224918),(437,9187491977934084259955),(438,10552654625477481431160),(445,9335070436872905252978),(449,824242854582894678),(450,157786898563120),(452,123157785501792),(453,463924093771759633),(454,1013426478418247825),(455,15168364658),(456,9150449851754152206400),(459,1540294300318351379),(462,68311208710241123220471862),(463,118761685311602),(464,134155586953330),(467,842274297670066290),(468,842274297670320242),(469,6510280774),(470,103375628089502813068115986),(471,544992185129943078),(473,15168037003),(475,139104932905143),(476,106115490013344),(477,139103388975218),(479,136903292051570),(480,1098993770350174322),(483,9335174027360043810930),(487,1013431974969417873),(488,842273745968218226),(489,118207835979890),(490,121509458231453),(491,873798944769122442),(498,129755929460851),(501,1292589721595535402),(507,139103724560498),(509,139103389016178),(510,139104932913266),(513,1121515618656944322),(514,977399330331181209),(518,7084369427270908559424),(522,1139534415347073177),(523,9298122867041077305433),(524,8486515702033475453042),(528,1035907085977919535),(531,102816283107375),(538,1135029166250483827),(545,1116998270905163831),(548,9003087595286742491250),(551,69520134534379144305754226),(553,8302034753246343700633),(558,124257096065138),(559,9150593984536695955545),(563,842273747041992818),(565,130869909619371662761017361),(566,106394622747099001271402576),(575,1139534415011578050),(579,123709890707571),(580,53332152991769),(588,23757471843),(589,127558852329586),(590,846779546565034098),(591,124804368777350),(594,12550791322),(597,4464580488032076292121),(601,14094409842),(602,9150657044280012824711),(603,1099002568859426930),(604,139102516559986),(605,950343094393421938),(606,139102986150002),(613,13282196222757367775272),(616,118208037216370),(619,7627032798534148470356282938957846),(620,13087752307),(625,1013428123927109746),(628,12987070844371909402653),(629,138553901662310),(630,1139528917520498842),(632,1139547609688113266),(635,999920070468231223),(636,102816619257970),(642,6604326223994952278045),(644,8302034753245873905809),(646,999917878961684594),(649,139104060145778),(650,113652235457530702204698662),(653,7626953570371634206016490371997718),(654,4464630027627306311705),(657,15503868018),(658,4464630036426218209367),(659,8302034753247283642521),(660,247725469846421526),(661,1013416029835419671),(669,122610379088057),(671,102816619552907),(672,26391433527322),(682,47834259308599),(687,9298023790046486437952),(699,224308694499386),(706,9335151509363584729282),(707,9298275991627162722397),(709,202325776408593),(710,616561242880162815798276448391),(711,124258371461295),(721,9150422813660022513722),(724,1747451633954258978),(725,282280554242609088729612304402),(726,14942159955973048975366),(727,59377990189073),(728,1842027226129039394),(729,3449143),(731,3514655),(732,3547439),(736,11879448623),(739,3547409),(740,138548666589208),(741,12550619182),(743,842269348726972551),(746,9150593972441799458873),(747,3547423),(749,1787984030600593442),(750,1805998429110075426),(752,219910647988282),(754,7158178974346951868550),(757,126458267099283),(759,3219755),(762,103371348841231314441519126),(763,828762948495417479),(766,3481903),(768,468418344933253158),(769,1139532765072941213),(770,14315123807345938333762),(772,19193847833),(775,436897546729095215),(776,3547447),(777,8228094636420488282251),(783,136351925117048),(787,3547457),(791,14647165200672710262850),(792,3285347),(793,8523400165938068603033),(794,15052993570294320398402),(796,3187019),(801,5369315354),(804,3187027),(805,13623672858),(808,36574286124867380446683161),(814,139104932790425),(815,96768768483467),(819,1842027227538399266),(820,122060556353741),(822,1035908187906162790),(824,19193847863),(826,1135012667535532079),(827,8597218688323234226386),(828,4966629398),(832,36271648796553706417479720),(833,15033565265),(834,102816082608270),(836,35737886384166),(839,86749762600709384632279065),(840,1116972981198831736),(844,12282175635),(846,183625354764305),(848,8265105217604838694970),(851,105562780344367),(852,1441218405574606903),(854,6510272537),(859,8781695141208057888977),(871,11677474865),(896,1035943925054292115),(904,122060556353675),(915,106115489857689),(924,8486502173637977514081),(925,292766964282245137),(930,56630687973431),(989,129755929600175),(990,1818670),(991,1639378441399271468),(995,111228259737975696661471312),(997,202317387800593),(999,3383583),(1000,166029410254865),(1001,4464634536726975143992),(1003,1117019166458323040),(1004,9150621011629736509529),(1007,35737886392346),(1009,3449209),(1011,6510166038),(1012,69520318997255801788555286),(1016,3383599),(1019,4464634536726706651192),(1021,436897547735482390),(1022,2891798),(1023,1013429227600052418),(1025,1135037963149344970),(1031,16980345037),(1032,309521583406453126157295878199),(1033,3547162),(1036,175926222979119),(1037,157783073046566),(1038,15973843139),(1039,8191322754810400415879),(1042,138551350526011),(1043,999917328803635350),(1048,4362559535),(1049,19193585689),(1051,995401079087431744),(1052,1013430875457847450),(1054,2629654),(1055,35738154827798),(1056,963850593868234838),(1057,3514721),(1059,64986847178257875573334160),(1060,3481935),(1062,436899746758737942),(1063,106663165255814),(1065,1134987379708313724),(1066,864771402066083904),(1067,1008886590141939808),(1068,837749804301860922),(1070,122058878435484),(1071,14899970243),(1072,3383607),(1073,4612231005115496538168),(1077,30790016876566),(1078,3088406),(1079,3449175),(1081,1292581477405999126),(1082,3383639),(1083,47832514355250),(1084,102264246001680),(1085,1292580925569687590),(1087,8302034751047320739985),(1088,819735405792378934),(1092,1040432131183337622),(1093,139103053611202),(1094,9150593984536427307062),(1099,15973753047),(1101,138555109621880),(1102,1139516821147631770),(1104,7084198299829709168678),(1107,53332488413209),(1108,122060220686486),(1109,12953297049),(1112,292766964349526054),(1113,3383631),(1114,184174707933264),(1119,4966629402),(1121,48384350666777),(1123,873796744135131270),(1124,1044962120432017583),(1129,183625354764368),(1131,1612355193964904486),(1132,35737886392342),(1133,252231818252861462),(1135,26391433494550),(1136,1035930179346415643),(1137,842274297670213779),(1138,3481969),(1139,1585333595798167632),(1140,138550948593688),(1145,12550873242),(1146,138552827338838),(1147,8523413698177427456135),(1149,102816686727191),(1150,1693488165703065656),(1154,183625354846295),(1156,13872496542762075086873),(1157,13208332681418425950255),(1162,9335052415876587913410),(1163,999917328333758611),(1165,544965794837250073),(1166,12282282134),(1167,183624952004625),(1168,227053110976534),(1172,16980476124),(1177,14899765402),(1179,202326045761616),(1182,1121520017039089872),(1183,3449191),(1186,8191349782456284315798),(1188,7084297404314104045593),(1189,1121520016837673154),(1190,16712007896),(1192,13872496542762007986201),(1193,139104932823256),(1198,122059885076619),(1200,684627416971264024),(1201,2250768520160596934678),(1202,12953452704),(1203,9150593984536695742522),(1208,1013431976714641568),(1209,1657384043010334767),(1211,193520556769297),(1212,59380608016476),(1214,139103120760986),(1216,139104597319868),(1217,999917328870744214),(1218,6510280730),(1219,396364601467551766),(1222,122059885224090),(1223,851278746333962378),(1227,8302034753246612430993),(1231,1441220604597829661),(1232,237501491314705),(1238,53332220182554),(1243,139104194674893),(1244,102264782872600),(1246,23623114844),(1248,30790016876569),(1251,1121530462198112440),(1253,13208332681419566800943),(1255,2809878),(1256,48384350765078),(1258,139103389196475),(1259,202317388120161),(1260,396364600662482970),(1263,463901551636111385),(1266,66524144779289),(1267,14831853590),(1269,20334780504),(1272,4612122915974116999197),(1277,1121515617918664857),(1278,999917878962176135),(1279,1121530462130856089),(1281,123708011675801),(1285,1040432681274515591),(1287,103908211294230),(1288,86749762600709384699387960),(1294,157236001693722),(1296,1892567),(1298,102816619511958),(1299,1892574),(1300,53332220239897),(1301,9150657044280013029574),(1310,544992186270933072),(1311,3800277004654618165270),(1312,1139540462862344349),(1315,139104932790456),(1316,3547158),(1318,122060556165259),(1320,4966268945),(1323,123314123386405014953541657),(1325,139104932823227),(1329,130857051963501),(1332,911200341774165260861761716313),(1333,71938244396500788295458962),(1334,66526292623385),(1336,103674724075314193145274424),(1339,11806956645352944967740),(1341,122060555313227),(1343,123709823844512),(1356,1049465171914449046),(1357,1949911),(1358,8523395679932774531207),(1360,4464548965583463874585),(1368,1139516821147566234),(1369,139104597278907),(1372,59380608016472),(1374,139104932954299),(1375,1121515067021918378),(1378,96722330575308749361905720),(1379,139104597409985),(1381,22415155270),(1383,102816351076506),(1384,12550750362),(1386,157233853972505),(1390,233653469454384),(1391,1540297598853333017),(1392,1117019716349321382),(1394,1134986279256858705),(1395,116009685147786),(1396,1288115265536188444),(1403,193520556802065),(1418,6510280778),(1427,67707852753721205614714937),(1429,12550856861),(1430,136904634466504),(1437,1040432681274695830),(1439,1360143716006101039),(1443,837748699420827695),(1444,1049460773398061206),(1447,8486511180284925698087),(1448,29058850871),(1449,22415155274),(1450,4697833489),(1451,202317119225873),(1454,35737886384150),(1455,56630755123225),(1457,15101173914),(1459,138553499009120),(1460,183625354764362),(1466,1035945574924869696),(1470,23623114840),(1475,12550873263),(1480,67103352950441142543122578),(1487,13577348633185682464815),(1500,1121502422637977753),(1501,1117015867252736089),(1507,1818799),(1510,58639839069350577686372486),(1513,16443203759),(1521,1135033558256771143),(1522,1044962119425318983),(1523,1135043460975263849),(1528,819740354534367366),(1529,123709823729818),(1532,139104060448956),(1535,9150548930945954291766),(1536,1693419988130259000),(1539,15089733908563463725062),(1540,999920077112828061),(1545,102816686727318),(1546,842274297670328455),(1554,1612345298024849446),(1555,139100771729562),(1560,837749804301860979),(1562,1139516821147631786),(1567,963872585039691799),(1568,117659959230487),(1569,8486186851289478258711),(1571,9150620988537844391975),(1573,6510313494),(1575,1396163716999208998),(1576,25841342136342),(1584,134703195054263),(1592,9150688561780017922200),(1594,139100771704989),(1595,166030618255402),(1598,123617129618052973334986786),(1604,292766964282212369),(1607,202317119365137),(1609,1396207697397170198),(1610,1013416581739552922),(1613,14351864157160289263626),(1614,1360143716006092842),(1619,9150404794861318774800),(1625,123709823795354),(1626,19193618461),(1628,544992186270679065),(1629,16980074653),(1630,19261038680),(1636,130857722790027),(1648,123314123386407213708361757),(1649,183632468435031)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2575554 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e60d18c150029 0x40c1d180cb061d 0x3fe47980268197 0x50e1cd82f7087d) (w 0x1e40a9cacf004d 0x1e4407f82490496 0x2c06680270ae2 0x32c429400b8056)) (q (w 0x68c0a9829880f3 0x9c23d800b00f2 0x172c2b881bb0056 0x9a005c0270056) (w 0x2c543d2402b95a2 0x1e4423d89fd0ffe 0x15c41a2833f0052 0xac083843b10a6))) (q (q (w 0xae2b88347004e 0x174428c87e31211 0xac27e83e480f3 0x2b5403c891a8197) (w 0x26143d2407981de 0x149c37a40ff81de 0x3fc49e80dd00f2 0xa41ac83650882)) (q (w 0xf942b8800b0ea2 0xae065847b0056 0xf7c2e4807901c9 0xe6c17f831100d2) (w 0x1d44014847b13fa 0x540cf82ef0016 0x9c0d185710f22 0xb442e440798056)))) (q (q (q (w 0x1e43ff84050f4a 0x5ac23d89170f22 0xbbc54d84ff0f66 0x1d44013802b033e) (w 0x5e203cc5710016 0x2d2405780e5051a 0x27f41cd82ff129a 0x5ac03c80dd0806)) (q (w 0x1d4454d84ff0f66 0x540cf82ef0016 0x15c43c8847b122e 0x1e601580270346) (w 0xb0c3bb89970f49 0xa405781b7084e 0x11ec0cf82ef0326 0x15c403c802b004e))) (q (q (w 0x4d41f587b28197 0x2c3a880cb153a 0x540cf82ef0326 0x68c3c8847b122e) (w 0x10c42b8802b004e 0x544fe80ef051e 0x9c0d18791122e 0x11042b8847b0056)) (q (w 0x2a7459640cb88f6 0xbe400587510102 0x245c00a89fd0862 0x9c0d185710f22) (w 0x1e4065847b0056 0x1ecc4f58c9c8103 0xdac3d28a9b09fe 0x2c3a880290102))))) (q (q (q (q (w 0x1e440cf82ef0326 0x20601580270ae2 0x32e49f87e30a29 0x6cc3df8c7d0d0d) (w 0x3961be89d70a22 0x13fc44b8b7d0f49 0x15c401480cb0f66 0x210c2fd808101ba)) (q (w 0x3942b140cb8bfe 0x12fc44b84c30f4a 0x5ac3d984ff062a 0x1f8c34580cb02c2) (w 0x1eb439185fb0fe2 0xbbc00587510052 0x11ec48b8015033e 0xac0d185710f22))) (q (q (w 0x20406e80790692 0x134c25f40cb804e 0x5ac3d984ff062a 0xbbc005875102c2) (w 0x11ec48b8015033e 0xac0d185710f22 0x9c040807905f2 0xbbc0c980cb038a)) (q (w 0x1e60158027033e 0xac03c84e5112d 0x247c57288b48103 0xa436b80810f4a) (w 0x2062b88079067e 0x5840b584c10f65 0xcfc0148b148197 0xc04065402980f2)))) (q (q (q (w 0xf3c0508c510cf2 0x11ec04080290f4a 0x64c00587510f22 0xbbc27284e7067e) (w 0x1e4013802b033e 0xdf403a400b8ae2 0x1d1a015c2eb0053 0x3543ff407992e6)) (q (w 0x9e2040c25d00f6 0x584149849b11fa 0x1f8c11d823d03fe 0x9741f040cb8b66) (w 0x3fe23d831501cb 0x24a20a9c30111ad 0x309438e417989be 0x520adc15502b6))) (q (q (w 0x12d41d983bb0422 0x1a0c34e846d0526 0x21243308b670712 0x3d409a85d30f9e) (w 0x1d6c38286cd00b2 0x11ec010859f0efe 0xca20c3c477000a 0x2941d9801505b2)) (q (w 0x167c2538293096a 0x23841f689ac814b 0x239c1b641958f62 0x191c45985d70cc2) (w 0x65646981948357 0x1a0c23d80210356 0x11dc00280a508ee 0x162c01940a5830e)))))) (q (q (q (q (q (w 0x19c418082391192 0x175c47288790132 0x6ec242866b0cca 0x84341819508be) (w 0x1423d80210356 0x29423b8683030e 0x32d461f403380b2 0x98456240a5826e)) (q (w 0x4444a841878eda 0x246c12d81ff0406 0xe540c3800d0e8e 0x1f3c4e8886d0c3a) (w 0x1c1409b87a301ea 0x1645dd82050eb6 0x8423b80330166 0x44623b868308f6))) (q (q (w 0x19ac2eb80a515d1 0x29623d80330042 0x29408889770dd5 0x11dc23d80591776) (w 0x1a0c3fd40a58066 0x1b1435f80f50166 0x294366810d0d7a 0x11ec01084770066)) (q (w 0xbe0a3802e814b 0xe740a7845d1081 0x3bc252410d853a 0xc540934111943a) (w 0x7207fc0ff0062 0x11dc1e7409d813a 0x53e12685a0824f 0x1a0c3c0c307b9)))) (q (q (q (w 0x17c2d6400780be 0x6ae02f862e832b 0x18d20d9c05f0c09 0x17c60341b780be) (w 0x74e02f8c9a839f 0x3ea101c05f19c1 0x17c0c640fb80be 0x88602f8a56831b)) (q (w 0x4620dac05f0369 0x17c033411980be 0x90602f846a80cf 0x6f2000c05f0001) (w 0x11ec286405f888e 0x29e00680a6837b 0x12d2121c3ef16bd 0x11ec0a142458a06))) (q (q (w 0x15e28080568287 0x91e3a38af70d85 0x92e37a84171451 0x17dc471853f0029) (w 0x1d92054c0a904e2 0x2a63c880a902ba 0x1e9400284170585 0x5763ce8751017e)) (q (w 0x2df433585d70221 0x9c63ce8417049b 0x1ddc06b824f157d 0xbe0cf8791005e) (w 0x41c53589370f75 0xbc15d84a5067e 0x1f3c47288490c3a 0x1e44088819f0ba6))))) (q (q (q (q (w 0x1d440ae82710b3e 0xbe3d2837d0f3a 0x1e9423d824d0f39 0x57401783e308ee) (w 0x11dc23d875100b2 0xbc054824a805f 0x11dc3d2847b0f3a 0x1451486f4805f)) (q (w 0x2a63d281ad0f3a 0x1bd206bc7fd0409 0x2520aec79d0d5a 0x199c2618be717ca) (w 0x1eb43fb82cb0ac6 0x343bb87b90e46 0x184c1408764812b 0xa6c05788c70ff6))) (q (q (w 0x5dc53b8b3b0c66 0x25412785f70f22 0x198443a86630fc6 0xdf45be866b0c4e) (w 0x1ddc054815d0f3a 0x1e9401781ad001a 0x1eca04ac47b08ee 0x2df4330809500e2)) (q (w 0x11ec01781ad0f3a 0x2cea038c4770f4a 0x1e7204ac8890436 0xbc0d687a50332) (w 0x11dc038875108f6 0x1c612e843e805f 0x343bb8215084d 0x2e1c17740a98eca)))) (q (q (q (w 0x1682054c7650152 0x8ac224815d805e 0xe9c0c082150752 0x5de13d80a90752) (w 0x8541d382f10491 0x60413d80a88303 0x75c0e8417782ee 0x1543e7861d0592)) (q (w 0x84c07788530266 0x2bc0cf829b08ce 0x8541d382490302 0x2a40bb800d0eee) (w 0x2fc1c5405584f6 0x5720bbc79d0153 0x191c12082ef0a02 0xdfc39187ad11a6))) (q (q (w 0x1d4400687770f3a 0x95428d415d82ee 0x6840e581fc82ef 0x5f60cf817c8333) (w 0x72e61881f90029 0x309c52d842d144d 0xbcc27f88031456 0x72c10382e905ea)) (q (w 0x74600a849f05ce 0x5424f82e702f9 0x24ca0bec1cb03a2 0xbac24f81b1051e) (w 0x215a0d8c59f002a 0x217c3c884590056 0x6c400a859f0ae2 0xac26c81f88057))))))) (q (q (q (q (q (q (w 0x2a6c04d402b802a 0x90c23d88408363 0x11dc42b800512c2 0xac2d0817d0cda) (w 0x460e4801083a3 0x74600a81cd03a1 0x111c1f680db1081 0x13cc26289791572)) (q (w 0x4440e878d10ae 0xba40e884d900b2 0x5f4336802b002a 0x217c232885c8057) (w 0x74622c826682fb 0x1b820fec1a11991 0x8163b185a30ca2 0x6ba109c0af141d))) (q (q (w 0x119425e41af8186 0x45608281148497 0x86e113821b04f9 0x21fa113c0ab0dd5) (w 0xe3a126c47b080e 0x392133c47b0082 0x260c17f40e58602 0x72138c47b1152)) (q (w 0x127c133401d8186 0x1c31d83428187 0x9ac630856a800f 0x11ec00c80210ef6) (w 0x105c2a88bba84cf 0x25e213bc6eb08f6 0x222c266831d14c6 0x130c373859f0856)))) (q (q (q (w 0x9dc4a984470ace 0x11ec5dd86eb082e 0x1645dd427987c6 0x10c41df428188f6) (w 0x254c13c828111e6 0x105c13b83e30ad6 0x9de23d8bbb0dd6 0x9de13b85790b91)) (q (w 0x97c21b88f30ad5 0xa061408279877e 0x9dc23d8bbb07c6 0x9dc1f7826684ef) (w 0x99e1f1847b1776 0x291a13bc571005d 0xf8c3d289530a76 0x99c5dd80590ae2))) (q (q (w 0x11ec5dd828108f6 0x7fc0f6426787c6 0x7b60b589cb047e 0x4da0ffc47704cd) (w 0x17e130805f1422 0x99e609853b065d 0x1e7402f80af0042 0x11ec3cd800d0ed6)) (q (w 0x17e23d87930ae2 0xa060ff8a290f45 0xa363f1886f09ad 0x98414685d10c11) (w 0x29c140828d83fe 0x182418388728503 0xa3e0ff828d0f62 0xa3c3b68b750911))))) (q (q (q (q (w 0xa06006847b0502 0xa040578267187d 0x17c2b88575005e 0x8ea02fc1ff08f6) (w 0x8942d9886f02e2 0x1d3c304809b0ba2 0x15d462080190ec6 0x147412d887682e3)) (q (w 0xe443b642678472 0x5c4133809b051a 0x646208571005e 0x17e23d81ff00be) (w 0x1ec20acc26102b1 0x11ec3cd83f70486 0xba133c05f02e3 0x99e3b182670ae6))) (q (q (w 0x19842408b2b0b0d 0x11ec3cd86090f9e 0x17c0ff826702e2 0xa4c47b810c82e3) (w 0x13e410a877b0462 0x1e5a086c47b0042 0x98402f810d1972 0x5c423d800d0ed6)) (q (w 0x35e1be80d6821b 0x1f4a086c6ad0219 0x9844318aa10afa 0x8c6232870482e3) (w 0xf2c0988a7101ea 0x1e7a133c47b0f26 0x2d9c133830707ee 0x7fc05981590eb6)))) (q (q (q (w 0x98423d879300be 0x34086876d0f46 0x310406b8018821b 0x1d2a0acc10d08f6) (w 0x12a43cf42618486 0x32c2b180b501c2 0x96c3f185b310de 0x2d42e88136816b)) (q (w 0x31040ac87470f46 0x43400c805f03fe 0xb0a02fc47708f6 0x2d623b86eb03fe) (w 0x4365c3860f05dd 0xf2205ac05f0169 0x1f8c2d9886f02ee 0x5de4e7803a82b3))) (q (q (w 0x92425d822b0781 0x85610a83a70302 0x3102115c66316f9 0x432124c47b11f6) (w 0x1b8c23b86eb03fe 0x2d44dc8249049e 0x71c377410d80be 0x1ba40ff810d07ee)) (q (w 0x310402f84770dd6 0x1722086c47b016a 0x854474424980be 0x11ec6208249049e) (w 0x4141e8421580be 0x8544f886d911d2 0x3104086802f0492 0x11dc37580b5015e)))))) (q (q (q (q (q (w 0x17c371847b03fe 0x24846498ae0816b 0x2df433586610c22 0x5dc37789b90526) (w 0x1ba437981ff1882 0x11dc375800d0dbe 0x11ec05a809b0dc2 0x17c2e4810d80be)) (q (w 0x13a408a86d882ef 0x23a409b87cf0cc2 0x31040bb86f50de6 0x11ec37484770dd6) (w 0x17c08680b5001a 0x67205ac05900bf 0x296c2a8842d11e6 0x2d423b805f08f6))) (q (q (w 0x23cc4e340b584ee 0xefc1da84370846 0x17c23d825f04f2 0x17c02c80b508ee) (w 0x15c404d802e80bf 0x414d8a76816b 0x28940778a0b179a 0x1e4c3818217170e)) (q (w 0x643cd87950ed6 0x6b463a819f039a 0x1423d845f0ae2 0x75c507410d80be) (w 0x3bc50580af179a 0x85c5c38a2501d2 0x140cf81cd014e 0x4240b940a780be)))) (q (q (q (w 0x3c2528685020e 0x17541a9400f839a 0x3a608887cf0c3a 0x17c00280a7111a) (w 0xfb43b6847b08be 0x11ec22f810d001e 0x82007c05f000a 0x43623d8019014e)) (q (w 0x175c09b80af0129 0x29c1c48b7d0cd6 0x8aa04ac05f000a 0x8e4131802502b2) (w 0x4cc0778ad0814f 0x29e0538cbd033e 0x2f4c568842d1565 0x29c05f8239033e))) (q (q (w 0x1882053c571005e 0x1d6c1a980bf02b2 0x1e8c3b685d50e8e 0x17c0028095014e) (w 0x3e0868575001e 0x15c40e68191005d 0x17c002800f00b2 0x841c18320801f)) (q (w 0x11ec00c805f08f6 0xecc1eb805e812b 0x1cf405486c4814f 0x10e425240a98ebe) (w 0xc74054810d8b1e 0x29c0e687568153 0xc741d980950152 0x3c2ba805f000a))))) (q (q (q (q (w 0x14086875a812b 0x25418e857500be 0x173c0804095801e 0x163c0bd83210872) (w 0x1bc1d9805f039a 0x29e18e805f000a 0x1d7c3b186a10a49 0xc7402f8005021a)) (q (w 0x3c04a80a70032 0x3a43a340a988f6 0x64054876d0eb6 0x17c002847b014e) (w 0x2562ba8095001e 0x25402c831d0219 0x3e007805f000a 0x2560ab81550389))) (q (q (w 0x2592007c477001d 0x29e01981f5028e 0x17a054c00f00be 0x22ac05440e99156) (w 0x2d402f8005001e 0x3e23b847b001e 0x3b413984b70b2d 0x9140e540a9801e)) (q (w 0xa4c29183b305b2 0x16402f8005001e 0xcf413682c8816b 0xbfc04280830536) (w 0x13ec0eb80610b2e 0x6841ca84370852 0xd1c0fe806b0cbe 0x12e4176827d0636)))) (q (q (q (w 0x9cc2fb849f015e 0x1a6408f820b07f6 0x3c23d859f04d2 0x8c267805f000a) (w 0x8402f800f0066 0x3c12580b508f6 0xa7c4b381308107 0x684030857301de)) (q (w 0x2bc1a3806b00a2 0x842cf811f07ae 0x3c0fc802f08f6 0x17c019805f000a) (w 0x492019c083016a 0x11ec01084eb0716 0x47c0578b67016a 0x146007808300be))) (q (q (w 0x213c1a381990cbd 0x1413483d70bee 0x7e4019805100be 0x92c0524033801e) (w 0x2fc0514051801e 0xb1c0f980e680c3 0x84413e406b8592 0x2a402b849f05b2)) (q (w 0x17c002800f04e6 0x2b7433240578306 0xc419183e30902 0x137401681d503ae) (w 0x9f4289821f09e6 0x10a444584b30436 0x2a4139859f088e 0x17c002805700da)))))))) (q (q (q (q (q (q (q (w 0x3c01981f900a2 0x21d40324031816a 0xb241f1861d00cb 0xe5457381d70646) (w 0x8a401681d505fe 0x137425c827d0536 0x203c19782190b2e 0x17c002859f1252)) (q (w 0x24054800f04e6 0x1d1c2ea85048013 0xc413e875b0e0a 0x8401180090852) (w 0x15c036827308f6 0x2d4019800f03f2 0x92c028805f000a 0xec2754009801e))) (q (q (w 0x8430f8a490cb2 0x3c030802f08f6 0xcc05a847b0042 0x260048b670012) (w 0x107c4fd84fb078d 0x2602c80088047 0x2f4c568843704f9 0x140cf800f041e)) (q (w 0x26004800f80be 0x12016c87b0ce1 0x16004805f014e 0x3c00280e90011) (w 0xfd40db400588ee 0x3e0028bc68013 0x120a017c005144d 0x19a018c377089a)))) (q (q (q (w 0xc601885b10442 0x1894000884311cd 0x74c3fe400186fa 0xce08980f3137a) (w 0x21343fd83f90405 0xd041fc80088077 0xec0e98643135a 0x7bc33385a90066)) (q (w 0x2635482cb054a 0x1ada019c00f05dd 0xc4c17f848f066a 0xa4c27f8459136e) (w 0x7940c6403b800a 0x15e1e9802080a3 0x247202fc155037d 0x3140f2860102c2))) (q (q (w 0x1314037873905de 0x1d7c1be826f0dc2 0x9640044067800a 0x1bf400080670e7a) (w 0x98c2bc837d0082 0x1401787150eba 0x1b5a004c3890aea 0x24013406782ba)) (q (w 0x8e40a88a488013 0xc9435582ef02ea 0x13142ba82090026 0x121c2cb8539046e) (w 0x171c03b406d804e 0x2d5c2d78695021e 0x48c362838103e6 0xa6c2cc84f300da))))) (q (q (q (q (w 0x9c02086fd090e 0x8dc262857509b2 0x29a42b14041800a 0x188c3f188e51802) (w 0x1426282c70c42 0x1b1412089a080db 0x1bc09182ef0d9e 0x10403682590412)) (q (w 0x13643ae8715098a 0x15d411b8487004e 0x94004802f04c6 0x16640dc85968013) (w 0x116411840258536 0x2da40c68646804f 0x1d745e382ef03ca 0x1ef2020c0050e2a))) (q (q (w 0x33439c406d9062 0x1f9c3ad406f800a 0xc340b180af067e 0x1d94077825d07a6) (w 0x20e1f683aa80ef 0x1164220833f0081 0x3bc18380830eb6 0x1dc010875f0eca)) (q (w 0x1401780090ec6 0x1de03783d28083 0x106002806d0081 0x15e05780bf00ad) (w 0x1e7c37781230da1 0x2164b183668107 0x9c2051c4590101 0xb041a284db03f6)))) (q (q (q (w 0x1aa444589150536 0xf4c0de8983013a 0x5f412e805d071e 0x14014409d800a) (w 0x11640fb82c08053 0x323c36280290eb6 0x1409a85d311ca 0x7e412e85eb098a)) (q (w 0x1782052c75f0ec6 0x24fc0af84990c62 0x8418381350ba2 0x2963b1875f014a) (w 0x294002827f0f79 0x2960048041005e 0xf54180864b01b5 0x1bc085898307c2))) (q (q (w 0x1412e873900ee 0x294036876480ef 0xa43d1406d800a 0x214014875a814b) (w 0x29412a809d015e 0x97409a87cf0c3a 0x111c03d409d80ba 0x2965be89bd07c6)) (q (w 0x140be80a30139 0x69456587a2813b 0x21434e8443194e 0x1ec43b1874f060e) (w 0x174c424806d005e 0x2df2053c0410266 0x175404240a987da 0x1aa05ac75b0e8e)))))) (q (q (q (q (q (w 0x1d2c36f80250a12 0x199c2bb4025800a 0x95404282cb0eba 0x2d422c868f004a) (w 0x19840ad80a70152 0x1f8c49f88e50c3a 0x4cc2e885d30f9e 0xbc04e802100c2)) (q (w 0x240be806d0082 0x9440904025800a 0x36c22384630902 0x102c20287a5068a) (w 0x8437a81bd07c6 0x21405780bf0162 0x1ee43c8875104aa 0x10403680250eca))) (q (q (w 0xd1c42c40258012 0xf4c18685eb019a 0x1ae062811e8083 0x259c39c817111d2) (w 0x104010876316ce 0x1b6002857901de 0x174419f886f0be9 0xa7c3af8137003e)) (q (w 0x15e407780410042 0x12c003401f800a 0x1e46983730696 0x191c12081270249) (w 0x2f407c82ef000e 0x1b400f8093187e 0x3bc0208021053e 0x1c543ae81f90af2)))) (q (q (q (w 0x7e403b401f8ebe 0x8241b340418ec6 0x116c05780c9023a 0x2d9c04080d5128a) (w 0x7e42bc825d0082 0xbc0048025003e 0xc1d64041800a 0x6cc31c86490686)) (q (w 0x21bc45f88d30696 0x4cc2e988490ba2 0x1d7409883f107ce 0x12e2bc829f0ebe) (w 0x12c057811f187d 0x1d8c00f80410042 0x7e0048025005e 0x7a020c0bd000d))) (q (q (w 0x30a00fc0250ae6 0x2a82025c0c7003a 0x12c47482050afa 0x1d8c2bc875b08ea) (w 0x1aa2025c4470e7a 0x12c22d811d107a 0x263405783470286 0x9741e9830d00e2)) (q (w 0x240128579005e 0x3bc00f873d0ec6 0x259c408404b800a 0x1b601087630eb6) (w 0x29b417f845311d1 0x116c659839505a6 0x193a03bc00516c6 0xa7c0b683ad039e))))) (q (q (q (q (w 0x187432c8861189e 0x1bf435480f116a2 0x2fc0368077023a 0x15e4077804b0042) (w 0x1c543ab8009004a 0x1cf4017875f0ec6 0x52025c01f04b2 0x158404883e3073e)) (q (w 0x59c3f184d10b56 0x174408e82a70afa 0x4cc1b388db025e 0x1d743ab80250af2) (w 0x1cf43af87630e2a 0x7c004804b04b2 0x118c37e406d805e 0x1d6c1a289f101b6))) (q (q (w 0x1b841f1840b080a 0x1b405780b1037a 0x1cf43ab80250012 0x4a036c01f04b2) (w 0xd9c2e8857d0fc6 0x1b401080bf143a 0x9439e82590096 0x942b9802f003e)) (q (w 0x2412e80288027 0x1dd41be8a3d0042 0x4c3b6802f0ee2 0x961f988c2803f) (w 0x20e437f813f0dc6 0x12e3b480ef01ea 0x1b8c05983f30261 0x12c5aa86c7034a)))) (q (q (q (w 0x1164051802116ea 0x1062025c7530ed2 0x1b6002825d1306 0x1d4c004804b1049) (w 0x4c00f802f0eea 0x16e404a818c8013 0x19ac2eb81288027 0x7e00286611166)) (q (w 0x18ec1b883050355 0x1f9c2e983431092 0xf8c278404b826e 0xd5433b856680ef) (w 0x206002825d058a 0x19a2042c0050275 0x25c41c94091800a 0x206a04ec0050926))) (q (q (w 0x29e29481390506 0x292059c4651481 0x198405240b58f0a 0x30e0778056817b) (w 0x28fc3e786610169 0x198405440b5826e 0x19c451f87cf0f62 0xa1402c80b50042)) (q (w 0x2d62ba82870186 0x30c05a8a3f0f3d 0x2d62ba8285050e 0x136c20280b30de9) (w 0x9741ea80db0122 0x2cc08583188167 0xe3c12e81bd1306 0x22a4058802f00ae))))))) (q (q (q (q (q (q (w 0x1405f8021015e 0x29202bc5730aea 0x4cc3e786610aea 0x311a052c57503f2) (w 0x1f3c33080a70152 0xbbc05280210266 0x2d3c05340a580b2 0x3405a8057014a)) (q (w 0x15e017800f05de 0x8444680610585 0x16402b874700ba 0x3aa02bc00d0aea) (w 0x2d1c17f81470086 0xa430084050736 0x1d6c3ab837d00b6 0x5ac02c8763098a))) (q (q (w 0xbc3af800f05de 0x1b8405f8021015e 0x15c006873d0162 0x3941d74043800a) (w 0x2fc010804306fa 0x1643b1875b015e 0x1cf400782ef02d6 0xbc02b875f001a)) (q (w 0x1340254043800a 0x31443f383b1069a 0x10c1be8c4b0586 0xbbc0b5875b0eba) (w 0x1d7c006873d001e 0x3da021c02f00ae 0x102c24a8491090e 0x2fc0a8852b0042)))) (q (q (q (w 0x3439e87570086 0x49c370404b800a 0x5ac46f89e5168e 0x1d8c025800f05de) (w 0x1d5c3af873d00b2 0x3e021802f001a 0x44030806d0041 0x10c017800d015e)) (q (w 0xbbc08d81248097 0x10640518bc7049a 0x15d40258573005e 0x140218011001e) (w 0x27640e8829e80af 0x325424880ef07c6 0x44017814508b6 0x13da02dc0050086))) (q (q (w 0x3d44708121004e 0x16c021847d005e 0x352013c0050aea 0x124404e83e305b6) (w 0x338c2754061800a 0x18422b845900e6 0x44017814b024e 0x4cc2e988490086)) (q (w 0x12c02b8021004e 0x186002800f0aea 0x10f44c784db0515 0x26042c282d30e22) (w 0x12444b88c71084a 0x1ce00284591072 0x1b4456f8a7b14a1 0x13dc00287b10dde))))) (q (q (q (q (w 0x21bc22c8073029a 0x1ce00281330ba2 0x226c14f80e111d1 0x1744437806100e6) (w 0x8402d80270266 0x12c02c802f00ae 0x10c008800f0aea 0x15e04286c2804f)) (q (w 0xc1c0988b5507c6 0x17437d802101ea 0x44013874b0072 0x12c021802f001a) (w 0x61a007c00f0aea 0x2cfa008c0050746 0x8635f870903ce 0xf82013c00507bd))) (q (q (w 0x142474043800a 0x16e00288268097 0x207a030c0050889 0x144c64073800a) (w 0x296002897c813b 0x2932053c00513f9 0x141bd40a9800a 0x2d60028b908167)) (q (w 0x10d2061c00512b9 0x1439c40c9800a 0x1a60028068819b 0x30206dc0051811) (w 0x1454c40c1800a 0x396002810281c3 0x1632073c00509ed 0x1419540e9800a)))) (q (q (q (w 0x18e002806281d7 0x62a03ac00500e9 0x1407140ed800a 0x3c6002860281c7) (w 0x1c2079c005029d 0x6ec0bf4005800a 0x3d60dd87c680e3 0xd6a07bc1bb0e01)) (q (w 0x6ec22740f98376 0x3960dd80e48203 0x22205cc1bb0171 0x6ec36740898376) (w 0x42e27a86808207 0x4360b084c30935 0x37a087c1e50a15 0xc0401340df89e6))) (q (q (w 0x3d61ba80f48223 0x2602c800f0011 0x1eca007c0cd10ad 0x9ec004405980ce) (w 0x4560d8800880cf 0x2208dccbb0011 0x834004411d840e 0x4861568008823f)) (q (w 0x22092c2b50011 0x42400441298346 0x41e08380088213 0x22082c1050011) (w 0xa5c004412f852a 0x4ce15b80088263 0x2209cc0670335 0x19c2f040a98152)))))) (q (q (q (q (q (w 0x50e03385768277 0x2207cc0f90011 0x296c004414593aa 0x2ce05980088297) (w 0x220a6cab10011 0x23cc004414f957a 0x30e061800882a3 0x220accc150011)) (q (w 0xefc004415b9772 0x57e185800882bb 0x3ea0b0cc350011 0x40400440fb80ce) (w 0x36e06d80088203 0x220b1c4670011 0x1274004403d807a 0x5b61e8800882cf))) (q (q (w 0x220b8c0670b55 0x109c0044047808e 0xd601a800882e7 0x2205cc0b90011) (w 0x13e40044175913a 0x26e04d800882ef 0x22050c0a10011 0x8d4004417b95a2)) (q (w 0x5fe1d3800882fb 0x22033c067031d 0x38c004418386ae 0x61e2f2800881c7) (w 0x220c5c1eb0011 0x3cc00440f181e2 0x15602a800881e7 0x3f2004c1810011)))) (q (q (q (w 0x3c609980f108ca 0x239c1f680650cc1 0x1943a287b080cb 0x1643d240658d06) (w 0x3e007869080b3 0x3f622c817917e5 0x88a099c1211405 0xaa41644179843a)) (q (w 0x1cfc01c86fb0ea2 0x4fe09f8a7e8303 0x2bc62084090379 0x64616c8200831f) (w 0x66600c8b750819 0x24fc202811111ad 0x2fc2fd86e30032 0x31440e280af0162))) (q (q (w 0x1dc43ba873f02d6 0xdf41d741118066 0x1014013876d0602 0x1b8c00c80af034a) (w 0x5ac4e0830910d6 0x66e26280330e7e 0x13602680490c85 0x17cc04180670f95)) (q (w 0x23943d381950002 0x5a405b804901f6 0x23643ef862302d6 0x15e412a88190d12) (w 0xcc0f2812b02ae 0x8f405780e08003 0x8b4201824f0ace 0x130c02340498aa2))))) (q (q (q (q (w 0x20e08786ef008f 0x20a05bc19302f5 0x13cc009812b0d2a 0xcc0be814f0ee2) (w 0x1fc01b40838f4e 0x1704188803f015e 0xb5417f802b032e 0x47c1dc81930252)) (q (w 0x5d40a6815109da 0x29409280330136 0x1fc400081c08057 0x1dc412a88190c3a) (w 0x1c404187b10056 0x5440b740378066 0x75c0f28771007f 0xde01987b3006e))) (q (q (w 0x2c47a80bf11bd 0x54c3ba407f8066 0x1b8c202865d004e 0x45c0898118804f) (w 0x5ec07e80f10baa 0x95411687ab0e42 0x9c16582c9049e 0x16dc30e8019026a)) (q (w 0x2bc05880bf127e 0xac2fd85ff0fe2 0x1fc05281c311be 0xcc038803302d6) (w 0x3142013c571006e 0x23d405f8033016e 0x11c371407f8016 0x111c41b88a712f2)))) (q (q (q (w 0x11e0a7814b09e6 0x134091837d0ed9 0x4440cd81390886 0x176c2f880470eea) (w 0x1c5c3b781e103ba 0x75c01f86a7014a 0xcc01b81e50066 0x15c401b816b00fe)) (q (w 0x1e2013c0270066 0x53c0a584f308b2 0xdf45fc8746806f 0x13145cf851109e6) (w 0x1a5409280370e9e 0x1cfc009c7490026 0x15c43a880330056 0x79401f873e8057))) (q (q (w 0x1d2c3a8802b03ae 0xcc0388571004e 0x15542908528804f 0x1d445f1816b017e) (w 0xde0f683cc8057 0x2c47a802b0f65 0x9c07780330ae2 0xfe0a380528057)) (q (w 0x24241f180850fb1 0xfc377891b0a32 0x64c0bc8160808f 0x14e0e181c503ae) (w 0x64c28784f30079 0x108436885410702 0x5ac0be8c47008e 0x1f8c47285fd00a6))))))))) (q (q (q (q (q (q (q (w 0xcc09a85d10ba6 0x1cc221403d81de 0x404187b0808f 0xcc3b88c7703ca) (w 0x6013802b007a 0x5ac294851f1395 0x24fc05f80330002 0x28742e985fd0ba2)) (q (w 0x122029c02701de 0x11a024c31d028a 0x1dd446b819b0602 0x1a9c0f288550092) (w 0x17f4000816b0386 0x17442e985b3127e 0x5140298019026a 0xcc0838109007a))) (q (q (w 0xac01380ef063a 0x86421880a68003 0x1d3a01ec09b02c2 0x9d436f87471972) (w 0x5bc01f8085049e 0x7043e881d70d86 0x174c2fe803d0326 0xcc02280ef026a)) (q (w 0xf608481071102 0xcc0f280130e95 0x43a5803d0e7e 0x1c5a000c0270056) (w 0x2009c15700be 0x4a41f24001805e 0xd341104027868e 0xae45382c30fce)))) (q (q (q (w 0xcfc22380db0df5 0x191c5a989bd08a2 0x111c054403d8cd6 0x7c07489bd10aa) (w 0x60c03a84030736 0x394006876d06fa 0x7e0008033005e 0xcc01fc11d02e5)) (q (w 0x2c000801f008b 0x93c0ac8948803f 0xbfc03482b90dc6 0x33403780290736) (w 0x11e00687750eda 0x4240138591025d 0x11a013c1290152 0x7c0198183007e))) (q (q (w 0x7e005802f0002 0x11fc1c6884700b5 0x12c53f80eb0736 0x3408d82b308b2) (w 0x2c0178001003e 0x1b8c1f189fe8017 0x90c1d580f7062e 0x1db43b58b750052)) (q (w 0xca00fc00d0ee2 0x40c5818702e6 0x2c0198027003e 0x241200fc02f0002) (w 0x1e943ce818d0c8e 0x1c8c3d687770cea 0xcc2b8801f0f66 0x2c0178001001a))))) (q (q (q (q (w 0x1dac1f68524803f 0x1143b887750eda 0x2c0178001001a 0xedc000401f803e) (w 0x1c3ef4027805e 0x196400b824f072e 0x6340c382890c8e 0x1ddc33a8be302e6)) (q (w 0x3243d987230f5a 0xcc006857111ea 0xbc0058001004e 0xdd4076804a800f) (w 0x5e5b488d3067e 0x105409180f50095 0x175c34586090dc6 0x1dac00b86471166))) (q (q (w 0x3401987710eea 0xbc02284590002 0x7c00080070016 0x1b5c09385c8802f) (w 0x2f9c5f1807d0956 0x37447a87770cea 0x1c00b80330ae2 0x4006800b003e)) (q (w 0x77c0184001805e 0x2e330800783b2 0x5e04983070081 0x7e00680c10ed9) (w 0xda013c4e70261 0xafc098403f860e 0x165426d84dd00c2 0x1060008125058a)))) (q (q (q (w 0x261a022c00102b9 0x104077843100ee 0x646208045072a 0x41fe812d0102) (w 0x62c06881008083 0xcc01780f30102 0x9a020c0410002 0x33c463809f0322)) (q (w 0x97418683d30186 0x6d40a140278002 0x4c01981e50002 0xae440c861d0fe2) (w 0xcc013801381fe 0x402082250af2 0x2fc412e813c804f 0x4c01380011442))) (q (q (w 0x10411285790002 0x183c0c240138066 0x57a013c2250572 0x645dd80270526) (w 0x10400080330026 0x2cc051803a8027 0x1dc2013c0010526 0x28a01dc73f13be)) (q (w 0x1b8a022c0130002 0x8945ae803b8076 0x4c01380451882 0x5fa009c0410066) (w 0x7e00f82b9049e 0x1f7c0c980ef02c5 0xcc0f28001011a 0x2e41098008808b)))))) (q (q (q (q (q (w 0xcc0f28045049e 0x400f80098002 0x2bc077816c803f 0x1160008137026a) (w 0x401780a3003d 0x1daa00fc0410026 0x1b8c5ba8775004a 0x41058172804b)) (q (w 0xbc00f80250066 0x8ba009c0410026 0x64c0d488e501be 0x65c41f85d302aa) (w 0x129c000813711be 0x174200fc03303ca 0x1cfc3ba81370196 0x400d40418002))) (q (q (w 0x1045ae80328037 0x310400d82250083 0xf43a8401b9442 0x189c3448c43169e) (w 0x4c01d8b5d1032 0x12023c0330036 0x229c223855f020a 0x43b6873f0dc6)) (q (w 0x1f3c05e8b4e800b 0x4019813711be 0x6f40148b268093 0x402480af04ba) (w 0x11c002803303ca 0xc2002c01b0026 0x1fa46288661034e 0x95c058816b0f9e)))) (q (q (q (w 0x1ddc3b8803b1066 0x1dbc3b6873f0dc6 0x1c3d940318e2e 0x2d3c0b586ef0f4e) (w 0x1f3c33088d910d6 0x1c3a84047826e 0x11c3a487470dbe 0x1f3c2fe8661012a)) (q (w 0xcc46c81370ba6 0x94c01f86ee800f 0x24fc43785b30066 0x1d1c13086de808f) (w 0x4dc2e880470097 0x1400c8c41000e 0x6c00980330062 0x5c40018138800b))) (q (q (w 0x16cc2ed823f0be2 0x1fa42e88c51034e 0x95c050883302d6 0x1cfc37187710076) (w 0xcc00087170ede 0x28402e8c408007 0xc000803316ba 0x1ba2003c01b000a)) (q (w 0xc612980470156 0x187401881e50301 0xcc09b85d10f9e 0x4c0f88001031e) (w 0x1400d8003000e 0x215401a80428007 0x3940bb825d010e 0xcc00082430ed6))))) (q (q (q (q (w 0xbc3b686e30ee2 0x1c1c00540058006 0x59c08287050db2 0x267c16382cb0536) (w 0x17f404a87cf0c3a 0xcc00080450ba6 0xcc00080f8800f 0x2c12780068017)) (q (w 0x14017800100aa 0x1b2002c0130006 0x1e0008177010e 0x14003826b0049) (w 0x24001802f0016 0x1e7a001c003005e 0x13541d040058052 0x9cc04d8115158e))) (q (q (w 0x27a003c0030002 0x2d45f8830d09c2 0xc00681bd073e 0x89a004c00104ba) (w 0x9740ae40138052 0x7742d8401b8002 0x124015808f01a6 0x1f5c058803306fa)) (q (w 0x292433e84ad0942 0x4c019816b0162 0x974002838f092e 0x4001802f001a) (w 0x34000805d0036 0xfc3cf40138006 0x16cc437893f01ae 0x6401986090ba2)))) (q (q (q (w 0x39a012c003001a 0x1bbc3758c4b088e 0xc0068019004a 0x4c62080190096) (w 0x4e0178003001a 0x225c20c84070011 0x26009802f0002 0x264288810b0a1d)) (q (w 0x21436884210702 0x9601983e307d2 0x132c03385ef0cfd 0x1f44288850f009a) (w 0x21436884210702 0xe5418180d51296 0x1ecc01289d11186 0x21242fe88e50aae))) (q (q (w 0x9601986090ba6 0x94015c03f0065 0x2ec2d9886f127e 0x9601986090ba2) (w 0x16cc437893f0055 0x4dc01285d10dde 0x310400c8013000e 0xc017800d0012)) (q (w 0xf8c34e8056804b 0x4dc2e98b5f1092 0x4c01286df0e96 0x340048c410032) (w 0x8ea009c02f0006 0x96c4848adf012e 0x1f8c3d987b107e6 0x237a012c86f0b66))))))) (q (q (q (q (q (q (w 0x5ac04588d30a0e 0x174c49f8849004a 0x401981370ba2 0x31040098019000e) (w 0xbc001800d0012 0xf2c2ad808a800f 0x292401686590cfa 0x1bcc377816b060e)) (q (w 0x310400c8033000e 0xbc001800d0012 0x2ffc5af40078026 0x4c00386df0e96) (w 0x3401780090032 0x402740038006 0xc00080230006 0x2bc4f381ae800f))) (q (q (w 0x6f403d80c30013 0x4001841104ba 0x2d3c0f288de8027 0x157c62540238eda) (w 0x7941be8384804b 0x93c2b684c3026e 0x94015c1e511b2 0xb0a012c0330046)) (q (w 0x2fc011802507c6 0x1c00980190066 0x114408c4025805e 0x1cfc37d87470ea2) (w 0xcc01287130e92 0xe540144025800e 0xcc01580318332 0x4c0198023005e)))) (q (q (q (w 0x4c00c80bf005e 0xae23180e28027 0x9401589fb0025 0x14401e40138006) (w 0x1d2439f87470ea2 0x1c01980130e26 0x3cc06280148027 0xc105814102ee)) (q (w 0x30c00a40258002 0x19f42d980368057 0x19c452485d10cb2 0x2fc019877116ea) (w 0x4e0128012806b 0xc0de800900f5 0x26000825d0186 0xc0448588130cf9))) (q (q (w 0x5424b80c70086 0x101404e80ef071e 0x7406180050012 0xc000800584ba) (w 0x237a00ac02f0066 0x79446c8255188e 0x2fc0118031003b 0xbc00a80190066)) (q (w 0x8cc00c40158026 0x1d3c3a581e506fa 0x5439f874700ba 0x4c01780010066) (w 0x22cc00b8134802b 0x8e33586610bae 0x5dc079806b001d 0x40178013002a))))) (q (q (q (q (w 0x1184048400f8006 0x412e8009080a 0xa9c13240098006 0x237c41f88d902ca) (w 0x4e00180d90066 0x6c00c80350e7d 0x4fc1b14015805e 0x49c20e80330292)) (q (w 0x1a9c46f40258006 0x3c00181270066 0xcc05f802502d6 0x1cea012c00f005e) (w 0x4c00bc647002e 0x1bec0f182410552 0x1d4401c874b0d86 0x5401287130e92))) (q (q (w 0x49c01785570066 0x6400780070006 0x177409d40078036 0x237c016818903b6) (w 0x1dc436380bf02d6 0xcc38b876f0e7e 0x7401940138002 0x7a43614015817e)) (q (w 0x40c00a874f0e96 0x28c00c80270026 0x401985790246 0x4e003800f0006) (w 0x1a9c044810d16ad 0x49c00080330d8e 0x174c47285fd0006 0x6439f80bf026e)))) (q (q (q (w 0x7a00ec00f1442 0x1c05f804104aa 0xaa419388b0803f 0x1d4401c86fb03ca) (w 0x288400c801d003e 0x4019829309fe 0x760098007001e 0xc26281271141)) (q (w 0xcc39f877102d6 0x740038775001e 0x974008802a803f 0xc00084e30816) (w 0x90400b8c888023 0x1bec15481270d86 0x1d243a880390e96 0xc01980150e26))) (q (q (w 0x7400f80110032 0x1e003800f0026 0xbc00182690015 0x2404d4007800e) (w 0x4843934009800e 0x2e0018007028e 0x17f433083370041 0x3e33885d30f9e)) (q (w 0xe2c2288023048d 0x1c4c361874b0df6 0x1a0c00c80ad001e 0xc0ad801b00b2) (w 0xbc0048007001a 0x172008c0330016 0xcc0018001000a 0x6003800d005e)))))) (q (q (w 0x194082839500c5 0x2c0568683001e 0xbc003800d0066 0x1d2c44681c6800b) (w 0x440048059000a 0x2c0008019015a 0xbc003800d0066 0x409980028003)) (q (w 0xe1768001800e 0x1dfa002c2eb0001 0x1e00080050052 0x7243c885710651) (w 0x1c00180050002 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2936 := (m.lowC 56 0 [57, 58, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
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
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h15 h16 h39 h55 h56 h59 h61 h79 h90 h95 h109 h117 h123 h128
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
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
  have good : Claims4 f s2575554 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1247,Z2250,Z3543⟩,⟨Z389,(R u61 Z1457 61),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3799⟩,⟨Z652,Z1746,(R u127 (R u117 Z2847 117) 127),Z3948⟩,⟨(R (R Z966 u81 81) u84 84),(R u56 (R u39 Z2021 39) 56),(R u61 Z3186 61),Z4089⟩⟩,⟨⟨(R u1 Z104 1),(R u90 (R u82 Z1323 82) 90),Z2270,Z3616⟩,⟨(R u65 Z447 65),Z1504,(R u34 (R u18 Z2557 18) 34),Z3858⟩,⟨Z713,(R u34 Z1801 34),(R u61 Z2931 61),Z4013⟩,⟨(R u117 Z1065 117),(R u109 Z2102 109),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4138⟩⟩,⟨⟨Z176,Z1370,(R (R u109 Z2326 109) u125 125),Z3683⟩,⟨Z541,Z1606,(R Z2646 u123 123),Z3900⟩,⟨Z817,(R u39 Z1856 39),(R Z2990 u26 26),Z4036⟩,⟨(R (R (R Z1153 u7 7) u31 31) u55 55),(R u98 Z2161 98),Z3359,(R (R (R Z1153 u7 7) u31 31) u55 55)⟩⟩,⟨⟨Z244,Z1413,(R u109 Z2363 109),Z3758⟩,⟨Z598,(R u34 (R u1 Z1666 1) 34),(R u117 Z2738 117),Z3924⟩,⟨Z917,(R u98 Z1942 98),(R (R Z3094 u59 59) u64 64),Z4062⟩,⟨(R u56 Z1189 56),(R Z2222 u123 123),Z3495,(R u56 Z1189 56)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u90 Z1264 90),Z2255,Z3572⟩,⟨Z402,(R Z1468 u31 31),Z2468,Z3823⟩,⟨(R u109 Z664 109),(R u39 Z1764 39),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3955⟩,⟨(R u18 Z981 18),(R u56 Z2030 56),Z3197,Z4098⟩⟩,⟨⟨(R u65 Z118 65),(R u90 (R u82 Z1331 82) 90),(R u109 Z2303 109),Z3620⟩,⟨Z486,Z1516,Z2604,Z3863⟩,⟨Z721,(R u34 Z1815 34),Z2947,Z4019⟩,⟨(R u18 Z1081 18),Z2114,Z3321,Z4147⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1390 u95 95) u123 123),Z2341,Z3697⟩,⟨Z548,(R (R (R Z1630 u16 16) u31 31) u64 64),(R u56 Z2664 56),Z3905⟩,⟨Z821,Z1905,Z2997,Z4042⟩,⟨Z1158,(R (R Z2193 u47 47) u59 59),Z3445,Z1158⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u90 Z1423 90),Z2368,Z3763⟩,⟨Z615,(R u98 (R u65 Z1692 65) 98),(R (R u117 Z2747 117) u125 125),Z3929⟩,⟨Z934,(R u98 Z1950 98),(R (R Z3119 u123 123) u128 128),Z4066⟩,⟨Z1196,Z2227,Z3505,Z1196⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u90 Z1271 90),Z2259,Z3579⟩,⟨Z406,(R (R Z1495 u95 95) u125 125),(R Z2484 u128 128),Z3830⟩,⟨Z680,Z1781,(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3981⟩,⟨(R u18 Z986 18),(R (R Z2058 u103 103) u120 120),Z3223,Z4102⟩⟩,⟨⟨(R u65 Z128 65),Z1341,(R u109 Z2309 109),Z3637⟩,⟨(R u15 Z518 15),Z1530,(R (R Z2620 u55 55) u59 59),Z3870⟩,⟨(R (R (R u15 (R Z746 u7 7) 15) u16 16) u47 47),(R u98 Z1829 98),(R (R Z2960 u123 123) u125 125),Z4025⟩,⟨(R u18 Z1088 18),(R u34 Z2128 34),Z3328,Z4156⟩⟩,⟨⟨(R u65 Z226 65),Z1399,Z2345,Z3716⟩,⟨(R Z560 u79 79),Z1646,(R (R (R Z2696 u84 84) u114 114) u120 120),Z3912⟩,⟨(R Z825 u79 79),(R u34 Z1917 34),(R u90 Z3004 90),Z4049⟩,⟨(R Z1179 u95 95),Z2198,Z3463,(R Z1179 u95 95)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z1430,Z2374,Z3773⟩,⟨(R u15 Z619 15),(R u34 (R Z1729 u2 2) 34),(R (R u117 Z2752 117) u125 125),Z3937⟩,⟨Z940,(R (R (R u39 (R Z1983 u7 7) 39) u47 47) u55 55),(R u63 (R u61 Z3125 61) 63),Z4073⟩,⟨(R u56 Z1201 56),Z2231,Z3521,(R u56 Z1201 56)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z1280,Z2266,Z3602⟩,⟨(R u65 Z434 65),(R (R Z1499 u95 95) u125 125),(R Z2513 u53 53),Z3847⟩,⟨Z700,(R Z1795 u103 103),(R u61 Z2919 61),Z3990⟩,⟨(R Z1046 u53 53),(R Z2089 u45 45),(R (R Z3227 u125 125) u128 128),Z4121⟩⟩,⟨⟨Z141,(R (R Z1363 u31 31) u59 59),(R u109 Z2317 109),Z3661⟩,⟨(R u15 Z525 15),(R u90 Z1538 90),(R Z2641 u123 123),Z3875⟩,⟨(R (R (R u15 (R Z750 u7 7) 15) u31 31) u47 47),(R u98 Z1839 98),Z2965,Z4032⟩,⟨Z1100,(R u98 Z2151 98),Z3339,Z4167⟩⟩,⟨⟨(R u65 Z233 65),Z1403,(R u109 Z2358 109),Z3724⟩,⟨Z565,(R (R Z1656 u95 95) u128 128),(R u117 Z2730 117),Z3918⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1932 98),Z3086,Z4054⟩,⟨Z1184,(R Z2217 u123 123),Z3488,Z1184⟩⟩,⟨⟨(R (R Z378 u7 7) u16 16),Z1439,(R u127 Z2414 127),Z3789⟩,⟨(R u15 Z632 15),(R u98 Z1735 98),(R Z2778 u53 53),Z3943⟩,⟨Z962,(R u56 (R u39 Z2014 39) 56),Z3177,Z4081⟩,⟨(R (R (R Z1230 u84 84) u86 86) u120 120),Z2240,Z3538,(R (R (R Z1230 u84 84) u86 86) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z1248,Z2252,Z3553⟩,⟨Z391,(R u61 Z1465 61),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3800⟩,⟨(R u109 Z653 109),(R u39 Z1751 39),(R u127 Z2850 127),Z3950⟩,⟨(R (R Z967 u81 81) u84 84),(R u56 Z2025 56),(R u61 Z3187 61),Z4091⟩⟩,⟨⟨(R u65 Z115 65),(R u90 (R u82 Z1325 82) 90),Z2271,Z3617⟩,⟨(R u65 Z449 65),Z1510,(R u34 (R u18 Z2560 18) 34),Z3860⟩,⟨Z718,(R u34 Z1802 34),Z2932,Z4015⟩,⟨(R u117 Z1069 117),(R u109 Z2103 109),Z3317,Z4139⟩⟩,⟨⟨Z185,Z1381,(R (R u109 Z2327 109) u125 125),Z3684⟩,⟨Z542,Z1617,Z2647,Z3901⟩,⟨Z818,(R (R Z1877 u45 45) u53 53),Z2992,Z4037⟩,⟨(R (R (R Z1154 u7 7) u31 31) u55 55),Z2170,Z3395,(R (R (R Z1154 u7 7) u31 31) u55 55)⟩⟩,⟨⟨Z247,Z1414,(R u109 Z2364 109),Z3760⟩,⟨Z612,(R u34 (R u1 Z1668 1) 34),(R u117 Z2739 117),Z3925⟩,⟨Z922,(R u98 Z1943 98),(R (R Z3096 u59 59) u64 64),Z4063⟩,⟨Z1190,Z2223,Z3496,Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u90 Z1265 90),Z2256,Z3575⟩,⟨Z403,Z1479,Z2474,Z3826⟩,⟨(R Z665 u79 79),(R u39 Z1765 39),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3958⟩,⟨(R u18 Z983 18),(R u56 Z2031 56),(R Z3203 u64 64),Z4099⟩⟩,⟨⟨(R u65 Z125 65),(R u90 (R u82 Z1332 82) 90),(R u109 Z2304 109),Z3632⟩,⟨(R u90 Z497 90),(R Z1525 u26 26),(R (R Z2615 u55 55) u59 59),Z3864⟩,⟨Z722,(R u98 Z1826 98),Z2948,Z4020⟩,⟨(R u18 Z1082 18),Z2117,Z3324,Z4149⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1392 u95 95) u123 123),Z2342,Z3703⟩,⟨Z554,(R (R (R Z1631 u16 16) u31 31) u64 64),Z2671,Z3907⟩,⟨Z822,(R u34 Z1906 34),(R u90 Z2998 90),Z4044⟩,⟨Z1161,(R (R Z2195 u47 47) u59 59),Z3452,Z1161⟩⟩,⟨⟨Z329,(R u90 Z1424 90),Z2369,Z3764⟩,⟨Z616,(R u98 (R u65 Z1694 65) 98),(R (R u117 Z2748 117) u125 125),Z3931⟩,⟨Z935,(R u39 Z1959 39),(R (R Z3120 u123 123) u128 128),Z4068⟩,⟨(R u56 Z1197 56),Z2228,Z3506,(R u56 Z1197 56)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1273,Z2261,Z3582⟩,⟨(R u1 Z417 1),(R (R Z1496 u95 95) u125 125),(R Z2485 u128 128),Z3831⟩,⟨Z681,Z1782,Z2912,Z3983⟩,⟨Z1023,(R (R Z2060 u103 103) u120 120),(R (R Z3224 u125 125) u128 128),Z4115⟩⟩,⟨⟨(R u65 Z129 65),Z1344,(R u109 Z2311 109),Z3639⟩,⟨(R u15 Z519 15),(R u90 Z1532 90),Z2621,Z3871⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u98 Z1836 98),(R (R Z2961 u123 123) u125 125),Z4026⟩,⟨(R u18 Z1089 18),(R u34 Z2134 34),Z3333,Z4157⟩⟩,⟨⟨(R u65 Z227 65),Z1400,(R Z2354 u45 45),Z3719⟩,⟨(R Z561 u79 79),Z1649,(R (R (R Z2699 u84 84) u114 114) u120 120),Z3915⟩,⟨(R Z827 u79 79),(R u34 Z1918 34),(R u90 Z3007 90),Z4050⟩,⟨(R Z1180 u95 95),Z2203,Z3464,(R Z1180 u95 95)⟩⟩,⟨⟨Z353,(R u90 Z1432 90),Z2375,Z3774⟩,⟨(R u15 Z620 15),(R u98 Z1730 98),Z2753,Z3938⟩,⟨Z941,(R (R (R u39 (R Z1984 u7 7) 39) u47 47) u55 55),(R u63 (R u61 Z3128 61) 63),Z4076⟩,⟨(R u56 Z1202 56),Z2233,Z3524,(R u56 Z1202 56)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u90 (R u82 Z1316 82) 90),Z2267,Z3613⟩,⟨(R u65 Z437 65),Z1500,(R u117 Z2525 117),Z3848⟩,⟨Z701,(R Z1798 u103 103),Z2922,Z3995⟩,⟨(R Z1048 u53 53),(R u109 Z2091 109),(R Z3228 u125 125),Z4122⟩⟩,⟨⟨(R Z165 u2 2),(R (R Z1364 u31 31) u59 59),(R u109 Z2320 109),Z3665⟩,⟨(R u15 Z529 15),(R u90 Z1539 90),(R Z2642 u123 123),Z3881⟩,⟨Z814,(R u98 Z1841 98),Z2966,Z4033⟩,⟨Z1129,(R u98 Z2154 98),Z3341,Z1129⟩⟩,⟨⟨(R u65 Z237 65),Z1404,(R u109 Z2359 109),Z3726⟩,⟨Z573,(R (R Z1657 u95 95) u128 128),(R u117 Z2732 117),Z3920⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1936 98),Z3091,Z4056⟩,⟨Z1185,Z2218,Z3489,Z1185⟩⟩,⟨⟨Z380,Z1447,(R u127 (R u109 Z2420 109) 127),Z3791⟩,⟨(R Z643 u45 45),(R u98 Z1736 98),(R u117 Z2787 117),Z3944⟩,⟨Z963,(R u39 Z2016 39),(R u61 Z3183 61),Z4082⟩,⟨(R (R (R Z1231 u84 84) u86 86) u120 120),Z2241,Z3539,(R (R (R Z1231 u84 84) u86 86) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z1260 u26 26),Z2253,Z3559⟩,⟨Z395,(R u61 Z1466 61),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3813⟩,⟨(R u109 Z654 109),(R u39 Z1752 39),(R u56 Z2875 56),Z3952⟩,⟨(R u18 Z971 18),Z2026,Z3194,Z4092⟩⟩,⟨⟨(R u65 Z116 65),(R u90 (R u82 Z1328 82) 90),Z2273,Z3618⟩,⟨(R u65 Z450 65),Z1514,(R u34 (R u18 Z2561 18) 34),Z3861⟩,⟨Z719,(R u34 Z1811 34),(R Z2936 u59 59),Z4017⟩,⟨(R (R Z1070 u81 81) u86 86),Z2106,Z3318,Z4140⟩⟩,⟨⟨(R u1 Z199 1),(R Z1388 u95 95),(R (R u109 Z2328 109) u125 125),Z3686⟩,⟨Z546,(R (R Z1628 u31 31) u64 64),(R u56 Z2652 56),Z3902⟩,⟨Z819,(R u117 (R u109 Z1886 109) 117),Z2994,Z4039⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),Z2179,Z3397,(R (R (R Z1155 u7 7) u31 31) u55 55)⟩⟩,⟨⟨Z275,(R Z1418 u26 26),(R u109 Z2365 109),Z3761⟩,⟨Z613,(R u34 (R u1 Z1669 1) 34),(R u117 Z2742 117),Z3926⟩,⟨Z924,(R u98 Z1948 98),Z3112,Z4064⟩,⟨(R u56 Z1191 56),Z2224,Z3498,(R u56 Z1191 56)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u90 Z1267 90),Z2257,Z3577⟩,⟨Z404,Z1481,Z2476,Z3828⟩,⟨Z671,Z1770,(R u56 (R Z2882 u55 55) 56),Z3959⟩,⟨(R u18 Z984 18),Z2052,Z3220,Z4100⟩⟩,⟨⟨(R u65 Z126 65),(R u90 (R u82 Z1334 82) 90),(R u109 Z2306 109),Z3633⟩,⟨(R Z507 u66 66),(R u90 Z1527 90),(R (R Z2616 u55 55) u59 59),Z3866⟩,⟨Z723,(R u98 Z1827 98),Z2958,Z4021⟩,⟨(R u18 Z1083 18),(R u34 Z2119 34),Z3325,Z4151⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1393 u95 95) u123 123),Z2343,Z3704⟩,⟨Z558,Z1643,Z2681,Z3909⟩,⟨Z823,(R u34 Z1910 34),(R u90 Z3001 90),Z4047⟩,⟨Z1167,(R (R Z2196 u47 47) u59 59),Z3460,Z1167⟩⟩,⟨⟨Z332,Z1426,Z2370,Z3765⟩,⟨Z617,(R u98 (R u65 Z1695 65) 98),(R (R u117 Z2750 117) u125 125),Z3932⟩,⟨Z937,(R (R (R u39 Z1979 39) u47 47) u55 55),(R (R Z3122 u123 123) u128 128),Z4070⟩,⟨Z1199,Z2229,Z3517,Z1199⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z1274,Z2262,Z3589⟩,⟨(R u1 Z421 1),(R (R Z1497 u95 95) u125 125),(R Z2486 u128 128),Z3832⟩,⟨Z691,Z1792,(R u61 Z2917 61),Z3985⟩,⟨Z1025,Z2064,(R (R Z3225 u125 125) u128 128),Z4116⟩⟩,⟨⟨(R u65 Z130 65),Z1349,(R u109 Z2313 109),Z3641⟩,⟨Z522,(R u90 Z1533 90),Z2624,Z3872⟩,⟨(R (R (R (R u15 (R Z748 u7 7) 15) u16 16) u31 31) u47 47),(R u98 Z1837 98),(R Z2963 u125 125),Z4028⟩,⟨(R u18 Z1093 18),(R u98 Z2145 98),Z3335,Z4165⟩⟩,⟨⟨(R u65 Z231 65),Z1401,(R u109 Z2356 109),Z3721⟩,⟨(R Z563 u79 79),(R (R Z1654 u95 95) u128 128),(R u117 Z2727 117),Z3916⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1922 34),(R u90 Z3010 90),Z4051⟩,⟨(R Z1181 u95 95),Z2207,Z3465,(R Z1181 u95 95)⟩⟩,⟨⟨(R (R Z374 u7 7) u16 16),(R u90 Z1433 90),Z2381,Z3784⟩,⟨(R u15 Z621 15),(R u98 Z1731 98),(R u56 Z2767 56),Z3939⟩,⟨Z960,Z2011,(R u63 (R u61 Z3137 61) 63),Z4077⟩,⟨Z1216,Z2235,Z3527,Z1216⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u90 (R u82 Z1319 82) 90),Z2268,Z3614⟩,⟨(R u65 Z443 65),Z1502,(R (R Z2538 u81 81) u114 114),Z3849⟩,⟨Z702,Z1799,(R u61 Z2929 61),Z4005⟩,⟨Z1063,Z2093,(R Z3229 u128 128),Z4123⟩⟩,⟨⟨Z172,(R (R Z1366 u31 31) u59 59),(R (R u109 Z2323 109) u125 125),Z3670⟩,⟨(R u15 Z530 15),Z1542,Z2643,Z3895⟩,⟨Z815,Z1850,Z2977,Z4034⟩,⟨(R (R Z1150 u7 7) u31 31),(R u98 Z2157 98),Z3351,(R (R Z1150 u7 7) u31 31)⟩⟩,⟨⟨(R u65 Z238 65),Z1411,(R u109 Z2361 109),Z3745⟩,⟨Z574,Z1659,(R u117 Z2733 117),Z3922⟩,⟨(R u18 Z890 18),(R u98 Z1937 98),(R (R Z3092 u59 59) u64 64),Z4057⟩,⟨(R u56 Z1186 56),(R Z2219 u123 123),Z3491,(R u56 Z1186 56)⟩⟩,⟨⟨Z382,(R u61 Z1454 61),Z2435,Z3792⟩,⟨Z650,(R u98 Z1739 98),(R (R (R Z2805 u86 86) u114 114) u120 120),Z3945⟩,⟨(R (R Z964 u81 81) u84 84),(R u56 (R u39 Z2019 39) 56),(R u61 Z3184 61),Z4085⟩,⟨(R (R (R Z1234 u84 84) u86 86) u120 120),Z2242,Z3540,(R (R (R Z1234 u84 84) u86 86) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u90 Z1262 90),Z2254,Z3560⟩,⟨Z396,(R u61 Z1467 61),(R (R Z2461 u16 16) u64 64),Z3817⟩,⟨(R u109 Z663 109),(R u39 Z1763 39),(R u56 Z2878 56),Z3953⟩,⟨(R u18 Z972 18),(R u56 Z2028 56),Z3196,Z4097⟩⟩,⟨⟨(R u65 Z117 65),(R u90 (R u82 Z1329 82) 90),Z2275,Z3619⟩,⟨(R u65 Z452 65),Z1515,Z2594,Z3862⟩,⟨Z720,(R u34 Z1814 34),Z2946,Z4018⟩,⟨(R u18 Z1077 18),(R u109 Z2109 109),Z3319,Z4141⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z1389 u95 95) u123 123),Z2329,Z3688⟩,⟨Z547,(R (R (R Z1629 u16 16) u31 31) u64 64),(R u56 Z2654 56),Z3903⟩,⟨Z820,(R u117 (R u109 Z1898 109) 117),(R u90 Z2995 90),Z4041⟩,⟨Z1156,(R (R Z2191 u47 47) u59 59),Z3399,Z1156⟩⟩,⟨⟨Z288,(R u90 Z1421 90),Z2367,Z3762⟩,⟨Z614,(R u98 (R u65 Z1689 65) 98),(R u117 Z2745 117),Z3927⟩,⟨Z926,(R u98 Z1949 98),(R (R Z3118 u123 123) u128 128),Z4065⟩,⟨(R u56 Z1192 56),Z2226,Z3500,(R u56 Z1192 56)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u90 Z1268 90),Z2258,Z3578⟩,⟨Z405,Z1490,(R Z2482 u128 128),Z3829⟩,⟨Z679,Z1780,(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3960⟩,⟨(R u18 Z985 18),Z2055,Z3221,Z4101⟩⟩,⟨⟨(R u65 Z127 65),(R u90 Z1337 90),(R u109 Z2307 109),Z3635⟩,⟨Z512,Z1529,(R (R Z2619 u55 55) u59 59),Z3868⟩,⟨(R (R (R u15 (R Z745 u7 7) 15) u16 16) u31 31),(R u98 Z1828 98),(R (R Z2959 u123 123) u125 125),Z4023⟩,⟨(R u18 Z1087 18),(R u34 Z2125 34),Z3327,Z4155⟩⟩,⟨⟨(R u65 Z225 65),Z1394,Z2344,Z3706⟩,⟨(R Z559 u79 79),Z1644,(R (R (R Z2695 u84 84) u114 114) u120 120),Z3910⟩,⟨(R Z824 u79 79),(R u34 Z1911 34),Z3003,Z4048⟩,⟨(R Z1177 u95 95),Z2197,Z3462,(R Z1177 u95 95)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1427,Z2371,Z3771⟩,⟨Z618,(R u34 Z1723 34),(R (R u117 Z2751 117) u125 125),Z3934⟩,⟨Z938,(R (R (R u39 (R Z1982 u7 7) 39) u47 47) u55 55),(R Z3123 u128 128),Z4071⟩,⟨(R u56 Z1200 56),Z2230,Z3519,(R u56 Z1200 56)⟩⟩⟩,⟨⟨⟨Z88,Z1277,Z2265,Z3591⟩,⟨(R u1 Z426 1),(R Z1498 u125 125),Z2488,Z3833⟩,⟨(R Z695 u16 16),(R Z1794 u103 103),(R u61 Z2918 61),Z3987⟩,⟨Z1037,Z2080,(R (R Z3226 u125 125) u128 128),Z4118⟩⟩,⟨⟨Z139,Z1355,(R u109 Z2315 109),Z3642⟩,⟨(R u15 Z524 15),Z1536,Z2633,Z3874⟩,⟨(R (R (R (R u15 (R Z749 u7 7) 15) u16 16) u31 31) u47 47),(R u98 Z1838 98),(R (R Z2964 u123 123) u125 125),Z4031⟩,⟨(R u18 Z1094 18),(R u98 Z2148 98),Z3337,Z4166⟩⟩,⟨⟨(R u65 Z232 65),Z1402,(R u109 Z2357 109),Z3722⟩,⟨(R Z564 u79 79),(R (R Z1655 u95 95) u128 128),(R u117 Z2729 117),Z3917⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1923 34),Z3071,Z4052⟩,⟨Z1182,Z2214,Z3467,Z1182⟩⟩,⟨⟨(R (R Z377 u7 7) u16 16),(R u90 Z1436 90),(R u127 (R u109 Z2411 109) 127),Z3787⟩,⟨(R u15 Z630 15),(R u98 Z1732 98),(R u56 Z2768 56),Z3941⟩,⟨Z961,(R u39 Z2013 39),(R u61 (R (R Z3149 u45 45) u53 53) 61),Z4078⟩,⟨(R (R Z1229 u84 84) u86 86),Z2236,Z3536,(R (R Z1229 u84 84) u86 86)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u90 (R u82 Z1322 82) 90),Z2269,Z3615⟩,⟨(R u65 Z446 65),Z1503,(R u34 (R u18 Z2551 18) 34),Z3854⟩,⟨Z710,(R u34 Z1800 34),(R u61 Z2930 61),Z4011⟩,⟨(R u117 Z1064 117),(R u109 Z2096 109),(R u127 Z3260 127),Z4135⟩⟩,⟨⟨Z174,(R (R Z1367 u31 31) u59 59),(R (R u109 Z2325 109) u125 125),Z3680⟩,⟨(R u15 Z531 15),(R u90 Z1545 90),(R Z2645 u123 123),Z3896⟩,⟨Z816,Z1852,(R Z2989 u26 26),Z4035⟩,⟨(R (R Z1151 u31 31) u55 55),(R u98 Z2160 98),Z3352,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z239 65),Z1412,(R u109 Z2362 109),Z3756⟩,⟨Z592,(R u34 (R u1 Z1663 1) 34),(R u117 Z2736 117),Z3923⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),(R u98 Z1938 98),(R (R Z3093 u59 59) u64 64),Z4059⟩,⟨Z1187,(R Z2221 u123 123),Z3493,Z1187⟩⟩,⟨⟨Z387,(R u61 Z1456 61),(R (R Z2456 u47 47) u64 64),Z3794⟩,⟨(R u109 Z651 109),(R (R u98 (R Z1745 u66 66) 98) u114 114),(R u127 (R u117 Z2843 117) 127),Z3946⟩,⟨(R (R Z965 u81 81) u84 84),(R u39 Z2020 39),(R u61 Z3185 61),Z4086⟩,⟨Z1235,Z2247,Z3542,Z1235⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
