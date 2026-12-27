import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s2576930 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 704590) (lf 90119) (lf 90119)) (lf 1417261) (lf 1008925627771322520) (lf 3211559)) (node (node (lf 43433863553039) (lf 138555109113976) (lf 43433863553039) (lf 43433863553039)) (lf 11363716797751741530132) (lf 106390194929471084095537184) (lf 3309923)) (node (lf 101715094462613) (lf 1859779) (lf 129758144315562) (lf 85772107743256)) (node (lf 1384611) (lf 6510206993) (lf 2039929) (lf 11677384750))) (node (node (node (lf 4764852231) (lf 15704342614) (lf 4764852231) (lf 4764852231)) (lf 11142112670088899641358) (lf 120960977551514) (lf 3506487)) (node (lf 792713258540826760) (lf 11437260579116744491030) (lf 860261) (lf 3375473)) (node (lf 50031738707987) (lf 47834057990151) (lf 139104396091565) (lf 133051108442136)) (node (lf 56628003266567) (lf 102158438002440724053245970) (lf 68727329366109) (lf 12482723894))) (node (node (node (lf 110512261177481) (lf 126458870415456) (lf 110512261177481) (lf 110512261177481)) (lf 11879702701) (lf 68725987057693) (lf 3162439)) (node (lf 10403111059) (lf 1414164371814629418) (lf 1908841) (lf 3219847)) (node (lf 51129237069845) (lf 1663051) (lf 1990771) (lf 133051376877596)) (node (lf 11879653543) (lf 16443449557) (lf 8658034785) (lf 13087752250))) (node (node (node (lf 13624369291) (lf 16912449637) (lf 13624369291) (lf 13624369291)) (lf 32439284441139) (lf 139103053717661) (lf 3178841)) (node (lf 30238247673875) (lf 1417373) (lf 9150666052578913616040) (lf 9664118800)) (node (lf 10335993998) (lf 15906480331) (lf 66528306159669) (lf 15033172003)) (node (lf 58827831894059) (lf 66526963769431) (lf 3178765) (lf 1597526)))) (node (node (node (node (lf 1335431) (lf 1876046) (lf 1335431) (lf 1335431)) (lf 11611234445) (lf 1794139) (lf 3359023)) (node (lf 96216999387275) (lf 1515701) (lf 1843416) (lf 3424615)) (node (lf 119309428007049) (lf 1745091) (lf 68727060930667) (lf 10200989720)) (node (lf 1482921) (lf 7583899665) (lf 13872528070710125199448) (lf 11677581358))) (node (node (node (lf 9597689991) (lf 16912449622) (lf 9597689991) (lf 9597689991)) (lf 96218744414351) (lf 53332555817037) (lf 3440955)) (node (lf 96766755192968) (lf 31339772715033) (lf 1908965) (lf 3424627)) (node (lf 12550643867) (lf 109964519030918) (lf 1974385) (lf 95667980976156)) (node (lf 96218610196615) (lf 981901281160872082) (lf 1711438235534458972) (lf 704566))) (node (node (node (lf 1812062219) (lf 136354475212896) (lf 1812062219) (lf 1812062219)) (lf 97318524493969) (lf 123709890977997) (lf 3457359)) (node (lf 14161240211) (lf 12550824107) (lf 66528037642313) (lf 3539325)) (node (lf 10537361557) (lf 58829174300683) (lf 1666395641519816786) (lf 11678277678)) (node (lf 12416589993) (lf 16443416725) (lf 3260675) (lf 123157785346106))) (node (node (node (lf 9887797121270329483274) (lf 133056342933606) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 63225878470707) (lf 9298154428528259072156) (lf 3473755)) (node (lf 47832447000599) (lf 4228341815) (lf 58830516477995) (lf 9664315408)) (node (lf 53328528744465) (lf 1062970472097464460) (lf 112434528969722038816768052) (lf 1876131)) (node (lf 102816082665643) (lf 66526963769429) (lf 3490073) (lf 1597541)))) (node (node (node (node (lf 1597579) (lf 16241279054) (lf 1597579) (lf 1597579)) (lf 15906250925) (lf 52232909905947) (lf 3522863)) (node (lf 11745222795) (lf 31339772796967) (lf 106994141352965631956762658) (lf 3211625)) (node (lf 972878684850667656) (lf 1745101) (lf 110016382146554406048989228) (lf 10201251864)) (node (lf 1876149) (lf 50033618231379) (lf 16712114409) (lf 11677769774))) (node (node (node (lf 11208351879) (lf 126458467762266) (lf 11208351879) (lf 11208351879)) (lf 96768768655502) (lf 51133398294557) (lf 3350935)) (node (lf 1812127763) (lf 12416622745) (lf 1612345848116297798) (lf 3309941)) (node (lf 14698111123) (lf 4899528713) (lf 70926084153393) (lf 10469621788)) (node (lf 1035920284480454790) (lf 7852433491) (lf 1056863) (lf 1876022))) (node (node (node (lf 5033385995) (lf 15704342629) (lf 5033385995) (lf 5033385995)) (lf 132503030849681) (lf 121510733455517) (lf 3277139)) (node (lf 29139004497941) (lf 102816283967642) (lf 136905372803303) (lf 3441023)) (node (lf 14832345229) (lf 981896882577490058) (lf 16443662547) (lf 12483584058)) (node (lf 15637881001) (lf 12617996333166656897094) (lf 3350935) (lf 128655343566906))) (node (node (node (lf 112711552868493) (lf 133056611369066) (lf 112711552868493) (lf 112711552868493)) (lf 102816485367955) (lf 6510338127) (lf 3318163)) (node (lf 10268893331) (lf 1507504) (lf 1630361895557480490) (lf 9664503824)) (node (lf 352291) (lf 12322848423038629232654) (lf 139104933028021) (lf 15704809578)) (node (lf 102816082649227) (lf 136904298930389) (lf 3522845) (lf 16107044931)))) (node (node (node (node (lf 1105927) (lf 15033172054) (lf 1105927) (lf 1105927)) (lf 1433647) (lf 12765570287405265141786) (lf 3359031)) (node (lf 2214731791) (lf 34638307581975) (lf 8929260084949279064226) (lf 3244397)) (node (lf 50029725442067) (lf 1630279) (lf 132507057873069) (lf 15369175064)) (node (lf 56628003282983) (lf 50033618214931) (lf 136904835801273) (lf 131953073193006))) (node (node (node (lf 40133852274697) (lf 136354072559706) (lf 40133852274697) (lf 40133852274697)) (lf 62125695688749) (lf 68725987057749) (lf 3227973)) (node (lf 5570256915) (lf 16711622809) (lf 15638257891) (lf 3424633)) (node (lf 120409073868947) (lf 14564270279) (lf 132506990739632) (lf 15369207836)) (node (lf 7046832169) (lf 7852499029) (lf 8658067577) (lf 16241279030))) (node (node (node (lf 10403045515) (lf 16241279077) (lf 10403045515) (lf 10403045515)) (lf 16174686377) (lf 123709890928797) (lf 3424599)) (node (lf 99516071190675) (lf 2072763) (lf 136905372803241) (lf 83572547584016)) (node (lf 10335993998) (lf 7315497035) (lf 1099011914909499570) (lf 1335374)) (node (lf 25841543503883) (lf 1777753) (lf 3514795) (lf 138550948364346))) (node (node (node (lf 25839664226315) (lf 136355548954736) (lf 25839664226315) (lf 25839664226315)) (lf 1089970077883973778) (lf 1843297) (lf 3490145)) (node (lf 31338296188951) (lf 811075) (lf 129207851638955) (lf 131951059927056)) (node (lf 1400995) (lf 6510207049) (lf 2040051) (lf 16241680498)) (node (lf 6862972516324592599178) (lf 123709622395033) (lf 3227941) (lf 16643981379))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 14630469710) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7315234859) (lf 1117015867454554264) (lf 3326247)) (node (lf 43433863536651) (lf 12416622771) (lf 15101296856) (lf 3342691)) (node (lf 119307280507029) (lf 11953940565911115726914) (lf 1062978719843958954) (lf 10200834072)) (node (lf 1417379) (lf 7583948817) (lf 66528306077753) (lf 102266258800686))) (node (node (node (lf 2617434119) (lf 16107044950) (lf 2617434119) (lf 2617434119)) (lf 11142112669538808283150) (lf 120410617757850) (lf 3522871)) (node (lf 79724123619464) (lf 1515577) (lf 893029) (lf 3482023)) (node (lf 50031738707979) (lf 56630151012359) (lf 8855504637150434525356) (lf 136349643374616)) (node (lf 56628540137479) (lf 102158438020455122562727954) (lf 14020102025498824900700) (lf 548918))) (node (node (node (lf 900812294115631238) (lf 128657893703776) (lf 900812294115631238) (lf 900812294115631238)) (lf 97318524526737) (lf 68725718491165) (lf 3162443)) (node (lf 12013723795) (lf 1414164371814629402) (lf 66528037642343) (lf 3375485)) (node (lf 10478164982626875818004) (lf 50033081294923) (lf 64329148555347) (lf 136349911810076)) (node (lf 12416524455) (lf 14564368533) (lf 8657969249) (lf 12482887738))) (node (node (node (lf 13624500363) (lf 16913309820) (lf 13624500363) (lf 13624500363)) (lf 63225610018867) (lf 139103053652125) (lf 3359067)) (node (lf 47830433718291) (lf 2072749) (lf 1925227) (lf 102264245534736)) (node (lf 18143888220177) (lf 15906611405) (lf 68727329415253) (lf 15033720928)) (node (lf 58827026554891) (lf 53332287348761) (lf 3178773) (lf 14631329882)))) (node (node (node (node (lf 1597575) (lf 15435874382) (lf 1597575) (lf 1597575)) (lf 15906218155) (lf 52233044189267) (lf 3408175)) (node (lf 9731956871) (lf 1482901) (lf 1859683) (lf 3457383)) (node (lf 828746454143238280) (lf 1679561) (lf 68726792478765) (lf 102264782405656)) (node (lf 1876137) (lf 7584096273) (lf 13872528070710125199416) (lf 11677646894))) (node (node (node (lf 10134560903) (lf 123159932829786) (lf 10134560903) (lf 10134560903)) (lf 792729753094504590) (lf 68725987057755) (lf 3473723)) (node (lf 96766755176584) (lf 66524279136297) (lf 1941733) (lf 3506547)) (node (lf 14698127515) (lf 1646665) (lf 7584194665) (lf 10469425180)) (node (lf 127005338443943) (lf 1089987672217763986) (lf 16980549853) (lf 14630469686))) (node (node (node (lf 2885804043) (lf 138553498501216) (lf 2885804043) (lf 2885804043)) (lf 132503030849705) (lf 139103322218715) (lf 3490127)) (node (lf 14161436819) (lf 12550824091) (lf 66528037642281) (lf 3359103)) (node (lf 121506572230805) (lf 99740291179273090748661770) (lf 1666395641519816754) (lf 442403)) (node (lf 11879653513) (lf 9003002018649834406036) (lf 3285391) (lf 12483076154))) (node (node (node (lf 86321394720907) (lf 136354877866086) (lf 86321394720907) (lf 86321394720907)) (lf 63225610002451) (lf 9298167940976408625308) (lf 3490139)) (node (lf 47832446984211) (lf 4228341807) (lf 1630362445917470794) (lf 9664380944)) (node (lf 1297089471455625232) (lf 5302214727) (lf 112434676543674628493180980) (lf 15435874339)) (node (lf 96218878664843) (lf 66526963769369) (lf 3522841) (lf 1876163)))) (node (node (node (node (lf 1335443) (lf 16643981390) (lf 1335443) (lf 1335443)) (lf 1417357) (lf 12765570287955625001034) (lf 3277107)) (node (lf 11745222791) (lf 31339772796951) (lf 106994141370980030466244642) (lf 3309929)) (node (lf 972878684850651272) (lf 1876173) (lf 110016824881924623227781164) (lf 119856968712216)) (node (lf 1026919682631073954) (lf 63227757764691) (lf 16712016089) (lf 15369355310))) (node (node (node (lf 11208417415) (lf 128657491050586) (lf 11208417415) (lf 11208417415)) (lf 96218677297294) (lf 68725718605901) (lf 3547567)) (node (lf 3422740499) (lf 16711622837) (lf 1612345848116297766) (lf 3252619)) (node (lf 12550627467) (lf 729161) (lf 13577380161132188991536) (lf 10469687324)) (node (lf 1384489) (lf 5704933397) (lf 1056831) (lf 15435874358))) (node (node (node (lf 5033517067) (lf 15705350250) (lf 5033517067) (lf 5033517067)) (lf 11879686289) (lf 139103053766861) (lf 3293523)) (node (lf 46731190542357) (lf 1532085) (lf 132506789404873) (lf 3473791)) (node (lf 990878240020267148) (lf 1053954476615417994) (lf 16309313747) (lf 1597475)) (node (lf 15637749897) (lf 12617996333166656897046) (lf 3416479) (lf 131953878499386))) (node (node (node (lf 918828891648401546) (lf 136355146301546) (lf 918828891648401546) (lf 918828891648401546)) (lf 133603213598867) (lf 6376087639) (lf 3375457)) (node (lf 10268893319) (lf 581699) (lf 130307900334283) (lf 15369109520)) (node (lf 417827) (lf 6510207053) (lf 9150688575524852891828) (lf 16107044899)) (node (lf 129205167055019) (lf 123709622493337) (lf 3293473) (lf 16107724912)))) (node (node (node (node (lf 2617319431) (lf 827478) (lf 2617319431) (lf 2617319431)) (lf 25841409253391) (lf 121510733439131) (lf 3408183)) (node (lf 3288473609) (lf 11437260579666835947558) (lf 8929278099347788546210) (lf 3309933)) (node (lf 32437539397643) (lf 47834058006599) (lf 139104127639757) (lf 126454038577176)) (node (lf 56628540153895) (lf 63227757748243) (lf 1121530463204868280) (lf 133052584837166))) (node (node (node (lf 84122371432583) (lf 138553095848026) (lf 84122371432583) (lf 84122371432583)) (lf 26941189333009) (lf 53332555767837) (lf 3260741)) (node (lf 5570453523) (lf 1116994424494424216) (lf 15638257831) (lf 3449251)) (node (lf 120409073868939) (lf 15638143177) (lf 16175169712) (lf 126454307012636)) (node (lf 7046897705) (lf 14564368595) (lf 8658067569) (lf 16643981366))) (node (node (node (lf 11476787339) (lf 16242221170) (lf 11476787339) (lf 11476787339)) (lf 16174686353) (lf 139103322218701) (lf 3473751)) (node (lf 954862087519248530) (lf 16980074653) (lf 132506789159081) (lf 85771570872336)) (node (lf 1261718) (lf 761933) (lf 2007157) (lf 704547)) (node (lf 58827026571307) (lf 53332287348821) (lf 3547567) (lf 639043))) (node (node (node (lf 43431850270731) (lf 138554572243056) (lf 43431850270731) (lf 43431850270731)) (lf 1482805) (lf 6510321753) (lf 3514795)) (node (lf 48929945346057) (lf 1630403) (lf 129758144512202) (lf 133050571571216)) (node (lf 1466531) (lf 7583948873) (lf 2040039) (lf 16643981347)) (node (lf 8633859947400709554314) (lf 136904298930329) (lf 3260709) (lf 16644595832))))) (node (node (node (node (node (lf 1138823) (lf 15033172046) (lf 1138823) (lf 1138823)) (lf 11879686315) (lf 1117012018828214424) (lf 3522857)) (node (lf 43433863536647) (lf 1482931) (lf 15101296856) (lf 3359079)) (node (lf 101715094462601) (lf 1646787) (lf 129207784521898) (lf 10939990040)) (node (lf 1482915) (lf 7584096333) (lf 70926621024345) (lf 11677491246))) (node (node (node (lf 4764917767) (lf 16241279062) (lf 4764917767) (lf 4764917767)) (lf 97318524510351) (lf 1810525) (lf 3359035)) (node (lf 792713258540826760) (lf 31339772813337) (lf 958565) (lf 3359091)) (node (lf 10537361555) (lf 56630687883271) (lf 9298226494919463764140) (lf 138548666662936)) (node (lf 88858040197222780681601030) (lf 133605361361107) (lf 1711438235534524524) (lf 1597494))) (node (node (node (lf 900812294652502150) (lf 131956428636256) (lf 900812294652502150) (lf 900812294652502150)) (lf 132503030849709) (lf 105181121517887267174711324) (lf 3342667)) (node (lf 14161207443) (lf 1414164371814563866) (lf 66527500755017) (lf 3391869)) (node (lf 10478164982626875817996) (lf 58829979639883) (lf 64329148424243) (lf 138548935098396)) (node (lf 11342766217) (lf 16443482325) (lf 3162371) (lf 12482953274))) (node (node (node (lf 15944059559947) (lf 128658296356966) (lf 15944059559947) (lf 15944059559947)) (lf 63225878454323) (lf 9298167940976811344028) (lf 3391835)) (node (lf 30238247673863) (lf 2072733) (lf 59930565173323) (lf 9664225296)) (node (lf 53328528777241) (lf 14832738445) (lf 68727597867093) (lf 1876003)) (node (lf 58827831861259) (lf 66526426882121) (lf 3195157) (lf 15033983072)))) (node (node (node (node (lf 1204363) (lf 15704342606) (lf 1204363) (lf 1204363)) (lf 1450157) (lf 51133398278219) (lf 3440943)) (node (lf 96216999387271) (lf 2007221) (lf 63229100089443) (lf 3506535)) (node (lf 972861642219094152) (lf 1745097) (lf 68727060930637) (lf 13087473688)) (node (lf 1482925) (lf 12396716473472743178256) (lf 13872528070710125068344) (lf 119858445107246))) (node (node (node (lf 11208302727) (lf 14630559834) (lf 11208302727) (lf 11208302727)) (lf 96768768688294) (lf 53332555816989) (lf 3506491)) (node (lf 1204243) (lf 66524279136281) (lf 2007269) (lf 3539315)) (node (lf 120407060603027) (lf 598087) (lf 62129722695729) (lf 102265050841116)) (node (lf 127005338427527) (lf 5973385299) (lf 16980484317) (lf 15033172022))) (node (node (node (lf 5033287691) (lf 15435874405) (lf 5033287691) (lf 5033287691)) (lf 11879702673) (lf 123709890977949) (lf 3244369)) (node (lf 7748434236364146507923) (lf 12550758555) (lf 108807456308923179341512744) (lf 3383707)) (node (lf 10537361549) (lf 129207314784459) (lf 1666395641519685682) (lf 1335350)) (node (lf 15637815465) (lf 48934106488855) (lf 3293443) (lf 15369453626))) (node (node (node (lf 95118293082253) (lf 138553901154406) (lf 95118293082253) (lf 95118293082253)) (lf 63225878437907) (lf 6510338139) (lf 3539291)) (node (lf 47832446984199) (lf 4228309039) (lf 1630362445917470762) (lf 119856431841296)) (node (lf 1335331) (lf 5302214671) (lf 139104664576213) (lf 15436374118)) (node (lf 129204361732267) (lf 66526426767385) (lf 3375389) (lf 15436636262)))) (node (node (node (node (lf 1597587) (lf 16912449614) (lf 1597587) (lf 1597587)) (lf 1941677) (lf 12765570287955625000986) (lf 3309875)) (node (lf 783705509597364358) (lf 34638441930775) (lf 133606435250403) (lf 3391851)) (node (lf 1269787) (lf 1876181) (lf 139104396091627) (lf 123155503644696)) (node (lf 1368103) (lf 63228026200147) (lf 16711884985) (lf 126455514972206))) (node (node (node (lf 13355901063) (lf 131956025983066) (lf 13355901063) (lf 13355901063)) (lf 1450033) (lf 51133398229021) (lf 3178821)) (node (lf 5570224147) (lf 12416524441) (lf 1612345848116068390) (lf 3375481)) (node (lf 14698111115) (lf 860233) (lf 132507057856689) (lf 119857237147676)) (node (lf 3825541159) (lf 6241853525) (lf 778303) (lf 15704342582))) (node (node (node (lf 9597722763) (lf 16107044965) (lf 9597722763) (lf 9597722763)) (lf 16174686381) (lf 139103053766813) (lf 3359063)) (node (lf 10182981059645553156114) (lf 1532077) (lf 132506789404841) (lf 3506559)) (node (lf 10403111055) (lf 1679437) (lf 16309313715) (lf 1597603)) (node (lf 1400875) (lf 12617996333166656798742) (lf 3449251) (lf 133053390143546))) (node (node (node (lf 918828892453707914) (lf 138554169589866) (lf 918828892453707914) (lf 918828892453707914)) (lf 837768498751226002) (lf 6376087631) (lf 3408225)) (node (lf 83573018345606) (lf 614467) (lf 130307900334251) (lf 126453501706256)) (node (lf 811043) (lf 7583948877) (lf 9298262528114529304756) (lf 16107462768)) (node (lf 129204361715851) (lf 136903762026649) (lf 3326241) (lf 16241279043)))) (node (node (node (node (lf 4764803079) (lf 1876054) (lf 4764803079) (lf 4764803079)) (lf 11142112670088899674150) (lf 120960977617098) (lf 3424567)) (node (lf 3288604689) (lf 11437260579666835947542) (lf 1876069) (lf 3342701)) (node (lf 50029725442059) (lf 56630687899719) (lf 139104127639725) (lf 128653061865496)) (node (lf 30239724199943) (lf 63228026183699) (lf 2072701) (lf 136351119769646))) (node (node (node (lf 92918464454791) (lf 15033213024) (lf 92918464454791) (lf 92918464454791)) (lf 62125695688745) (lf 68725987057741) (lf 3293509)) (node (lf 10134659219) (lf 1531963) (lf 15504007335) (lf 3506553)) (node (lf 8043618171440365453450) (lf 14564270217) (lf 16175136944) (lf 128653330300956)) (node (lf 7046766601) (lf 14832804051) (lf 8658067553) (lf 16912449590))) (node (node (node (lf 13624270987) (lf 16643981413) (lf 13624270987) (lf 13624270987)) (lf 8855234388183685070992) (lf 123709890863261) (lf 3490135)) (node (lf 954862087519273109) (lf 1482909) (lf 8855486620552901755048) (lf 10939924496)) (node (lf 1261710) (lf 893005) (lf 68727597867123) (lf 1335382)) (node (lf 58827831877675) (lf 66526426882133) (lf 3383707) (lf 1597518))) (node (node (node (lf 25839664226311) (lf 136355683172466) (lf 25839664226311) (lf 25839664226311)) (lf 7852171315) (lf 6510321697) (lf 3539297)) (node (lf 84628054252200188107210772) (lf 1663171) (lf 129758144512170) (lf 136349106503696)) (node (lf 1859747) (lf 5302198289) (lf 1990887) (lf 16644333688)) (node (lf 8633913990596238000266) (lf 136903761928345) (lf 3309861) (lf 16912449603))))) (node (node (node (node (node (lf 1204359) (lf 827470) (lf 1204359) (lf 1204359)) (lf 1417387) (lf 1117015867454455960) (lf 3244331)) (node (lf 9731956875) (lf 12148170901) (lf 1843420) (lf 3408231)) (node (lf 119309428007063) (lf 1679555) (lf 1941613) (lf 95667712540696)) (node (lf 1417385) (lf 7584096329) (lf 66527500640313) (lf 13087653934))) (node (node (node (lf 79187223900077411688054791) (lf 16643981398) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 97318524477583) (lf 53332555817045) (lf 3391803)) (node (lf 96766755192972) (lf 66524279136309) (lf 1876195) (lf 3391859)) (node (lf 10537361547) (lf 98531217785703672605851654) (lf 9298240007367613317292) (lf 10940022812)) (node (lf 88859811084653856798556166) (lf 133605361344659) (lf 1711438235534524508) (lf 639030))) (node (node (node (lf 1138699) (lf 133055940280416) (lf 1138699) (lf 1138699)) (lf 11879702697) (lf 123709890978005) (lf 3440975)) (node (lf 12013756563) (lf 11584834533905444192282) (lf 66527500754985) (lf 3416479)) (node (lf 86322065875085) (lf 50033081278475) (lf 63228563054643) (lf 11677319203)) (node (lf 15637749927) (lf 14832803989) (lf 3187075) (lf 119859250413626))) (node (node (node (lf 24740957921293) (lf 131956831289446) (lf 24740957921293) (lf 24740957921293)) (lf 32439284424723) (lf 9298167940976811278492) (lf 3440987)) (node (lf 47830433718279) (lf 1135009372759752860) (lf 59930564976683) (lf 13087408144)) (node (lf 53328528777233) (lf 15906480269) (lf 68727597867061) (lf 1335397)) (node (lf 90068884478223274941366282) (lf 66526426882073) (lf 3162391) (lf 1876035)))) (node (node (node (node (lf 1335435) (lf 16107044942) (lf 1335435) (lf 1335435)) (lf 11879686285) (lf 51133398278171) (lf 3457327)) (node (lf 11745239183) (lf 34638441930803) (lf 106993846205060452603936802) (lf 3539303)) (node (lf 972878684850667668) (lf 1876169) (lf 68727060930605) (lf 10201186328)) (node (lf 1876141) (lf 1728595) (lf 13872528070709319761976) (lf 123156980039726))) (node (node (node (lf 10134610055) (lf 15369715802) (lf 10134610055) (lf 10134610055)) (lf 96768768688270) (lf 68725718605909) (lf 3522875)) (node (lf 3422724115) (lf 66524279021593) (lf 1892455) (lf 3178869)) (node (lf 12550627475) (lf 7047028807) (lf 8657969257) (lf 13087506460)) (node (lf 783718705347707014) (lf 6241820755) (lf 139104597410012) (lf 827446))) (node (node (node (lf 2885902347) (lf 15436914790) (lf 2885902347) (lf 2885902347)) (lf 16174686383) (lf 139103053766869) (lf 3162451)) (node (lf 15944596496403) (lf 102816351084699) (lf 108807751488355205353373736) (lf 3408255)) (node (lf 14832345237) (lf 129207314768011) (lf 1666395090623021106) (lf 12482723875)) (node (lf 12416524425) (lf 47834326425623) (lf 3326211) (lf 126456320278586))) (node (node (node (lf 112710479126669) (lf 131957099724906) (lf 112710479126669) (lf 112710479126669)) (lf 92487031319405306755432466) (lf 6510338135) (lf 3244381)) (node (lf 10256632912558071889926) (lf 1515697) (lf 1630362445917274154) (lf 123154966773776)) (node (lf 319523) (lf 5302181903) (lf 134706483601589) (lf 15704342563)) (node (lf 129205167038635) (lf 103972048137830297449857048) (lf 3490077) (lf 15705071722)))) (node (node (node (node (lf 873787397950750854) (lf 14630469718) (lf 873787397950750854) (lf 873787397950750854)) (lf 15906218125) (lf 12765570287955624935450) (lf 3391797)) (node (lf 1187857) (lf 30239992635415) (lf 8634112179769926238370) (lf 3457387)) (node (lf 32437539397651) (lf 1026937276964864194) (lf 132507057873101) (lf 10201374744)) (node (lf 30239724216359) (lf 63228026216531) (lf 136905641238745) (lf 128654538260526))) (node (node (node (lf 13745036271623) (lf 133055537627226) (lf 13745036271623) (lf 13745036271623)) (lf 26941189365777) (lf 68725718605853) (lf 3195205)) (node (lf 3422773267) (lf 16711622825) (lf 1612345298024710182) (lf 3408249)) (node (lf 14698373275) (lf 7047159881) (lf 16175169768) (lf 123155772080156)) (node (lf 7046766631) (lf 7852466261) (lf 210015311609918) (lf 16107044918))) (node (node (node (lf 10403029131) (lf 16108003440) (lf 10403029131) (lf 10403029131)) (lf 11879653521) (lf 139103322218709) (lf 3408215)) (node (lf 86321931657363) (lf 1532061) (lf 136905372803273) (lf 3539327)) (node (lf 10335993998) (lf 630859) (lf 16309182643) (lf 639011)) (node (lf 32438747504683) (lf 12617996332616565440534) (lf 3482023) (lf 136351925076026))) (node (node (node (lf 1171471) (lf 133057014022256) (lf 1171471) (lf 1171471)) (lf 1089973376486105250) (lf 6376054863) (lf 3440993)) (node (lf 1253401) (lf 680003) (lf 130307900137643) (lf 128652524994576)) (node (lf 1368227) (lf 5302231057) (lf 9298276040562678857908) (lf 16241279011)) (node (lf 129205167022219) (lf 136904298930377) (lf 3178789) (lf 16241942642)))) (node (node (node (node (lf 1543626759) (lf 15435874390) (lf 1543626759) (lf 1543626759)) (lf 11142112670088899674126) (lf 120960977617050) (lf 3473719)) (node (lf 97316511015049) (lf 11437260579666835849238) (lf 827491) (lf 3285391)) (node (lf 50031738724379) (lf 56630687948871) (lf 139104396091597) (lf 131951596797976)) (node (lf 56628540203047) (lf 102157552558725185994768402) (lf 70926889558125) (lf 138550143057966))) (node (node (node (lf 92919001325703) (lf 15369764960) (lf 92919001325703) (lf 92919001325703)) (lf 62125695688721) (lf 53332555702301) (lf 3342661)) (node (lf 10403094675) (lf 32439015923739) (lf 1044962122311188646) (lf 3187075)) (node (lf 1286173) (lf 15638012041) (lf 132506990739632) (lf 131951865233436)) (node (lf 89464347826477860678582280) (lf 14832836821) (lf 8658034801) (lf 12482797626))) (node (node (node (lf 11476885643) (lf 16644874360) (lf 11476885643) (lf 11476885643)) (lf 1466419) (lf 139103322218653) (lf 3539287)) (node (lf 1237015) (lf 2072757) (lf 9150634525732254580904) (lf 95667175669776)) (node (lf 1228942) (lf 14832738507) (lf 66528306159701) (lf 14631067738)) (node (lf 32438747488267) (lf 53332287348809) (lf 3522823) (lf 704579))) (node (node (node (lf 43431850270727) (lf 138554706460786) (lf 43431850270727) (lf 43431850270727)) (lf 7852204085) (lf 6510288929) (lf 3162467)) (node (lf 84628054252200188107210760) (lf 1728707) (lf 1062978719843958954) (lf 138548129792016)) (node (lf 10773348927599370633250) (lf 7584096335) (lf 16644980966) (lf 16912769148)) (node (lf 8633913991695749628042) (lf 1117015867454554312) (lf 3326245) (lf 16913031292))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x220e377823f0f1d 0x2124442c37f1025 0x5d4259488790f2 0x1b34342488982de) (w 0x1a2435d860c8d0b 0x210426188489117 0x21141f5871e911b 0x1aec35c488f90f2)) (q (w 0x182636686089123 0x1ae4449c6bb0ced 0x225626185888d73 0x17762ee86cb0b6d) (w 0x1b2a44bc6cd0d69 0x16dc33988998d9a 0x227634286b49137 0x1bd2312c6cd0c49))) (q (q (w 0x17f244fc8670716 0xc0c0bf863d0ce2 0x228e2eb868a9143 0x226435a48a5896e) (w 0x2254453c5b71133 0x225e44b86189153 0x22ae17e830109f5 0x8ca35ec5d90d79)) (q (w 0x67c10e48ad83e6 0x20d4216873e915f 0x22ce36a85b69163 0x22d60af80c102b9) (w 0x5a45bc1e1043d 0x11245cc17b04e6 0xa0c13a48bb805a 0x22f628a85368507)))) (q (q (q (w 0x13ea45fc44b090d 0xac40c948c18a2a 0x23161fc84889187 0x5a463c3fb0911) (w 0x19e2464c7e10eba 0x1a8c32446798cf6 0x233633d864a9197 0x198a30ec5d50c39)) (q (w 0x176431646638d9a 0x23463638626919f 0x5a467c8cf0cd5 0x1b0a3afc7e30ebe) (w 0x1ffc00b48d38cc6 0x1f9400b48d58efe 0x1d4400b47638ec6 0x83417347518f82))) (q (q (w 0x1b442db48d785e2 0xc5c22d848691b3 0x236e24483f907e6 0x237622d8457062d) (w 0x205a461c2b51185 0x183a46fc47508ee 0x11dc40c45d78bae 0xa8c14f447188e2)) (q (w 0x2014237880091c3 0x1da63b4801691c7 0x4c4472c135002d 0xbf417f841c91cf) (w 0x1866366861891d3 0x188235ec6bd0b19 0x12b42d745d98bb2 0x1aec32c48eb8956))))) (q (q (q (q (w 0x23be366865491db 0x1d3400b48f18d6a 0x1a8c36948f38f4a 0x183e2db860f11eb) (w 0x176c30848f78442 0x23e632f82210c23 0x191a35ec6bd0cb9 0x7ac117464791da)) (q (w 0x1ea41f087ba83d7 0x1b1247ec7ad11f7 0x91c0c948ff8d8e 0x20743ae878b05a6) (w 0x230a480c20d0f8a 0xb5416c88630efe 0x1d3416a88c29207 0x184a3a6c7a10f62))) (q (q (w 0x172e2fd826f0b96 0x17ee40e875d0325 0x64a3aec6350605 0x17fa3bfc8630efe) (w 0x5722e8c17f0ba2 0x3c40ad45ff8122 0x582461c12f10c7 0x4bc3af4905826e)) (q (w 0x582483c1370266 0x5a484c1330122 0x1402485c133025e 0x234430d490d83e6) (w 0x244615082c3121f 0x56a489c49509f9 0x1b1c33249158262 0x12d248cc657122f)))) (q (q (q (w 0x1b042f2491b8d12 0x247646e84868bcb 0x21222eac5d51235 0x212248dc5bd0b72) (w 0x1eea48fc5bf0b86 0x121a490c7ad0b82 0x53c06d492386be 0x249605e828b078e)) (q (w 0x249e05f814901b5 0x21a4494c3971061 0x24b626184b49257 0x24be3a48787002d) (w 0x2fc1e3814b01b5 0x1f743ac80168297 0x24c624688428eb3 0x24ce42085c110d5))) (q (q (w 0x1b5249ac1c70a79 0x170443c46d58cf6 0x14f248fc91f108a 0xf843ce49378676) (w 0x10dc41549398f16 0x239249dc7371096 0x57c0ae80f301e2 0x24f60f082c491cb)) (q (w 0x24fe0c3818d0575 0x174e2e986c50b4d 0x250e2c689418d6e 0x1aec35449458aba) (w 0x1a924a3c6290d53 0x141c29c46a58d9a 0x252e0e8853c9293 0x56a4a6c05b02b9)))))) (q (q (q (q (q (w 0x2546168894f8186 0x254e3d5819f1061 0x1a9c4aac6c70c35 0x2566097815a92af) (w 0x163a4adc28905cd 0x12ac292495d8d6a 0x207c2be882492bf 0x14ec185852492c3)) (q (w 0x252c29e84a909be 0x259647f86b692c7 0x7ea4b3c0df02bd 0x17124b4c2d1040e) (w 0xc2fb896b8d7e 0x76c0f1896d82fe 0x78e2af858c83b7 0x16324b7c23505e1))) (q (q (w 0x14f4411497187d6 0x25d636386a692e7 0x16d42a589570539 0x25e60f0822292ef) (w 0x15fa4bdc5070a6d 0x255c150497d8a82 0x36a4abc5b50a96 0x44416983c38786)) (q (w 0xbc0ad497f8216 0x260e257857e9303 0x207a4c2c1311191 0x20a24c3c8270af6) (w 0x136429e49898aba 0x209c2bc88249317 0x171c2e28002931b 0x171e095815c8b8b)))) (q (q (q (w 0x26324c7c8d10d0d 0xa7c15082ad04d2 0x264e127853c9323 0x1d8a4cac55d0a99) (w 0x225c2c749978262 0x8140fe4897853e 0x266e019815e9333 0x189c4cec6c70c15)) (q (w 0x8cc4cc82308c4f 0x5dc0bc8232933f 0xb9a4cfc99f1343 0x1e724d1c1870312) (w 0x107a4d2c7d703c2 0x67c11149a7826e 0x176e2ed862e9353 0x56a317c55d0b4d))) (q (q (w 0xab44b849ab81be 0x26b6062815a92e3 0x12da4d7c0df02c1 0x129c24c49b1833e) (w 0x11042d149b382fa 0x17c0308504936b 0x26e61c18844936f 0x26ee02d805d0a09)) (q (w 0x203a238c47111c5 0x130c4ae48e38716 0x26fe261858e937b 0x8ba4e0c51509f9) (w 0x243c14d49c383e6 0x271e28a85ae938b 0x25324e4c2ad0e21 0x15e424c49cb80be))))) (q (q (q (q (w 0x239c21144998af6 0x273e2da89a8939b 0x107a353c99d0d4d 0x243c160499d8272) (w 0x1a5e351869693a3 0x83411749d38c56 0x70411749d5840e 0x70401981b093af)) (q (w 0x8ca4ecc22f0466 0xb0a4edc99f00be 0x78427749dd84d2 0x13bc4e982c493bf) (w 0x1a56363869493a7 0xe9420e49e18c36 0x95c05049e3889e 0x279e2ed82c093cb))) (q (q (w 0x12fa4f4c4d30a6d 0x4c443149eb838a 0x27be09b82d093db 0x108a4f8c38b10ed) (w 0x56a4f9c2fd05fe 0x1afc32749f5822a 0x190a4fbc6350c9f 0x157440a46438d7e)) (q (w 0xb440bc896893f3 0x27ee19e80aa92d3 0x16a24fec5b1137d 0x1aec34449ff8a12) (w 0x280622483168d13 0x137a501c3bf062d 0x281629b853b039a 0x1992503c3f7062d)))) (q (q (q (w 0x111c500466592aa 0x2806363865692ab 0x28262ae83e70b19 0x11c2505c25f05a1) (w 0x1a5c2774a0d8912 0x1c343828016941f 0x284614482f08e0b 0x284e0c4818d04ba)) (q (w 0x18d250ac6c30b51 0x25ae181800312d6 0x34c0678039006e 0xe60b180fd01fe) (w 0x25b2069c28504e9 0x15da50bc26104ce 0x11a22d5c5ab051a 0x5a50cc2d905ae))) (q (q (w 0x21c0ae41818302 0x1bb41c188349437 0xc442028488943b 0x11cc4004a1f8616) (w 0x202246fc8df1006 0xbc2510c81d08ee 0xf042d74a23841a 0x289e1dd841c944b)) (q (w 0x28a63f084770fb9 0x28ae3c484770f15 0x28b64118477101d 0x1cca517c33b0911) (w 0x1e32518c817023e 0x125a519c78b08e6 0x10418b4497894e 0x31407a40418316))))))) (q (q (q (q (q (q (w 0x28de19c8328946b 0x1196232831108cd 0x107a233c5cb02fd 0x16322e5c42306be) (w 0x157444cc5b71132 0x28ee44d84809473 0x104c51ec9170d9d 0x16f42158a3f8b6e)) (q (w 0x199414e4a4188da 0xba41cb8269082a 0xd0c1a3896a8ccb 0x107403083529487) (w 0xd8c2924061883e 0x13c415f854e8a4b 0x13042ad8588948b 0x108c27c82d0948f))) (q (q (w 0x96429c4a49826e 0x293628484ea9497 0x293e1cc839112d5 0x29461fc83f3062d) (w 0x14921f8c3f1140d 0x281e29e85370422 0x2ac05380290089 0x294e2158416808b)) (q (w 0x19124ebc9d70465 0xc1a585cf0c62 0x55e04381568c8b 0xa742ecc5d90cb9) (w 0x1e6428a879e94ab 0x120252bc5bf0b72 0x1e62449c6591126 0x95c1784a5986fe)))) (q (q (q (w 0x16dc36a865c94b7 0x297636785b68dab 0x7e252fc4411475 0x1ca2530c8b90416) (w 0x10ac216879f05b6 0x1b143638a5c94c7 0x10ac51d4a658b46 0x1b1436386ce94cf)) (q (w 0x18fe31f830294d3 0xa8c07c810f0e0d 0x195c2c6848107aa 0x1b1436386b70cea) (w 0xf243cf842b0b46 0x3e62ad83c10ada 0x37c3628a0107a9 0x1e7c21580f90b46))) (q (q (w 0xf5207cc55b0ada 0x1e3a14cc4b70532 0x23d434546758906 0x1e6426184b10b6e) (w 0x280608280a091eb 0x130c258889d0b1d 0x298244ec7950f32 0x29862aa850500b6)) (q (w 0x16a2535c67b0cb9 0xf52534c5b714d2 0x1aec0af865901be 0x196623a85b70da2) (w 0x1e0c35dc1f71171 0x1414530865905d2 0x1e043c387490ab2 0xd1c0768a4e8da3))))) (q (q (q (q (w 0xf541e8837306f2 0x19ec325865d06e2 0x1e1432c88b300ee 0x192e18f87910e8e) (w 0x242c168465988ea 0x1964485c2e90f06 0x1e04368855509ea 0x1e1c3a4893901f2)) (q (w 0x1e2c18f84750a0e 0xf1424140f98f3a 0x340fc46d18782 0x82c14282c904ea) (w 0x1222536c5590a0a 0xab4537c70707e6 0x1d24536848b113a 0x26dc0ae4a6d8f02))) (q (q (w 0x141453086bb03f2 0x3a453746bb8ab2 0x22cc33d865d07aa 0x242c530c475063e) (w 0x146435d855509ea 0x1e7418f86d114da 0x1e2c2bc80f90f1e 0x1e543c687890f0e)) (q (w 0x1b5a35dc7490f02 0x16dc163890b8bb6 0x29c61ec848894df 0x15e407c878f0d76) (w 0x27343ca878d0f12 0x64a07cc7870e92 0x146429e81130396 0x1e6415184c10e0e)))) (q (q (q (w 0x22542c6858912e2 0x168c36286c70d6e 0x141c3c987490856 0xf241e0856f0ab6) (w 0x1e5433a856d0f3e 0x1e342bc879d0f02 0x19d21e4c3c50782 0xf141e4856f9272)) (q (w 0x253a1e4c5790782 0x1d2400b86bb818e 0x1740ae49cd8f0e 0x273627989cd136e) (w 0x8d4539c2a305e1 0x29de1bf878894eb 0x13cc1e489cd0ab1 0x18cc31149cd81f2))) (q (q (w 0x16dc14e86d70c47 0x29ee07482ad14f3 0x239a53ec4890f1d 0x29a2473c7870e92) (w 0x156445c878305d2 0x29fe3c38425078a 0x107a2b7c3d90add 0x239e5158a7f11ce)) (q (w 0x15b420f80c70ab1 0x5c473879f089e 0x13cc3c089cd069e 0x141c3c3874901f2) (w 0x239e53b879881f3 0x26d439449cd8f1e 0x1b2c366812b0d86 0x4dc3c182e90b6e)))))) (q (q (q (q (q (w 0x196a365c79f0a0e 0x19d24dac3d50d46 0xf2420f8a2b0d96 0x156c1e0856d078a) (w 0x3cc0ad43c18f02 0x1b2e03a80a68793 0x1b7c16b825b0116 0x196417487830702)) (q (w 0x1e0400287950f12 0x15e449c89cd0a32 0x1e3c18880f90f16 0x74417846598f1a) (w 0x29fe12c853d14ef 0x1e54536831f0f11 0xf042bc879d0f16 0xb242824a6d8cb2))) (q (q (w 0x1a1c14c42c98ab2 0x1b142d442998cae 0x1ca414c84370d8e 0x13d453082d10252) (w 0x141c164848b0aaa 0x1e0428a879f063e 0xba453042c98f16 0x29b43c482c90f06)) (q (w 0xf043c587810f2a 0xb2632c8a330f1a 0x3cc0af80290219 0xf9c3838483078e) (w 0x1e743c582c907b2 0xd4432c80f90af2 0x3e400283110f0e 0x141416781f88593)))) (q (q (q (w 0xa642db42cf8aaa 0x16a436286c70d9e 0x15642458789063e 0x24e44e68519059e) (w 0x111c3cf878f08e2 0x108c20e89e3084a 0x143ca85070e92 0xf042bc878b0f02)) (q (w 0x120a14cc2c901f2 0x224c1ea42cf87b2 0x1ca438380e902ca 0x107c21284510792) (w 0x23921e4c781026e 0x1a8c324837100ee 0x29ec2db87070da6 0x24e41e4878305d2))) (q (q (w 0x1e2c3c087870e92 0xfcc38343c98f3a 0xba41438a7b0796 0x107c09b878304ea) (w 0xc7c1e4878f088e 0x15643c48a2b04be 0xb2414c834109e6 0x1e043c5879d0782)) (q (w 0x1e5407c80070af2 0xa8207cc57d0e92 0x15e43ce42878c46 0x1e3a07cc0f914ae) (w 0x1e241bf8299890e 0xc5c28b879906c6 0x3e63c9878701f2 0xf4432a86cd1429))))) (q (q (q (q (w 0x1e0a164c789063e 0x1afc31a43c1826e 0x159424983030cfe 0x225425883c986f6) (w 0x1b3433d86b50d1a 0x130c1e886550cba 0x130c25843cb863e 0xf2e1ba83ca88a3)) (q (w 0xf2a2aac6390605 0x1e7c3c48a2b0ade 0x1d1c3c2851b06c6 0x1e2c3ca84e30f22) (w 0xf2e3cc879d14ae 0xeec1de88e70ce9 0x1e1c3c983cb062e 0x15f407c838f0a82))) (q (q (w 0x10ac16443cb8af2 0x1e2c3ca85071272 0x28cc33a879d14ae 0xe941dd83bd0f1a) (w 0x145428b879f062e 0xe3c2be85790796 0x3e63c3879301f2 0xf02164c3410a01)) (q (w 0x112420e43c185d2 0x18f418143cb869a 0x18d636985b68adf 0x12c425b81b7099d) (w 0x18e64fb8302836f 0x19aa31ec4c10a6d 0x4ec21146498cf6 0x196648585b68cab)))) (q (q (q (w 0x1e5232ec8a90f31 0x19743ca466b91ea 0x19d650287988cbb 0xd42346c2e90f05) (w 0x1a8e27e84fb00c6 0x1e6232cc6590585 0x16ba362c79508a2 0x45420a46cd88ae)) (q (w 0x1a2c14a89b48d9f 0x1052345c6c5113a 0x1222362c5b7147a 0x2734369c487077e) (w 0x224e26085388e93 0x3e43c98a050e91 0x248c27d47498af2 0x1a2e3c0868b0916))) (q (q (w 0x1e1432e83c90cd5 0x1e5418f87910e8e 0x23742d743c98f32 0x29c434583c88cbb) (w 0x1e2418f835509c6 0x19743cf8a050f2a 0x1e743c580f90a82 0x1e1c3a483170af2)) (q (w 0x281447343c98f26 0x1e4c1e4865d8f1e 0x22a21e4c57901f2 0x1e2418f8a710d16) (w 0x1e4c3cc86d1062e 0x1e743c587950f0e 0x28ac1e4855b0af2 0x15e43c98a0501f2)))))))) (q (q (q (q (q (q (q (w 0x3e43c9865d01f2 0x16fc33a43c98af2 0x1e4c2bc879d0792 0x14da1e4c57d01f2) (w 0x1640af465d89a2 0xb143c1467582b6 0x1b4618089b28d17 0x125a0e2c1c51175)) (q (w 0x5dc0d7449782fa 0xea617f83a8835f 0x15d22b9c4ad0ae5 0x5f424d4575895a) (w 0xca617d83288937 0x7e213cc17b04f1 0x5e40fe41f982f2 0x7ee0bc81fa83fb))) (q (q (w 0xeaa1a8c2fd06a1 0x5dc0d843ab85fe 0x9de0bd82768363 0x15da13ac17b04e9) (w 0x5e40ff4577895a 0x148e255852283ff 0x13721a9c2fd06a5 0x12a427044dd8952)) (q (w 0x149e255852689c3 0xa0a26fc4a909bd 0x5f424c428382f6 0x1d260bc89988933) (w 0x16aa44ac2fb146d 0xbb41e045ab878a 0x79e0b881e68783 0x15aa266c4a10999)))) (q (q (q (w 0xbd41a5456b894a 0x133e25084ce8697 0x9ba2b4c4a50ad1 0x5bc0d2426f82e6) (w 0x144e2518512834b 0xe8a288c4a30a21 0xbdc1cf43a385ee 0xe8617b83a0873f)) (q (w 0xc9a0d3c16f034d 0x5d4248432785e6 0x123e0ba848e8923 0x25c2249c1750925) (w 0x11b4529489d8b82 0x23964d089d89177 0x2642069c17b01a5 0xbd432248e785d2))) (q (q (w 0x23d617489108c8b 0x290a0edc17103b5 0x11b4533490b85ea 0x248e17b8a4e9223) (w 0xa2e6c5cd0005 0x172400145cf8b9e 0x9e2ef80268007 0x5fa2e4c5f702fd)) (q (w 0x17f40bf45df8bf2 0x6fe30281be82ff 0xc0a140c6170501 0x18ec18145f78c6e) (w 0x16de36b85b68607 0x17a2140c6c70501 0x19ec2f745e98cf6 0x17ae31985ea8bdf))))) (q (q (q (q (w 0x9a2f8c6330be1 0x18cc0df40278c66 0x17e635f867e837f 0x179a2fec6bf0c81) (w 0x1b042fb45e78d7e 0x177e35985de8bef 0xa2aac6b30aa9 0x1a7c18140038d3e)) (q (w 0x17ce33885f28607 0x1732302c6710ca5 0x19c42b745cd8ce2 0x17d631885f48adf) (w 0x173a301c6310c05 0x5dc00b45cf8c62 0x6160c2801682ef 0x5a0bec17d002d))) (q (q (w 0x5e400b416d82da 0x5ee0bd801682f3 0x5a0c1c183002d 0x1db400b46178ece) (w 0x18ce3bc80168c63 0x5a31bc775002d 0x1df400b463b8e4e 0x194e3b880168c83)) (q (w 0x64a00bc6dd002d 0x3c0c940098012 0x4e0098192801f 0x12420c9c7550325) (w 0xbe4247449185f2 0x124e17c8492891f 0x123a248c49f0921 0x127c249448f893e)))) (q (q (q (w 0x19c63f587688927 0x126a33dc301092d 0xc0424c449b894e 0x16ae25685aa8933) (w 0x5b20bec30102f9 0x1fa430b416d8ea6 0x64e3f581928c2f 0x18ca318c7ed0c61)) (q (w 0x1fcc31b46338fee 0x18ee397863a8c6f 0x194a320c7fb0c81 0x1b9c00b46538fde) (w 0x19fe175893c802f 0x199234fc5bd1221 0xf742b7466588e6 0x1a0424946b387ca))) (q (q (w 0x1b0617487808d7f 0x1b1e007800902f5 0x121a36bc45d090d 0x47c39446dd884a) (w 0x1c9e212845d082a 0x28fa3a9c91714b9 0xbc07a4755868a 0x25a23b3c15d02b6)) (q (w 0x18523b4c00d0192 0x23c41e9476d8b9a 0x1b4c18b47718b1a 0x1de63c387930eeb) (w 0x1dc1ea864706e1 0x191e0ad815d01be 0x191c16585ab0ab1 0x1e0c1ec88c30752)))))) (q (q (q (q (q (w 0x125c1748489143e 0x15e451983110f02 0xf243cb878d068a 0x1e1c3bc8789063e) (w 0x248a323c7950f16 0x104c0d1837b0092 0x192425a8371082e 0x18d445986891196)) (q (w 0xd1418f864711b2 0x28143cc87890986 0x1e443c9842506c6 0x1e2c3c087950e8e) (w 0x1de41aa85790f3a 0xf243cb878d1466 0x147c5024647890e 0x16fc3cf87990efb))) (q (q (w 0x15e43ce87930b72 0x112424347e98ef2 0x1de43f486470fd7 0x1fa608a815c8c8f) (w 0x8444af48f180ee 0x148a488c5370a7a 0x105a291c6cd042a 0x10dc08f85a911a6)) (q (w 0xc8418d896a8d9b 0x57402a8152927b 0x16c0fd4971824e 0x57416882d51323) (w 0x4c004892e9333 0xc6c49149a1801e 0x26d61c187889367 0x14da4ecc0070279)))) (q (q (q (w 0x142453449e3948e 0x28ce3a9841693ef 0xf4a51bc57d0c8d 0x1dc251ec4151232) (w 0xadc4d0477181d2 0x297251fc7930566 0x13942d14a438ba6 0x139647f84130a92)) (q (w 0x1e0a523c8cb06e1 0x146429d46c18d82 0x294e28384fa949f 0x5da52bc0e907a5) (w 0xab43b84a618062 0x299e2b786928ee3 0x1446288856f0d35 0xf4427586970cb5))) (q (q (w 0xe5c1a2831f091a 0x29a6045815e8d37 0x29b6287850d1141 0x14e2540c1151355) (w 0xa342b94a838a32 0x2a162f580388ae7 0x13ea2b9c5730b5d 0x80c2894a8786be)) (q (w 0x2682544c4f109d6 0x192c3c549a18f26 0x1e6c2be87810f2a 0x1ca2325c78d0f12) (w 0x1e3c2168a8b85ca 0xf441b58412951b 0x236452e88ed122e 0x13360dd84cc951f))))) (q (q (q (q (w 0x150c44c8a918b12 0x2a2446c8891091a 0x17dc2aa86910d32 0x1a541a28755072a) (w 0x18f42c4454394ba 0x145412d853a8c7b 0xe042a186df0f2e 0x1e143c8837906e6)) (q (w 0x1e741bf87990f3e 0x2a261cb8a8e8d33 0x1e3c3258a8d0d31 0x192e3cf878d0f12) (w 0x11862308463062d 0xe0429d825b0dbd 0xbc415a89a08d33 0x24e43254a8d85be))) (q (q (w 0x174434e464b8f1e 0x28961df8a248d3b 0x291420c4a938ae6 0xde41b98542948b) (w 0x1e7c28a86988a87 0x168c260897a952b 0x224454a855d0b12 0x25ee52e88ff11b2)) (q (w 0x25ec3cb862f0a85 0x1e4452e88ff1272 0xdfc3cc879d0f0a 0x25ee0b28a8a8a87) (w 0x10ac20484790c95 0x96c29e45438a86 0x105c02483708c97 0x12dc011890b0b8a)))) (q (q (q (w 0x1d74340849307aa 0x245c46683730ade 0x297445988ed0d12 0x2a3c1c8839911b2) (w 0x15f43ca8a8b863e 0x1e4427180f90656 0x150c3cd87470f0a 0xdc207cc9390f16)) (q (w 0x2a5619083d5003e 0x13c1bc83731246 0x1a54466841709de 0x297445988ed122e) (w 0x3e43cb834511b2 0x2a3c3a387910a0e 0x1e5207cc9390f16 0xcac3518a8b092a))) (q (q (w 0x1e1c27183c90616 0x10243a387850f22 0xc7c2484a8b8f36 0x124027837109e2) (w 0x1d743408a950b8a 0x105c1bc83730ade 0x23b448b8695119a 0xd1446c8a5d1166)) (q (w 0xe4407c8a8b0f2e 0x1e443c58a8f0732 0x24e42a187470f0a 0x2a2e24a84fa81f3) (w 0x16242c7827f0ad5 0x1e542be879a951f 0x1a2a2a1c543152f 0xde4491804b14c6))))))) (q (q (q (q (q (q (w 0x10342078a9506e2 0x176c47688cd07a2 0xc7c2db88d91166 0x1d1c3c8878b0a86) (w 0x3e649c80f90852 0x1e1c28a851f00c1 0x1e441bc8302881b 0x15742d245438f0a)) (q (w 0x10f42a186510746 0x1e34283840d0f3e 0xe3c52e88ff084a 0xf441ea80b5075e) (w 0x1a2e18f88d911da 0x278e3ce89e30b5d 0x278c3cf855d0c79 0xd6c2a186510746))) (q (q (w 0xf541d780b50d16 0x2364476889107a2 0x109407c879d063e 0x26822a1c9390f16) (w 0x14f426a863d85be 0x1e02345c6df04b6 0x14843454a998526 0x2d41d1468b8f2a)) (q (w 0x28e205ac3d107aa 0x1a4454b855d1522 0x1a2c3cf84390bee 0x1e441bc83730702) (w 0x14a449c879d0f0a 0x150e46c88910a86 0x2a322fbc0eb0f01 0x1c1c0b386df04b6)))) (q (q (q (w 0x4ac0ac468b92f6 0x1a62348c0df00ee 0x18e405a45438a86 0x1a66095841e8c73) (w 0x13362c484cd0b19 0xbc416f82571341 0x25ee0b386df05c6 0x11162aa866f0889)) (q (w 0x2962337ca990a99 0x2ec1cf45438a86 0x13ea05dc54b0a92 0xbc2546c517069a) (w 0xb6c3c14a9184b6 0x1e4431f85cf03ca 0x78a54cc7470f0a 0x17dc54c855f0cde))) (q (q (w 0xf4c190836b09de 0x184394838f07a2 0x148428f87970d16 0x1e7c4f185070a2a) (w 0x23fc1bc83730c5e 0x23b435488910d2a 0x1e1c46c8a5d1476 0x1e2c07c878d0f3a)) (q (w 0x78e2a1837f0f32 0x115439482e30d15 0x23fc317879f0abf 0x1e740f18a5d1476) (w 0xdfc3cc80f90f1a 0x17de54b81e38a86 0xc7c52185650c71 0x1e743c287910bee))))) (q (q (q (q (w 0x23b40f1878b01f2 0x150c1b9837911b2 0xdc41a0841c8bef 0x18e64bd87290d22) (w 0x22642ad840d0b5d 0xf541c786390546 0x28ec54b831f07a2 0x22cc46688d911da)) (q (w 0x157c1bf87990f3e 0x78c51d85f70f3e 0x1e743c5837f0f32 0x3e62a180f90f1a) (w 0x78e52e88ff0c5d 0x108207cc93901f1 0x1304325440d869e 0x2a2c1af86a28a87))) (q (q (w 0xa1413c4495892a 0x22f22fbc2d10abf 0x3241d546398676 0xd341e5866f8842) (w 0xa621e5c3110892 0xc7c335429981f2 0x3a43c0466b8f2a 0xf641fc83d50e0e)) (q (w 0xc7c46c88ed0912 0x28dc3c5857d0f2a 0x169a345c0f90f1e 0x1e6c2ae8299084a) (w 0x297447f879f0f3a 0x1a4618f83d08533 0x1da214cc68b0531 0xc7c1ea468b8196)))) (q (q (q (w 0x13ec0f785268d47 0x249408941ef8a0a 0x134c48841138222 0x18e424444d38616) (w 0xf74190890a8ed3 0x56c06f83d307ae 0x105420981150232 0x236452e88ed122e)) (q (w 0x1e743a38791072e 0x1ca43c6878b0656 0x109446e845f0896 0xa643c98787090e) (w 0x1e163cd80f90f1e 0x1a8a488c3530841 0x15f40ad879501be 0x23b448b8417022a))) (q (q (w 0x1e5c1a288d914ba 0x12243b483d90f16 0x121c225878d084a 0x3e43c78785146e) (w 0x3e453e46a38532 0x39c30181a4924b 0xf5434182af055a 0xc7c249858f096a)) (q (w 0x15f43ca866b0986 0x1e142a0879d09c6 0x2364448868911da 0x47449141a58f32) (w 0x1d5454a841706ea 0x1c1c0d28797068a 0x24941ec83f90f16 0x18d447689171196)))))) (q (q (q (q (q (w 0x1d1c3c888d914ba 0x117c39484250656 0x28dc243844b0f1a 0xa6407c878f0f0a) (w 0x1a6207cc6a30f32 0x15ec3ca41a5871e 0x177c30381e68533 0x296428a865c83cf)) (q (w 0x15ec07c42af81f2 0x180e2d084ea8bbf 0x84c29f84d70089 0xadc51f82b9042a) (w 0xe0436f825b05e2 0x1e3c1bf879901f2 0x19ae28b85368c0f 0xfd61fe83f5062d))) (q (q (w 0x10721fec2b905e1 0x4b420f441d8cde 0xdac30180ba825b 0x181a05dc1b7063e) (w 0x1aa42a441b78912 0x1fac1f8460391b2 0x1e343c387930cdf 0x6de30380f9036e)) (q (w 0x1e5418f89ab07ad 0x192420a81150af6 0xe5c07c88b314d6 0x1e7c3cd81b70856) (w 0x1e3a303c78b0f1e 0xf42157c607055e 0x1e2c1cb831f08f6 0x6dc4598a6b0f1e)))) (q (q (q (w 0x1a6615787950f36 0x12d43cc84c11179 0x2c4485802306fe 0x104c1eb83df07b6) (w 0xe5c18f8a89082a 0x192453587470f22 0x6dc46c86891166 0x1e5434c878b0f36)) (q (w 0x8e3c78607055e 0x1de2157c4250905 0x1b3a303c30d0622 0x37c241815b084a) (w 0x22cc535864907ae 0xe5c2bd8795063e 0x3e4011879b036e 0xe5c3c540238f16))) (q (q (w 0x2912351c7550d33 0x123453187830d32 0x1aa434a857b0f2a 0x22cc46c8a5d0c92) (w 0x8c3cb83450f36 0x1a8c07c878f036e 0x6dc01187970f36 0xe5c15787548d33)) (q (w 0x1e5c0db86990f36 0x1a42011c78b0046 0x29ac3c582af872e 0xf642ef87951166) (w 0x8e011879b036e 0x16a20dbc6d5055d 0x15e401145df884a 0x7e2011c78901f2))))) (q (q (q (q (w 0x190c1a540f98416 0xf8c52b434b8eba 0xf4401283268c87 0x146c2b9432787a6) (w 0x28941ff451b862e 0x1202348c5150c72 0xb8c31e46998d72 0x131c0cd84b28c7b)) (q (w 0x1a8e2a2829c898f 0x12e636884b91179 0x1ae62b786b10ad1 0xc5a367c35f1405) (w 0x18e628a8639144a 0xffe185831107fd 0x292a2bbc28d0aed 0x9cc16846d589aa))) (q (q (w 0x1e1628a853a8ef3 0x1ac2453c8a70b1d 0x27c02148bd8ade 0x24960f284f0813f) (w 0x1aaa096c3a70259 0x147c2b946ab94d6 0x7040d745738622 0x24e61cb83d2835f)) (q (w 0x1dc24bdc39707a1 0x26f24f1c55d072e 0x24641eb49bd8bba 0x233c1624a038826) (w 0x29162348486944b 0x247228dc8dd0a35 0x136431e4a5787ee 0x14f412c863c94b3)))) (q (q (q (w 0x17043ce8a590c7b 0x16f43cf85c30f32 0x26842b8859a94c7 0x14f42908259147e) (w 0x1e3a290ca590a6e 0xb4c3c1457194c6 0x195c48b84870e4e 0xfc43c58397055e)) (q (w 0x1e543c9878707b2 0x135c26886470f36 0x16e43ce84d91342 0x95401185bb0f32) (w 0x122401185bb0f32 0x1e2c34d87968e4f 0x1e1c1ec83f10a2e 0x1e742dd87990f26))) (q (q (w 0x122434dc5070b72 0x191c3cd87270a76 0x1e2426884d70f2a 0x16e43ce85bb0f32) (w 0x1a6c14c44d78046 0x1e741fb8a370f36 0x135c29b84890b72 0x1e642b887890f1a)) (q (w 0xa66011879f0b76 0x1e1c26bca570911 0x1e7414c85710f26 0x191e3cc80230b7e) (w 0x1e4c3c3833b1239 0x8c2b884890c7a 0xb1214cc6470532 0x188c14f45718bb6))))))))) (q (q (q (q (q (q (q (q (w 0x14da323c66d0c7b 0x199234dc31706c6 0x298c011472781d2 0x16e4337879c8f07) (w 0x1e7a3c9c7930f0e 0x1e0c3c78793117e 0x1e7a14cc2990046 0x16f43ce87990a42)) (q (w 0x8c53e85c10b86 0x165c29b40238532 0x28fa14cc51f0b5e 0x12c2290c6c105aa) (w 0x16cc4a245978926 0x159c2b28a6c8f07 0x1e5608f84148f27 0x1e9a3cbc3810f4d))) (q (q (w 0x494479494586fe 0x29661c187b694af 0x1e9c531c3830dc1 0x1edc1bf87ac94fb) (w 0x2a5e1bf87b69513 0x23c54cc3810dc1 0xb4254dc7810f4e 0x9341184a9d83e6)) (q (w 0x13242658a6c953f 0x295e0938a569543 0xc5a0fbc1f705a1 0x108a551c45d08b2) (w 0xa141684aa5826e 0x4c00788f2954f 0x89c0d74aa98f62 0x93c11641af8062)))) (q (q (q (w 0x2aa60048aa8844f 0x8b2555c1150589 0x23411844bb8976 0x4c40788160811b) (w 0x2abe1dd83a8955b 0x2ac64eb81b10465 0x8b2559c4870f59 0x19ac1f84ab583fa)) (q (w 0x2ae6094815c956f 0x172c21181f306a5 0x15642bf4abb85a2 0x23bc4ae4497892e) (w 0x4cc09788f28aff 0x13f41b0835092bb 0xc342034abd8a0a 0x22f454744038806))) (q (q (w 0x22f63d88aa8880f 0x95c547c2b505e1 0x2afe2bd88fc9553 0x2b0617082dd1179) (w 0x2ac0e9833f0089 0xd601a80f483a7 0x8b219fc1c70361 0xb4c45e4ac38356)) (q (w 0x84c0394ac585aa 0x47c33f4ac782a6 0x298e53187b69593 0x2b2e15882b51179) (w 0x152a566c24f0a75 0x91429d4acf84d2 0x2b4e308821e95a3 0x23c37783831009))))) (q (q (q (q (w 0xc5c1df841e95ab 0x5ee061817a95af 0x17da56cc3830ddd 0x13444c94adb83e2) (w 0x2b5e2e58ad695bb 0x2b7e1c5853d101d 0x2b860bc81770465 0x210a571c6270589)) (q (w 0x4d44cb4ae583c2 0x2b9657287c8932f 0xb024e2c9c50585 0x2b9e10f86278c4e) (w 0x3e628280f909f5 0x25b2574c13502b9 0x1b8a0d0c1a10332 0x9a42a64aeb847e))) (q (q (w 0x2bbe283850095db 0x7545054af18682 0x1532505c21d0542 0x184410e4af392ea) (w 0x2bde134829a95eb 0x2be617c849f12d9 0x88a57dc2150a4d 0x16d457346278c4e)) (q (w 0x2bf629d87d295cf 0x2bfe09880c502c1 0x115609584550841 0x19541d583bd0841) (w 0x1400680f49603 0x25964b285a49607 0x2102582c3bd0755 0x9841604b07833e)))) (q (q (q (w 0x1b5c5284b0985d2 0x2c36581815e9617 0x196032806712d9 0x19e27e83610a09) (w 0x1f0c1b0c3830dc5 0x183e3078222961f 0x1eb247bc19f11ed 0x11242104b07960e)) (q (w 0x4a40ad4b11869a 0x2a2654487a69627 0x210458ac37f10cd 0x120258cc80b162f) (w 0x146427e4b1b8882 0x219c18f8370963b 0xdfc4004b1f901e 0x19c57d84fc9643))) (q (q (w 0x279e4f385b69647 0x18ca592c24d0df5 0x2c9e42d800f0012 0x2ca612382410011) (w 0x2cae00988c30f99 0x121420b810713e9 0xc5439c8a19086e 0xb5c20485b50626)) (q (w 0x240bc822c965b 0x240bb8193001e 0x240c5968b2f801e 0x2cb615a82b10326) (w 0x1f3400780090ea1 0x2cbe0c98b2e9663 0x216c0ad82cb0ab1 0x12143178aaf020e)))))) (q (q (q (q (q (w 0x217c39c8a19086e 0x129c2568313062a 0x2cb433186c3165e 0x268415c85b30812) (w 0x2cc416b890305da 0xad445e82e91656 0x2443384aaf8562 0x4dc0ad815d01e6)) (q (w 0x27bc3af4b2d905e 0x3c363800902f2 0x2cac5988aaf165a 0x64c17682e91342) (w 0x2abe15a82b1117a 0x57a599c2e90ea1 0x2cde0798b358126 0x1eaa599cb3311e5))) (q (q (w 0x1a3259cc7c705d2 0xbac3c0468d85da 0x1eda3a6c68d0e9a 0x1b8410a83830a76) (w 0x81c117808f0f4e 0x1f4a59dc2d50e9a 0xe0c57e4b3d8706 0x2cec17487c30dc6)) (q (w 0x8543a6822f011e 0x194a57ec2d5040e 0x2cfe4298b37001e 0x12ac018800f02f9) (w 0x2434282822d045e 0xd14404490d83e6 0x243459f8b2f165a 0x244117490d8682)))) (q (q (q (w 0x24345984b2d83e2 0xbb417489a11656 0xac457e88bd155e 0x19c4597490d856a) (w 0x2abe4618b37165a 0x8bc116805914c1 0xac416a8aae94c3 0xbb44d04aaf856a)) (q (w 0x2abc57ecac505aa 0x1d34557c2b50562 0x2cae59d8aca8e9b 0x1f0c596c3810dc5) (w 0x2cee103822f011e 0x2cec59fc0131661 0x2cac17487cd0f92 0xac44868aaf0e9a))) (q (q (w 0xe0c3ac474d856a 0x1d36177874c921b 0x162a557c013165d 0x4bc0b0496592ca) (w 0x24c0c24b2b81e2 0x1a642c64b2f8122 0x7240e1822c8d33 0xea61de83a89677)) (q (w 0x1b8c3e483810f85 0x204c1c188789683 0x7b428e84fc9687 0x2d161c087c88a3b) (w 0x8aa5a3c09302c1 0x238a5a4c1c90386 0x10b43a248e38702 0x4bc3b14b4b8856))))) (q (q (q (q (w 0x18da5a6c7c90266 0x5943834b4f8706 0xdfc41a4b518e52 0xfac3894b539006) (w 0x2c3c3e94b559072 0x24c0488b32961f 0x2cc417488bc96af 0x1f24216872c9663)) (q (w 0x22f417487cc96b3 0x145429c4b5b8026 0x24c0e181b096bb 0xaea5afc22f045a) (w 0x39401c4b618512 0x174434184908073 0x2d2402f81fc8923 0x24400b4b4982ba))) (q (q (w 0x1be25b1c093011e 0x172c1a94b6586fe 0xe2c43743538846 0x19a6523866896cf) (w 0x291e15982b70011 0x28fa5a7c24f169d 0xadc15988bd05da 0x1e3417687aa947f)) (q (w 0x1e3c17687ac96d3 0x1cd4220883a96d7 0xe044014b4b9696 0x27e64fc881096db) (w 0x1e6c5b7c4370f05 0x2dc6394879f0f3a 0x1eec3de8b6f0f71 0x2dbe5b882ed0e56)))) (q (q (q (w 0xf9c2da85b313c5 0x28f62da8a3c93c7 0x2dce3db82ed0f31 0x2dd63d482ed0f15) (w 0x122421b83d91479 0x1e7c08a81290e52 0x2de624687b296ef 0x19a62da8669082d)) (q (w 0x242c49180e31479 0xdf433483470686 0x1d2c03b87a7063e 0x38e1f380190f5e) (w 0x23bc1ea831f0f4d 0xe6403281450bda 0x38c0af80df147a 0x1d2c3d185b502c6))) (q (q (w 0x38e1f380190f5e 0x1b84334c08b0151 0x15942be87b301c6 0xf9c4a18b6f0ace) (w 0x6cc0e784370f76 0xb5456287bd148e 0x1cac3d582ef05b2 0x4544ae8129026e)) (q (w 0x1c245ba82a30b66 0x1e4a071c7b10e9a 0x23fc1ea85a9063a 0x163c35a86b711de) (w 0x1ecc52587b70986 0x26642ac857d09ea 0x2dbc4a1855b0ef2 0xa8c2da85b3086e))))))) (q (q (q (q (q (q (w 0x37c3d7874b0f46 0x1cac58187a502f6 0x6cc16c87bd05ae 0x3d40628ac503a2) (w 0x1eec1f3815d005e 0x38c0ad82d5147e 0x2dbe5ba874d0e12 0x13e43c185590f71)) (q (w 0xb444cc84250b56 0x2dbc5b4899d0846 0x28fc06287bb07ce 0xb5407a817b0f7a) (w 0x574581802f05b2 0x2dd415180e302b6 0x38e3d2874d0e12 0x105c198890b0f11))) (q (q (w 0x23bc33180ff07aa 0xe4433e86730bd6 0x2d4451e84810732 0xa8c2da85b307c6) (w 0x1c1c07487470f22 0x4a408a8b750e9a 0x24bc00c83c116d2 0x4bc07182ed0266)) (q (w 0xc2c50c84868663 0xbb430383c1146e 0xb645bb460781c6 0x3a4303879b072e) (w 0xbb45ba874d0e0e 0x2dac07183c116d2 0xb643cf43318662 0x2da43948331086e)))) (q (q (q (w 0x38c17683c10252 0x11a424389cc8663 0x13d4185830d1496 0x156c4cc85590792) (w 0x7445b889430ef2 0x268406283e7086e 0x5ec3ce87290f3e 0xb6416a82d301ea)) (q (w 0x2c0c017852105ae 0xa8c2d9815b02ba 0xbb4383878716ea 0x1024198874d01c6) (w 0x1e0c2ac879a8783 0x267452484250b56 0x1e7c062899907ce 0xb6407a817b0f3a))) (q (q (w 0x574581802f0a42 0xcc41e0878d02b6 0x38c17687870e0e 0x38e151874d16ea) (w 0x26ca198c2d315f9 0x29f45b943c18642 0xbc4198825904ae 0x26d436f43c981c6)) (q (w 0x95c5b983c905da 0xcc407182f104b2 0x4441e1810a81c7 0x8aa01fc0f3007e) (w 0xb4c0044111859a 0x93c123824110ae 0xd1c1a189228457 0x1b641c1870e8663))))) (q (q (q (q (w 0xcc088824d0456 0x24c0ae8b3702be 0x72c085411181c6 0xf0e099815c8457) (w 0x904169819315c1 0x38c1e182f1048e 0x2d8a1e4c74d1656 0xbc40488759169e)) (q (w 0xf2446180e30e9a 0x91c16980128793 0xe0c38f44f58482 0x1c5450f895f0a72) (w 0xb440f9870f0702 0xb6400981d1056e 0x13d4178828905aa 0x23c36c8719025e))) (q (q (w 0x14860bd815a89eb 0x244382812f09ea 0x4441e4870d01c6 0x181e097815c89eb) (w 0x4441e483c30e09 0x44627a860709ea 0x2af21e4c0f502b5 0x24c1e444f583e6)) (q (w 0x57408880f701c6 0x1b7e0f985048cfb 0x8ca383c0331159 0x15f424b47298126) (w 0x1bdc1c1886e8e8f 0x1e2656c88448f0f 0xe04422478d900a 0x238c5b286e88f23)))) (q (q (q (w 0xb34119479d8f1a 0x24c33e815f0066 0x243431b479f81c6 0x934127801711c7) (w 0x19f4099879f01c6 0xb4c59d8aae925f 0xbc4166894385aa 0x1e7c49781330ce2)) (q (w 0x181c338c0e30cfa 0x344d683528cfb 0xc2c18684688f3f 0x24ee5a5893a925f) (w 0x202400981d115bd 0x14f437c495f8702 0x1ba4009837f03a2 0x121a4afc95f0de6))) (q (q (w 0x287c3ba892f925e 0x1dd429e878c8eeb 0x5400981d1056e 0x28642ca84848eeb) (w 0xc4c18a883f0576 0xb4c08880f70316 0x19c409781f30f3e 0x38c33e822505e2)) (q (w 0x44407b895f0eea 0xb5c16a82d9011e 0x4bc0f9879f05a6 0x19f411282f10ce2) (w 0x19c4097895101c6 0x44615b82f081c7 0xea2167c425059d 0x8c21d4c5590836)))))) (q (q (q (q (q (w 0x7f220dc02f0066 0x2cec338c23100b6 0x19f60e481c3030e 0x14e23bac28d138d) (w 0x92c29e478d89a2 0x257e1a2841692a3 0x13b24ccc33b09c1 0xf9c3b8499d83c2)) (q (w 0x212c2e088808ee3 0x229431a491b9236 0xe5c50148a5891a 0xbac08f8a329367) (w 0x1f5c1f3870a936b 0x1eec1f38708938f 0x280e10a853a939b 0x28661f083e70e29))) (q (q (w 0x286439183e31091 0x20641f587109467 0x4c409a8176946f 0x28cc51b8826947b) (w 0x28fe1a288749467 0x29f638783e31001 0x2b6642183e30e39 0x2b7e39083e3108d)) (q (w 0x8b257ec215155d 0x12225a7c23100b6 0x2d961858b5194a2 0xe5c49c86ab0a9d) (w 0x7340e3823096d3 0x3c009865296df 0xadc1598853148e 0x2dc61bf87dc948f)))) (q (q (q (w 0x2dce212841f1275 0x2dde12c82551179 0x2dee12982571179 0x2d425bec44d090d) (w 0x11dc3d44b7f88ba 0x3c407988f29703 0x126e180849a9707 0x149224cc4a70931)) (q (w 0x286451b45258956 0x1b3e17e86ce9433 0x18ba363c0130d8d 0x16ec4ff462f8b72) (w 0x24e6239893893ff 0x2cc251bc0f314d1 0x11d41574a6996b6 0x2be60ba8af8855f))) (q (q (w 0x1ae2598c8e900c1 0xbd41a546b9894a 0x6de23a81b68697 0x1e7a01fc189007d) (w 0x16fc454479f8262 0x28e62dc8a389153 0x29b254ac4771529 0x12845504a6d8946)) (q (w 0x1e4e25187929543 0x2b5a0d0c16f0341 0x18c1a84ad793e6 0x1b1a5adc4fb09fa) (w 0x11bc32146c78326 0x25ee239897a8c87 0xfa56dc00d15b5 0x11d43aa403f800e))))) (q (q (q (q (w 0x26ce23989b28eab 0x1af259fc7cd167d 0x3d235ec97b0aba 0xbc4118874d0066) (w 0x2e160af815d0182 0x107a5c3c077135d 0x12342594b89884a 0x276600289d89717)) (q (w 0x298e126824f14c5 0xba41758781170a 0x2bf25c2c2e90f4e 0x284429d853d03a2) (w 0x1b841c187b705e2 0x2e143d3808f14c6 0xba417587810f62 0x20541c086fe85d3))) (q (q (w 0x1b6c1c0873085d7 0x2e1610581fc95fb 0x2e125c6c4f700c6 0x12d25c2c22d169e) (w 0x1a0c2494b8f863e 0x2e4e1c086f49723 0x12ac29c4b959082 0xc7c4364b978952)) (q (w 0x2e1429d4b99902a 0x298602f8a609737 0x202a486c90d16c5 0xe0c37e4b9d8706) (w 0x204a5d0c813173f 0x15fc1ea4ba38702 0x16d42d9831f0986 0x2e565ca880a8aff)))) (q (q (q (w 0x2e961178209014d 0x7e25d3c08f02bd 0x2ea627e84fb00c6 0x2a2c031820503f1) (w 0xc7449140639226 0x13f403385269227 0x219426188729757 0x2b860098ae0975b)) (q (w 0x91c0c98b29001e 0x4c3184baf8482 0x91c1208b29001e 0x3c00986409763) (w 0x16a25d9c85f0012 0x2ede2d38bb58f26 0x13c24c4c9891049 0x252c15d4bb9868a))) (q (q (w 0xd9e1b380749777 0x2ef616a82d3155d 0x14f22a4c3970a91 0xe0c4084bbf89b6) (w 0xe0c40a4bc18df6 0x3c009817c9787 0x5da5e2c4a70012 0x2f0c37f4bc78026)) (q (w 0x1d0421b88369787 0x2f2e2ae87ba9793 0x1ea25e6ca630f4d 0x123422849cd939a) (w 0x33c0688064979f 0x1952032c1450286 0x94411740cf869e 0x19562b388a08287)))))))) (q (q (q (q (q (q (q (w 0x24e21bac3750c7d 0x84427e48a187ce 0xd0421142119756 0x2e261c78b8897a3) (w 0x12ca0f1c5b903c5 0x96429e4bd38986 0x135626a853c97ab 0x91c5614bd784b2)) (q (w 0x12140e5811297b3 0x7cc5ec411385e2 0xf9c074889697b7 0x9a414e4897855a) (w 0xa2459d8bc497bb 0x22cc466837097bf 0x1c3c23b871097c3 0x3c009870497c7))) (q (q (w 0x1c1638c80090e32 0x4c00780090ca5 0x240bc4be590a6 0x243ac4be78026) (w 0x2fa64048013001e 0x2fae405819f0f4d 0x872360c6c10045 0x153a353c54b0d4e)) (q (w 0x1aa425b82a1079e 0x18ac31488a30c3a 0x26840f0819f0582 0x27045f2848d044e) (w 0x2f140bb81790c62 0x2cfc13482e90326 0x5de16f82d905c6 0x12a625484ab0a6d)))) (q (q (q (w 0x268617182df0012 0x2c9c0bb84a9001d 0x22f42fd857b0af2 0x5de4d082e305be) (w 0xb8c0bb84a90025 0x9644c5417785be 0x274a0bbc1771343 0x133a4e9c2e903c2)) (q (w 0xbb43d04bed94ce 0x278414d4bef85d2 0xbb4246819f133a 0xec4533499d84d2) (w 0xcbc0dc84cf06b2 0x12dc278854f0a96 0x7844ce821d0966 0x1a5c45185d7091a))) (q (q (w 0xa6c30d89750c3e 0x6e6176819f04d2 0x8b2197cb97155d 0x2042267c19503aa) (w 0x7843da499d8102 0x10b43af49e18f42 0x24533c63b0ec6 0x1d8a5f8c00f0026)) (q (w 0x2fce00780130012 0x2fd631d8167002d 0x2fde0b381650db1 0x5a57bc2e915ed) (w 0x20fc5f94bf9801e 0x4c004863097e7 0x2c9a5fdc84f001e 0x2bd42db4b278026))))) (q (q (q (q (w 0x1eec0cf886a95eb 0x2ffe05c854e97fb 0x120a600c35b12d5 0x16ec31a4c0388be) (w 0xba432c4c0585d2 0x301e13382a08cb3 0x5fa604c2e90162 0x6d625281b504fe)) (q (w 0x219213fc39715d9 0x22dc3da8aed833e 0x38c3e14c0b8442 0x23c0a14c0d85d2) (w 0x289651284168287 0xcac52e87930ba5 0x109422c8823062e 0x2f40478ac71496))) (q (q (w 0xbc58188c903f2 0x20743ef815b02ba 0xaf417487e10eb6 0x174e2dc81b30a0e) (w 0x1412563c4390add 0x10f45634c0f869e 0x15742b38490887b 0xaac15385d08923)) (q (w 0x14cc2c185a48ba3 0x2b1e09288628b07 0x2b3e4128989159d 0x8ba608c08f02b9) (w 0x1a5c2764c1383ea 0x27fc2208732982b 0x49c50d4c1785ae 0x156427c84229833)))) (q (q (q (w 0xba42ee44f9874e 0x15c62b885b69837 0x8bc018833f0a79 0x1b5c5a84c1d845a) (w 0x37c08a81608daf 0x308602f88c8983f 0x2322611c3811031 0x3096049809113da)) (q (w 0x304117841b1841 0x16a427384169843 0x309e17085fa89cf 0xb84614c2b50bf5) (w 0x2b0a615c2dd05e2 0x8b2338c1ab0ce2 0x4446134c2d832a 0x27544ad4c2f9422))) (q (q (w 0x2062618cc2b05e2 0xb746134c338716 0x30d636e89fe984f 0x256c14d82071859) (w 0x1baa616c2f10546 0xe0c4004c339866 0x1bac1278c379046 0x2c3409e4c39849a)) (q (w 0x2d7a586c15d116a 0x30ee17382070afa 0x28442ce8c2b05e2 0x174c50a4c3d9872) (w 0x109422688df0bba 0x56c03980bd02a6 0x23240928c23143e 0x24c2dc86eb1002)))))) (q (q (q (q (q (w 0x2d3c1188827011e 0x70c15b8b3b03a2 0xbc41748c2705c2 0x28442ce8c3b0ba7) (w 0x30e43e28c3d05e2 0x309446f85b69877 0xba46188c2d0c46 0x1f1441282690b3a)) (q (w 0xff441385b91856 0x24fc2bd8b5e984b 0x16742e982e7040e 0x309450882f10f8a) (w 0x174e3d48c391876 0x1baa612cb7d102d 0x56a611c8011846 0x1aec13a4c2b818e))) (q (q (w 0x236c40c4275850a 0x1bac3f0881d0716 0x16b429d46bb9046 0x30c6018833e985b) (w 0x121a5dfcbbf062d 0x10b43ca4c3b88be 0x30fe03b822e987b 0x572620c1d50ae1)) (q (w 0x2772610c15f1842 0xbc51a49dd85d2 0x28c40ad815d083e 0x9a432c4a35822a) (w 0x3116047822e9887 0x311e0e88b5d0cf9 0x308a49ac9351709 0x121c61c8c21011e)))) (q (q (q (w 0x2c865908822970b 0x22442c784c11496 0xab40b284810cee 0x1ccc54787111466) (w 0xb8c17285ad0bf6 0x1704238842505be 0x20a43d488271032 0x19de5c28c390ba6)) (q (w 0xbc41748c411675 0x311c41185bf11be 0xb7c17185fb05e2 0x112c5188c39104e) (w 0x20a433b845f0f8a 0x17ea33bcb850ba6 0x30e416f82e30222 0x174e2e988290cee))) (q (q (w 0x196233bc2e30bf5 0x16dc31182671812 0x77c2e74a4b85d2 0xb040ce80b10d06) (w 0x2bdc5ee89dd091e 0x1f7c4128acf04d2 0x207a058c2e90eb6 0xd8c18b4b858afa)) (q (w 0x14fa604c53b126e 0x274414d4c2183a6 0x65c14d49d185d2 0x8ec3754c238556) (w 0x6740cb8a168477 0x2e1261cc1d703be 0xba41118c41833e 0x312447882c49893))))) (q (q (q (q (w 0x16dc3088a5d11a2 0xba440c85bd08e2 0x37c0cf82a09893 0x312e2be815b103e) (w 0x16dc3118115057e 0xba440c85bd08e2 0x22ec57885a8989b 0x23fc45986490856)) (q (w 0x285a45dc5bd14ba 0x232400c808b0476 0x56c0af80590262 0x8ee3ad881b0fbe) (w 0xa7c06f88bb102e 0x88411a82f10546 0x206c3ef86591872 0x16dc31186110eb6))) (q (q (w 0xba440c85bd08e2 0x20840eb81df03aa 0x67c4b04af183c2 0x20a457887a8989f) (w 0x2bc62e9878b0f8a 0x232415680f30e21 0x37c0608135053e 0x22ea628c15f02ba)) (q (w 0x86c628881705d2 0x20846268af100ee 0x188c62481d503c2 0x1e2c3d482e90b6e) (w 0x16f423887c50ba6 0x22ee41388291032 0x1094215841f102d 0x2064238811503c6)))) (q (q (q (w 0x15344ee838f05d2 0x9a452e88d112ea 0x209c45d88251312 0x11c43e287a905d2) (w 0x22ee41488190b7a 0x2bc66178259184d 0x22ea617c27d0b4d 0x10ac2d34c498af2)) (q (w 0xba40f089e6989b 0x67c14385b693cf 0x56c2bd80df103e 0x209413482e9022a) (w 0x196423888190b7a 0x9a440c85bd08e2 0x1f1445d8c49104a 0x20a42e9878b0f52))) (q (q (w 0x207c15f89a8850f 0x454174857d1896 0x16dc45dc6230c22 0x16e446f89a985d2) (w 0x4540ae8077104e 0x26a62dc89a89893 0x20744738b650e21 0x2f4c41148e78fc2)) (q (w 0x8d427e853b0916 0x175c4e7822103aa 0x16a428388e70c3e 0xba445d868f0d92) (w 0x15044b0819f0b72 0x183430e88e69177 0x22ec41081e10446 0xc5c4d48961033e))))))) (q (q (q (q (q (q (w 0x121c2128449088e 0x56c03b80df1892 0x1f8440e811502ba 0x22ee413854105d2) (w 0x37c1108a75053d 0x26a60ae815b00ee 0x23240d98019142d 0x206c3ef8125184e)) (q (w 0x8541644b658eb6 0x1ccc4ad8437136a 0x37c0af805916ca 0x75417882a3053e) (w 0x78441081d703be 0x23441628c391352 0x1d6c45d865914ba 0x184431187df1036))) (q (q (w 0x20a441385b90b6e 0x1ea42e9878b050e 0x12da5b2c7c505d2 0x1a0c0108bd38926) (w 0xa7c15585d1142e 0xba403b815f01be 0xa7c06f823a984f 0xbc45b282a3102e)) (q (w 0x207c6138221046a 0x77c0eb8c390afa 0x188c34482c503c2 0x236432c88d10c22) (w 0x206c3ef8a5d0b6e 0x16e42a082e90eb6 0x20a414388bb104e 0x1f143d485d30f16)))) (q (q (q (w 0x309e151829c96cb 0x2d92624c0770441 0x1dc6284c4b91be 0x18a42eb861d139e) (w 0x67c17482c50c56 0x8f611e879298a7 0xc5c527832b1046 0x23fc2d485a712b6)) (q (w 0x186c212844d088e 0x55414f84871622 0x1d6c40e87df01be 0x16e43e282e90fc2) (w 0x207c0cf8829104e 0xa8c2e9878b0f52 0x556143823505e2 0x24fa4e2c2e91389))) (q (q (w 0x4d4464895b01e6 0x5540ae88b50b8e 0xbc415189c50476 0x207c0cf87c5046a) (w 0x5562e9878b0f52 0x285c2e78b91098d 0x64451823b84ce 0x4d4464861f11ea)) (q (w 0x57445a8c5101be 0x1d6c40d87df02be 0x1644c244c785d2 0x111c4738316930b) (w 0x56c2438b1101be 0xb0c11d8019130a 0x1834468861d0d12 0x131c03b82210c16))))) (q (q (q (q (w 0x314c0ef81d702aa 0x15f440f819f1896 0x207440d87df09c6 0x150417487e10eb6) (w 0x20a414388bb104e 0x1f143d485d30f16 0x37c470415596ca 0x1dc11a815f05e2)) (q (w 0x273c470c21d098f 0x238411148e7833e 0x1874473896091c3 0xb1431586290bae) (w 0x2d940aa882103c2 0x1f143d482e91176 0x174c3c58541050e 0xfc424441559052))) (q (q (w 0x261624384491177 0x186c0ae88d11555 0xba411188e100ee 0x117445d48e183c2) (w 0x5562bc8154939f 0x2972555c9cf090d 0x23442eb861d11ce 0xba4160862b0c52)) (q (w 0x188c08a89a891cf 0x2c4617485b70cb2 0x18744ee8a810541 0x2d96305860d11a2) (w 0x16e441282691621 0x18141cf4b119052 0x1a0420880b9075e 0x23fc247854d0c5e)))) (q (q (q (w 0x37c30d895712ea 0xe7e08a815b1352 0xbc40af82351891 0x271447a82a301be) (w 0x2c44470839f0823 0x2094134882905d2 0x2e457c439f9312 0x15340ef81d7054e)) (q (w 0x188c16080b1159e 0x16dc32c88d112ea 0x9a417489e714ba 0x262441485b9104a) (w 0xbc2058c197033a 0x18a411a861d184e 0x2e617482c115ce 0x45c0908c250e65))) (q (q (w 0xa9c247897692af 0x17142e685c90d02 0x2e40ef81d712ae 0x5740ad807701be) (w 0x1d6c40d87df022a 0x27242c640b984d2 0x12141e583d914a2 0x18bc2058425102e)) (q (w 0x224435486c30a9a 0x2e44ee86290c4a 0x9a43f0881d1042 0x18ba05cc5b9104a) (w 0x1536361840b8dba 0xba40f082c10c4a 0x2d941cf497784d2 0xe7e412826905d2)))))) (q (q (q (q (q (w 0x6740cb80b90161 0x20944c18977073e 0x209c4c488290f52 0x207403388ba8163) (w 0xba45b240b98fc2 0x75405c439f84d2 0x67c470882111ce 0x28c41e588ba8173)) (q (w 0x2bc43e287e1103a 0x2e42dd88230822 0x1b441cf88e11042 0x20a417484af033e) (w 0x2c43d4882504d2 0xa1c3e2878b02aa 0x2c42c089870ba6 0xa1c3e2878b02aa))) (q (q (w 0x2d7441140b18ba6 0x55603b8c1e8173 0xb7c1718a8f0bf5 0xa7c1568711050f) (w 0x874111823502aa 0x67c1748411858a 0x130426180b891cf 0x9411084b5046a)) (q (w 0x8d45ae401f803e 0x130c01088230442 0x124c25984b70982 0x7c14f85d10d06) (w 0x239c0ef81d70476 0x1d6c40d87df1042 0x104205cc19f05d2 0x25b211dc2e903c2)))) (q (q (q (w 0x77c0eb82a7003e 0xb04611829b0542 0xba43ad881b0fbe 0x9a405c401f833e) (w 0x1a2411d8821003e 0x292c46886110c46 0x67c52e85b711b2 0xb7c33b401f85d2)) (q (w 0x88411a82868477 0xa8415681550e22 0x170400f8b8482ab 0x9a40aa8af6854f) (w 0x15842a5415585d2 0x1046340817f091e 0x173408b82e50e65 0x75c0aa819d0822))) (q (q (w 0x279c1608c2303be 0xa9c412826913ba 0x23444ba86110c46 0x1f7c00f8a5d0b6e) (w 0x1f14174875b1036 0x2c42e9878b0f52 0x206441385c108e2 0x5540bb8b2082ab)) (q (w 0xa7a0aac8190162 0x234430e82c51502 0xa9e174860b0c1a 0x12d63d4801f12c1) (w 0x1e142b0c2590475 0x189434280b88cef 0x2e613486090c32 0x1ad4304ca7113f9))))) (q (q (q (w 0x208433b88230172 0x1ea413484b512c2 0x78415388e08173 0x9a405c8c4f054f) (w 0xefc60440b98f52 0x208462082a6896b 0x2e42df88230cee 0x2e63d48269104a)) (q (w 0xa9e33b86091045 0xea62ac80c90751 0x1aea05cc0b9104d 0xbc411d825904ae) (w 0x182615687110546 0x1e2c3d487c50172 0x209c0aa80b10ba6 0x1ea462789d08173))) (q (w 0x1ad415346858a82 0x67c00f829b0c32 0x208c2df857d103e 0x1a140f088210cee) (w 0x1ea430487a905d2 0x2c42e9878b0f8a 0x7e05c882702aa 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(15,136355750821974),(17,95663820357678),(19,130868802688602808906743815),(26,109411608748178),(28,25577393810342749760629556947743772732714110763015),(31,828755250638954631),(32,7822338328240803946633),(34,7379490355387416322188),(48,8634067138824709439682),(49,73450951463264431780536494),(50,3166841946425577551089311086220187494791651334),(51,129207784546474),(70,792729752825897095),(79,7379494858986439647366),(88,16912957526),(90,6937420966373282454330931436748870),(92,136351924797491),(93,1247046469598402444111371694857565554346160134192789567782743683227720),(103,1058466323049701515),(105,12483715218),(113,1531967),(124,8670987639222433071242),(136,16711549097),(137,1013428675763576985),(150,1094495670428213395),(161,132502896590993),(165,121508115734677),(170,15033909334),(171,84672462856331),(182,80273610948643),(187,16980582641),(188,873792345753075846),(189,873796744135131270),(190,124804368777350),(191,14905419600110310195234),(192,873791246241448070),(193,873793445264703622),(194,873797843311214726),(201,107214464712872),(208,2089335797133173826439968242941962),(210,120960977182803),(211,10847144907794660253702),(215,11879637135),(216,126455112851590),(218,14905496164052754554914),(219,316947410474810426097557692478),(220,163354646046384696539016463816118745096239),(223,130870057148278909912268808),(226,109962371203209),(233,1049435480402305164),(237,2170465435547780508135207559380998),(241,4612231017210527318078),(243,2150183021712667094620374800023562),(245,792729753295634571),(247,76171182131347189529133243),(251,1058448728715903115),(252,837765199746654346),(253,1053937981860438154),(254,1053944578930204810),(255,1053944579064422538),(264,9298240006267967250602),(275,132502896591014),(277,6789199049178161004692),(285,16979918934),(286,20771641895413477735140884063891873826),(311,11289920815357093109778),(314,1523891),(315,133053390684339),(316,133052988022930),(319,111829918476942290041921591),(320,15385107005820423782420),(321,102266997989522),(323,139100033327190),(332,9335174030110165246157),(343,103367400792108542938767439),(356,129758144053323),(359,15100256345),(372,516155),(373,138548129792097),(385,14794739153262386675778),(403,6937391252185562137352696987500616),(404,13423403142),(407,8892141388229699272872),(408,2028466291749516073564784185065478),(415,128108541042822),(421,262473514573395310948597170186),(424,119860459298954),(425,1053962723422060682),(432,837748703112060986),(435,1067447680156934282),(442,123314603015258981706301506),(463,1364653912971730982),(464,12470512451469814947858),(465,12470512453668838203410),(468,9003105606939358675099),(469,133055135768722),(480,2028466291749516073565333873770506),(481,12550520971),(484,84672597082246),(485,1090000317541212365),(504,9187505493132019597506),(506,9187505488733100589209),(510,16711549081),(511,136354476007629),(513,136354476007576),(515,4192714342501109059612010883309064809450373186),(517,1711491561848512627),(518,1058466873409224843),(520,549957784193497929607120731413282958934050),(525,96768768532615),(526,1089992070801293514),(542,122408351372412926619615298),(546,2515266406971510306941989988876316),(552,13208413754460270772294),(554,139102919409821),(560,9335079443521531822237),(562,1135030266232520860),(563,2312442300355490579888528234397714),(568,1835103),(583,194620672491619),(584,2535600817310809674953263623241762),(585,194621209395299),(586,73450951463264434129682626),(587,74962403881183749829312690),(588,2040035),(589,16242262243),(596,1974501),(602,8892357585753643434160),(604,1139543762806857955),(605,1049465718582927530),(611,11437260579116677382159),(614,7627077366491404415415201427030088),(615,96768767647783),(617,1135039612953878729),(618,132506654736553),(619,1139547610225057986),(622,1080992019110232232),(623,1117020816129196200),(624,1117024664621220008),(626,4650209049288385189583074884517069763633700946),(627,63145347830456800377844449370605707290),(634,8670987648018593210506),(636,604188190085763263703031169171),(648,2271899778577775247328590166507564),(649,13429788193594314162220),(653,5132063721132041249219137427275970),(654,1139539913509036205),(656,873796744336457862),(657,76473561182725834091962572),(658,1135037413930541228),(659,1135039063399170220),(673,16174424169),(676,13651113095330339184727),(678,1855606749924368499),(682,14647165200672710262850),(687,16241811602),(688,139104395599958),(692,13724918087124272185396),(693,13724936101522781667380),(695,14942313105852063088706),(696,4722789855323438268442),(697,9335169527061703000269),(698,1135041812513849524),(699,138555110105300),(703,2454451367623817491130021256298518),(705,7708226811946787259666526789640240),(715,108211921663782136115421254),(725,16645005533),(731,237503102304318),(738,14351864145614343323654),(739,14698127502),(740,14315123789751604543522),(741,120410617782426),(742,14942159955973048975366),(743,15089733908562725388294),(744,123617129618052973334986786),(745,12483682390),(746,1896072624640409638),(747,3481903),(748,2810167),(749,3547451),(750,227057741840446),(751,1711489363026616428),(754,3219733),(755,3186967),(756,3514649),(757,3547417),(759,3514653),(760,3547421),(761,3318049),(762,3350817),(763,1089973925570625682),(764,3187043),(765,98967590600790),(766,3187015),(767,11745312907),(769,38689906390261073732845630),(770,3318099),(771,12550561934),(775,38689094494803009225408526),(776,3547439),(779,80273610948709),(780,3383607),(782,3449143),(785,3547447),(786,3383611),(787,18740527145033272645697550),(791,1711436585998639196),(792,1035908187906162790),(793,1089951383434608754),(794,233105055793214),(795,1080944184179867760),(796,76473450479740094625972418),(797,702641815480746012),(798,15975159621799385546774),(799,15052993570294320398402),(800,1116972981198831736),(801,12618009843415447429145),(802,262466865186225991416331452422),(803,12802319641121342668822),(804,3514715),(805,16175136913),(807,3187027),(809,1053922586415644778),(810,170161290407195015609613930756355599433762),(812,576512433309761562),(814,136905372827879),(817,3383643),(818,2332704912893443004169322554933270),(820,96766755143815),(821,132506923630797),(823,9187505493132153921730),(824,70730683680984159992774825),(826,1228939),(828,3514721),(829,15705358563),(830,1053944579802652841),(831,1414189110826229786),(836,3449191),(837,1053958323832209555),(838,102266258841655),(840,9335169526511544565977),(842,3416427),(843,3481963),(844,2596448045819348736855267885908000),(845,72846340947973834312057026),(846,13466573562360965169186),(847,4612122917624927993888),(849,767558189680284468151704805398),(850,3383667),(851,2353044269853599608671035514503206),(852,3449203),(853,3039575),(857,122408203798455938494070850),(860,297140974714950986839901093940),(862,2596457950851484363689409118781496),(863,222109000089699),(864,102266259095598),(866,38689094629935189986885658),(867,1026919683100868776),(869,61661710828964941218824330),(870,316950432973840415854866948125),(871,1026942225639629000),(872,16242229475),(873,1843413),(874,132506990731433),(875,1026944423119003801),(878,1843293),(879,1058470170803527855),(898,810742502202212376),(899,8670811983991209574535),(915,2332704912893443004169322554933273),(916,96218677297287),(931,74962403921718345498902706),(932,1053944579265749130),(934,12416393279),(936,837749804301860922),(937,190773858123838),(938,38689574245281106435366974),(940,80273610948686),(942,14315123807345938333762),(943,981864992377716826),(945,1008886590141939808),(947,10336010386),(948,1139543212648308937),(950,11326598117525976858630),(952,316949224343168704206558650393),(954,1139543212648267957),(956,1094477525197996179),(958,76473708761179824573751496),(959,1135006073687965820),(961,37783396492987540009639992),(962,139104396075184),(963,1080992563093913679),(964,1080987065535692879),(966,1121528814205984944),(968,1080987063388069905),(969,2535600817311215543840439949131810),(970,104575551798932480008347677),(971,6510002193),(974,16107962512),(975,15705268371),(1012,1163291),(1013,15101288653),(1073,10336018579),(1089,8264925050529462878257),(1090,136347495833697),(1091,136355549806712),(1092,196819561537571),(1093,2941231),(1094,9150621011627119288416),(1095,9150666047626010296409),(1096,3449209),(1097,132506990280809),(1098,14564253830),(1099,316949223900415307494430392345),(1100,38690090862203211029659704),(1101,194072393007166),(1102,13872496542762679066649),(1103,1080990364070625377),(1104,103367622207080622914215958),(1105,3481959),(1106,316947410622438425180156444710),(1107,38690090808160015501213752),(1108,36574286196931022201487422),(1109,15839617219),(1110,1058448728514674830),(1111,91277699689437103546294314),(1112,8855419025868775497821),(1113,235304079048766),(1114,1204366),(1115,91277847263391892245962766),(1116,8965991420966902775942),(1117,1121521666641985730),(1118,98967590600758),(1119,16980386011),(1120,1139543212648317130),(1121,12550611091),(1122,15101141145),(1123,16711950489),(1124,80273610948694),(1125,3481935),(1126,3514703),(1127,2842939),(1128,3416379),(1129,3121499),(1130,1134987379708313724),(1131,1135009373028253852),(1132,230906032537662),(1133,1139536065151385753),(1134,9335079445721964413122),(1135,1785951),(1137,1080944184179867665),(1138,1035924132972388494),(1140,14765744323),(1141,16980418780),(1142,3449175),(1143,3383639),(1144,221199),(1145,80273610948662),(1146,2176963526167573512214),(1147,316943783365179566349508534286),(1148,12654745684133082873870),(1149,136345952133174),(1150,136354474958902),(1151,3416445),(1152,97312550895662),(1153,102816753590396),(1154,120409073827982),(1155,102814740168794),(1156,102816082477195),(1157,2028466290842674116885172300431366),(1158,6457018029968282665073),(1159,2580791),(1160,8634067138824306376842),(1161,17115838912022541379696567684838801414),(1162,14698070163),(1163,3416411),(1164,2842967),(1165,138555109933185),(1166,1139536065151434946),(1167,136355549806721),(1168,136354475286582),(1169,2028466291749516060052333485178886),(1170,13355924648406880313355),(1171,116560313409685),(1172,8486484121853924925523),(1173,8929260079443331440723),(1174,13208413754460270542886),(1175,1135030815786868892),(1176,8634085096041432768608),(1177,1117019166458519654),(1178,72846525442416925302186153),(1179,132505715417264),(1180,12618090910408166268950),(1181,1135030266030686301),(1182,16617114724944771795730637837180223498),(1183,136351858401432),(1184,1697927436652413020),(1185,8412557572458511982762),(1186,7584096310),(1187,3039547),(1188,132506721845357),(1189,132503567728809),(1190,11476877451),(1191,12013748371),(1192,132506721837225),(1193,1035947767102824487),(1194,8412728729038447247554),(1195,1013357199118000147),(1196,12550586515),(1197,1135009373095297180),(1198,102814740168758),(1199,104576031423286146071388186),(1201,623996742093032377855052742828),(1202,38690238458685894813351992),(1203,1163287),(1204,8633918497494601515146),(1205,2028448957264014187361744988487686),(1206,2028404384168011861222355525255174),(1207,1507377),(1208,120956816359563),(1209,127555160899670),(1210,3416435),(1212,91277847263391892178780174),(1213,12618090910408166268998),(1214,16644882547),(1215,56524071171448703609356424),(1216,10335936647),(1218,1121521666642108610),(1220,1135040155125456982),(1221,136905372336297),(1222,8053997654),(1223,2941243),(1224,1053937981860438159),(1225,16175136943),(1226,13651153631026661179442),(1227,1008926723457204320),(1228,1117024664621359272),(1229,11208343687),(1230,1089933785140699151),(1231,8633913992245169733770),(1232,16712081577),(1233,138550948733084),(1234,9150422825756194070571),(1235,120960977617083),(1237,1261591),(1238,14161232019),(1239,10335928343),(1240,13208332681418425950255),(1241,34760011924705551143452694),(1242,316941063208429071974319644701),(1243,129207784136843),(1244,1080987062314328081),(1245,129207784038539),(1246,316949224232528776009641082936),(1247,113643749955255696299327544),(1248,1139543212648317098),(1249,1058448728581857422),(1250,2176968032516785356826),(1251,9150422813659485626426),(1253,1400971),(1254,136349643120694),(1255,9187505493132287951005),(1257,3984978645767281827866),(1258,11745468558),(1259,96218677321870),(1260,981886983818403975),(1261,8633913992245169840270),(1262,1414193508872806426),(1263,13355929156954310008879),(1264,1053944571010342955),(1265,309521584070549423609587621913),(1266,761188061149233288),(1267,4722848419710780194863),(1268,132506990731465),(1269,8560329705973257412745),(1270,14698094739),(1271,120409074057386),(1272,1090003058870198289),(1273,14698438810),(1274,1228827),(1275,38690238422652149052440638),(1276,1135040155125456974),(1277,977391631870337164),(1278,113643491664804369251631160),(1279,1711436585461702748),(1280,55919313100224310939861132),(1281,16174678189),(1282,9150670557827942875336),(1283,9298244509318241878237),(1284,930969599781064652067789275161),(1285,51513710587401913503921931202173648918),(1286,1769567),(1287,1914089222441615402),(1288,1482928),(1289,131953543463056),(1290,1855553423610314844),(1291,16616688732438838669006218255830958086),(1292,123155503849561),(1293,10335953035),(1294,1080983767000760399),(1295,136354543018136),(1296,1876063),(1297,1507501),(1298,232760536037143350028437635098),(1299,990912329109119178),(1300,1597535),(1301,11677720622),(1302,16107044959),(1303,15638208713),(1304,981870486445580315),(1305,136354475475033),(1306,8117270037542728065051),(1307,10268844167),(1308,37783396492988639521259576),(1309,38689205319407381657403424),(1310,986394982230483078),(1311,9298212923638247186507),(1312,4612122917624525439038),(1313,4722929496601049923646),(1314,9298172442926768554140),(1315,1121524962492252266),(1316,8670992152169519997106),(1318,13356005721448725102666),(1319,132506923172013),(1320,8412728726838417309849),(1321,129207784521837),(1322,12654745688531666354198),(1323,86322065752118),(1324,131946697375761),(1325,12349415569),(1326,228707009282110),(1327,316950432568012044583183843357),(1328,7158129430351393734795),(1329,97318523756598),(1330,38690238436163497690366014),(1331,67707889381477186628796509),(1332,837768498281513023),(1333,3514711),(1334,2535581007851665260734022372622370),(1335,38689094494809606832078874),(1336,1843289),(1337,1441849),(1338,466993),(1339,15637807273),(1340,38689094494807957900247062),(1341,316949223531480426020239458329),(1342,83569393999950),(1343,1974441),(1344,221207),(1345,1085496718383251629),(1346,4828247463051697865716831886419456869456289802),(1347,1062978719844114637),(1348,16107962422),(1349,1094504467595583690),(1350,1085496717980950733),(1351,11812544665),(1352,16174743697),(1353,9335169527061367455961),(1354,103375480398456633684475911),(1355,131947905540150),(1356,79171347406902),(1357,78621591388206),(1358,1058448728716075162),(1359,96218408689806),(1360,2535600816102142132265419658395682),(1361,8412728729037172129949),(1362,120410617757883),(1363,102816485294234),(1364,11342651537),(1365,1121521666641903773),(1366,120406792102030),(1367,8412526042313250930856),(1368,1035924132972314758),(1369,14764736566),(1370,70729023428980979902234762),(1371,616566986015765833424005963970),(1372,12550643854),(1373,66196437098682903925309578),(1374,1058470171877130378),(1375,127008626122806),(1376,11275575350),(1377,1040428282691272873),(1378,12550733878),(1379,10537345171),(1380,11585037213481465929757),(1381,101716369547318),(1382,16175169711),(1384,132506990272685),(1385,15975159617400802197518),(1386,1008902533395914848),(1387,8412701705241055789210),(1388,8634085116382599127127),(1389,1089973925906169995),(1390,136905372786863),(1391,8929233021562488823895),(1392,4624869764775942602002249773301894),(1393,1364624775913488410),(1394,8634085135073625366571),(1396,14698004619),(1397,6862837375892594237487),(1398,8634112112688173015079),(1399,129206173646957),(1401,1878064824006098994),(1402,38689094494803559316799526),(1403,11437499272096421175334),(1405,138554573168844),(1406,85771571437596),(1407,120410684416142),(1408,73148092670419289255329931),(1409,10201784459),(1410,133055739748498),(1411,1035951066040360999),(1412,1414162722278776874),(1413,8412728726837745918105),(1414,981886983818379406),(1415,131953878761530),(1417,12550643862),(1418,1080990361252012111),(1419,1080990369439334479),(1420,131956832206950),(1421,871548477895258300936769241117),(1422,1085496717980573866),(1423,827016490277817630130642173966),(1425,1135039063265132714),(1426,1089968428347703312),(1427,8929251051358054056050),(1428,1026919682966675591),(1429,102814606057614),(1430,837748702038319162),(1431,873797845257437327),(1432,1053963273782313164),(1433,837749804301860927),(1434,11745280135),(1435,11745304711),(1436,119859250413631),(1437,101716571013289),(1438,1080966170452377617),(1439,837768498281513018),(1440,123157785739322),(1441,136355548954641),(1442,1008908576414449681),(1443,96217603424391),(1444,70729023469513376548593806),(1445,1135026963334570077),(1446,1008891537675518010),(1447,96768768655499),(1448,1026944423790395545),(1449,131956025860186),(1450,9150566928848098377817),(1451,837765747757408319),(1452,8264979100320718872634),(1453,1062978719844090060),(1455,1035929630933377194),(1456,136351858360472),(1457,96217066496016),(1459,1080992560543703057),(1460,284755831186615783449415794710),(1461,123156980039743),(1462,119853277724689),(1463,128104850071694),(1464,13087154273),(1465,9298167934925336166493),(1466,11677646911),(1467,132503232192566),(1468,1035891143395270710),(1469,98967925956662),(1470,15101288605),(1471,8412728729036769173657),(1472,6375989302),(1473,84122774093878),(1475,10334953487),(1476,120406858768467),(1477,13208386729564038815782),(1478,130305752514731),(1479,13208337187767973437478),(1481,1035907085978312783),(1482,126458870759526),(1483,16175112368),(1484,1135033558256771143),(1485,8892384588107202551974),(1486,126451421331473),(1487,1116971880479072335),(1488,136349106503793),(1489,136347495702545),(1490,792729753295659150),(1491,11745280145),(1492,8707921672960638042284),(1493,9298240006267967209642),(1494,9150639029324163661929),(1495,1026919682966675598),(1496,8486529193589360418918),(1497,1116991675178483832),(1498,517250467903359840429511331488498450759714),(1499,63140926257734355373512043279721758754),(1500,13355924648408021327914),(1501,9150670529787040497816),(1502,1026923531190263976),(1503,72846193301954303540723881),(1504,133050571571313),(1505,138548129792113),(1506,124806650757288),(1507,564559297457987292910505246854),(1508,8929206002164486258781),(1509,1116961434917298230),(1510,11879702582),(1511,108203325485551235583762502),(1512,120410617364555),(1513,108211921663782136048042022),(1514,16175136937),(1515,16175128745),(1516,127005338452137),(1517,1058472918575866025),(1518,93695994050526330485137430),(1519,1022418831984132266),(1520,38689094571379048176926734),(1521,10201325592),(1522,1053941280395296874),(1523,68915929865476964667949194),(1524,98967590600782),(1525,126449072070695),(1526,2434166482744992868098160277864488),(1527,12482764847),(1528,564568365803622983227350941789),(1529,1008905284121591904),(1530,47153494062834282639663137),(1531,684626314707345437),(1532,564555065922452710034360025104),(1533,1035926881885814886),(1534,1117019159478525991),(1535,13651108582381641228307),(1536,2028471242602572963435951522136070),(1537,139103322177693),(1538,1909594969065898043),(1539,93694038682141518159069203),(1541,747786514374598671367896686606),(1542,639039),(1543,1058470171944239243),(1544,11745312913),(1545,1058442681200525451),(1546,1914089222441812010),(1547,114854852508685421979115606),(1548,10537279627),(1549,227057741840443),(1550,1085493965846077610),(1552,8892393589807288295564),(1556,833264898654019670),(1557,12013715603),(1558,139104395960496),(1559,14020102025497213837363),(1560,128108541042831),(1561,123154966913110),(1562,1711491561848447083),(1563,16106831889),(1564,2028404386284037923464322595741730),(1565,16980385949),(1566,104575662488404121520398365),(1567,96768768688143),(1569,4722884448507799199770),(1570,96768768688273),(1571,76473450259040070633119913),(1574,14020102025498824810587)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576930,get4 s2576930 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576930 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa1c51a844b1461 0x1dc110823505ca 0xa9e174811502ba 0xba453c8a810cb1) (w 0x19de45f88de8c13 0xa7420880e10b99 0x1822342c61d0d52 0xa9a304c7a90cee)) (q (w 0xa9e3d489c5073e 0x75c20889570b99 0x25d416081e103be 0x37c14e861b11a2) (w 0x206c3ef811502b6 0xa1a1cfc2e90eb6 0x252c11d42878ac2 0x75c342423b85e2))) (q (q (w 0x8d410f88b703be 0x1dc14387110476 0x187414e80df02be 0xb0c31586290bae) (w 0x67c0ce8197073e 0x1d6c40d87df054e 0x1e2c41287a905d2 0x209c30485bf1046)) (q (w 0xab446d87108477 0x209c05c801f0476 0x1ea43e287e1103a 0x7e0aa80b10ba6) (w 0x2c43f0881d09ad 0xb0200fc01f02aa 0x92c62340b183c2 0x556246854e8173)))) (q (q (q (w 0x144a11dcb4f1569 0x1a5427842878d3a 0x277a153c48d14ba 0x2b8c45b439f868a) (w 0xf845d1451383c2 0x174e1cb89948ac3 0x9ba304c69f0f55 0x10ac41c46778eda)) (q (w 0x158424046859102 0xbcc17b83d68ac3 0x5cc05b86768d3b 0x19de1bf8876816f) (w 0x26c235dc37f10dd 0xd54491476d863e 0x8343c648e1862e 0xf8437e478d842a))) (q (q (w 0xbaa2b0c5610902 0x1584473cafd0882 0x20441c086fa8ac3 0x25862dd884492af) (w 0x25de240842b16d9 0x8ba4c1c42b1485 0x7a60f489878486 0x2f9a304c6090f79)) (q (w 0x22924d4c193001e 0x2c9a4d8c19f063e 0x10ac37649c590b6 0x10ec31f49c98dfe) (w 0x47c398463f887e 0x12842c449d19006 0xd5c20b49df894a 0x28c62148a5d122e))))) (q (q (q (q (w 0x28d6004801317f1 0x21ca521c2350155 0xdfc3e949a5934a 0x2ad60cf8b8e9497) (w 0x203a567c31f096d 0x18ea571c80d0a12 0x2b9e00780090026 0x55a578ca4b0f85)) (q (w 0x4c31b4157824e 0x153a57cc00f0012 0x1d6257ec269072e 0x48c2e64b1186fe) (w 0xdcc4914b218242 0xf4c48983d4964f 0x153c4a382c69227 0x85429c49478b66))) (q (q (w 0x73410289a896bb 0x2db60cf8b8a96cb 0x21d4437817710e5 0x2e3e2618ab4970b) (w 0x2e4617182df1789 0x21cc3a18ac91071 0x16f443d4ac98fae 0x7844374ba38b86)) (q (w 0x63412e4be78fa6 0x7843134bf98312 0x2bae57587d28c4f 0x3026407823f0dd1) (w 0x307e0718bef0d81 0x1bfa611c4ab1751 0x2aa43ce4c258706 0x251e2468946984f)))) (q (q (q (w 0x1d7a620c2590f09 0x311e009800f0012 0x2be2624c5150da9 0xc7c4334af990ae) (w 0x1c3c1f588129897 0x223e447837f189f 0x1b62623c82f188d 0x313c1c086fd07d6)) (q (w 0x1bcc51a4c4f8902 0x1c040b486da946b 0xfac4404bf797ee 0x110440a4c518e4a) (w 0x10ac1754c538e62 0x110439f4c558902 0x10ac6284c5790f6 0x96c57c4c51989e))) (q (q (w 0x315262ccbe906fe 0x95c0884c5198a2 0x11e4447848098ab 0xdfc5f4488f9136) (w 0xf8c38d489b95f2 0x200c04086ec98b7 0x317411f822098bb 0x1cc262ec8350dda)) (q (w 0x1cfa62fc70f02ca 0xdfc630c71f02ca 0x2b8c2d44c6398be 0x26242d34c65902a) (w 0x202a633c829104e 0xee42034c69962a 0x22a41c3835b1122 0x101e51d88d90986)))))) (q (q (q (q (q (w 0x140a635c5151751 0x2d544bb450386a2 0x313c62889c91076 0x1f640f0887492ef) (w 0x221644288789393 0x3c0c98009178d 0x2d665ac87c696ab 0x31625e3c2e115f1)) (q (w 0x293a627c2f104ae 0x1ce45734a4f84aa 0x1c7c1f1882295cf 0x2b6656c882098a3) (w 0x316638583e30f89 0x2ba20fcc9cb03f1 0x318c51d49cb810e 0x2d7612a8b5c95d3))) (q (q (w 0x318e37e80811025 0xd9a4cec99d0df5 0x5bc0da4217842e 0xb0e17482c2836b) (w 0xb1a162c2e90589 0xba416042c785d2 0xd9e17488b68583 0x30f245bc84f1761)) (q (w 0xad40894bb188da 0x144e17485128227 0x1242288c4a30a21 0xba4512449182ea) (w 0x30e60b98c38944b 0xa1a47bc2ed11ed 0xba453742878946 0x302e1748c0a94df)))) (q (q (q (w 0x285a4b2c5b912c9 0x16f44c14a1782e6 0x15c617485709307 0x2d224d8c4771361) (w 0x11d45f04b49830e 0x11be237856097c3 0x1922b0c4731225 0x16d460f406582c6)) (q (w 0x2f761748bdc9227 0x257a60fc5bd1899 0xba4058447588ea 0x148e2b685228163) (w 0x1af2248c4a50921 0x11cc5b446bd8b72 0x12d65cb84b488e7 0x26c2236c46d1305))) (q (q (w 0x174580495f85da 0x26c61b1853e9307 0xeac1de83111221 0x82c4d443ab86a6) (w 0x1b8c0b4870a877b 0x81610281fa9223 0x260a580c5091085 0x25d42724983801a)) (q (w 0x8fc37b44e5922e 0x10125b4c1e117ce 0x24bc61ec4890da6 0x31b64e387c4989b) (w 0x1cb2637c11f0e89 0x252638c7c7086e 0xb4c5d94c7380b2 0xb4c4e24c7585aa))))) (q (q (q (q (w 0xc7c4184c7785aa 0x56a63cc3d51272 0x311a639c15f18e6 0x31f608f8c7b917e) (w 0x11234ec69d0fbd 0x84c022c48913f6 0x1cec08f883093f7 0x32065cf887898ff)) (q (w 0x1f163e283e10f91 0x320e40f83e70e35 0x321616a81f31755 0x280a1f6c3ed14d9) (w 0xf844144c8784aa 0x71c11d4c899096 0x322e4418844838f 0x3236433823f0de9))) (q (q (w 0x1bda647c3830de9 0xd9a648c80d0706 0x96c25a4c938c22 0x1d8a64ac489090e) (w 0xb02588c6371622 0xf845f94c9783aa 0x211264cc5fb1766 0x326e43c882307c2)) (q (w 0xbc264ec7c50fad 0x2041b34c9f848e 0x3246648886e86cf 0x304a650c3e10c81) (w 0x5e45d540898112 0xf0e04883c29827 0x4cc09781290c75 0x4cc09786369947)))) (q (q (q (w 0x303e0fa8c0e994b 0x329e09781330c81 0x153a654c31f1021 0x552655c17302ea) (w 0x32a44344155872e 0xc5a654c93907aa 0x81c4e0477d8efa 0x146456849c198d6)) (q (w 0x32b62468bb895a3 0x308e253818f1845 0x7ae5d781eb001d 0x32be41384771025) (w 0x29442c682ad17c5 0x32c623885b107b2 0x1e9a000c0010071 0x255424340399702))) (q (q (w 0x237c514ca291703 0x28a2659c4711442 0x11dc40a4a219442 0x32d61f3870e9453) (w 0x219a609c1831825 0x304a65bc6f50706 0x4d42064c1382fa 0x28a65148828881b)) (q (w 0x2042107c20f00e9 0xe265cc82508ee 0xc3c18583051962 0x13e627c87789963) (w 0xbc07a817b0f3e 0x5740ad85ab1606 0x18f43644779826e 0x141c51585a917d6))))))) (q (q (q (q (q (q (w 0x16c425a8537049e 0x109450680390b6a 0x66c47f8bb68c7b 0x130c4fe88970d6e) (w 0x1d5c405863d145a 0x7c23b80e90fb6 0x16d42d8857d0ef2 0xcec1ec832b060a)) (q (w 0x23145f182ad084a 0x121c6578a0d0072 0xe646f84711966 0x32e42ae89411961) (w 0x283424384250072 0x32bc65984710b62 0x237c23888bf1452 0x11de0e182f08073))) (q (q (w 0x16c63da867f0f41 0xe424483f71441 0x57a01cc8df08e2 0x256a238c8b501ea) (w 0x2d7a2dac2f1127e 0x984140463d840e 0x4cc50d40d181a2 0x19fe4dd815c8503)) (q (w 0x27723bcc51516b5 0x177246fcbdd121e 0x16e443d45dd8072 0x11d441d49418b7e) (w 0x20ea4ddc875102a 0x1d4c23a49fd98de 0x2886156871c941b 0x28a62dc85bb10f1)))) (q (q (q (w 0x21ea175c2eb1095 0xe43a94a2b86fe 0xe408f8a248ea7 0x27fa5afc345145b) (w 0xba44fb4bb78d86 0x1f224fbc0390b76 0x67c3074be386fe 0x2834421460f8072)) (q (w 0x2812506c039100a 0x96c5084c6f86c6 0xaac0cd829e995f 0x32ce04386529963) (w 0xa0a65ccc190ca5 0x81c0fc4cbb8186 0x27fc4698474997b 0x306e01c8c1a91a7))) (q (q (w 0x211265fc9411101 0x91c0884b019602 0x330e1708be89983 0xe7a662c081002d) (w 0xb845fd4cc78a12 0x1bd4664c2dd18aa 0x333615a8c9e9997 0x333e16e82e1178a)) (q (w 0x8c2526c3451499 0x16fc4074cd184a2 0x16fc4374cd39026 0x16fc41a4cd590e6) (w 0x17044094cd79072 0x17045d94cd9900a 0x17044214cdb97e6 0xaf436081e1134a))))) (q (q (q (q (w 0x17044154cdd8072 0xab43234cdf9072 0x1edc38f819f0f2a 0xba443c88670e7e) (w 0x16fc43346478072 0x16fc5cf4ce190d6 0x28a65148cbe973f 0x32fe37a819f0dc1)) (q (w 0x25a2046c1ad0119 0x16f440a4ce39172 0x2dbc2704ce5900a 0x1f0c5f187d289c3) (w 0x2c06580884a97c7 0x1eda673c1f102f1 0x212a674c867033e 0x23624b0cba312c2))) (q (q (w 0xe444748d98072 0x1b1601c86c4911f 0x204a566c5151599 0xe434c49f993f2) (w 0xf4601c83d08d33 0x105a240c0390901 0xe420a44178072 0x104e01c8412882b)) (q (w 0xf5a1eac03907a9 0xe41e943d78072 0x106601c841887a7 0x28ea1b8c03906e1) (w 0xe451c4a3b8072 0x29e601c8a789473 0x226253dc03914f5 0xe42db48998072)))) (q (q (q (w 0x297601c8a5c8b6f 0x18d2459c0391165 0xe43b846358072 0x29be01c8a6e8ee3) (w 0x1b3205ac0390169 0xe401146cd8072 0xc9e01c83268047 0x26d258fc039163d)) (q (w 0xe43ca49b58072 0x229601c88a48f2b 0x22a2301c0390c05 0xe453248a98072) (w 0x1b0601c86c094cb 0x19620f1c03903c5 0xe451246598072 0x301601c8c04944b))) (q (q (w 0x279a273c03909cd 0xe415349e78072 0x2bd601c8af4854f 0x28c247bc03911ed) (w 0xe42b84a318072 0x310e01c8c428ae3 0x26f2203c039080d 0xe463c49bd8072)) (q (w 0x2c6e01c8b1a98f3 0x229a4bbc03912ed 0xe452f48a78072 0x2ba601c8ae894bf) (w 0x139234ec0390d39 0xe465444e58072 0x1ec03f89228073 0xc7c1a2837106ee)))))) (q (q (q (q (q (w 0x1fe08e80b680f7 0x16f443b817710fd 0x245c20b40b78b86 0xd8c2c985369953) (w 0x216c244848707e2 0xb744e24ceb8fee 0x33be4d082e119db 0xf4a678ca6b07a9)) (q (w 0x28b252ac5b314aa 0x23e41ea4cf3886e 0x23e62d980e9033e 0x14fa675c57919d5) (w 0x7260c381c90a4a 0x4450382d301f1 0x93c4aa86cf0326 0xbc424389a116ba))) (q (q (w 0x12242c983f702ee 0xc40d846cf8932 0x1b3c2ca848899eb 0x20447c46cf8952) (w 0xacc5574cf7863e 0x30c41174cf9856e 0x16ec3bf4c31845a 0xadc1598cfb95f2)) (q (w 0x33fe1c18b2499fb 0x18ca680c4b50911 0x55c51b815b024a 0x22c04386329a07) (w 0x341e60c89569a0b 0x342607980f10c65 0xb740a689e51389 0x18cc0ae802b05c2)))) (q (q (q (w 0x1c840b486fb1a0a 0x16a20a6cd071a12 0x229c36184c11292 0x21f42ee8877055a) (w 0x95c62a85bd06fe 0xb7417289c510fe 0x23c3cd82ed05c2 0x107c41b49e59022)) (q (w 0x1094172887f0856 0x1ee40ae8adf13ca 0x53406280c1104a 0x342439081690df6) (w 0x2a420a6c4791a0e 0x20424f2c25b1402 0x279443b8a0186fe 0x3424043815d00ae))) (q (q (w 0x5940b387210df6 0x27120a6c14d0e82 0xbc4683c2b50562 0x34360a6815a9a17) (w 0x1442681cd0312ad 0xde42d48221047a 0xd0c1a28c390762 0x196423686110d86)) (q (w 0x1b144da87b90ae2 0x246c43e85b70bba 0x94c17183fd10fe 0x1ddc3fa88590402) (w 0x10b4174879b08f2 0x341c5488676847b 0x4c43ea8837047a 0x2e9c6828811025e))))) (q (q (q (q (w 0x340c3a081670df6 0x343408a815f00ee 0x34140af423d829a 0x1d0433bc15b024a) (w 0x1c840b481650df6 0x2aa0a6c14d047a 0x73c243815182a2 0x340e2438846847b)) (q (w 0x1b0c5da4d0d829a 0x6cc17485dd1132 0xb8416b89c50faa 0xab43bb87f505ba) (w 0x2504551832b0f72 0x21f422f887f0a52 0x109442d87f71556 0x5344238721090e))) (q (q (w 0x30e414f494187b2 0x344612c84b49a1f 0x16e450ac5dd1429 0x1e6c29b850705da) (w 0x34444e28a11049e 0x2a8c43f833b0f72 0x21f4686842508be 0x250443b8cef05c2)) (q (w 0x53442387f710b6 0x25060a688470912 0x33be17480e30fa9 0x1b0c26584c91769) (w 0xab42ee88a71132 0x1fd443e87b919de 0x47420b4bb58eee 0xc6c19083311246)))) (q (q (q (w 0x29ac32483d507a6 0x1ee467780e91166 0x20941aa8449106e 0xf642128bb507e2) (w 0x1fdc42d8489090e 0x534423877710b2 0x20444a087210e82 0x105c08f807e976b)) (q (w 0xf541e983210662 0x2264535864904fa 0xab40748a7b1166 0x209441b87b919de) (w 0x2374225887d0656 0x121c26b83d9084a 0x21643fb885b0912 0x53442387770fea))) (q (q (w 0x21fc4a087410e42 0x21fa03fc811176a 0x16fc2dd887d09ae 0x53442387f710b6) (w 0x16b429f407f80fe 0x34444fd89c4976b 0x96c2438a110912 0x58c37d807f10ee)) (q (w 0x1fdc39089410e82 0x88203fc14d108e 0x19642b886111872 0x21644ce86fb8b6e) (w 0x31dc3ea811f0fea 0x96c12c824f0f36 0x1ee4677853b046a 0x1d0441b887f0b72)))))))) (q (q (q (q (q (q (q (w 0x255446e887d06c6 0x121c1fd8a511546 0x23143fb885b0912 0x250603f814d108e) (w 0x436242814b0219 0xec426584c90ca9 0x1b1443f88a71132 0x109446e8355106e)) (q (w 0x121c1ec8a5112aa 0x56c08a8489118a 0x1fd442c87f710b6 0x8040a688470eee) (w 0x21f42df874d0546 0x250443b807f0572 0x52c08384888297 0x288c03f814d108e))) (q (q (w 0x52e09981f6820f 0x2944081845d12e1 0x9745fc811305ce 0x5fa081ca1b0bfe) (w 0xa7c0b582ab0be6 0x9740eb8c39012e 0x1ddc3fa88590f36 0x1774361417f84c2)) (q (w 0x79c1018a1483ef 0x8cc0ca829f0556 0xb0c130817f0432 0x216431185db058a) (w 0x37c07b814d0eee 0x16fc0238cef0f72 0x342443f894110ee 0x10dc2db84e300fe)))) (q (q (q (w 0x1d0446b88370312 0x164093805f026a 0x52c3ea8103022a 0x33bc17887f710b6) (w 0x41c68380f10abe 0x21dc2df814d108e 0x1fc684887f1282 0x1b0c2ef84868207)) (q (w 0x21c40bfc5090bba 0x534423887f0206 0x250443b85bf19de 0x1fdc42d887d11b6) (w 0x231c03f814d108e 0x40e0a6884700fe 0xa2c0858029013d 0x249c085409f938a))) (q (q (w 0xfcc04f81890396 0x57c0ad848907f2 0x41c68382f10206 0x1fe03f814d108e) (w 0x298204fc8c511b9 0x34042434103801a 0x5360f08a6e820f 0x2de2e080b710f9)) (q (w 0x2aa0c4c07712cd 0x3141a941e78426 0x7cc55842018272 0x7c44eb81ea8bbf) (w 0x13f428c8b2283d7 0x19561cb86c48be7 0x10622ecc5d907a9 0x8340f34927872e))))) (q (q (q (q (w 0x7960f2892283cf 0x2506007800915c1 0x275e48b81150829 0x11d250ac2690fa5) (w 0x9a43534a618c92 0xb12353c5b3033e 0x116c2b942038406 0x2fe61348a5495c3)) (q (w 0x11ca47cc31f11f1 0x2cc2680c48b04d2 0x1712686c51f0a2a 0x22ac3f74d138092) (w 0x4400a80169a2b 0x1f3c47b87a0802f 0xe5c20a4c0b9816 0x34661cb83d69a2f))) (q (q (w 0x346e249831d0961 0x261a68ec5bb1029 0x29ac1eb498783da 0x34860fb85a49a3f) (w 0xe5c579caf314b9 0x93c4a182f09a47 0xd0420b494383e6 0x121c68884889a4b)) (q (w 0x349e169801e9a23 0x286c694c0750155 0x20640888a1f039e 0x1c4416b873302ca) (w 0x17ec12b82f1056a 0x34ae00f82d51a4e 0x1d4464808b0141 0x287c6958133025e)))) (q (q (q (w 0x1ccc38881651032 0xbc416b82b5039e 0x349c2fd82570222 0x18d2693c01f05aa) (w 0xad401f4a0f941e 0x2a3c12c8c36807f 0x1ccc2fd81630e22 0x7c16b82d305aa)) (q (w 0x1202399cd270dd6 0xb542fd4c378856 0x1a5c31a4d2785a6 0x14242dd8d209a57) (w 0x8bc67a822c9a43 0x18443118a0a99eb 0xbc412b8d269417 0x34be16c88289a5b))) (q (q (w 0x34b437580811001 0x7a698c01f0f16 0x16ec6974d339a5a 0x1bac11f88f71a6b) (w 0x1ea400f8d311a66 0x16746334d318f16 0x10942bd85dd0d86 0x207c2be8b75090e)) (q (w 0x34bc00f8d351a62 0x34b46194d2f803e 0x9e2619c01f1a5e 0xb6400f4d2d8196) (w 0x30a61588c289a5f 0x26f41ec84891431 0xed41f64d318b76 0x319c51c82630b4a)))))) (q (q (q (q (q (w 0x207c2be88251312 0x188c361829b1a62 0x1f7c3ad85b70bba 0x16ec1518b750f52) (w 0x209c0d98d2f1052 0x1c441778d270222 0x30cc00f82d51852 0xf642428a1884c7)) (q (w 0x20940f18a39084a 0x98c0cf881f0afa 0x349c0888c29104e 0x1ea400f82ef05aa) (w 0x30cc151878b16ea 0x105a131cd2f1052 0x37c5d343b5885a 0x1c46071801e87db))) (q (q (w 0xb6441481f7182d 0x1c44410801f0b86 0x20a42dd817e83ef 0x1c4400f882105b2) (w 0xbc20fbc1f71032 0xb645d58bdf1202 0x7cc10c8529057a 0x7c13181f705aa)) (q (w 0x98e1278c1c83ef 0x349a388c2ad1131 0x7dc411801f04b2 0x1e2e08a84168eb7) (w 0x283a414c2550a75 0x96453b4901868a 0x7c0fb88231a4e 0x7c0fb8972803f)))) (q (q (q (w 0xd1420c401f8eb6 0x1eac3d387b5072e 0x1e143de41f78f72 0x2ddc29d475b8f6e) (w 0x16e43db87bd05be 0x1b024b9c7bb0b7e 0xd1408f89d3126a 0x1ed43d08c3b0e56)) (q (w 0x24dc20249358a0e 0x23a403084830776 0xb643d389350f56 0xb8c45e875b151e) (w 0x147c49082df16ee 0x25cc2d685bf0f6e 0x1863dd85b90f7a 0x1e8228fc4b5090d))) (q (q (w 0x2baa3adc2e901c6 0x24d6110822316d2 0x1eec2df89bf0f65 0xdd61bd837492e7) (w 0xdee3d9857b0f75 0x1ef24c4c11f082d 0x16f403087b702ee 0x2b6c2be88e4937f)) (q (w 0x126c25f4a0f83e2 0x47c1da4a198afa 0x7c3a981f6876b 0x15f42bd89b700c2) (w 0x17c11988e5097a 0x5740af8115026a 0x22d447987a105d2 0x2574507890880bf))))) (q (q (q (q (w 0x17e45a88f300be 0x57c02f8bcd0835 0x15ec31e8cf880bf 0x7de3d8806105e2) (w 0x1e941c181070f6d 0x23c3708bcd0f4e 0x33c4459405f80be 0x7da25ec31f0467)) (q (w 0x1d6c53588b314c6 0xe9c1a941f78f4e 0x228418f837a874f 0x1c240fb839707ae) (w 0x170c4df41f78f4e 0x106c1288a9686f7 0x272c0af80c111e6 0x1eb43d3808f1822))) (q (q (w 0x1eb43d38a9900be 0x295c0ad463d80be 0x1cac21686548ea7 0x56a472c11514ae) (w 0x2cdc47285ff1706 0x1d6c02f87ad06f6 0x2392484c63d0f56 0x37c0af815b0126)) (q (w 0x18f43d5890903ee 0x1d6c02f87ad06f6 0x18f654d815e83ef 0x5720fbc1f7003d) (w 0x1eb410c812f1536 0xc2c03a48e580be 0xcc26f80a51626 0x14f447981a9005a)))) (q (q (q (w 0x50c12881f10462 0xdfc37087b703d2 0x1e9c10c8a9b0702 0x15e42be805f0f5a) (w 0xb647281f70f72 0x1eb41bd84bd0f4d 0x23f42be87b30f52 0x17c0fb87b90af2)) (q (w 0xb601687a105d2 0x17c3d682190c79 0x2992016c02d01be 0x248c1e8405f8aba) (w 0x199c47683d4814b 0x255441a84171046 0xf6421288570fe6 0x195c6548cd68287))) (q (q (w 0x208c51483d50896 0xdbc1b6814307ee 0x45421283d9101e 0x574243848901be) (w 0x165a0a1c07702be 0xcc42e683350d02 0x7a61cc8345068e 0x1fcc22f8aab1451)) (q (w 0x28a20fbc48710ae 0x1fcc225895507ee 0x23e4407425190ae 0x1edc2bd836d90ce) (w 0x44412382350f32 0x208a1bdc3d91046 0x288a1b6c3d906da 0x1c7c1bd8af90b2a))))))) (q (q (q (q (q (q (w 0x21da1bdc48907f6 0x47c33285978af2 0xc841ea463d81d2 0x199c2f888ed00ca) (w 0xe5c2cb45f18cda 0x18f415485f1082a 0x1fc4126880f0df2 0xf6421288550ee6)) (q (w 0x3a41288835023e 0x21da2cbc3fb0e3e 0x21bc03184ff1a02 0x1e640fc836d0a26) (w 0xf6441180e90b2e 0xd8c1af83fb0e3e 0x63442b87f307e2 0x1f4c08f8a11046a))) (q (q (w 0x94441a837b05a6 0x7dc39f8489090e 0x33c4316436d8f6e 0x75451682c506d6) (w 0x1f4c178811f1676 0x3a457c82d9048e 0x28a4171871f0f6e 0x2c7c0f4841486f7)) (q (w 0x232c45189170002 0x197c32d86570bd6 0x15f4433831f07aa 0x47c1bb866510ee) (w 0xb4c12687d30df2 0x1fc4407837b1422 0x21e415688550ee6 0x638f87b701d2)))) (q (q (q (w 0x125c3248d250a01 0x23d414f825f0c42 0x219c323819f071e 0x47c33288770afa) (w 0xb8c2d687d303f2 0x43cc85ab05b2 0x1c7c3db82ad01d2 0x21e4514845b14a2)) (q (w 0xf6439f883506da 0x12240fb842504a2 0x215c3f98823090e 0x642281430b66) (w 0x13c20a1c359050d 0x157c0a541e99a56 0x15442d5841e8297 0x16b429241f78af2))) (q (q (w 0x62414f4251842a 0xa1e171891a8313 0x26ac15043598af2 0x454011822d032a) (w 0x16dc62189e70c46 0x210c3d6826905d2 0xa1e103820d050e 0x228c4b0889316d9)) (q (w 0x279c058862b05c6 0x33d442082690f1e 0x81c143857b0f5a 0x8344218187042a) (w 0xa1c16a87c8850f 0xdb61e6892c850f 0x18d44518ab51009 0x81c67a878f16d6))))) (q (q (q (q (w 0x1eb41ac820d030e 0x15e444688411032 0xa1e14388470afa 0x8341438a031089) (w 0xd661348a6e850f 0x21f21bdc5bb1165 0x16ec2dc887719d6 0x2ac02a8074892f)) (q (w 0x1a2c1a940558152 0x2712289c00d0272 0x22b22a8c25504b2 0x7060f9822f0382) (w 0xfe61f983f90a35 0x1d140b289ed0e49 0x914363451b9096 0x165e28a8d14848b))) (q (q (w 0x21022f8cad30b6d 0xf8c36c463d9262 0x28ec5c483d28c8f 0x346232dc8d911da) (w 0x31444224665863e 0x19b663c88028ccf 0x1a6227ec1f309f9 0x17043e446998b82)) (q (w 0x33923c7c9a519ba 0xbc23ccccd902ee 0x3a41ea4819849a 0x2eca456c3e31127) (w 0xb8c472caf90b7e 0x347440748f985be 0x24c645f8cd69213 0x1dfa297c52f0965)))) (q (q (q (w 0x26ae5d9895d8b72 0x336a24bc49710fd 0x204a4dfc2e305be 0x93c1784a0f8b72) (w 0xb4c4ae8c7494c7 0x254626c895092bb 0xef2537c3e10901 0x272c32943bd8956)) (q (w 0x148a53bc9ed146e 0x16f458d45238622 0x15ce2298572952f 0x22ba081c0110205) (w 0x16f461b48af85da 0x2c4e1c08c0c9533 0x2d7a313c2e90c4d 0x16e45044b1b886e))) (q (q (w 0x80600682009413 0x25721d3c00d074d 0x12a4503495d85b2 0x28162548a04940f) (w 0x303259dc3831819 0xc2c637457f8afe 0x7260e881c896bf 0xfe24a0c1931281)) (q (w 0x242463243f987f6 0x297e2de8a5e96d3 0x244a0a5c00d0295 0x33f45144b6b8432) (w 0x26f62df89bc96eb 0x342307c2ed0c1d 0xc4c5af40d1854a 0x17e2dc805e8627)))))) (q (q (q (q (q (w 0x7aa4c1c13b1305 0x90c5d241eb8122 0x17ce0f985f28487 0x2d7e15a82b10011) (w 0x2d1a0fbc1f70ab1 0xc042ac4b4781e6 0xf8434c47478e8e 0x14fe26d853e8d33)) (q (w 0x25c4c11f0e6d 0x16fc3914b9f973e 0x1bf42df86f8974b 0x20e42dc883a979b) (w 0x10d4218856e97bf 0x1bfc2dc86fc8863 0x84c10a8c20886b 0x1f5c2dc87d8982f))) (q (q (w 0x27f42dc8742983b 0x11d24fecbdf023e 0x16fc39f4c218dba 0x16fc3eb4c298e86) (w 0x20437c4c338fa6 0x31465d18000986f 0x31963a285bb0e7d 0x4612c5bb1849)) (q (w 0x235454b863a98cf 0x239e4738a3a98df 0x14da5adc52716b5 0x19c28b853b16ca) (w 0x2d960f68cf480cf 0x240251fca3f1075 0x20ac40288431602 0x19c3bc490192c2)))) (q (q (q (w 0x200c215881480cf 0x91612582449603 0x4e609c827309f1 0x108a125c31f07a1) (w 0x19121e8c421160a 0x941ab805106d6 0x104c20a89950166 0x23bc33186a507a6)) (q (w 0x1461f0842b072e 0x2ce27d83bd0a09 0x203a1decbc910fd 0xefc34d44219896) (w 0x1ecc074871a89f3 0x612322c24b07a6 0x57c0ae80f3026a 0x1a6e22c8bbe8cc7))) (q (q (w 0xa8c56589cd12e5 0x25ce18f8bce8d4b 0x117c39c872f11b9 0x273655481928e73) (w 0x15612b804100a9 0x2772582c1e10ae1 0x2dec3704bc991a2 0x200c6918810979f)) (q (w 0x232c31a48019002 0x21bc0aa88669897 0x31d64118877106a 0x20cc40b89731061) (w 0x266424448179072 0xc940d184b69333 0x32a607484bc98f3 0x335e18082fd0a09))))) (q (q (q (q (w 0xf8c3754cd983e6 0x1bbc22085bd1476 0xec42d346eb8db2 0x27fc1c6864d0aaa) (w 0x1b4c243846906aa 0x57403b8371065a 0x167437886e508f2 0x23343aa83450812)) (q (w 0x11d408a8a5d11fe 0x1baa1c6c8b30c92 0x28d412c8a8f17ee 0x27fc37c82d505a6) (w 0xe343778437027e 0x10dc09f8a5d11fe 0x26841698a34871b 0x10d42dd86f905aa))) (q (q (w 0xe36071859d071a 0x30c436684d10869 0x93c29d853d0a0e 0x78446980230df2) (w 0xba458d811f03aa 0xd142ce838d0dc6 0x20c307438d886e 0x3ac603455583be)) (q (w 0x186435183d28c9b 0xd74275461991de 0x16f453246a386ae 0xa2410a8bf28d9b) (w 0x1f4424687ce8dcb 0x1bc65bc87b48dd7 0x121a477c1e1115d 0x23341b84b799546)))) (q (q (q (w 0x13a4344876c980f 0x312c1b8860f11b2 0x22e454e44e9863e 0x145454387789897) (w 0x13c191896a8ef3 0xcb41ce83951772 0x123423a83710d46 0x1a5c46583450eaa)) (q (w 0xc8e45986490c6a 0x174445383cd053d 0x228c25984930d06 0xe562db86230c6a) (w 0xe7632c8c390ae1 0xf3609589810b8d 0x1212351ca2f09bd 0x152440d496b939e))) (q (q (w 0x129424f882d10b2 0x1bf42e986fe8a93 0x29ac1e945d38dda 0x17042de8b849037) (w 0x1419f8b4e905b 0x33d410381fd0a7a 0x1e4a0fec24f1316 0xc7c49641998332)) (q (w 0x162429585a4867f 0x177436186b50aba 0x1cdc3a1847b0b7e 0x16960f187428a57) (w 0x14ae2d286dd0a56 0x229a2d2c9190829 0xaac658819b06da 0x16fc2db86230986))))))))) (q (q (q (q (q (q (q (q (w 0xdb61cb8bf88337 0x1bda48cc24f1735 0x4a4c0c80d0102 0x21024e7c2dd05c2) (w 0x29c41e94a2f98b6 0x17fc0498750950f 0xc7c4d94b4f82ba 0x1f2458986e29367)) (q (w 0x1a36346875a970b 0xa3c49c86ab1329 0x1ad2147c397052a 0xa3c2c686bd00a2) (w 0x16cc3eb8c9d0aba 0x1e843a7801f08f2 0xba43ea857b05d2 0xba407187cf0afa))) (q (q (w 0x11dc0d8405189c6 0x1c126808f0462 0x12bc4898b2d051f 0x146606805105d2) (w 0x2ccc0d48a11167d 0x9344c380890462 0x1445ab8b130dc6 0x2eba028c91305d2)) (q (w 0x14214ac9c305a6 0x2cec371405181c6 0x93c12687d308ef 0x57445a87510206) (w 0x40e48980e305d2 0x106c59482dd13b1 0x57c0ae87cd0206 0xba4204891301c6)))) (q (q (q (w 0x106e1278b3c8207 0x2f43e9869b02a5 0x3a4039815b0afe 0x1c2c4e38a1f024a) (w 0x1d3449f82e70576 0x106c1788a110546 0x15f43eb87cf003e 0x1f043e68c0d0af2)) (q (w 0x1ce17486e30f42 0x1d3400f89e30e15 0x2d5c03987d50f42 0x1f24081808f0122) (w 0x244c02880e305d2 0x2cec3e940518b3a 0x1f5c02882f1049e 0xba4081808f0dc6))) (q (q (w 0x1b8a028c91301c6 0x33d2039c08f0836 0x33e40f680bd8af6 0x14403982f10222) (w 0xba407187cd0206 0x1b22028c913181a 0x234c4ff811d150a 0x26c402287d3071a)) (q (w 0x1efc3e5874f181a 0x3a415180510fa2 0x1e843a6870b003e 0xf641098c710e5a) (w 0x90424483f106aa 0xadc1598a6905c2 0x1f043e684091226 0x30c2022c48705d2))))) (q (q (q (q (w 0x1222039c2070f1a 0x1f4a022c0450b32 0x904606837f00e6 0x244c15b82b314d2) (w 0x40e17480450f92 0x1f240818b5d1495 0xadc1598a69008a 0x235a022cc0d05d2)) (q (w 0x1142ce818d05c2 0x54e64f8a688207 0x303440c83830719 0xb7439680510fa2) (w 0x244c022810302a6 0x264c3e9410385d2 0x40e48982e90206 0xd820a9c4d103f9))) (q (q (w 0x1f4c17881fd849a 0x3034022810302a6 0x11617480511226 0xba4489824d08ed) (w 0x298c3e9410385e2 0x40e17489130206 0x93c33e8a11155d 0x15f43ea41538f9a)) (q (w 0x1f4c2bf87cf13c6 0x31b4151893f02a6 0x7c3d0870b01d2 0x244c02882e90fae) (w 0x11608180450e9a 0x744557405181c6 0x2e5c1788a1105aa 0x1c5444b884882a7)))) (q (q (q (w 0xb5468342138f5a 0xe3616c849686c3 0x17c223bc00d0bed 0xe443aa44d1933a) (w 0x11d2217c051085e 0x6b43944599859e 0x1b445ed8c768be3 0x23c5e0469b990a)) (q (w 0x9e406189588d57 0x1b261f08a968d7b 0x574684805b08ed 0xd844bf447782b6) (w 0x34240af80290252 0x230c23b81330c66 0x87c0ec800286c3 0x119c13782390c26))) (q (q (w 0x3fc14f80af0036 0x188c13e84cb01fa 0x1c4445386110bd6 0x20941f385b714f6) (w 0x33bc42c87f50eee 0x21f4156879b057a 0xe1b087210f72 0x28ec057cadf1049)) (q (w 0xe20ecccef08f2 0xfc422488370af6 0x2364476848907b2 0x1fdc243882519de) (w 0xc500884710b6 0x3a4412400390ee 0xd8439087b90006 0xe616c887e8007)))))) (q (q (q (q (q (w 0x1fc43b80030b76 0xe622080388007 0x76401c8ab90e81 0x76603b80b700fe) (w 0x9ba11cc2d90779 0x15a42d3426f985e 0x9bc53c8a7b054a 0x17142e686af0c2a)) (q (w 0x105c1c88399009a 0x297432488ff082a 0x33bc3fa87771166 0x8e416c887f092e) (w 0x37c41288370032 0x45409b81330c66 0x57445a815f1572 0xaf43dc81d9108e))) (q (q (w 0xc03b83610e42 0x12d416985508007 0xc3fb84870912 0x13627b86d48007) (w 0x2bc01c8cef1475 0xe61b0807f108e 0x1d02057c259177d 0xe00182d70072)) (q (w 0xc05b838d108d 0x141c2128a928007 0x78424489d3145a 0x47c4088ceb068a) (w 0x211c24b8c3b0e82 0xe641b87d5016e 0xe443884b91381 0x2dc42384970f36)))) (q (q (q (w 0x216c26b40398006 0x21dc2df887d0fee 0x2dc42384970072 0x7660e484868073) (w 0x216c07486d70e41 0xa7a11cc7b90fee 0x9be17882a3073a 0x16dc31186fb046a)) (q (w 0xd8411c882486c3 0x33bc3dc88590fea 0x2c0a11cc7d5133a 0x2543fb885b0dae) (w 0x4543f4815b005e 0x1e6c00180390472 0x56c4ec8c728473 0x47c4ce836101be))) (q (q (w 0x21643fa82390e82 0x20dc3ea87b919de 0x8e63cd80030072 0x6740cb827b12d9) (w 0x8844e281df03ae 0x8d412b8253043e 0x33bc42c87f50eee 0x39450b438d8f72)) (q (w 0x271468381b30e42 0x119e3dc88590fea 0x193c2e280ed0741 0xec41a180690bc2) (w 0x1b144da81450b4e 0x119c171887f077a 0x15c432c81df03ae 0x2b41c68a1105e2))))) (q (q (q (q (w 0x57c02c813d00ee 0x1fd43bb80df02b6 0x22cc2f780970f72 0x297447f85b70c22) (w 0x1f543a0811f19de 0x9ba02cc07f106e 0x21f2034c5b70c46 0xaa41558721118e)) (q (w 0xe740eb8a17053e 0x16dc31185710cb2 0x1fd442c8cef0f72 0x1641b080850106) (w 0x1ee467788590fea 0x20dc3ea8741023e 0x51606f867680b3 0x1fd4034825719d9))) (q (q (w 0x51417087b910b2 0x8f415d406999de 0x2b1c5558a1105e2 0x1fa403b8d05071a) (w 0x184402c80690242 0x33bc3fb885b0b6e 0x8e440888370faa 0x16601c80030f36)) (q (w 0x2712034c2df1389 0x166c35c81cd04f6 0x307c2d4855b06ba 0x21f41fe82b9041a) (w 0xf7c56f83e107b6 0x297434f88ff07b2 0x211c2158cef0fea 0xd840918b26828b)))) (q (q (q (w 0x190c1bc832106de 0x1ddc39080e9115a 0x29ac3dc88590fea 0x211c4128cef1166) (w 0xb8c6838a908473 0x8e41bf895710ee 0x209403f814510fe 0xe402c88471022)) (q (w 0xc3ea879b106e 0xbc40e8864a8073 0x27b4319405984b6 0x27140f38c170076) (w 0x272c12d8a1100b2 0xe41bf895710ee 0x1fe4628b8080b3 0x340a0a2c85b0fee))) (q (q (w 0x3ec14f41e780b2 0x2a840cb88a7037e 0x169c2b385650f26 0xcac2da85a9046a) (w 0x79c2128955089a 0x21fc3fa877710ee 0x297447f85b70c46 0x1fdc67788bf092e)) (q (w 0x1ee443e82ad10b6 0x16442381450e42 0x3ee3cd80030072 0x3a453d8d0f09a1) (w 0x16d4412823504b6 0x188c42c87f5089a 0x1f5445f84970b6e 0x1ee443e82ad19de))))))) (q (q (q (q (q (q (w 0x51407d84870e42 0xc01c8059108e 0x1fdc42d89850f36 0xe01c8059108e) (w 0x204201cc967053d 0x1fdc08340038006 0xc7c1f083d480b3 0xcdc2c38bec81f7)) (q (w 0x49c2ff41458376 0x6fe04987068377 0xa0f3c2ad053d 0x29cc14f423999fe) (w 0x1ee411c8231032a 0x33bc2db862301be 0xc40886ab0006 0x2dc24b88468473))) (q (q (w 0x8f61f38892816f 0x9be12789f11649 0x71a13dc0b905e1 0x9bc00141c7830e) (w 0xcde047823084df 0x14ec50882151389 0x9bc408837f10ee 0xd740478b6e86bb)) (q (w 0x255c1bf88770a7a 0x9be13780031022 0x16fc11c8ba71781 0xef211cc00310fa) (w 0x248c091841716f2 0xc6c1c883991216 0x3a411983d30642 0x1fdc42d88590eee)))) (q (q (q (w 0x23b441b826f108e 0x33bc52e891711b2 0x15ec11c4233816e 0x9bc24488468473) (w 0x8e611c887686bb 0x12221c6c4bb0a79 0x8e21cecae10c72 0x166137884700b2)) (q (w 0x1621cec57b0739 0x16611c8003049e 0xf6443e89bd10ed 0x271424281110172) (w 0x216c17188dd05b2 0x1644348cef0fee 0x211c17882a31422 0x204211cc00304de))) (q (q (w 0x1fdc28f43a19952 0xc127826f108e 0x120c46e8524877b 0x14ec618820b077a) (w 0x1fdc42d824f0a7a 0x16413788470006 0x2dc2ee8bb6877b 0x216c21288dd10fe)) (q (w 0x9bc4238cef0fee 0x121c1de887710e2 0x209205bc26f108e 0x33bc24483d90742) (w 0x2d44390805910d2 0x1fdc13788470616 0x24da1d0c0b710b6 0x16fc43b83bd849e))))) (q (q (q (q (w 0x216c24484d710fa 0x211c24b80030fee 0x2de05b83a104de 0x9bc42383bd0911) (w 0xab44de43a18006 0x2d44244872107b2 0xe8443b88bb10fa 0x33bc3fb885b0616)) (q (w 0x164434826f108e 0x26f41ec835c8743 0xd7602c886919de 0x342c4a18b790b69) (w 0x2b441d087f710b6 0x93c05b826f108e 0x2b3400143bd8006 0x2dc1ae8877077a))) (q (q (w 0x2f0443b435d8b02 0xa8c40c82f1049e 0x1a21aec35d0006 0xc28e8239048e) (w 0x2042034c0590da2 0xd541e587210466 0x166c1ec83f107f6 0x1f54159828d131a)) (q (w 0x90434d84dd138a 0x1fdc42d824f048e 0xe8405b80590006 0x9bc423835d10fa) (w 0x33d40f68cf88467 0xc02c885b05e2 0x2dc03482330222 0x1ee41ae887d0742)))) (q (q (q (w 0x1662b283748007 0x3482034c0810db1 0x71c29e40b78aba 0x8ce2468a4c83db) (w 0xb0211cc5bb0cb1 0x5e2137caf7099e 0x28921aec127024a 0x1d721bac1e1068a)) (q (w 0x55a1d0c4270852 0x15f400141579606 0xa1efc397077b 0x5dc38f44298af2) (w 0x1c942e085c30e46 0x170c3d644678b7a 0x119c38a44778f6e 0x120e1bf8ce888cf))) (q (q (w 0x210442284c30425 0x84e48f8849160e 0x125e38f80e90f6d 0xe5c38983e71071) (w 0x2b9225cc3d507ae 0x1e3c0bb8be70b86 0x170c41644bb8d82 0x133c4638842899f)) (q (w 0x147e074801e89a3 0x2aac39e811f11ea 0x15ec38e8865033e 0x9a44c284d11066) (w 0x214c3f787b519d6 0x134643784cf1086 0xf6400f80e906d9 0xab426788430912)))))) (q (q (q (q (q (w 0x22fc41945518f6a 0x154626788430aa2 0x67c18f85d9053d 0x7c074857d10ca) (w 0xc244880d07b2 0x1ed42d982ad0aa2 0x1c722a8c4cf1086 0x16e44e4855111b6)) (q (w 0x8643e884d1134a 0x133c42188530fde 0xb541698be48aa3 0x21d42dc88731342) (w 0x1546437855105b2 0x16ec66a84d710e9 0x133c42185510a52 0x27222a8c7ef10a6))) (q (q (w 0x86425d87c90b7a 0x25225dc55103c2 0x56c0ae8b03005e 0x31cc06080f48ad3) (w 0x2ed2060c56913b2 0x294419d80c104b6 0x121c22d845f11ba 0x86461988bf0912)) (q (w 0x15440f087cd0f82 0x7843e087cd09ae 0x1fea2c3c2d90aa2 0x26aa2ecc7ff0b72) (w 0xbc22f0c1910316 0xb4c4d582590392 0x282a2f5ca2905aa 0x24e432f865713ae)))) (q (q (q (w 0x67c3678c47072e 0x19743828bfb01d2 0x16cc67589a116ee 0x2309c235084a) (w 0x242230ac4790b76 0x95c30a887b184a 0x288c292861319f6 0xfec00f83d905e2)) (q (w 0x17ac2ca85870bd6 0x149624382d30b0e 0x1be22caca0f1029 0x1eda2f5c6ff0b76) (w 0x1222309c7bd0b76 0x29c449c45258a4a 0x1a3a30ac62114d6 0xdc63c8325004e))) (q (q (w 0x2a440ed86e300fa 0xa8c15282a904d6 0x3a430a829f0542 0x7843df87cb0b66) (w 0x231c3854037833e 0x1f344c287c7006e 0x1f3c60e8ceb0f82 0x15ec375801f03c2)) (q (w 0x30742dd87d319d6 0x161c29289e11392 0x1dfa01bc55103c2 0xb4c0edcbf30b7a) (w 0xb540bb89a104d7 0x149416c891a8a4b 0x149416c89608a4b 0x1fca01bc0370976))))) (q (q (q (q (w 0x1eea25dc7ff0b76 0x21b2292c7b70b7e 0x1c8a2a8c8410b7a 0x15422c3c7250b72) (w 0x16f437746158af6 0xb5413546338dfe 0x18e65c382a084d7 0x2db2267c4cf1085)) (q (w 0x1ef232ec8af1116 0x7a33bc7ad0b7a 0x12342a784b7079e 0xa84344860b12ea) (w 0x16cc457860d0c3a 0x16e43dd43cf833e 0x16ec392469b8f7a 0x32ec61582828d57))) (q (q (w 0x121c22d80548507 0x1ae616c82748d5f 0x219a35ec6bd04ed 0xa0a375c86d0b76) (w 0x4441788cfb05aa 0xa0e35c8a29050a 0x1bee1428aab11ad 0x9e2383c5791451)) (q (w 0x1bec1658707129e 0x28a425d8cfb0316 0xa0c177820d0d72 0x150435e4283850a) (w 0xb2e141828519d6 0xa144d582d504e9 0x9d61418a7f0596 0x9d2141c44b083d)))) (q (q (q (w 0x17043eb42758d72 0x16f43ec42cb8f92 0x15e413b46b98f92 0xa1448f896105b2) (w 0x189e31c86268d7b 0x18742be8933033e 0xb2c06382c10c52 0x5dc06982771242)) (q (w 0xa1412f85b305b2 0x189e2d9862684ef 0x246c5eb878d03b5 0xb0448786268c73) (w 0x97c06986b9018e 0x268413546278cee 0x18e42a8819f0c4e 0x1af413b891b0cee))) (q (q (w 0xdc1428275099e 0x9de4d0891a84eb 0x18744578a7515ed 0xb0431586290bae) (w 0x88a313c19f04d2 0x18a42eb861d0312 0x10a20c4c5b30c56 0x19dc48d80370c4e)) (q (w 0x185413b826b0d72 0x16e443542779236 0x25745eb861590da 0x15ec5fd463985aa) (w 0xb5416986391342 0x7660ec82768c73 0x280c13b8193020d 0x76417846bd9422)))))))) (q (q (q (q (q (q (q (w 0x2c6c40541d98d7a 0x21943e782dd0e76 0x95412c8bfb10da 0x1af62bd803703b2) (w 0x213c4c2895305a6 0x95412c8bfb0fda 0x1bee0ec82770af6 0x1e843958b1b0f4d)) (q (w 0x26144a982d305ba 0x1e943da8b770f7a 0x76437d819f0f62 0x1bee13b857b006e) (w 0x13c43d583450f4d 0x1e943da86f1130a 0x1f42383cceb0f62 0x13465f284d105a6))) (q (q (w 0xb4c5f48bb9188d 0x13e424346cf8d9e 0x189c2cd87c107ee 0xacc0c88ceb051a) (w 0x2cfc2cf86a689f3 0x130436784f90efe 0x33ac246865d09da 0x16cc10e860b0d2a)) (q (w 0x20c431c86bc89f3 0x13e43f6884f130a 0x182c34a870709a2 0x16cc2bd86fb043a) (w 0x8d412a82590a52 0x87601b81d904ee 0x134643a85b910e5 0x76412a825912b9)))) (q (q (q (w 0x281c24344f9843a 0x76413b82590d46 0x27f423a459f843a 0x10944aa8aa317be) (w 0x182c48b84870bb2 0x8d42d98081043e 0x10d412a85e1006e 0x307426881d904b6)) (q (w 0x167c269821d09f2 0x76610e859504ee 0xb6425a825b0181 0x1f7410c8b510912) (w 0x76422f844b08b6 0x3063cc84870952 0x9a45c5898f0581 0x1f942e087fa843b))) (q (q (w 0x116e12c853a84ef 0x15641cf83a519bd 0x1df4343856d0d2a 0x14f426084db156a) (w 0x62c0bb82771242 0x9d400f84af04b2 0x116c28384cf0182 0xb2c257867b03b2)) (q (w 0x9d60ec817705b2 0x5dc13a8bd71265 0x1354499427583b2 0x18ac34b84ed091a) (w 0xb6416582690582 0xc12c81771242 0xdc22d850704ea 0x5dc4df81d9099e))))) (q (q (q (q (w 0x4f40ae427583b2 0xb2e08f837484ef 0x1f8c39782d90f82 0xdd606081d90fde) (w 0x109422582cb188d 0x2f9459f8ae7090e 0xb6417282e305be 0x30613a80c103b2)) (q (w 0x9441ba853f11b9 0x62c13a84250896 0x76417280c104b2 0x30424382748183) (w 0x76622588e88183 0x9463e985c30f91 0x21ba13acb9f19a5 0x2165c8750b76))) (q (q (w 0x62f58ba30706 0x24241c180c118a1 0x2dd452d8cfa86eb 0x20d21d2c2d505a6) (w 0xd1451f845b8b76 0x151c21444b58596 0x125c07486aa89a3 0x170c5f944db8c26)) (q (w 0x47c49844f995f2 0x95c27c453f923e 0x44427c454784a6 0xb8c27c456d8a8e) (w 0xf3a2cfc9610222 0x170c43343cf84d2 0xf3c2bd85c19082 0x1e9426b84768c17)))) (q (q (q (w 0x213a23bc0c10f62 0x8fc00183cf0af6 0x215c3e686f30af2 0xb64060803710a6) (w 0x15ec3f6463988ee 0xdc26b87c10c4e 0x15e4001847705b2 0xa940a146278c72)) (q (w 0x6e427884ed046e 0x15ec2e0848d079e 0x1dcc42a87f10df2 0x133c2c080c1006e) (w 0x220c30541438366 0xdc10c81430b86 0x2a3a0a1c4cf0182 0xdc2e083cf046a))) (q (q (w 0x119c2bd84cf0182 0xb0431586970286 0x189c12884f904d2 0x30401b85790006) (w 0xb6416f82e30b3a 0x3042b6414388ee 0x50e0a182df05c6 0x67c1e785310439)) (q (w 0x1fbc3e087ed0373 0x87606080370fe6 0x215c3e681b9109d 0xdc10e84d710a6) (w 0x50c23b82d90182 0x23920a1c4290af6 0x6e60c8818b031e 0x187411184c7115d)))))) (q (q (q (q (q (w 0xb1431586290bae 0x30cc01b85b30a7e 0x247c61d8c2905b2 0x14942be8ce1033e) (w 0x87600180c10286 0x12fc17d88db0069 0x67c1788ce1039a 0x2f7415082a3032a)) (q (w 0x37c16386290c3a 0x22d40ae815f022a 0x6e401b85b300ee 0x30cc13485410936) (w 0x247c292821d05b2 0x125a01ac0c10286 0x2f7400f80e9174a 0x8d454782f10546))) (q (q (w 0x18a42eb861d043e 0x149401b85b30c56 0x50c16c8c33043a 0xb1a01ac0350182) (w 0xdc61480350a7e 0x87416c8c3304d2 0x30ec06081430a4a 0x23e40608143123e)) (q (w 0x33ea01ac0c10286 0x28a462a825305ba 0x11642bc85748287 0xbc40e684850b36) (w 0x8de2448960843b 0x946060803506e9 0x6440c5818f19f5 0xf3c4d987c6858f)))) (q (q (q (w 0x15e42bd80030dd6 0xb2c3098a29006e 0x24240608035096a 0xfdc00f895509b6) (w 0xb1c243842507f6 0x8d425d89611452 0x9442f582f1074a 0x122401a80c116ea)) (q (w 0xde060803512c2 0x27ea13bc8b504ed 0xdc51182530572 0x258451482510bd6) (w 0x17ac62a80350182 0x30401a8a2904a2 0x1f4c2dd87d8806b 0xd410c80f8806f))) (q (q (w 0x30617e80110602 0x268416a82d30325 0x94416c84ba84a3 0x116c41d40c18182) (w 0x75c2e681b484a3 0x9fc0ce81230242 0x25d415082c30582 0x5d417c86230bb6)) (q (w 0x24e4239865f0cae 0xb2e13485b306da 0x50c16e821d04b9 0xbc4511811f18ca) (w 0x67c2bd86ea8287 0x9a410c814311ea 0x50e30982cb07b2 0x277408f896b18c9))))) (q (q (q (q (w 0xa8c14e861b11a2 0x9a416583d90286 0xb1c30980c10b66 0x50e128842909b6) (w 0x11e448483a518cd 0xde00f8143006e 0x50e01b80c109ad 0x63c25582d91751)) (q (w 0x15ec2bc86d10286 0xde01a8219006e 0x12ac163844b0b5d 0xdc4c28143895a) (w 0x164c55b40378182 0xd401b84a90912 0x1db42ca40378182 0x2a1c1c785590916))) (q (q (w 0xc2be898d0c2a 0xb4c1468c1d04d2 0xa8414f825f055a 0xdc34d85870b66) (w 0x147c34488ed0c3a 0xdc34d85870c1a 0x88404085948183 0x8d412d84350182)) (q (w 0xdc51485b31422 0x8762df871e8183 0x302128c76911b9 0x165c3f940c185be) (w 0x138c3fd85d90b7e 0xb2c12887748597 0x94601a8191006e 0x122436989e90809)))) (q (q (q (w 0x125400142f9806e 0x67c17c861486db 0x41a17cc0370d36 0xce461e43758a6a) (w 0x307219cc4bf0912 0xe9634d826905a6 0x1d141e7c11500c9 0x2f7c2f7844d0846)) (q (w 0xa74239838f0c42 0x10d407483a514aa 0x122432583d9003e 0xdc2c3869b0b66) (w 0xc21288610ffa 0xdd419c848b09e6 0xab417c84870afa 0x5bc0ca82cb0b72))) (q (q (w 0x6740cb8587006a 0x30434d819f0c2a 0x1d0a1fbc251006e 0x17bc2268423079e) (w 0x11cc1c7862117be 0x3a41d28a55053a 0x192c1ec801f086a 0x1a6c2d984870912)) (q (w 0x121c212885d0ff2 0xb0c31285ec874b 0x30742b4811500ca 0x10d416e874305a6) (w 0x1fe42c382190c96 0x121c212803710ba 0x122c27983a50522 0x161c0b781950672))))))) (q (q (q (q (w 0x67c30a819d032e 0x9441fb80c10d36 0xb2c1ba8035006e 0x18541de8037006a) (w 0xdc060869b033e 0x30412882f904a2 0x30416f8a288183 0xdc47c40c1806e)) (q (w 0x2f1416c8c6a84a3 0x1e12148c0350432 0xd4128829104aa 0x293c4d542518182) (w 0xd406082511452 0x28a468880c1806e 0x94601b80350596 0x19210ec21d0e45))) (q (q (w 0xa74156885d0dba 0x18740b7819d0d3a 0x3a447a85ef14d6 0x7c134862d0c52) (w 0x15f429f800313ba 0x6cc2d98257179a 0x149410e82d91866 0x312401b82e51852)) (q (w 0x19601a80c104a2 0xbc429f82a311bd 0x7c00180e90a4a 0x87416c8c330afa) (w 0x1941728c290a4a 0x3041288c49006e 0x124c2974065806a 0x21e442e85c90bf2)))) (q (q (q (w 0x1874344829f055a 0x6cc01a84e30b66 0x9a41308173033e 0x2f3214ec1d70a4a) (w 0x95c50b822100fa 0xbc43fc885d046a 0x6cc2d982a3055a 0xbe60eb81df0a4a)) (q (w 0x12dc29880210441 0x17242fc84930966 0x21e43fc885d142e 0x67c01a84e30b66) (w 0x1494134826102e6 0x3fa010c1d703be 0x12cc25b8585003a 0x172450b85f90926))) (q (w 0x842df88550fe2 0x187c31088a30bd2 0xa7430682f9053e 0x6cc01a84e30b66) (w 0x9a41308173033e 0x760eb81df0a4a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1135039057157431375),(1,1982578),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,107212048482320),(14,2765619103772599467304054416416385420117614614),(15,86),(17,11677450286),(19,130868802688602808906743815),(22,1433654),(26,15704530991),(27,1121520012474982447),(28,11437620870935627620390),(31,92919202783367),(32,7822338328240803946633),(34,102262970736703),(38,8892389116447653453993),(40,8389353535),(42,64080595584950316809027729),(44,1010196855453372310602627276866),(47,4612231017211466842174),(48,16644055094),(49,73450951463264431780536494),(50,1040455219182313519),(51,76473450479740095230066868),(52,5608458760187908653071),(57,9187564044322470224045),(61,454635022720153215127120197213664087130129),(63,1026944424797028505),(68,1058442681200550027),(70,1040428282691068039),(79,9335079445721964363929),(82,465522895143708307142464802077541291606022),(87,8892357580804968693929),(88,1414189110826254383),(89,1058470170803470504),(90,846853145309220565352855535686),(91,4612231017211802509374),(92,9335137971074227364009),(93,1247046469598402444111371694857565554346160134192789567782743683227720),(94,1121493075983941800),(96,1013402285336698927),(103,1058466323049701515),(104,126034796605192810220724249),(105,12483715218),(113,1531967),(124,8670987639222433071242),(125,103367622153040725921095702),(129,12483756095),(131,132506252230832),(134,68010047157495888950247560),(136,16711549097),(137,123709555024025),(150,1094495670428213395),(156,9003105611887026856083),(161,1080989819751587969),(162,277330306792439746886575341625),(165,133056679075979),(166,4722848400468722704410),(168,995392285209403528),(169,1085495615851724975),(170,111829881547431942942285874),(171,86321864515723),(182,80273610948643),(187,16980582641),(188,873792345753075846),(189,873796744135131270),(190,124804368777350),(191,8301611362648662564926),(192,873791246241448070),(193,873793445264703622),(194,873797843311214726),(196,95207667806854883429400614),(201,107214464712872),(204,170161290407227209607417847414915835682850),(205,886401642303803698613202640937),(208,2089335797133173826439968242941962),(210,120960977182803),(211,10847144907794660253702),(215,11879637135),(216,126455112851590),(218,1819518574713471015),(219,316947410474810426097557692478),(220,136355549847681),(221,11745337483),(223,1058448728514551943),(224,1058448728514699406),(226,109962371203209),(227,8634125667475641458857),(228,9298244509317503328425),(233,1049435480402305164),(236,139103322202307),(237,9298167918433735606401),(241,563016481593065534),(242,145657470238023674397888280710453490106374),(243,93696215411453014768295958),(244,4722848421910810181674),(245,1026923531458699403),(246,8892384588107202551977),(247,76171182131347189529133243),(251,8966135553749245378714),(252,102266259734699),(253,1053937981860438154),(254,6862986028768849158202),(255,1053944579064422538),(256,1053962721878532243),(257,1414190210337841178),(258,1053939631262097546),(263,918831641232777354),(264,9298240006267967250602),(265,5030631862445970701456995080716335),(267,130302598029450),(270,1117024659184820248),(275,132502896591014),(277,6789199049178161004692),(281,896306371617738378730550288463),(283,138554572996737),(284,563012079788113946),(285,8633913992795529773222),(286,12618117929805699014681),(289,96218878451854),(290,8892357563211104788655),(293,12618036865563303231567),(296,1135030811357093935),(305,132506587619498),(309,1135030263950409857),(311,6369444191570174390305752890138674),(314,1117024658647949408),(315,981886983818297482),(316,133052988022930),(317,9335137971073623384233),(319,111829918476942290041921591),(320,12550545547),(321,1139534415481421978),(323,128657894252640),(327,126455582449809),(328,76473450232011325506068527),(330,1058471269308424334),(332,9335174030110165246157),(339,38689869460746876731506730),(343,103367400792108542938767439),(352,172627285393450),(353,172627285393434),(354,172627285327898),(355,138554573103233),(356,129758144053323),(357,136355214024833),(359,15100256345),(372,516155),(373,138553498665084),(385,14794739153262386675778),(393,1117025214175879373),(401,1427404240375257292179721552501433272480579598),(403,846849518089030855946956030024),(404,13423403142),(407,8892141388229699272872),(408,2028466291749516073564784185065478),(411,96768768655505),(415,108203325476538537428508710),(421,262473514573395310948597170186),(424,119860459298954),(425,1053962723422060682),(428,4722884429266077171738),(430,873792346491412614),(432,21269676336945844846341055246007189518),(435,91277847339953085911261201),(438,71335294367430789385699442),(440,1504245711217672206),(445,235303877877822),(454,1085494515601891498),(458,95792025181537141922588882546873236413758416766681122),(462,626470808782878220613358198978),(463,109411771653779054783848495),(464,117269494288334069109948482),(465,12470512453668838203410),(467,1094503367009583251),(468,9003105606939358675099),(469,8929278094395086880906),(474,12765583798203610259485),(478,1892466),(480,2028466291749516073565333873770506),(481,12550791307),(484,84672597082246),(485,1090000317541212365),(486,14698127495),(488,1089991519904153746),(489,1540279456911474710),(490,1540279456911376406),(491,1540278906820018198),(495,126999700627539),(502,11745239063),(504,9187505493132019597506),(506,9187505488733100589209),(508,626470808561485763232178651289),(510,16711549081),(511,136354476007629),(513,136354476007576),(515,1427416492866838577283415079489924183959781408),(517,1711491561848512627),(518,129207382007947),(520,549957784193497929607120731413282958934050),(521,1558296054712647754),(522,1558296054712647706),(523,1558296054712582170),(524,1558295504352788506),(525,6862986028766567284753),(526,1089992070801293514),(528,1080990361923018823),(532,2039922),(535,38690238395621754725376079),(536,122407429003680743806222365),(542,122408351372412926619615298),(546,2515266406971510306941989988876316),(552,13208413754460270772294),(554,139102919409821),(560,9335079443521531822237),(562,1135030266232520860),(563,123155503915032),(566,563013731606028350),(567,7140032177224344669734709418975264),(568,10201710726),(570,12765628834750780792858),(576,12987084341976316444704),(577,8855473036626495922215),(583,194620672491619),(584,37783396502000237560561704),(585,194621209395299),(587,1080947480969535511),(588,2040035),(589,16242262243),(596,1974501),(604,846825948315481241548315213846),(605,138554572824705),(606,38689426653311919024750614),(614,7627077366491404415415201427030088),(616,136895842115635),(617,1135039612953878729),(618,132506654736553),(619,1139547610225057986),(622,1080992019110232232),(623,1117020816129196200),(624,9150666052577034363022),(626,8458081755156015649691427482067026),(627,7708172342585058639872490431930394),(628,2596413379568870830008062401961998),(634,8670987648018593210506),(636,8855446060664706367617),(638,1062978719843836079),(641,71335294344911141041684618),(648,277331515939597768003812868140),(649,1053962721878720659),(653,76170591763440750052737057),(654,1139539913509036205),(655,3691192343),(656,873796744336457862),(657,9335147007963584798933),(658,136355549028406),(659,1135039063399170220),(661,74959156763271189135605788),(671,76473708756620688266338331),(673,16174424169),(675,8855446060665041723521),(676,203425893269605),(678,1855606749924368499),(680,1135033564968001638),(682,38689426612764127604891659),(687,16241811602),(688,465523393786755840861655188370248951742470),(692,95667847626896),(693,13724936101522781667380),(695,14942313105852063088706),(696,70372703944730),(697,9335169527061702992077),(699,138555110105300),(703,299615645461891783584133873686),(705,7708226811946787259666526789640240),(716,104580384913433786791354394),(719,9187559535775308972161),(722,1544785255830536218),(725,16645005533),(728,11585609222860608757786),(730,9298276008123595718808),(731,28992077886),(738,14351864145614343323654),(739,14698127502),(741,120410617782426),(742,14942159955973048975366),(743,15089733908562725388294),(744,123617129618052973334986786),(745,7505115550092362133623752429551632),(746,1896072624640409638),(747,3481903),(748,138555109695617),(749,3547451),(750,27717009470),(751,8671005645373866885254),(752,1135043460908548225),(754,3219733),(755,3186967),(756,3514649),(760,127005338452103),(761,9298217483319410811053),(762,3350817),(763,1089973925570625682),(764,3187043),(765,98967590600790),(766,3187015),(767,11745312907),(769,4722888963654916128830),(770,3318099),(771,12550561934),(772,76170369853035321898745888),(775,4722830383870988599310),(776,3547439),(779,80273610948709),(780,8376924879037196996799359030321174),(782,3449143),(785,3547447),(791,1711436585998639196),(792,1035908187906162790),(793,1135030261064409104),(794,28455206974),(795,1080944184179867760),(797,702641815480746012),(798,8634112177563386011744),(799,123314123386407213708361757),(800,1116972981198831736),(801,12618009843415447429145),(802,103371643763920228542201935),(803,5608458770086332391440),(804,3514715),(805,16175136913),(806,93694961032858202682998803),(807,3187027),(809,1053922586415644778),(810,38689869393186286123597850),(812,70372704010266),(813,4442229027421021012352150330933270),(817,8080547702128564650126),(818,103367400792108542871592982),(819,1080987066072694873),(820,96766755143815),(821,132506923630797),(822,846820508149126328786988228630),(823,9187505493132153921730),(824,70730683680984159992774825),(826,1228939),(827,138553498542134),(828,3514721),(830,1053944579802652841),(831,129207784128651),(834,9298276025712023183453),(836,3449191),(837,1053958323832209555),(838,12483674175),(840,9335169526511544565977),(842,3416427),(843,3481963),(844,36574286124867380379582496),(845,138555109154870),(847,4612122917624927993888),(850,113648177664765333024415798),(852,3449203),(855,626465669778049022139936506001),(857,122408203798455938494070850),(860,1135030263882981434),(861,1080992560543703119),(863,222109000089699),(864,12483674158),(866,4722780864068645797914),(867,1026919683100868776),(868,106390084357094681826557981),(869,61661710828964941218824330),(870,4612208495364301094974),(872,16242229475),(873,1843413),(874,132506990731433),(875,1026944423119003801),(878,1843293),(879,1058470170803527855),(882,1067476269405634656),(888,1053968764360220726),(898,810742502202212376),(904,38690090862199910749888537),(915,2332704912893443004169322554933273),(921,704545),(924,1139534415615557660),(931,9150684072475383972018),(932,1053944579265749130),(934,12416393279),(936,837749804301860922),(937,86321730207798),(938,38689574245281106435366974),(940,80273610948686),(941,516150),(942,14315123807345938333762),(943,981864992377716826),(945,1008886590141939808),(947,10336010386),(948,1139543212648308937),(950,108202661326189092844003375),(952,38690090862199362336251929),(954,1139543212648267957),(956,9335137998015014084826),(959,1135006073687965820),(961,37783396492987540009639992),(962,139104396075184),(963,1080992563093913679),(964,1080987065535692879),(965,1558330689396105290),(968,1080987063388069905),(969,2535600817311215543840439949131810),(970,12765561280206010277917),(971,6510002193),(972,132506184589390),(974,16107962512),(975,15705268371),(994,1008908579233275962),(1012,1163291),(1013,15101288653),(1024,73148055443625731647062066),(1035,7261716727097430491967127309467727),(1036,12349464721),(1037,1932092624492707862),(1044,16175169709),(1073,10336018579),(1090,136355548954721),(1091,136355549806712),(1092,196819561537571),(1094,9150621011627119288416),(1095,614090800643112206592943570976),(1096,3449209),(1098,14564253830),(1100,4722911482202137542712),(1101,1080962878159519841),(1102,13872496542762679066649),(1103,1080990364070625377),(1104,103367622207080622914215958),(1105,3481959),(1106,38689869460746876463071270),(1107,4722911475605067776056),(1108,4464634545523806371902),(1109,15839617219),(1110,12618009843414642122777),(1111,11142297321521979711530),(1112,8855419025868775497821),(1113,28723642430),(1115,1035926882221416550),(1116,8965991420966902775942),(1117,1121521666641985730),(1118,98967590600758),(1119,16980386011),(1120,1139543212648317130),(1121,12550611091),(1122,15101141145),(1123,16711950489),(1124,80273610948694),(1125,3481935),(1126,3514703),(1127,2842939),(1128,3416379),(1130,1134987379708313724),(1131,1135009373028253852),(1132,28186771518),(1133,1139536065151385753),(1134,9335079445721964413122),(1136,2542573545314274923653608200986032597666709510),(1137,1080944184179867665),(1139,623968933220035436399846473760),(1140,14765744323),(1141,16980418780),(1142,3449175),(1143,91277847448039477437923375),(1144,221199),(1145,80273610948662),(1146,2176963526167573512214),(1147,4722830383871055749134),(1148,1139547061274083457),(1149,136345952133174),(1150,136354474958902),(1151,3416445),(1152,623994323983093688965452513322),(1153,102816753590396),(1154,120409073827982),(1155,102814740168794),(1156,138554572283982),(1157,2028466290842674116885172300431366),(1158,6457018029968282665073),(1160,6862873421734660751393),(1161,1425471),(1162,14698070163),(1163,3416411),(1164,1085496165540421798),(1165,138555109933185),(1166,1139536065151434946),(1167,136355549806721),(1170,13355924648406880313355),(1171,12765664862997775466522),(1172,8486484121853924925523),(1173,8929260079443331440723),(1174,13208413754460270542886),(1175,1135030815786868892),(1178,6125881982250684735367682497757198),(1180,12618090910408166268950),(1181,1135030266030686301),(1182,16617114724944771795730637837180223498),(1183,136351858401432),(1184,8412526041763293757582),(1186,7584096310),(1187,2616715597422667195450545198678042),(1188,132506721845357),(1189,132503567728809),(1190,11476877451),(1192,136905372328105),(1193,1035947767102824487),(1194,8412728729038447247554),(1197,1135009373095297180),(1198,1116995523469181057),(1199,316947410622438421332469669935),(1200,138554573062273),(1201,623996742093032377855052742828),(1202,4612231017761222754360),(1204,8633918497494601515146),(1207,1507377),(1208,120956816359563),(1209,886401642377635721902182555727),(1210,3416435),(1211,7140032177226632102037444595818528),(1212,91277847263391892178780174),(1213,12618090910408166268998),(1214,16644882547),(1216,1053921484755820559),(1217,1089991518897430667),(1218,1121521666642108610),(1220,12765561280205473407005),(1221,136905372336297),(1224,1053937981860438159),(1225,16175136943),(1226,13651153631026661179442),(1227,1008926723457204320),(1228,1117024664621424808),(1229,11208343687),(1231,8633913992245169733770),(1232,16712081577),(1233,138550948733084),(1234,9150639005139001606187),(1235,120960977617083),(1236,1026919682631098536),(1237,9298276004824792498305),(1238,14161232019),(1239,10335928343),(1242,38689020838445948128845853),(1243,129207784136843),(1244,1080987062314328081),(1245,104581381609640741120475162),(1246,4464621029226359275576),(1247,1139547060200341633),(1248,9335137998015013798062),(1249,1058448728581857422),(1251,9150422813659485626426),(1253,14698029195),(1254,878300894927724689),(1255,125355601141907),(1256,981870485908709403),(1258,11745468558),(1261,8633913992245169840270),(1262,1414193508872806426),(1263,1693423836756484184),(1264,1053944571010342955),(1266,8892019777293851410572),(1267,576519580135342127),(1269,8560329705973257412745),(1270,14698094739),(1271,120409074057386),(1273,14698438810),(1274,1228827),(1275,563012083009683515),(1276,1135043461780512846),(1278,76171477202652687275352091),(1279,1711436585461702748),(1281,16174678189),(1282,1117025214578606280),(1284,113643639274792352479641625),(1286,579423642954255266904088756250),(1288,1482928),(1289,131953543463056),(1290,8855274888140710928435),(1292,1053969871657287846),(1293,10335953035),(1294,1080983767000760399),(1295,136354543018136),(1296,8633760840166997958711),(1299,990912329109119178),(1300,138555110064257),(1301,1135039055814991951),(1303,8486511163792654278743),(1304,4722803382066447106074),(1305,136354475475033),(1306,810742502202146832),(1307,10268844167),(1308,4612231017210124419128),(1309,4722803382616941117472),(1310,986394982230483078),(1312,4612122917624525439038),(1313,79723989368881),(1314,9298172442926768554140),(1315,1121524962492252266),(1316,8670992152169519997106),(1319,16175161517),(1320,8412728726838417309849),(1321,129207784521837),(1323,86322065752118),(1324,131946697375761),(1325,12349415569),(1326,27918336062),(1327,4612122915973915475997),(1328,15827788350986566361114),(1329,16174743727),(1330,4722929496601989447742),(1331,67707889381477186628796509),(1332,837768498281513023),(1333,3514711),(1334,2535581007851665260734022372622370),(1335,106390195037559124419862560),(1336,1843289),(1337,1441849),(1339,1053962719596781674),(1340,4722645736836559159318),(1341,38690090731581227435180057),(1342,83569393999950),(1343,1974441),(1344,221207),(1345,1085496718383251629),(1348,16107962422),(1349,1094504467595583690),(1350,1085496717980950733),(1351,11812544665),(1352,16174743697),(1353,9335169527061367455961),(1354,103375480398456633684475911),(1356,12987070831177367224352),(1357,78621591388206),(1358,1058448728716075162),(1359,96218408689806),(1360,2535600816102142132265419658395682),(1361,8412728729037172129949),(1362,120410617757883),(1363,102816485294234),(1364,11342651537),(1365,1121521666641903773),(1366,120406792102030),(1367,8412526042313250930856),(1368,1035924132972314758),(1369,14764736566),(1370,108202698242195238399959087),(1372,12550643854),(1373,66196437098682903925309578),(1374,1058470171877130378),(1375,127008626122806),(1376,11275575350),(1377,1040428282691272873),(1378,12550733878),(1379,10537345171),(1380,777501306706093033125370069039),(1381,101716369547318),(1382,139104396075183),(1383,13208332681419566997542),(1384,132506923163821),(1385,15975159617400802197518),(1386,1008902533395914848),(1387,8412701705241055789210),(1388,1053965468308422745),(1389,1089973925906169995),(1390,136905372786863),(1393,1080992561818869838),(1395,810742502202245148),(1396,594258372572334214981888966718),(1397,8855274904080005603375),(1398,8634112112688173015079),(1399,129206173646957),(1400,131953878376506),(1401,4722888963653842223154),(1402,4722645732437975711782),(1404,1080962878159519856),(1405,138554573168844),(1406,111829881506892948957519927),(1407,120410684416142),(1408,1135026959375114318),(1409,10201784459),(1410,576519580135317530),(1411,1035951066040360999),(1412,1414162722278776874),(1413,8412728726837745918105),(1414,981886983818379406),(1415,131953878761530),(1416,1080987065670254726),(1418,1080990361252012111),(1419,1080990369439334479),(1420,131956832206950),(1422,1085496717980573866),(1423,100954161410866409458188302),(1424,122407096840672632358789126),(1425,1135039063265132714),(1428,1026919682966675591),(1429,102814606057614),(1430,837748702038319162),(1431,873797845257437327),(1432,1053963273782313164),(1434,11745280135),(1435,11745304711),(1436,119859250413631),(1438,1080966170452377617),(1439,837768498281513018),(1440,123157785739322),(1441,136355548954641),(1442,1008908576414449681),(1443,96217603448967),(1444,8633913997743332073614),(1445,1135026963334570077),(1446,1008891537675518010),(1447,837765748294303802),(1448,1026944423790395545),(1449,131956025860186),(1450,1026919682631073959),(1451,837765747757408319),(1452,8265123232005697019962),(1453,76171182131347190468673708),(1454,16175136941),(1455,1026922431410020487),(1456,136351858360472),(1457,96217066496016),(1458,8671005639326553186472),(1459,1080992560543703057),(1460,14020660535082456154190),(1461,516143),(1464,13087154273),(1465,9298167934925336166493),(1466,1135039059909247105),(1467,132503232192566),(1469,98967925956662),(1470,15101288605),(1471,8412728729036769173657),(1473,84122774093878),(1474,1008908580776566842),(1476,8264843959346414444571),(1477,13208386729564038815782),(1478,130305752514731),(1479,886401642303803698614343491631),(1480,16980402344),(1481,1035907085978312783),(1482,126458870759526),(1483,16175112368),(1484,1135033558256771143),(1485,8892384588107202551974),(1486,126451421331473),(1488,136349106503793),(1491,11745280145),(1493,9298240006267967209642),(1494,9150639029324163661929),(1496,12765583798204147130397),(1497,1116991675178483832),(1500,13355924648408021327914),(1501,9150670529787040497816),(1502,1026923531190263976),(1505,138548129792113),(1506,124806650757288),(1507,1080962877890994288),(1508,1878064270491967514),(1509,1116961434917298230),(1510,1117024658647949328),(1511,98967925211152),(1512,120410617364555),(1513,108211921663782136048042022),(1514,16175136937),(1515,16175128745),(1516,127005338452137),(1517,1058472918575866025),(1518,11437499272096421175318),(1519,1135043460169998426),(1520,38688983890914605919617038),(1521,131956429242426),(1522,1053941280395296874),(1524,98967590600782),(1525,126449072070695),(1527,12482764847),(1528,564568365803622983227350941789),(1529,1008905284121591904),(1530,47153494062834282639663137),(1531,702645114417979425),(1533,1035926881885814886),(1534,1117019159478525991),(1535,13651108582381641228307),(1536,2028471242602572963435951522136070),(1537,139103322177693),(1538,233104854622267),(1539,1932087675817869326),(1540,1080943080641011759),(1541,747786514375157155654841786382),(1542,639039),(1543,1058470171944280203),(1544,11745312913),(1545,76171182131329593450250374),(1546,1914089222441812010),(1547,1085464278830612625),(1548,10537279627),(1549,27717009467),(1550,1135043458022514746),(1551,1711436585662947419),(1552,12766160267753147719706),(1553,129207985717422),(1555,131956429103257),(1556,1117024659453255708),(1558,139104395960496),(1561,1117024661466521658),(1562,1711491561848447083),(1563,8855085735304879267855),(1564,247607957310063223079140941863),(1565,16980385949),(1566,136354542977176),(1567,96768768688143),(1568,139104396075177),(1569,576523978181894170),(1570,96768768688273),(1571,981883686357368922),(1572,1139543212648358057),(1573,601709890642776143012215996550),(1574,9298276029566891032728),(1575,828761299026583649),(1577,1134992874514653262),(1578,16711491729),(1579,9298239962829606887517),(1580,837753100084912186),(1582,747788327320975547755443642406),(1583,702645111263707169),(1584,8855139800492855271457),(1585,1116971880478531599),(1588,131956831207521),(1590,1116994972370542650),(1591,7140032149418681856698464980369440),(1593,95667579125894),(1594,916148777938759212642278965298),(1597,9335065910180782080090),(1598,626465668597358320024316780571),(1599,8486484144393913065499),(1600,1117024658647875663),(1601,1035911485299933273),(1602,9298240006267967332527),(1603,1974445),(1604,1135030259722166361),(1605,8855446057364291846193),(1606,8855473062466562695215),(1607,1035907086716551247),(1608,131957099987050),(1609,15975362285431414972430),(1610,132506252230801),(1611,172634801659954),(1612,9150593965844059193433),(1613,1117024664016519257),(1614,1117015865373171770),(1615,12349464745),(1616,74958787886946954387333207),(1617,102814740168732),(1618,1080966725309087856),(1619,1116995522328051832),(1621,203417369329699),(1622,109412029908202684592807978),(1623,16174719121),(1625,8633733831765856927850),(1626,684613669787197518),(1627,1080990364070625359),(1628,8633783371911648034922),(1630,12483674283),(1631,1035907082286850064),(1632,16711540905),(1633,98967322075214),(1634,44131105699797614385815567),(1635,896306371543924372040243961903),(1636,1121522761589727334),(1637,1121522761589374992),(1638,11745435801),(1639,124806315090073),(1640,1085463728604979342),(1643,15772180650),(1644,129205704024239),(1645,9150593965844059193473),(1648,1117024664419311718),(1649,601709588411321238805166506118),(1651,7158178969948368552070),(1652,1080990361922691111),(1657,4612095886679368613917),(1658,1035924683063902376),(1659,21435890738124688538264389997746659345),(1660,9187505471139035340972),(1670,9335137999114123043026),(1673,117570471080877648846643206),(1675,12765664863547799822362),(1677,886472062269703259057531052105),(1679,1932092074401251350),(1684,61661710828964941218791560),(1686,133055068405939)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576930 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb2c3578457090d 0xd412880c1030e 0x25bc4574021806e 0x18ac0c485d70546) (w 0x2f340b1801d058a 0x33840cf88f50042 0x30cc29f852500ca 0x3041728c2905b2)) (q (w 0x149428f8251006e 0x944620821d006e 0x7601a80370182 0x740dc88db1451) (w 0x2472010c0350596 0x86416c88c51846 0xde01a82cb003a 0x7a032c2d512b9))) (q (q (w 0x18b43248415072e 0x27f4031800313ba 0x1a6c10c82dd1422 0x2f7c36a8065183a) (w 0xd4165802100fe 0x742438425006e 0xdc01086d51356 0x1782031c0211052)) (q (w 0x3065a88065831e 0x3020c4c259151d 0xb2c03280630a2e 0xdc010801d006a) (w 0x30416f8290806f 0x231426f866b16ba 0x62401b80350596 0x74463801d0042)))) (q (q (q (w 0x8615984f8803b 0xde3f285bd0ffd 0x76a031c2551505 0x76a032c2b70566) (w 0x1644031828d17aa 0x18e0bb8035003a 0x8d43198cf70f31 0xfd4233853d0c96)) (q (w 0x7c33585370956 0xdc01a859b07b2 0x18c032857b0aa2 0xde00e81770cee) (w 0x43c23340638b26 0x19dc06f80e90516 0x228c55a87988183 0x1ae413482a10c3e))) (q (q (w 0x7433b819f0b66 0x7c060826b0982 0x76c03185790006 0x15ec2a8803709b2) (w 0x293c00e817700ca 0xadc0104037806a 0x7417189608043 0x151c3ce4063806e)) (q (w 0x844b082f105be 0xde00e803700c6 0xd410c82d91381 0x7401b891b123e) (w 0x246c6208b9080c7 0x7401b891f006a 0x1c9c00f401d80c6 0x311c3828003023e))))) (q (q (q (q (w 0x15e457388bd167e 0x4441fe8021117e 0xb7c17282e302ee 0xbc4151842505b2) (w 0x23e435782748043 0x16b445582e505c6 0x30b4010845708f2 0x336c05c891e806b)) (q (w 0x8c1788021006a 0xb7c17185b3003a 0x1e1448f402185b2 0x2aba01ac021090e) (w 0xb8c01088eb0222 0xb7c2d9801d0046 0x233c4934021806a 0xd0400f811f13ba))) (q (q (w 0x15e40598c470006 0x22f459f84f9117e 0x91c47c8b9115ce 0x740118021049e) (w 0xb7c17282e30b66 0x55463d402185b2 0x2f942bd801f116e 0x23e42bc80030042)) (q (w 0x8c127824709f2 0xb7c17185b3003a 0x176c63e89dc806b 0xc13480350d5a) (w 0xb9457388f90af2 0x8c127824709f2 0xb7c17185b3003a 0xe5c08f8946806b)))) (q (q (q (w 0x7c6238bfb03aa 0x5dc0a1857b017a 0x845f282e515ce 0xc16f82e3155e) (w 0x16cc00e80230af2 0xd42bc800304d2 0xdc01a8110806f 0x18e01a82f0806f)) (q (w 0x74011832f11f1 0x19616f82e30b66 0x8416c867d00c5 0x8c01a803700ca) (w 0x26fa01bc5b3003a 0x8c01a891f03da 0xb6401085b3003a 0x5dc2cf4021806e))) (q (q (w 0xd416f80370042 0xd60bb80608043 0x91c01a81110a49 0x740118021117a) (w 0x8616f82e30b66 0x16cc00e8cc10045 0x8416f82e3167e 0x9ec619403585b2)) (q (w 0x8459f8247006a 0x8c17182df05b2 0x41a010c5b3003a 0x28a4127891b0bb2) (w 0x16cc00e80230042 0xde0a9853c806b 0x8c127824d0001 0x242401085b3003a)))))) (q (q (q (q (q (w 0x16cc00e8023049e 0x44405e40018042 0xd42d9801d0046 0x8411b40018002) (w 0xbc41038cf880c3 0x93c5cb8001006a 0x18e2d9801d0046 0x182032c5790069)) (q (w 0xb4c586406180c6 0x1844b083fb05ba 0x2dd2059c021006a 0x8403182f1040e) (w 0x4d42ff40638002 0x2cc1e587490183 0x91c4d4822500ca 0x12ec1f882410002))) (q (q (w 0xd40308961058e 0x740118063049e 0x26a416980210b66 0x93c1238241058e) (w 0x8c010800100c6 0x2f92000c5b3003a 0x2f1457c8c8502fe 0x91c07182d30efe)) (q (w 0x2f3a00ec0010482 0x863db87a70706 0x213a01ac13713e5 0xc3c61e857b11ee) (w 0x22c03b80f50026 0x56c0ae8b7b04ae 0x8c11a81370ad2 0x213a030c00101c6)))) (q (q (q (w 0x15ec07483d9097a 0x1ec44048489080a 0x24bc00f80f7062a 0x12c47040638002) (w 0x1f7440387571006 0x12f44578325063a 0x24aa025c00111ee 0xf4c025857b0af2)) (q (w 0x18d453585d707aa 0x400f82351166 0xf64010801f01d2 0x24bc0118489080a) (w 0xb4c16a806100c6 0x38c09f80f7003a 0x217c0f540218da6 0x24c0ae404b954e))) (q (q (w 0x1fec168804b1172 0x186003855f0097 0x21e41918245187d 0x21743fc82330b42) (w 0x1aa42a5885f0ef6 0xd14275825f11b2 0x431a8697091a 0x18c16c888080c7)) (q (w 0x18432082711026 0x18e025800310d6 0x21cc03183531071 0x18e03086410196) (w 0x1dc1b8831f104d 0xd0410a8bb30382 0x233403186df09fa 0x1b4443588131166))))) (q (q (q (q (w 0x18432082710096 0x7aa025c0e30002 0xb4442f804b154e 0x2ce402287d88097) (w 0xc6425c404585d2 0xde127803680c3 0x180a031cbad10dd 0x19600083970aba)) (q (w 0x4219850d14c9 0x1dac426890a8167 0x50e49f86a48197 0x2faa0a9ccc50eb1) (w 0x203a0bfccbf0102 0xb7462f41b9986e 0x7ae556866283b7 0xa0f6c5590005))) (q (q (w 0x150424d421d9172 0x9162a98002846f 0x1202128c54104f1 0x42c642558002) (w 0x9c6000858e84d7 0x162a13ac0010b11 0x155c00142798002 0xa4600085a284f7)) (q (w 0x14ca14ec0010b51 0x42d342c78002 0x9ce13980028597 0x28ea17cc5410da1) (w 0x453c43158002 0xc760008a7a8633 0x1772191c5230005 0x444c432f8002)))) (q (q (q (w 0xdd600084cc8673 0x23621d2c0010b6d 0x452e43cf8002 0x101600088b287ef) (w 0x1d5220ac0010c69 0x43b844358002 0x115e5458002889b 0xf2a20ec5410839)) (q (w 0x40db43cb8a82 0x11662a08a92836f 0xa22dc0011835 0x15042fb412d825a) (w 0x11ce2a08ada88cf 0x26d21d4c3a90005 0x445244778002 0x125600086028903))) (q (q (w 0x2f8224dc0010cb1 0x427344b58002 0x12ee00089e68973 0x2bd2153c001054d) (w 0x44ef44c78002 0x133e00088f6899b 0x15c226dc0011461 0x423744df8002)) (q (w 0x139e000895e88df 0x101a278c0011885 0x44bb44078002 0x13e600088a689e7) (w 0x1392286c00115d1 0x15044c144e58002 0x148e2a085728a3f 0x1b12292c0010c1d))))))) (q (q (q (q (q (q (w 0x338c001452f8002 0x14ce2a089f88a63 0xeaa29bc0010ca9 0x460543ab8a82) (w 0x14fe3a380028a7b 0xa1acc00106b1 0x425e43a7874e 0x7a600081e8897b)) (q (w 0x29ba0a5c5410295 0x432d45478002 0xfe62a083f88aa3 0x2bca2a9c00111cd) (w 0x7dc00145578002 0xf462a083d083ef 0x223a2acc54118e9 0x40a6455f8002))) (q (q (w 0x15b60008710829b 0x15c600085411001 0x155209cc1390005 0x458245558002) (w 0x15d60008a0c8ae7 0x1522274c00109d1 0x312c00145498a82 0xd8600083608007)) (q (w 0x10ba2bcc5411a59 0x41ca442f8002 0xe762a0839c872b 0xf3a000c0010b05) (w 0x14442545418c3a 0x1443de457d9056 0x298420245838f56 0xa72028c051086e)))) (q (q (q (w 0x12e416245858a0e 0x2ac225cc11f086e 0x7d6002809103ea 0x30522c3c2690631) (w 0x20e2246c415091a 0x2c22c4c82b07c2 0x9961d285db04ca 0xc520e3c1cd038d)) (q (w 0x42a0e6c7c916b2 0x532021c0430562 0x2e0c3a9458b84d2 0xce22c6cc19146e) (w 0x1ef229fc53f0ab6 0x14da2c7c7bb03c6 0x59452f4591823e 0x165622081e28b27))) (q (q (w 0x93c1c645978e56 0x13ac4f086f10046 0x1ed41a08b8d09de 0x289c20e438d8a0e) (w 0xb6420a8697071a 0x1a440bb84590eb6 0x11e44a287b702ee 0x1cac21687ab084a)) (q (w 0x27b44e588f2871b 0x1c243708a3708b3 0x167e0b284eb82ce 0x1d6c39583d9062a) (w 0x114c20e45a1871a 0x1e82229c311069a 0x16843d5859105b2 0x7c3ad872b071a))))) (q (q (q (q (w 0x1e8436e8590871b 0x1d6c39587ab05b2 0x22fc1c687ad003e 0x19ba1c6c38d0f5a) (w 0x24e43d587b10f4a 0xf643ad840514d6 0x13ac52f45a1803e 0x1eac2d087ad0b26)) (q (w 0x29ac39583d91272 0x7c1c687bd080a 0x96c54444eb8eb6 0x1c240b386e107fa) (w 0xf643d6859314be 0x14da2d0c7bd0e56 0x1fac3d5843713ea 0x13ac06f85a107e2))) (q (q (w 0x1ef439587a50f62 0xfc63ad801f071a 0xfc43dd832f0a99 0x13ae3ad838d0f7a) (w 0x1d6c1c685970f79 0x1eb21c6c3f10f76 0x2c2a1c6c38d09d6 0xf3a1f8c7a50f62)) (q (w 0x163a275c93911da 0x121c212845f1556 0xe343ad87a50f62 0x163e62a8ac08a9b) (w 0x9260d58249066d 0x237439581650f59 0xcde3d287b108c2 0x594230c2e50e55)))) (q (q (q (w 0x15416f88bc8b2f 0x1cac0b186e105c6 0xc342cb87ad08be 0x1e9438483370616) (w 0xbc416f8b7a866f 0x16861718acb0b2f 0x1b840b3809f0f59 0xcdc3d287b10b42)) (q (w 0x1ac5c1409f88c2 0x7b20acc1590146 0x59455943378916 0x1c2404f872b0b47) (w 0x2aca2d0c2e50b42 0x1b84172872b02ce 0x11da04fc09f0b42 0x1e8428387b50592))) (q (q (w 0x1e040fc829d13fe 0x296c12687b7158a 0x110456582f11522 0x59438481670dc2) (w 0x1ef419786c30f5a 0xed20fcc75b013e 0x8543d083690682 0x19240fc807105aa)) (q (w 0x59c370875b080a 0x28dc22c87ab0f5a 0x59438481670dc2 0x1c639584870f5a) (w 0x2b2c10a853b1511 0x94c0fc421585e2 0x11643d5872b042a 0x1c220fcc487146e)))))) (q (q (q (q (q (w 0x7e639581f90b46 0x1c243d68a510909 0x7e4370816302ce 0x1c439587a50f62) (w 0x1eb42cf846480e3 0x7e63958071013e 0x8563d887a516a1 0x42617881090155)) (q (w 0x96c3db80590595 0xcbc3dd86c30212 0x8541b2848907f6 0x3dc0b585f50f4e) (w 0x1ef43ad87a30f5e 0x11e40388425013e 0x287a02cc09703f2 0x164244854d0852))) (q (q (w 0x1ec445d409783f2 0x42604b81f90f4a 0x1c404f86d308d1 0x1520b5c09703f2) (w 0x24fc15d816b088e 0x1e941788a110212 0x25c02c81f900e2 0xb2c0cc87b28213)) (q (w 0x1b0c1de8221053a 0x1e84602832f0bae 0x8d43d1874b0042 0x1ef43db87bb03c6) (w 0x28c03b875b013e 0xcac244820f067a 0x1ec40b589551396 0x1cac03884250f4a)))) (q (q (q (w 0x25c02c870903f2 0x424126878104b6 0x1e943d880971176 0xdb43da402183f2) (w 0x1e9c25e80510f66 0x12241b183d90a9a 0x45409a87ab16a2 0x57400f80df1706)) (q (w 0x1d6c3d287b102be 0x58c384809f0f7a 0x1c40fc80210dc2 0xf041ea40598e56) (w 0x31cc3d380df07a6 0x1ebc00280470122 0xc4c52c40978e96 0x109423a87b508ae))) (q (q (w 0x4543d3836306be 0x192404b8b8302b6 0x1eac00f840514d6 0xd5422483d90a9a) (w 0x1e943d88b510912 0x58c38488c70eb6 0x1c40fc80210dc2 0x2aa010c0590e56)) (q (w 0x2e0c085405996f6 0x1c40a3815880e3 0x1ae01080a300d6 0x25e043808b11e5) (w 0x426035808700e1 0x1ac08480d7012d 0xac402c406b8042 0x1ac0108acb00da))))) (q (q (q (q (w 0x25c52b886280b3 0x1ae02c803b0042 0xec0108a5702b9 0x1c201dc06b00b2) (w 0x2b0454789710396 0xb8456540598042 0x1eb202cc02100b2 0x8402c8b7f0f2e)) (q (w 0xec37087b10f4a 0x2e0c0ad814900b3 0x96452c406b8042 0x56c08082f11582) (w 0x1b84010806b024e 0xee3d380590076 0x54202cca590f4d 0x121c551833d16f6))) (q (q (w 0x1ae01087a50f62 0xce43c986c30539 0xcac05787b7065e 0x1094551845d077e) (w 0x1e943d887a30e96 0x8404f87bd0eb6 0x121c3dd81b307b2 0xbc456082a30222)) (q (w 0x1e4c16340718042 0x130c19783890d42 0x6cc1de87b31152 0x1e8c3a587bb1582) (w 0x842a683d90eb6 0x1edc11a809f0f7a 0x1ac370807116ee 0x843d287b11556)))) (q (q (q (w 0x11f414e406b8912 0x1b0c264879300e3 0x1d2c19784f90672 0x28cc3de875b0f46) (w 0x6cc17882a30f76 0x1b845bd858f1582 0x1c2403587ad02d2 0x27e04f80210076)) (q (w 0xbc404f894b0f6d 0x5a43708b7b1582 0x1c2403587ad0042 0x1534244403b8076) (w 0xec16e802080d7 0x1dc19883708043 0x2334535815f0496 0x12f420280df01ce))) (q (q (w 0x160c195801f063e 0x1d2c3d7845f1546 0xf6438487a50f62 0xef43d984870f56) (w 0xee5be87a70a9a 0xea04fc033133d 0x105201dc48907e2 0x20426740af9146)) (q (w 0x39e477884081af 0x12ca080c3970aad 0x1f140e640af815e 0x2e2441541098fae) (w 0x1d0c08f8838828f 0xba416c87ce8293 0xac415a800e82a3 0x5ae48887c882b3)))))))) (q (q (q (q (q (q (q (w 0x66613481150935 0xb7c5f941b382b6 0x1c540b187368397 0x2b9a0e6cbf70dde) (w 0x1b8a0fcca3502ce 0x7e2107c72d02ce 0x169449c421585c6 0x1a4c1ba4253872e)) (q (w 0x9d419a856f0563 0xf3c1ad84391122 0x15ec3dd8bcb062a 0x843d187af095e) (w 0xb1e2a687ad07b2 0xe343d8812b15ad 0x1e943d883170776 0xf64010869f0f56))) (q (q (w 0x192a164c54d0f5a 0x1edc37082c90676 0x1eb43d3837f0702 0xe4c22242c98a9a) (w 0x1ebc3d98645055e 0xf641bc857b0f46 0x15343d6838d027e 0x1e9400f83f506b6)) (q (w 0xee424a42af8f62 0xabc3d343398726 0xf6401083150592 0xf3c476854d0f5a) (w 0xb261cb8326855f 0x1ef214cc2990a45 0xc542128299058e 0x1eb4010837f0f6e)))) (q (q (q (w 0xac214cc3d90a9a 0x1e8c3d7843d1796 0x163437043278f76 0x15343d687a70702) (w 0x15341578403071a 0xb6c1c642af8eb6 0x9b4090849a8677 0xcb43ae85e701de)) (q (w 0x13ac4bd8427004a 0x961e788ed062a 0xd0415382990f65 0x10743d387b513c2) (w 0x1e8401287ab08a6 0x100407b8b6b0676 0x1e8c3d783d9003e 0xc2c2a687ad0042))) (q (q (w 0x118c3c083550622 0x96157838d0f7a 0x3be157854d07fd 0xa662a689450f59) (w 0x122c54682c70de1 0x1eb434f87ab055e 0x841ec80250a9a 0x1eca153c2990f6e)) (q (w 0x16043da82c70176 0xf3c354868901de 0x1a4c15383f70d2a 0xde41818651087a) (w 0x1ebc34f82990f4e 0x841ec83150872 0xd54012854d0f5a 0xda205dc7a3055e))))) (q (q (q (q (w 0x1bc05d834d0a2e 0x1edc3d383810dc2 0xc543d584250532 0xe3401083d90d3e) (w 0x94157854d0f5a 0x9416b868c804b 0x295c0b04025871a 0x6ec59b8a9b1706)) (q (w 0x15343d6838d0802 0x86415783110616 0x1443294025804a 0x328c483875911aa) (w 0x1be08a8b2b190a 0x1e7205dc57d1201 0xbb42c140ef82ee 0xa9e2ae844c8533))) (q (q (w 0x20ec41c82ad1471 0x155a157c0e909d6 0x13ac2ae8a390526 0x1c4c3928723072e) (w 0x2fc42c842c78e12 0xbb65738c47167e 0x9ba188c0e917b9 0x4cc239426f84d2)) (q (w 0xcf632386ee8677 0x2a403a830b0389 0x2a61188243014e 0x10120e2c6851091) (w 0xe0c57c42439a3e 0xd965f4834d946a 0x93c126801d0f39 0x1bc0ae401d85b2)))) (q (q (q (w 0x1bc30380f480df 0xf0c11881ad02be 0x7401b89c3046e 0x2f5c5de401d85b2) (w 0x2862037c24f172e 0x744476820100c2 0xbc41e780df01ea 0xb3454780e302b6)) (q (w 0x15ec5ed81ab1586 0x23c1b28093003e 0xd92030c2d300de 0x23c1698061048e) (w 0x1b9a00ec01d00de 0x244c01140618706 0x18ba00ec01d00df 0x1adc20f88ff084a))) (q (q (w 0xab41538a09071e 0x6ae17487d70e16 0x2d12100c9ed169d 0x2d3c37180c50506) (w 0x6ac3ec8c1102b6 0x3034360801f0402 0xba45c2428385d2 0xb341ce8b3c859b)) (q (w 0x1f346068c110dc6 0xa0c02282e90f82 0x1b042bd82e90f42 0xd740544283803a) (w 0x23c0468089045e 0x1e0c3ec4089849a 0x10941298b390896 0x3a44e38115090e)))))) (q (q (q (q (q (w 0x1f5c38582ad003e 0x22416682e90f42 0x1d42044c2e90f82 0x29a2046c131026a) (w 0x2340228ccd05be 0x15ec1418089166e 0x2a600e82e90d82 0x345a129c28d11ad)) (q (w 0x23fc1fb4283886e 0x38c534428d93fe 0xb360c7818b0322 0x20221aec44b11d5) (w 0xfec38c80e9097a 0x1ec4166848907b2 0x6442bd8bfb003e 0x217a1b2c18f0316))) (q (q (w 0x62c3bf836503c6 0xda62128191031e 0xd94255830f1409 0x29b43418d1a86db) (w 0x2a840cd850f0ba2 0xdb442b89bd0a12 0x2fec3f38765093a 0x6440c5818f077a)) (q (w 0xa741e786890f62 0x109416585650ace 0xd9442f83f711fe 0x62c0c7877f14e2) (w 0x121c40e83690322 0xb643e6419b859a 0x62c0c885fb0b22 0x10941878739031e)))) (q (q (q (w 0xd74166882f11d6 0x97c0f6418b8336 0x1e5408f838f0936 0xfdc48b82d90f9a) (w 0x109441782cd0316 0x66c475873906ba 0x62e256830f094e 0x12a442b837f1011)) (q (w 0x10520c5c18b107e 0xa8c137418f9196 0x66e64488808323 0x2b4a137c2691329) (w 0x5fe26383a502fe 0xabc01086090f59 0xc5a14cc299058e 0x62c46d42af8316))) (q (q (w 0xb360c58a50858f 0x3a009c18b0025 0x62c004400f8316 0xc3e0c584d68013) (w 0x2ca218bc18b0d8d 0x62c557435d8316 0xda60c58bbc86cb 0x2aaa1b6c18b16a1)) (q (w 0x62c36b43758316 0xe4e0c589a88713 0x25021cec18b12a9 0x62c67c43b98316) (w 0xf060c58b548777 0x2d7a1f8c18b07f1 0x62c03343f58316 0xfe60c589ce80cf))))) (q (q (q (q (w 0xa5203fc18b00fd 0x62c4c242958316 0x10060c588ba87ff 0xbb20acc18b02b1) (w 0x1fa42c5418b8316 0x2c1c10f8077077a 0x7841d284c70c22 0x210c11a824f0046)) (q (w 0xbb63e487ad05d2 0xef4201c2690975 0xba401187ad160e 0x7840a382c4883b) (w 0x3a40f3413f827e 0x2a3c0f58bf283cf 0xa1c42481e70e2a 0x1f9409f801f0852))) (q (q (w 0x4fe3d682e91086 0x4fa0f5c1150ae5 0x10744bc80770806 0xf3c30e80231086) (w 0xba41d285db0c22 0x252c5f9413f8f5a 0x1cdc1708a1105e2 0x19f41b2413f827e)) (q (w 0xb84143ca1105e2 0x19f4372853a8807 0xbc417687c9027e 0x65401c413f85da) (w 0xba41e7861d13b6 0x15d201cc7ad0f92 0x4a409b882b1276 0xbb608a80e305b2)))) (q (q (q (w 0xe420ecad51089 0x107201cc2ed027e 0xdc3c442ed827e 0x574402808f05da) (w 0x91c0e540398072 0x20e5c2e305e2 0x615182f1046a 0x1e72176c037027d)) (q (w 0xa8c17682f1049a 0x3b41ea40398072 0x14bc20b833106d6 0x1924535847d06f2) (w 0xbcc12142ed880a 0xdc217bc7df05ee 0xbd40af8077031e 0x1f6c17b80df05e6))) (q (q (w 0xbce1518a62831f 0x63c17480e30f7d 0xbd62358b30831f 0x7044ea8aa70771) (w 0xfac18a41c183e6 0xdae103839285ef 0x2d4a20ec18716c9 0x1712222c315085a)) (q (w 0x11260c780850106 0x16d2225c74d14c5 0x113612783ff16fa 0x29a415d807316b9) (w 0x93c50882f11296 0x1ce48980e30896 0xb7c225c24714d1 0x15fa229c2e305e2))))))) (q (q (q (q (q (q (w 0x1c2c63682ad01d2 0x29a40a88247151e 0x7c3eb82e30152 0x1cc3e9868d17de) (w 0xb7c17482d90f42 0x10740888a688153 0x112a22bc2d90d1a 0x15ec17c84570a3a)) (q (w 0xb6434682df0152 0x1a34120844a8153 0x4441718a688897 0x542088c2d90896) (w 0xab4074857f0ce2 0x29a4547870b18da 0x112c08887d705c6 0x1cc3e9868d003e))) (q (q (w 0x2a417482d90f42 0x1a3460681fd1422 0xba416c80730fa6 0x1a343a684528153) (w 0x1a3404481aa8223 0x1f3c05480450fb2 0x1cc3e98c6d0afe 0x1c2c07487d7055a)) (q (w 0x22617487a1003e 0x2345ab81ad13b5 0x6ac34682e90262 0x1f5c636857f0f9e) (w 0x1143ec80730fa6 0x7c38580e90152 0xba408182a30f42 0x29a410380bc8357)))) (q (q (q (w 0x6ac15982b70896 0x29a205ec1030d1a 0xacc15b844b083a 0x40c05e80890af6) (w 0x2cdc04640898d1a 0x1a3402280890402 0x22607180a905d2 0x27c0af40a9877a)) (q (w 0x38c3468093000a 0xba43cf8b4e813f 0x27c04680e30d1a 0x27e17480e3008a) (w 0x1f245be841b0b69 0x80414786e30716 0x1f4c606808d1826 0x2a40fa87c100e6))) (q (q (w 0x114346809f0852 0x11617480e30112 0x7c04fcc6d0afd 0x57c38580df055a) (w 0x1e8403987d3166e 0x10a43eb80a90f9e 0x11404982e90112 0x1f5a022c0e30d1a)) (q (w 0xa8c03987d3013e 0x1e84229801f01d2 0x54417481110e16 0x38c3468089077a) (w 0xadc5344073808a 0xb8c22980730566 0x116071868d008a 0x9c2039c7790ee9))))) (q (q (q (q (w 0x12460040898986 0x242c25a84130832 0x63c1cb83e507ba 0x344c3304049808a) (w 0x242c1f783710832 0x1142a0409f831e 0x5d4567876a8153 0x28bc40f40bd82de)) (q (w 0x2be02280ae81c7 0x1142a983810679 0x44602284048207 0x19a0a8c0450749) (w 0x63c49e406780e6 0x6ae0228a4080e7 0x219a0fec045065d 0x11440784bd077a))) (q (q (w 0x208c4f6871f07ce 0x4c40ad80df10f2 0x11418c42018852 0x540bd891484e3) (w 0x21e2159c007001a 0xa5c1eb42e98af6 0xfda14bc0450902 0x230c06e433d808a)) (q (w 0x33414583c7029e 0x290c10f40cd934e 0x1040ae804500ee 0x27bc0ea82190ad2) (w 0x211433385928083 0x1c7c227844710f6 0x10542eb8041008a 0x2be403a80450e7e)))) (q (q (q (w 0x33407882d305ae 0x269c4f785cb040e 0x106098800d002a 0x340208abb0045) (w 0x4c44d680450262 0xdd443c40418566 0xa8c64f83f8819b 0x4c40ad80df0632)) (q (w 0x1043e987b704d2 0x211206ec0450402 0xffc411880f0206 0x91c1208af905be) (w 0xc74151887905e2 0x304406f88230632 0x1c7c098801502b6 0x1f4c3db826913da))) (q (q (w 0x11406e82010082 0x58c60886f88207 0x4c406e873f0206 0x33a206ec9ed0e3e) (w 0x208c150831d05d2 0x1874098815b01be 0x9a44f6871f079e 0x80402087d30f6e)) (q (w 0x10602280dd0046 0xa7c1a183db0289 0x33a458f8ab5097a 0x2334407885510ce) (w 0x187420a88a3080a 0x1140c787b7079e 0x22c4243884481bb 0x218c0928041084a)))))) (q (q (q (q (q (w 0x122c2ad81ec8207 0x8c43d876d0596 0x5160228ba7058e 0xcc42fc81a317a5) (w 0x51437c837d0eba 0xd0c03983bd10ce 0x228c20b8475068e 0x10541c886c30c92)) (q (w 0x1644297832f080a 0x2b400a880f1046 0x3c441a88550ee6 0x1f4c06480c7022a) (w 0x1cfc0208007194a 0x40c3db8863024a 0xa72003c045031e 0xc52063c34115de))) (q (q (w 0xae408740c9808a 0x14da081c3d91936 0xbb4222410f808a 0x20d442a87730206) (w 0x203c422873f022a 0x2fc0788823008a 0x1edc43181250082 0x24e41de4007800e)) (q (w 0x29ac422866701ba 0x1144118497080a 0x40e1de842081bb 0xdd443c88a1047a) (w 0x304403b802301ba 0x49438f801502ba 0x10441a840514d6 0x1140038823092e)))) (q (q (q (w 0x24e408183d48047 0x11441a840514d6 0x3741f380cc81bb 0x125c01186f90f22) (w 0x1c38f80151046 0x8e3db880f0082 0x208c24b8a7101b9 0x1112066c041000e)) (q (w 0x318402288450cce 0x8c39f80cd108a 0x79a003c0070082 0x882011c045033e) (w 0x11410f40cd808a 0x40e022822281bb 0xa6a0a2c045053d 0x114150414f808a))) (q (q (w 0x8060228a388347 0xc7210fc0450d3d 0x1141e74221808a 0x91e02284148447) (w 0x1aca145c0450869 0x63c2e6429b831e 0xa860c785ce853f 0x15ba159c18f0605)) (q (w 0x63c3ae42e9831e 0xc560c785c48607 0x6da18cc18f14d9 0x63c55041b7808a) (w 0xcbe0c78792863b 0x14420d0c18f0341 0x63c21e438b831e 0x78e02281e2874b))))) (q (q (q (q (w 0x131a1e3c18f1871 0x11423643cf808a 0xf960c7863e87bb 0x31721f7c04509b5) (w 0x63c59043f7808a 0x63c0228406880b 0x105602289bc880f 0x297a20cc04509f1)) (q (w 0x114286441b808a 0x10f60228934886b 0x12f202fc04500bd 0x1140f44445808a) (w 0xdee022837a83d3 0x10c2223c0450aa1 0x1142a94431831e 0x113e02285568897))) (q (q (w 0x1862229c0450abd 0x1142b64457808a 0x1176022864c88b3 0x1b32231c0450ae1) (w 0x1142744465808a 0x11b6022852a88d3 0xd860c7804506c1 0x2ca1cac0450729)) (q (w 0x63c1d040b3808a 0x84e0228212831f 0x2da032c04500c9 0x1140c540b7808a) (w 0x5fe022817e8317 0x164a1d0c0450b29 0x1141214481808a 0x125602285868487)))) (q (q (q (w 0x164224bc04509d5 0x114146449d808a 0x1236022848c851b 0x25e2253c0450a7d) (w 0x11413244a9808a 0x426022810884cb 0x79a19cc0450671 0x11417641e7808a)) (q (w 0xbde02282f685db 0x512022c0450201 0x17ca080c1510c46 0x61c02a44ab8a3a) (w 0x61e535811080ab 0x91a256c3150605 0x206a25acb8b1146 0x116413881110a8a))) (q (q (w 0x8b225dc2ad01d2 0xd2449242118422 0xb0402782c28693 0x80e101829c809f) (w 0xb0e37a81690e35 0x12f640982ad0e1d 0x131e1788a111775 0xaec14e81d11291)) (q (w 0x1b6412d82f11422 0x1c7c0fe86c30702 0x1c94389842b06fe 0x131e12784c683a3) (w 0x138226bc0331825 0x68a26dc4bf0af6 0x88c08a861d135e 0x9a40ea819506b2))))))))) (q (q (q (q (q (q (q (q (w 0x8c429a84fa89c3 0xc1426d84bf133e 0x5f427082fd05f6 0x1d4447983bd02f2) (w 0x157417989648463 0x1fec26088c111aa 0x5f417e84fb0a0e 0x136e486863685e7)) (q (w 0x15ec26d82f31735 0x8c41148225097e 0x8960bc82fb02fa 0x8940ffc0f903fd) (w 0xef40bc82fd02fa 0x5e2114c2d9044b 0x1fba01ac225006a 0x23fc272829114a6))) (q (q (w 0x6bc178422585fa 0xa8c06f84bf02be 0x9d413589390982 0x1b7411286b70cae) (w 0x157417d817d07b2 0x23241cb857b0ff6 0x6be46a875f0912 0x1d8c21582250679)) (q (w 0x1fec1cb855d035e 0x1d7c0be857b1192 0x5e401a83bd11aa 0x14e43f940358452) (w 0x82c1e784c10a5a 0x7ec102848d096a 0x67c0bc81d50ca6 0x1bc01a863111e6)))) (q (q (q (w 0x1b0c215829c835f 0x2ae4522420b83fa 0xbfc55283070612 0x82c3b1422585fa) (w 0x1dc552875f044a 0xbfc46088d50a4a 0x5f427d850700de 0xb640f7420b85fa)) (q (w 0xbf4183817d0416 0x18c40ea88f3035e 0x5e417e81ff006a 0x75429241af82fa) (w 0x1bc01a863111e6 0x1dc053815283df 0x7ec102820903de 0xe641eb41ef80de))) (q (q (w 0x2a9414f875f01d6 0xbfc0b68083010a 0x85c053408385fa 0x8d403b81531572) (w 0x1a3c30888af0206 0x20c35f40a7833e 0x138c464831f0eda 0x23cc0f784fb014e)) (q (w 0x6bc0be82fd03fe 0x5e401a863100de 0x23cc535852503aa 0x75401a863100de) (w 0x20e0bc87dd0222 0x242a053c7dd02f1 0x2e9c373416d87b6 0x1fec07d80df0702))))) (q (q (q (q (w 0x29ac04181790852 0xd431880a70222 0x166422241af9192 0x57c0ae80df022a) (w 0x1d7c66c86531192 0x5e404181110c92 0x7be01a8631014e 0x5740ffc11509bd)) (q (w 0x1f940f7875103aa 0x6be0bc8077035e 0x1d4447987e906b1 0x1a5c65687ef03e6) (w 0x29c0ea81af048e 0x1d7c03b80350c62 0x27ca0d7c1790106 0x2a943a881ef83fe))) (q (q (w 0xbf417f81d5035e 0x7540f741af82f2 0xbf417f8aa50ea2 0x301c08841ef82f2) (w 0xd144648205863e 0x6bc05380350c62 0x20c0bc8cd90ca6 0x29201ac1ef0ebe)) (q (w 0x9a4160408381da 0x18ec08f84de814b 0x7bc3af80350ea2 0x75405240a783aa) (w 0x10a42bb81ec835f 0x34c05382e5035e 0x176c18482ff02fa 0xd4479875102a2)))) (q (q (q (w 0x108411e403582f2 0x28543db40a78e3e 0x82600a803483db 0x322105cad100dd) (w 0x96c2da421787d2 0x6ce06f81b2844b 0x1c3a114c81900dd 0x4fc4dc41d183a2)) (q (w 0x9ae15684148463 0x2c01a824d1889 0x2f72148c011002a 0x11b439f42f381be) (w 0x29cc5ee42fb8e8a 0x1f246498150879f 0xad411543db9086 0x2fe05f8013151e))) (q (q (w 0x2af2115c95307ed 0x1c31b42b5806a 0xe542ea822287ef 0xe1c1978070872b) (w 0x23fc35a82ab04ea 0xf8419e81fd0832 0x56c0788cb880e3 0x49c092865284eb)) (q (w 0x32ca092ca3704ea 0x2a4435d4275805e 0x1aea197c80d0557 0xcbc1fc82ef09aa) (w 0x2b64406844510ca 0x1ed439980e908f2 0x572177c1250e3a 0x57a13ac15b04ea)))))) (q (q (q (q (q (w 0x194c04580a30056 0xae1778275024e 0x21cc12f84bb094d 0x3a41518a4704e2) (w 0x1b440682ab0f6a 0x29ac321838f0056 0x49438e8ad90222 0xae3da873308f2)) (q (w 0xb845f2818916cd 0x1bdc0b4871d05ba 0x296c5f2402b8056 0x1b616f82e302b2) (w 0x2794437837f1019 0x21c0ae815f00ae 0x59438e81670dee 0xbb2043c02b0e7a))) (q (q (w 0x3c40ad880d022a 0x1dbc51b80870ca6 0x20cc3da873310a2 0x1bdc0b2871d14ee) (w 0x11fc015873d02ce 0x230c14086528057 0xe2c14e4087946e 0xd2c43a837f0406)) (q (w 0x10b4428804700da 0x20cc04387d1023e 0x3b4410404794ee 0x1dc037890b06c2) (w 0x3c40af8ba7101a 0xeb40238653015a 0x23441da8bb107de 0x44419e86c30c92)))) (q (q (q (w 0x21443b7833303fa 0x1f4408f8a370f6a 0x1cf453b8833010e 0x1cf421680c9024a) (w 0xac53b8833024a 0xb7c1718be4808f 0xe04406406d8312 0x2b62023c0470dee)) (q (w 0x2192043c04708f2 0xdfc222886f15ba 0x3a4410880d010e 0x1ed4023871d1042) (w 0x496098841e8147 0xb643118bdd0fa1 0x190c153865f10ea 0x11c38e80e9055a))) (q (q (w 0x24c4ed41278f6a 0x49432981ad026e 0x304093838f083e 0x28c43983bd1042) (w 0x1a6422b8672824b 0xef4092842504aa 0x21cc15680870056 0x1c7441080e90146)) (q (w 0x2032051c7b5008e 0x3a40518865088a 0x11c38e80871042 0xb9439e40878f6a) (w 0x87c0648875085a 0x21e04388330056 0x11e4043804715b1 0x11142bd8864810f))))) (q (q (q (q (w 0x11e44108ad901d2 0x2034023871d0f6a 0xb9410f88748147 0x28c43983eb0056) (w 0x49639e80470e3a 0x10942ae812d01e9 0x19cc35a8255113a 0x56c172887503fa)) (q (w 0x494419812b079a 0x21cc1f587b50056 0x1cf4023871d0146 0x46c0ef82c4824b) (w 0x234415082d90fa2 0xcf419a83e510ea 0x1dbc20c80c90836 0x21c037802b10a2))) (q (q (w 0x28c43983eb055a 0x1ed407080e5024a 0x9c2043c0470e3a 0xba4358856b04fa) (w 0xfac1568419066a 0x1c740518873010e 0x10ec42887b5008e 0x11640928441087e)) (q (w 0x1c74051887307d6 0xfac06487b5008e 0x11c38e80a310e6 0xbdc43940e18056) (w 0xac023871d0146 0x3f40a089dc81cb 0x188430d85e911a2 0xb643e8412797ba)))) (q (q (q (w 0x3942208875024e 0xfac092808701c2 0x1c740518873055a 0x11e01587b5008e) (w 0x1ba043c31f01c5 0x13440d140a393aa 0x1eca070c19f0eda 0x3963d387ab036e)) (q (w 0x1ba092c1c100dd 0x17f40c74127898e 0x29ac4bd832d0592 0xc0a0a0c1110192) (w 0xde40b4c0b50c9e 0x324476835b0872 0x3a4222418f8446 0x70649d80c8835b))) (q (q (w 0x3a447684970cd9 0x1072072c0e50446 0x111439d42558482 0x9d64a8806e84bf) (w 0x1f6213ec18f0e49 0xa063e38c9d043e 0x12a153c3e1043d 0x12e32081f10276)) (q (w 0xcf44ba81ed0ab1 0x5c40b781028277 0x5c61f084068207 0x204a038c4c300e1) (w 0x1a0a0f6c37f0a8e 0x1ba0f8c4930542 0x133442e422f845e 0x1f2464e8a988543))))))) (q (q (q (q (q (q (w 0xac61d282b08557 0xb263eb85470f91 0x7b62a381ed10f1 0x1f6215fc2bf0345) (w 0x1f5c3e887d3016e 0x1f1c2ae8c1e85df 0x7f436187d70fb2 0x77428584ec85ef)) (q (w 0x1cec1c4871a83bb 0xcbe5388418865b 0x2c5219ac32d1081 0x31c20b434b81f6) (w 0x203425c8730818f 0xf9654c8b52875b 0x8ea1f5c03900dd 0x2884439423b840e))) (q (q (w 0xfe665a881287df 0x152c41d855d1071 0x245c46883ac883b 0x12ec38543ad91fe) (w 0xae0158842885b 0x31a221cc0471085 0x33345fd4441833e 0x11b616e82e108af)) (q (w 0xc0a23fcccd17d1 0x5d40f84303870a 0x33a41bf8bea82eb 0x67c15f852483e3) (w 0x1c60388732857f 0xfe4044448d8fb2 0x203c4058813097a 0x1f1c33287c28113)))) (q (q (q (w 0x61e0c383f98f9e 0x67c38581e70fad 0x33341c98baa896b 0x12f661d8ccf05ba) (w 0x130628a87691409 0x1fc1ff824d0b69 0x1c2c13587d6899b 0x2052135c7cf0fa6)) (q (w 0x2d821d6c803075a 0x121c178845f0392 0x7261ba838904b6 0x2c8a1acc1df06b1) (w 0xb745488257178a 0x39a22fc2a305e2 0x39e3e4813f1916 0x4f2058c2690161))) (q (q (w 0x15741ee44d185ca 0x9a40d981a289ab 0x29fc5c889c08347 0x1f1c15587d88367) (w 0x1bc07384388557 0x7ae0f5815c81cf 0x54430884a900ee 0x136e4f686408953)) (q (w 0xbc450880b906c9 0x31a05cc9c1049e 0x1f3c63f82c503aa 0x37c22342c59062) (w 0x138609884df82b6 0x13963ac89ed14f9 0x23c16f8c550771 0x13a6171897d0f3a))))) (q (q (q (q (w 0x68c27481f100dd 0x7c60a8862317c6 0x37c0ad8b35132d 0x1bc0e582a304e2) (w 0x54431181a3160e 0x72e0f887c904d2 0x2eac0ea80a517c5 0x5442ed82f904aa)) (q (w 0x67c0d140a58396 0x13a6318875103e3 0x68a275c9cb0f39 0x1bc5f184418882) (w 0x2960a88623014a 0x27b4020837f0111 0x842020c1fd0d6a 0x654583806f192e))) (q (q (w 0x176c31182f90346 0x2943e4826902a2 0xb8c05c40a58396 0x72e09a867e8173) (w 0x95412783bb05e1 0xe0451b86e28423 0x32fa1ddc7c318b2 0x2fac0718a370702)) (q (w 0x188c1dd81a3033e 0x305c4ad43bb82a2 0x112c12d8a3705e2 0x38a1ddc3cd0776) (w 0x1dc22384e5040a 0x4c40ad815d01be 0x188c1dd84e913da 0x3e41a0801f02a2)))) (q (q (q (w 0x2e44be821100de 0x25f2071c2f90396 0x68c583806f0422 0x38c3e481510c46) (w 0x26dc33f40a5814a 0x3e60478a9e81c7 0xb7c1728cc10315 0x62e00f82e312fa)) (q (w 0x188c3e389530345 0x3e43ce43bb82a2 0x68c272c1950897 0x13a657881510c46) (w 0x2bc40a886230881 0x1104274806e8883 0x124199809e8883 0xedc07680e901d6))) (q (q (w 0x9fc332831f036e 0x2104402801f072e 0x20f43e487611056 0x29ac32486a90882) (w 0x2940888223119a 0xbc40c882f684ff 0xbe4033824f0422 0x6460a885db0c46)) (q (w 0x21b21dbc19f18fd 0x68c0cf8bfd09aa 0xeec0a886230502 0x3b4075816c8883) (w 0xfe41bc821f0356 0x44453587c30fb2 0x88c35483971956 0x1cec1c08cca8357)))))) (q (q (q (q (q (w 0x68c5d8819f17d6 0xeec1cb84410356 0x188c354806f0a92 0x54411181910c92) (w 0xbe4033801f0222 0x13c454082428323 0x21044028397063e 0x7c0c887c91056)) (q (w 0x111a052c0a504fe 0x37c01780c51942 0x4540ad815d083e 0x7b42128be309e2) (w 0x7c27581110cf2 0x56c59a808c8323 0x2942bd8190811b 0x304c045846e8323))) (q (q (w 0x56c0af81310256 0xb7c6138bf28357 0xb8c00f82210e2a 0x1f24134857b1092) (w 0x1cdc08d823884ff 0x304c00c83cd053e 0x8841cd871513da 0x123c0e58681003e)) (q (w 0x15744ca854b0916 0x88c354827f1096 0x1d84422884904d2 0x12bc27181910f92) (w 0x2e208dc0a50af6 0xac205ccc491722 0xb2464e83790aba 0x1f2c3e187d90fae)))) (q (q (q (w 0x1ad40888679003e 0x325c113419183fa 0x28cc1f084da8397 0x31bc0d28994844f) (w 0x1094270864111aa 0x44433c82270192 0x16d20d2c2230d52 0xf34237825b146e)) (q (w 0x4d41a783d08473 0x8e40d2400d801a 0x4440c8867904d2 0x1ba0d2c01f0a52) (w 0x340d242b18396 0x46c05c857b095e 0x13c14f41a5814a 0x123c3b186810032))) (q (q (w 0x1c541cd854b13da 0x88422785db0d52 0x15743b081510446 0x212400682c984d2) (w 0x2e40d2884b0f92 0x138c2bd811b003e 0x1ca08dc0a5095e 0x2f244bd81230242)) (q (w 0xd6c23d84270282 0x444535833d16a6 0x7b40d1854902de 0x88c33c86230d52) (w 0x7c5f1811102a2 0x2af2090c57b095e 0x33340a0c0e3197a 0xb7c57e8bf30916))))) (q (q (q (q (w 0x88411187150d52 0x9a4090882b1092 0x15ec171801f17c6 0xf841f28a2a8243) (w 0x6960f68b01038a 0xa040d2845b0ce5 0x29408d8121003e 0x7a0e2c0a50af6)) (q (w 0xa06134855d008a 0x212c140857b1091 0x4840e287c91056 0x1072090c11b014a) (w 0x2af20e2c26915fa 0x72c0a0435b81c6 0x65400f81c50916 0x1aa40a0c2690346))) (q (q (w 0x88c17b86230bb6 0x48408d80b902a2 0xa0442441cb814a 0x72c3e4882b1096) (w 0x46c09080b90af6 0x139403740a5814a 0x10e405881a30237 0x2f8c0a885db0c46)) (q (w 0x93c1434121814a 0x1f1a143c06f0397 0x6dc03780df011a 0x7c64e84e701f6) (w 0x10e43e187cf0fae 0x23609f811114d6 0x654127823b04c5 0x23405881a300de)))) (q (q (q (w 0x5442ed86230872 0x98c508836a811b 0x139c00f40fb849e 0x3ec03787c30f9e) (w 0x3ec03780b11342 0x5442ed808d1342 0xb7c59f408d8872 0x14a40c882e317ae)) (q (w 0x2342bd813f095e 0x1bc0ca8918811b 0x176c04680b10346 0x23621c81510c46) (w 0x7a052c121014a 0x6aa090c59d02e2 0x7c020844b09ae 0x1060fa81110cf2))) (q (q (w 0x1040c8c1a5003d 0x44433c80a50242 0x204c40788071016 0x101c1f483028083) (w 0x85c1744121870e 0x17e40908385074a 0x67c25984930d02 0xe1c261804100de)) (q (w 0x202c403880f1026 0x88c34484e3014a 0xd2c1f6879c8083 0x7c090c11114d6) (w 0xebc2aa84ac8357 0x2bc41b980eb01da 0x2f463482a10496 0x29ac1f081ed0696)))))))) (q (q (q (q (q (q (w 0x88c34481fd0d6a 0x85e088867906f2 0x1040d5806f003e 0x46c4964041910e) (w 0x223400f831f156a 0x211442088051092 0x10611186890082 0x115a08dc2df08fd)) (q (w 0x2aa45f941ab85be 0x8ee16f879d05c6 0xf3451b8a1311ad 0xba615c89ed0eb2) (w 0x5d407680e10485 0xc7c3b6855508ba 0x54431184e3033e 0x102070c2230d12))) (q (q (w 0x2941de80a50852 0x6ce56681b28083 0x314c206812d0eb1 0xbde4098547084a) (w 0x89c0c482a104f9 0x10a41de81f501f6 0x9f60fe86b50812 0x32412583af0169)) (q (w 0x38c34082270c0a 0x1bc3b6848b0926 0x138c18f88ad04fa 0x44453584090852) (w 0x18c205ac2230d12 0x109439d840d025a 0x21b443585470d92 0x19e411c82f7016a)))) (q (q (q (w 0x7c21483bd0222 0x2d605280410366 0x5d407180190ec5 0x15543b6845d0916) (w 0x27b407d806f033e 0x1a2411e87150312 0x88c18f8a6b0c46 0x2014424811102a2)) (q (w 0x138c05a87c91082 0x10400f8429077a 0x2c042a34019814a 0x122c1ad40b59026) (w 0x4b60378cbd0eda 0x21b443582a71061 0x2d453f80fb025a 0x88c34481110cf2))) (q (q (w 0x8f40c48714844f 0x2124096831f01f6 0x1a241138841100a 0x64088822314d6) (w 0xef4214801f0366 0x204a00cc0a50082 0x202c403880f02e2 0x48410b806e8083)) (q (w 0x7c2ce8041110e 0x1060528429077a 0x322c377808107b5 0xf4334412180de) (w 0xf63cf89cb0ec6 0xf417281470ae5 0x4841718bf304ae 0x1f2401c880500de))))) (q (q (q (q (w 0x6421c82df0082 0x2054629829c807b 0xf3427587588083 0x1e7c40a8ae30082) (w 0x315c1e686368083 0x7b43ce837f1396 0x1b0c3cf8041003e 0xf408881fd0cf2)) (q (w 0x10605284290032 0x48608886790321 0x7f43618b0116d1 0x21ec25c873e82e3) (w 0x19241bf8af116a6 0x1b0c0a885db0222 0x31545e3419183fa 0x64416e879d06fe))) (q (q (w 0x104090843902e2 0x7aa020c03d0032 0x1e7c4e587630116 0x78437780bb0f92) (w 0xe4402806f0462 0x10e401e80410f92 0x8c03740398032 0x2fa40c484c70e1e)) (q (w 0x7c409880b05be 0xef417181510c46 0x67c254403d82ee 0x2fec05dc06f0083) (w 0x62416f80fb167e 0xc2c502412185c6 0xe3c2128d0d1662 0x48451986450192)))) (q (q (q (w 0x7c0888a6b007a 0xf61de81770872 0x5c63e18beb0951 0x42425483b70ae5) (w 0x48426382e500de 0xef40bb8439007a 0x62416e8c98807b 0x56c06f80f5088e)) (q (w 0xb9a0c8c2e10256 0xbc414481eb8306 0x644237825b1396 0x11a20c8c01f0472) (w 0xb842e38bfb00ee 0x646214819083db 0xf43cf81110cf2 0x29400c8039027e))) (q (q (w 0x89e1d687c2842f 0x32643bf821f188d 0x8c6170818905ba 0x15cc322840f12a5) (w 0xaec0378bd70952 0x2a4406482890806 0x8c42798a3304b6 0x29ac33c82ab016a)) (q (w 0x7c09f84390222 0x162425c8742816b 0x176c361819b07c2 0x7f408480c90c92) (w 0x2d2c00f811102a2 0x4fc01e8439016a 0xe410b8429016b 0x2a2400cc0a50032)))))) (q (q (q (q (q (w 0x1b8465788bc8073 0x32f458e838114fe 0xc9c06440a5805a 0xbe42578abf06f2) (w 0x116c35a80a50932 0x1e9c29487ad0f42 0xc7c10f818e814b 0x10a43d487b311fa)) (q (w 0x6cc3de80a5077a 0x1e9c3d687af0072 0xb9436540a58032 0x1b8412d89cb012e) (w 0x1e7c29182e30702 0x25e0bb87a70f5a 0x1eac1a283b508c1 0x44432480970213))) (q (q (w 0x1e9c3d687a11512 0x25e00c80a50872 0xa8c1c08a910dc1 0x63e3dd88fb0402) (w 0x6841368bff0299 0x7741a484a904ca 0x3ec3d986f100de 0x1aa43d789a10af6)) (q (w 0x63c19e86950446 0x1e8404b87bd0072 0x29421c87a70f5a 0x10fc0b440398032) (w 0x1cac18f85470876 0x1024172801f11fa 0xde453587b30f5e 0x1eec1de81110cf2)))) (q (q (q (w 0x1eb43d38a8902ee 0x1e8408886490212 0x25e21c87a70f5a 0x2a243d6879f0321) (w 0x44433c8039012e 0x23ea084c019014a 0x1cac3708ac118aa 0x1eac10f84b90702)) (q (w 0x19242ed86c30212 0x1e84088815103fa 0x1ef421c87a70f5a 0x640528039012e) (w 0x1fcc5b887e48033 0x7fc21140398032 0x4401a8cd6812f 0x64052c0150016))) (q (q (w 0xbd2046c039011a 0x64a084c3530256 0x268439782e105ba 0x4243f180b50972) (w 0x7f432485db0d86 0xf43ff811102a2 0xe404685050872 0xc1c3e087e5006a)) (q (w 0xc24008801505fa 0x64180800b05fe 0x1c4c15683108073 0x67c066403d9072) (w 0x1b6c39d8081047e 0x7a2046c7310e7e 0x1aa42a7838f17a2 0x12e437640b58446))))) (q (q (q (w 0x33d2084c6ff0db6 0x784037824f1346 0xc7c11e414d83aa 0x63e3e082c682d3) (w 0xad20c8ca710829 0xc040058011002a 0x66e17181aa8327 0xe445f8193058d)) (q (w 0xa8404184448343 0xd1c195848907b2 0x28741028c3d06ae 0x7d413b8077011e) (w 0x6ae00f8089063e 0xd820eec92d014d 0x11740748175010a 0x1f5c39181490aaa))) (q (w 0x2ad43b684a103ba 0xc7c0d5806f033e 0x1ad43448089017a 0x7f41118a6b0c46) (w 0x7c271811102a2 0x357 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,114861530230044503286054969),(1,581890458266250536891381235826),(3,16107331696),(4,98967590600839),(6,129207314243699),(7,98967590600843),(9,98967590600851),(11,107212048482320),(12,123158322954272),(14,1040434329803448366),(15,86),(16,442401),(17,93696215596118192817561625),(18,14563565622),(19,130868802688602808906743815),(21,128657893703713),(22,1433654),(26,94018043199622),(27,16174768303),(28,123157785010208),(29,15100780598),(30,6288161061283568877199136599269431),(31,92919202783367),(32,481941788937347119),(33,495230725806284813912507547782),(34,522480784801194034),(35,15704342625),(36,3858193635121068443402515334027711944998404102),(37,614087780800692631159679533176),(38,8892389116447653453993),(39,172627285393419),(40,4612167953620597448730),(42,7822338328240804036753),(44,16106569745),(47,563016481593196636),(48,107212048310351),(49,9150666053128802877545),(50,4612231017210795745367),(51,1139543212648317146),(52,5608458760187908653071),(53,15100436534),(54,1139543212580610154),(55,1425454),(56,309521583996816496007298957345),(57,2028456387322359838346022978994186),(61,454635022720153215127120197213664087130129),(63,123709756555417),(65,3813563557017258452111071658619229807319375882),(67,69521499453782276891598919),(68,931005871798895140596576010295),(70,747788327763751478406345515036),(75,986403780671529002),(79,17377065107396725235215872413134773559489896203139951542550534),(81,11610996782),(82,1925315),(83,846823530906563873359207784503),(84,311),(87,57181517660198),(88,11585073251074577981487),(89,563013732679770189),(90,66194370739048437453832234),(91,563016481593237611),(92,1139543212648358074),(93,783685165947248695),(94,1612415116274950179),(95,6641602570893766344851),(96,14698274955),(99,940939010611021069652740235290),(100,53332488683552),(101,4665206776114060220146751226658822),(102,1360113478899384334),(103,1058466323049701515),(104,126034796605192810220724249),(105,12483715218),(107,3800385093794521276433),(110,1360113478899417102),(112,5050901857585916344444786055766063),(113,15772434571),(114,8486484121852985401369),(115,6125867125762689632952119970234423),(119,139104932855952),(124,11745411217),(125,132506587619496),(128,30790016876566),(129,166029410197518),(131,132506252230832),(132,63145348291008882482235112238170464272),(134,68010047157495888950247560),(135,517964540790104090),(136,428),(137,123709555024025),(141,1139506924536143950),(144,76473450457199002449174583),(146,1058448727105191982),(147,136355616325678),(150,7261684535819082281977994373881911),(156,9003069574291767058546),(157,72544183289052020098359408),(159,1085496168090648672),(160,4126065307893714597870934112048238854964469815),(161,113648177664765331682238518),(162,1396146674501730326),(163,8265123215508995792923),(164,9150566931048664883227),(165,129205166760051),(166,623994626066803469163107409963),(167,1396146674501828646),(168,432),(169,5387097863744825712655),(170,111829881547431942942285874),(171,86321864515723),(172,101716369547403),(180,103367622153035227825889305),(181,8264979098125117898785),(182,136129065503743931046655107892832507150342),(184,1035930176057884719),(186,4206335084793312657414),(187,16980582641),(188,873792345753075846),(189,873796744135131270),(190,124804368777350),(191,1035907082354024490),(192,873791246241448070),(193,873793445264703622),(194,873797843311214726),(195,69521278245990073358565398),(196,16174620825),(197,76473044601825377476010099),(199,1139534413266362426),(200,1013376444195987512),(201,15772369091),(204,85219869155383),(205,1139537161307234406),(208,9335110949474314674208),(209,1396179110363324454),(210,7140032177227444083076540836536352),(211,10847144907794660253702),(213,2765619114740779258005008554659933114740826167),(214,3800425643785434095641),(215,1414224298956513335),(216,126455112851590),(217,139104396075194),(218,1819518574713471015),(219,4243215057748501389391),(220,1080943082922696719),(221,11745337483),(223,1058448728514551943),(224,76170591758937147069628448),(226,7505115550092362003010017387044919),(227,1053970418393014441),(228,8892384609548887105681),(229,1085496165540421804),(230,1008892088639684641),(232,9298276025714170667032),(233,1049435480402305164),(236,139103322202307),(237,815235101947969569),(241,68727597850716),(242,145657470238023674397888280710453490106374),(243,11437526309087280939033),(245,623980419565082497188717740166),(246,38219747172228725881727582959099633711),(247,986382336437338246),(248,11437499296285878313007),(250,129208052736139),(251,8338914725095779025010),(252,54408008319310177917214753),(253,1053937981860438154),(254,413),(256,563016481593032760),(257,114859537981668596111482906),(258,463918595677175822),(260,107213860454534),(261,132506923147310),(263,6862891436133170233377),(264,1121528814138867887),(265,614090803521236657892699594799),(266,76471199675182339708428321),(270,7158178972145177116786),(271,563003285842886688),(272,544983387359035417),(273,420),(274,76171477306251973191991441),(275,126039814907800413132783694),(276,12349218862),(277,91282754854007654002147375),(279,96768432914478),(281,896306371617738378730550288463),(283,15705333875),(285,1139542662153707616),(286,12618117929805699014681),(289,47834259308566),(290,15235440754),(291,424),(292,127005338443921),(296,98968060182643),(297,1135041808755523740),(298,129208052736173),(303,69518990408356776191950870),(305,132506587619498),(309,614090803521065521106322407479),(311,111830250545370408382062647),(312,30790016974870),(313,102816350888050),(314,136905372278830),(315,981886983818297482),(316,1693419988130267192),(317,14161436786),(319,626470203950983967482082754615),(320,4612231017210325721143),(321,104576695600647841765367834),(323,1085496165540397102),(325,481935743771099215),(326,68727060914268),(327,126455582449809),(328,13087662225),(330,129205167054990),(331,6936868843000473018281953585455155),(332,5111781306087595858896799622946863),(333,14942407690241203429452),(334,208915598770268),(335,1823976541990764550),(336,206724829847640),(343,116561924391106),(344,11585640737063219642414),(345,1805998431794724936),(351,767553956373754371656273543182),(352,172627285393450),(353,8486186900221437157409),(354,517286693199902678962199380812900195942492),(355,139103321997465),(356,2497981572520571062052499664631502599044423735),(357,208915598835804),(358,1013429226861772953),(359,15100256345),(372,5111783786803414754758840825233486),(373,138553498665084),(374,16617317566374689351388726445239181338),(375,76171477301774763856650298),(377,11437661432469533425719),(380,15436898419),(381,9298276037809067155484),(391,139104932864194),(393,1117025214175879373),(394,1751918947952836614),(395,98968060395688),(396,309519165997517732022256468002),(398,309521583996843522005055995938),(401,9335133493865563725938),(404,13423403142),(406,8486515690482025332760),(407,123703179149368),(408,2028466291749516073564784185065478),(410,8486376028315639316504),(411,1098993769745629283),(412,517967839459205205),(413,102816082387059),(414,416),(415,108203325476538537428508710),(422,8855247897882786922575),(424,119860459298954),(425,1053962723422060682),(428,4243016879570935824395),(430,98967926202503),(432,30225322453890246868385806),(434,810744701695393960),(435,91277847339953085911261201),(436,102816149790888),(437,12080996520),(438,123708749922457),(440,1504245711217672206),(442,136904298741917),(445,28723617905),(452,123708078530713),(453,33853944816845430664527916),(454,119307481538614),(457,98967590625448),(458,164715609238867092016240209018022726516770),(462,1013431426891710658),(463,109411771653779054783848495),(464,563016481593106461),(465,12470512453668838203410),(467,1053962719663906930),(468,9003029042994028437618),(469,8634062599486658658419),(474,12765583798203610259485),(476,810744151738220686),(477,69521278245990073559867439),(478,1892466),(480,98967590600871),(481,12550791307),(483,30225322453892447301099559),(484,84672597082246),(485,1058469622188712051),(486,14698127495),(487,11437774022460217679894),(489,1540279456911474710),(490,1540279456911376406),(491,1540278906820018198),(494,68727262158939),(495,126999700627539),(501,128657893621806),(503,9150638986442740015159),(504,76473229073769164979773555),(506,101716369547399),(507,131950657454192),(508,846820508149446098104359534614),(510,16711549081),(511,136904298946754),(512,136904298823874),(513,1053944579198673053),(514,14942272559708702466054),(517,1711491561848512627),(520,549957784193497929607120731413282958934050),(521,1558296054712647754),(523,1558296054712582170),(524,66527433523256),(525,563003285641101341),(528,1080990361923018823),(532,2039922),(534,460559638259936846350322712631),(535,4612167953621134778447),(536,14942313110800872046621),(538,8855139800491848597592),(540,15705309290),(542,747788327911460538984306098190),(546,463919145969901590),(547,66194370657973198062354454),(548,14351922699557398528015),(550,623994625882484668109738598552),(552,13208413754460270772294),(553,9150666008039900545056),(554,139102919409821),(556,544999332492271641),(558,11437373171306787553299),(559,76170997380148886429114425),(561,981848498159337522),(562,563013732344275036),(563,842266599142604915),(564,32342566095827116572925966),(566,1035924132099989606),(567,871585959133831136440144814112),(568,10201710726),(569,842269347921617011),(570,12765628834750780792858),(571,3394610777814538248221),(576,563003285641076761),(577,8855473036626495922215),(582,41874454695026774669101076624894607393),(583,194620672491619),(584,37783396502000237560561704),(586,517946396499173398),(587,517963990832963606),(588,2040035),(589,3959832602),(590,4243165518152532975645),(595,614088989394430290376474165304),(596,58827831894054),(597,1058470169796796589),(602,6288161051612162266237256459542575),(604,940939013525403961419945697309),(605,4464630028179209642009),(606,72544220159998528941432985),(608,9335169526511544615137),(614,623989789957732686319056027793),(615,463901001410535438),(616,9335034388280784339082),(617,1135039612953878729),(622,1080992019110232232),(623,8080367511959618904096),(627,34760565381070958293868591),(632,63225878470682),(634,8670987648018593210506),(638,1062978719843836079),(641,71335294344911141041684618),(649,1053962721878720659),(653,76170591763440750052737057),(655,986391132329042035),(656,873796744336457862),(658,463901001343385614),(659,1135039063399170220),(664,579414578187675272741955616882),(665,1135043453391888462),(670,91282533493061170858680334),(673,16174424169),(675,12987052816778924843040),(676,203424281813093),(682,3800385095994014294027),(688,465523393786755840861655188370248951742470),(692,95667847626896),(693,13724936101522781667380),(697,58827831894042),(699,138555110105300),(700,116010557792371),(706,208923115102300),(715,139100570132534),(725,16645005533),(728,11585609222860608757786),(730,9298276008123595718808),(739,14698127502),(741,120410617782426),(745,7505115550092362133623752429551632),(749,3547451),(751,8671005645373866885254),(754,3219733),(756,3514649),(760,127005338452103),(767,11745312907),(776,3547439),(779,80273610948709),(785,3547447),(792,1035908187906162790),(795,1080944184179867760),(798,8634112177563386011744),(802,103371643763920228542201935),(804,3514715),(809,1053922586415644778),(818,103367400792108542871592982),(826,1228939),(828,3514721),(836,3449191),(837,1053958323832209555),(842,3416427),(843,3481963),(852,3449203),(878,1843293),(882,1067476269405634656),(898,810742502202212376),(921,704545),(924,1139534415615557660),(936,837749804301860922),(940,80273610948686),(945,1008886590141939808),(947,10336010386),(950,108202661326189092844003375),(959,1135006073687965820),(963,1080992563093913679),(965,1558330689396105290),(970,12765561280206010277917),(974,16107962512),(975,15705268371),(1035,7261716727097430491967127309467727),(1036,12349464721),(1090,136355548954721),(1091,136355549806712),(1092,196819561537571),(1096,3449209),(1098,14564253830),(1101,1080962878159519841),(1103,1080990364070625377),(1105,3481959),(1119,16980386011),(1121,12550611091),(1122,15101141145),(1123,16711950489),(1126,3514703),(1130,1134987379708313724),(1137,1080944184179867665),(1140,14765744323),(1142,3449175),(1144,221199),(1145,80273610948662),(1153,102816753590396),(1154,120409073827982),(1155,102814740168794),(1157,2028466290842674116885172300431366),(1163,3416411),(1171,12765664862997775466522),(1172,8486484121853924925523),(1174,13208413754460270542886),(1175,1135030815786868892),(1180,12618090910408166268950),(1181,1135030266030686301),(1190,11476877451),(1193,1035947767102824487),(1197,1135009373095297180),(1201,623996742093032377855052742828),(1204,8633918497494601515146),(1209,886401642377635721902182555727),(1214,16644882547),(1216,1053921484755820559),(1220,12765561280205473407005),(1221,136905372336297),(1224,1053937981860438159),(1225,16175136943),(1226,13651153631026661179442),(1228,1117024664621424808),(1229,11208343687),(1232,16712081577),(1233,138550948733084),(1234,9150639005139001606187),(1235,120960977617083),(1243,129207784136843),(1245,104581381609640741120475162),(1253,14698029195),(1254,878300894927724689),(1256,981870485908709403),(1262,1414193508872806426),(1269,8560329705973257412745),(1270,14698094739),(1271,120409074057386),(1273,14698438810),(1275,563012083009683515),(1281,16174678189),(1288,1482928),(1292,1053969871657287846),(1293,10335953035),(1295,136354543018136),(1305,136354475475033),(1307,10268844167),(1310,986394982230483078),(1316,8670992152169519997106),(1331,67707889381477186628796509),(1333,3514711),(1342,83569393999950),(1343,1974441),(1350,1085496717980950733),(1351,11812544665),(1352,16174743697),(1354,103375480398456633684475911),(1358,1058448728716075162),(1362,120410617757883),(1363,102816485294234),(1364,11342651537),(1370,108202698242195238399959087),(1374,1058470171877130378),(1379,10537345171),(1380,777501306706093033125370069039),(1397,8855274904080005603375),(1398,8634112112688173015079),(1400,131953878376506),(1404,1080962878159519856),(1405,138554573168844),(1406,111829881506892948957519927),(1407,120410684416142),(1409,10201784459),(1411,1035951066040360999),(1412,1414162722278776874),(1414,981886983818379406),(1415,131953878761530),(1416,1080987065670254726),(1419,1080990369439334479),(1420,131956832206950),(1422,1085496717980573866),(1423,100954161410866409458188302),(1425,1135039063265132714),(1430,837748702038319162),(1431,873797845257437327),(1434,11745280135),(1435,11745304711),(1439,837768498281513018),(1440,123157785739322),(1441,136355548954641),(1443,96217603448967),(1444,8633913997743332073614),(1446,1008891537675518010),(1453,76171182131347190468673708),(1456,136351858360472),(1457,96217066496016),(1465,9298167934925336166493),(1469,98967925956662),(1470,15101288605),(1479,886401642303803698614343491631),(1481,1035907085978312783),(1482,126458870759526),(1484,1135033558256771143),(1486,126451421331473),(1488,136349106503793),(1491,11745280145),(1493,9298240006267967209642),(1497,1116991675178483832),(1500,13355924648408021327914),(1505,138548129792113),(1506,124806650757288),(1508,1878064270491967514),(1515,16175128745),(1516,127005338452137),(1518,11437499272096421175318),(1521,131956429242426),(1522,1053941280395296874),(1524,98967590600782),(1525,126449072070695),(1529,1008905284121591904),(1530,47153494062834282639663137),(1531,702645114417979425),(1533,1035926881885814886),(1537,139103322177693),(1538,233104854622267),(1540,1080943080641011759),(1543,1058470171944280203),(1544,11745312913),(1545,76171182131329593450250374),(1548,10537279627),(1552,12766160267753147719706),(1562,1711491561848447083),(1565,16980385949),(1566,136354542977176),(1571,981883686357368922),(1574,9298276029566891032728),(1575,828761299026583649),(1578,16711491729),(1583,702645111263707169),(1585,1116971880478531599),(1590,1116994972370542650),(1599,8486484144393913065499),(1600,1117024658647875663),(1601,1035911485299933273),(1603,1974445),(1606,8855473062466562695215),(1607,1035907086716551247),(1608,131957099987050),(1610,132506252230801),(1612,9150593965844059193433),(1614,1117015865373171770),(1617,102814740168732),(1619,1116995522328051832),(1621,203417369329699),(1627,1080990364070625359),(1630,12483674283),(1631,1035907082286850064),(1632,16711540905),(1633,98967322075214),(1635,896306371543924372040243961903),(1636,1121522761589727334),(1638,11745435801),(1640,1085463728604979342),(1651,7158178969948368552070),(1657,4612095886679368613917),(1675,12765664863547799822362),(1684,61661710828964941218791560)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576930 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15ac20b84310d61 0x79c00d83b30662 0x132407f80fd0c8a 0x17a453586490c46) (w 0x4440a882610832 0x3a411082ad08b2 0x20c463f880b1906 0x1dac426871b10d6)) (q (w 0x6ac3e788670e76 0x7c45f8c3b0342 0x6e01c897d0b3a 0x188c0588aed0345) (w 0x2eca0d0c1510bb6 0x333408d8be512e6 0x63a0cdc19b05c6 0x4ec0cd806f0342))) (q (q (w 0x88c34482df003e 0x11d4432419b917e 0x10944c4873883bb 0x1f743f78487068a) (w 0x7a618287c10fc6 0x109424e828b0e79 0xf6463684851806 0x22440b83970c8a)) (q (w 0x22fc0cd801f0276 0x7f435a811114d6 0x46a09dc2230d12 0x46e1718ccd069a) (w 0x184425489810879 0x32341b3419b82a2 0x67c5f58cbf10ca 0x46c037818f0336)))) (q (q (q (w 0xb1a08dc1510c22 0x46e08d82e3139a 0x1c720c7cc6d04d5 0x1e520ffc873047a) (w 0x1c0438986d900f6 0x1ec37e42178e2e 0x8f41eb885d1072 0xc7c0ff821701d2)) (q (w 0x20c463f81dc80f7 0xf640d6870483bb 0x77403d848900aa 0xabc1958487084a) (w 0x1fec0b487ec80ab 0x2f40c780550e1a 0x46c50f808905c6 0x30ec45f801f00ab))) (q (q (w 0x1a2409d832305be 0x233453586490d6a 0x6c08881fd0446 0x454087401b8072) (w 0x22fc0c9830e80f7 0x1c2c07483f88237 0x9a40aa801e82d3 0x1f043f687e30fde)) (q (w 0x1aa421488bf061e 0xe400d811b0446 0x1f5c5c787c28037 0x304a08dc7d30f9e) (w 0x1bc0608155966e 0x63c08d819393da 0x6b61118689003e 0x55606089ed02a9))))) (q (q (q (q (w 0x29c1c1823d0db1 0x22410bcc81063e 0x7c5be84cd02aa 0x7f435a811114d6) (w 0x5d40ef817e82ab 0x2ad405783251812 0x88c34484c3125a 0x544311819f08ba)) (q (w 0x26c0768026815f 0x15543b684cf02ea 0x203c21081b90df2 0x9e311819f08ba) (w 0x54401380af1741 0x5d2013c2230d12 0x15543b6844501da 0x122404483d90137))) (q (q (w 0x1bc0cf845d00fe 0x188c00f84e302aa 0x1a240fe86b502a2 0x2be4be81ad0446) (w 0x219c5be84cd191d 0x6c01c80af1016 0xf1c1b780dc82ab 0x8d4110823d03ce)) (q (w 0x1bc03f85b50e36 0x2134435880b02aa 0x184431181ad015e 0x2df4088815114d6) (w 0x55601c801b003e 0x23a42bb80d30751 0xc04184801513e6 0x55600d897d02aa)))) (q (q (q (w 0x6e601184c30e3d 0x77e26182ad065d 0xc7c07580ed0091 0x1f1c3e183f9036e) (w 0x126088864914d6 0x174c1c1853308c5 0x1f5a118c0f904d2 0x7c118874f0092)) (q (w 0x12611186a90a92 0x21ac494826f10d9 0x1241fb42318f9e 0x8c46668b370362) (w 0x12611186a9003e 0x8e629383510a01 0x1240c78a1f035e 0x5442ed825503ea))) (q (q (w 0x1bc0f8811a8093 0x188c00f82310092 0x88c354868902a2 0x4c06c80428093) (w 0x304c49780f901e2 0x333459b84bd0362 0x29a021c1f504aa 0x65407c8c810986)) (q (w 0x29e18f84b1096e 0x69c06a85e50c01 0xe4419881bd19e6 0x3f420c831b0642) (w 0x2c24322826701fe 0x88415681e7047a 0x20c44368c8301d2 0x29c38d884d10d6)))))) (q (q (q (q (q (w 0x2f4245850103aa 0x2245ad852706a2 0x7d4021818f143e 0x29ac2f4821904aa) (w 0x5442ed86230222 0x88c34481fd0d6a 0xe400d8155003e 0x2744101839481b3)) (q (w 0x2e6418f8889100e 0x5442ed892d0986 0x88c34481fd0d86 0x1a24096880e81ff) (w 0x4b440941a78446 0xe2421281a701fe 0x124271819f090e 0x88c344806f0236))) (q (q (w 0x109416240ff803e 0x19240d3c4870712 0x1b0c0a885db0222 0x3fc0d8c86d03fa) (w 0xe400d815501b2 0x122c2938502837b 0x6ac3b682e102ae 0x1a2408d84e3004e)) (q (w 0x7c0448a1f0446 0xd820abc1fd0d6a 0x178c18a84490246 0xc6c0658cf301aa) (w 0x159c1e380fd033a 0x79c11e83990722 0x11640748221055a 0x21b4641871b0c8a)))) (q (q (q (w 0x55c426886b1062 0x46c0de8089017a 0x7c06c806f197a 0x188c35a86890092) (w 0x7f411185e914d6 0x55401c811102a2 0x2bec27f40498036 0x5417e8307006a)) (q (w 0x32e180800b0022 0x1c72024c01b0092 0x12a4439886f03be 0x67c0cd40d5833e) (w 0x3f6126806e81b3 0x2df42da821701aa 0x29ac00f818f0112 0x1fc0fe86b50222))) (q (q (w 0x129c1c7864481ab 0x1e7c00f8c8301a6 0x21b438d82ad016e 0x219c435880b10ca) (w 0x444535807f01aa 0x4f402b80a0816f 0xe2412680f1020a 0x2e9c40c8c11011e)) (q (w 0x1424000819080af 0x1b0c3508bc30143 0x6ec39f40d383fa 0x20d443d86370972) (w 0x2e82003c0070fa6 0x15c648800701a6 0x176c0888649166e 0x15e0fe86c302a2))))) (q (q (q (q (w 0x12a40318ab51019 0x15c037811b033e 0x7c05b82230d12 0x1cec236806e80af) (w 0x219443684b9198e 0x1f3c43388311016 0x176c088864900ae 0x1a540fe86c302a2)) (q (w 0x2d8202bc0b7067a 0x85c40c808f1692 0x15c0fe86b50112 0x2ec0888a6b003e) (w 0x444535831f03fe 0x15c00f8089031e 0x792031c1fd0d6a 0x10cc2778a950636))) (q (q (w 0xd14284823d0c8a 0x21b438d8c8313ee 0x2134435883110ca 0x22405e806310ce) (w 0x2dc02b801f031e 0x1ad40888a6b119a 0x1a54111868903fa 0x2843f74057867a)) (q (w 0x1fcc3fd87ed0ffe 0x7f435086c300ae 0x12600d80390092 0x1f0c3718aeb01ad) (w 0x454040836080c7 0x7c2b4806f01d2 0xdd404782768143 0xd8c1af84fe816f)))) (q (q (q (w 0x5a40d78401090e 0x44453588c7003e 0xbe41ff81510bb6 0xae4129859a8177) (w 0x2ec21440d387f6 0x1f42065c0cb0177 0x32c3e987d9051a 0x2e9a06ac487084a)) (q (w 0x10a205bc0b71606 0x35405b806f0342 0x315449784dd01a6 0x2de1ff80cb06ea) (w 0x2c340498383000d 0xdd411387870212 0x231c58780d900de 0x176c0888649016e))) (q (q (w 0xcf40fe86c302a2 0x2fea003c3ff0196 0x1bc16e82e11982 0x21b425c8cc70e76) (w 0x219c418880b10ca 0x19241ff80070f9e 0x1b0c0a885db0222 0x32c19e869503fa)) (q (w 0x18603087dc800f 0x1fbc020806f0522 0x1c3e087f30fda 0xe400d80490196) (w 0x484074870a8037 0x1263e187d1088a 0x2de43980230e39 0x188c024804100da))))))) (q (q (q (q (q (q (w 0xb8c0e5806f02a2 0x30ec36e81dc8197 0x192406587cf1016 0x22fc1ec801f0222) (w 0x6c01c84c10912 0x356127810681a7 0x1c3a06bc235020d 0x188c00f802300d2)) (q (w 0x8d4267815118c6 0x2df422685b500de 0x1c3a034cc9500fe 0x1bc09688130046) (w 0x121c189836c81b3 0x188c344801f01b2 0x35403481510446 0x3341e3822080d3))) (q (q (w 0x16d411a801f02fe 0x1f3c03f8b7d0e36 0x1bd4040886b109a 0x544308880b192a) (w 0x41606a806f00d2 0x41e074811506c1 0x7c0d3871b0ad2 0x19242ed86c3020a)) (q (w 0x4440a881fd0102 0x2134405886d0dea 0x35403780690f9e 0x34c00d8039192a) (w 0xab40a6870a8247 0x57c06f814507de 0x14f44d280770436 0x16d4112823502fe)))) (q (q (q (w 0x1fc2268b7d00de 0x4b60a886230c22 0x1f4423a88f108d1 0xe441c5414d8f8e) (w 0x1e5414e82030686 0x1cf4419811f08ee 0x13140a684a910ea 0x2b240cf801f156a)) (q (w 0x109407d822700de 0x14a424381890712 0x176c0888649067a 0x1a240fe86c302a2) (w 0x2da0aac12d0446 0x188c0cf84b50952 0x71c4c940b782a2 0x7c05b806f01f6))) (q (q (w 0x72c050415582aa 0x3dc0e482e10dea 0x20c425c832d0e76 0x2134405886510da) (w 0x1b0c09681550f9e 0x5440fe86490bb6 0x6c01c81230222 0x14143f740a181a6)) (q (w 0xd4131806f0082 0x5417e87c10fda 0xd6180800b0022 0x345a050c01b0142) (w 0x4441dd81150c92 0x1094463801f0ad2 0xffc64a842900de 0xd4069c0d5090e))))) (q (q (q (q (w 0x6e01c801b0142 0x13c201ac42d0fad 0x31b401a40a1880a 0xf2c00f836d006b) (w 0x1c9436e81e281ef 0xc62091c2690442 0xb2c14e832b0ac6 0xaa41528425073a)) (q (w 0x1c8c0748271090e 0x5bc09188791102 0x1b0c07b82690346 0x7c0a881fd0c46) (w 0xef445f83cb06da 0xe4c0078abc81ef 0xfc416f8113178a 0xd601a801e8227))) (q (q (w 0x52408f82210e01 0xd4134803d1792 0x7c0a8833d0c46 0xb8c08982e5007b) (w 0x24e2089c0f7077a 0x1a0414d82010526 0x1940598045091e 0x1f643eb87c70aba)) (q (w 0x1960888a6b0fa6 0x122c07181af1579 0x7c2a48065038a 0x54411185db0d52) (w 0xef407b84e3095e 0x7cc03740658226 0x3de0d4806e8167 0x252049c09300dd)))) (q (q (q (w 0x8b403740958432 0x48e127806e8227 0x1ba0abc21903f5 0x23c03740918122) (w 0x5a6120806e811f 0x1a2a0c8c21904b9 0x11cc037419b8432 0x6a61ae806e8343)) (q (w 0x1ba0decb3700dd 0x13d403741c79692 0x72e1b2806e8393 0x1ba0eecb6300dd) (w 0xda403741df965e 0x7c610c899083cb 0x1ba0f9c5ff00dd 0x8644b441fb981e))) (q (q (w 0x85e10c853083ff 0x1ba10dcc1100dd 0x2a74037422d8772 0x906255806e846b) (w 0x1ba125cccd00dd 0x13f4037402d805a 0x93e10c8512849b 0x1ba12ecb4700dd)) (q (w 0x33440374265851e 0xe001806e84d7 0x1ba0ddc1bb00dd 0x6fc037426d852a) (w 0x9be10c8568837f 0x1ba138cce700dd 0x7d403742498492 0x9de2f8806e83eb)))))) (q (q (q (q (q (w 0x1ba13ec3c300dd 0x100c03742898676 0xde01b806e851b 0x1ba147c5df00dd) (w 0x2f640374295889a 0xa9659a806e8537 0x1ba025c04b00dd 0xa44037425584aa)) (q (w 0xa9e10c8cbc8523 0xba2073c21901cd 0x98c03742a98432 0x3e607c806e84c7) (w 0x1ba0c5c18b00dd 0x3ec03742118422 0x306060806e81f7 0x1ba021c04300dd))) (q (q (w 0x86407f40a7814e 0xaae660806e81ff 0x362037c0d500dd 0x4410440d58432) (w 0x26406640d98016 0x2a3c10a4099813a 0x67c118409d85be 0x12343e940cd8346)) (q (w 0x8263a787c90fae 0x28f407b82df0395 0x3de10d80f901fa 0x99426841cb8f3a) (w 0x72e0e5879d0436 0x72a0e6c2e50399 0x72e0fa8255014a 0x18c31181a3004d)))) (q (q (q (w 0x1cc2013c19f02a2 0x1ba43ac8167079a 0x27b451b863080c7 0xb9439d42159396) (w 0x8c638d81650433 0xb7c11d8aa91135 0x6e455a423b85c6 0x188c34488850112)) (q (w 0x7f40a882230d6a 0x8ec01341b98426 0x2c6401c87330372 0x304a013c4e30396) (w 0x3e404780a51336 0x28dc58841b984ca 0x26a0e5c9cb13da 0x1a24044845d0346))) (q (q (w 0x88c0c786b50c46 0x28cc0cf81fd02a2 0x1ccc4e581b90396 0x1e7401384e30072) (w 0xb74116409b9632 0x23c114813d0386 0x95410d826501f2 0x1c440a413d83ea)) (q (w 0x1c640788130eae 0x3b404282bf06c1 0x15543b6849f02ea 0x67c22e82230d12) (w 0x2012042c1510c46 0x334042407180e2 0x88c35481510c46 0x5d609e879c819b))))) (q (q (q (q (w 0x138c1048071019a 0xe439980270136 0x7d40dc40279632 0x26e0d9802680e3) (w 0x56c21180c503dd 0x14ec09583cd09ee 0x7d413182f112b6 0x7aa0d9c1230416)) (q (w 0x56c04581310256 0x96c50889cb02be 0x4c406f81008263 0x40612d82f10546) (w 0x1c3a0dcc0851659 0x204c03181e713da 0x1ccc0a886230372 0x2144024063833e))) (q (q (w 0x6e601c87330f92 0x4d407182450845 0x4040dc8063069e 0x2944be81b3033e) (w 0x26c01384e30072 0x2fa464c82ec80c7 0x45405f8617188e 0x56c33a85190dca)) (q (w 0x28dc0b980df0a76 0x3540a781450312 0x54411186230d12 0xbc4508819f0546) (w 0xe4399825b027a 0x49a05fc063004e 0x1ba206ac0fb0496 0x33459640998132)))) (q (q (q (w 0x544308819f0132 0x33440240998e66 0x2fc06a80990f92 0x138c01c873300c6) (w 0x1062031c09b004e 0x96c17882a30a86 0x21ac4058b9307c2 0x1ccc01380631082)) (q (w 0x29407b40278072 0x68c578406385c6 0x67c0a886230852 0x68c070409982ee) (w 0x67c04c87c9100a 0x1ccc01381510c46 0x59438d40998072 0x210466482150e76))) (q (q (w 0xe403180990137 0x18e01380ef004e 0x10a205fc18b0851 0x1f3c6648c7f1792) (w 0x18c05f833d0132 0x9c0bb879d004e 0x5ac2ed81ae80c7 0x12640c981511756)) (q (w 0x8440388429014a 0xe4013806304aa 0x76c6618c5e80e3 0x68c0dc80850552) (w 0x1ccc0a8862317c6 0x67c01c8c551396 0x68c58e8b3e810b 0x96c21484991422)))))))) (q (q (q (q (q (q (q (w 0xa9c271819f010a 0x26c62a81510c46 0xe4013807100c6 0x10a40d18b40810b) (w 0x1c40a88623033e 0x2145ca8085004e 0x9c108817480e3 0x284340408580e2)) (q (w 0x2bf40cf819d091e 0x1ec0ad40998346 0x61c3ec80df0856 0xeec1cb8cab0132) (w 0x88c35481510c46 0x68c0dc407b8852 0x138c3e48841160e 0x1ec04281510c46))) (q (q (w 0x9c0318071010a 0x9e01c873309c6 0x18e07e808f045d 0x48c07d828d1345) (w 0x2fdc0de8bf480e3 0x71c1c9806280f7 0xb8c047822905be 0x9c17182870f3a)) (q (w 0x71c1b58062810b 0x3f404782291422 0x9c04280710f3a 0x2c1c10a823080c7) (w 0x18c21c84a90082 0x1f3a042c039004e 0x21408d8c9d0092 0xe439982230d12)))) (q (q (q (w 0x2c1a024c02700c6 0x5c45f184a90906 0x216013843900c6 0x176c27380b10f9d) (w 0x280c4b1409982a2 0x124042825b05e2 0x2dc1184049804e 0x32340bf40858242)) (q (w 0x2f8c0f080410137 0x18c01c81cd0242 0x28602480270872 0x18c01c80410411) (w 0x227c05bc0270872 0x2840a8861101ce 0x2860248063004e 0x2fe1c080410dc5))) (q (q (w 0x62439d82dd03d9 0x2fc37a82c302ce 0x184407380a102e2 0xe4399804902a2) (w 0x126013843900c6 0x862050c2e5041d 0x254c5838345076a 0x1a2408d84a90082)) (q (w 0x5c419e89170446 0x10e401c873300c6 0x4fa05fc0270092 0xe439980bf010a) (w 0x216013843900c6 0x2de04280b7162d 0x1f1c3ec842b0299 0x2fe19e89170082))))) (q (q (q (q (w 0x65c5dc850b0921 0x12a40f0839f07ba 0x1f3c435886d1062 0x5c405b813f017e) (w 0x18c024833d0d2a 0xe439980270872 0x2643e14049810a 0x5442ed84290162)) (q (w 0x9c21c80630092 0xf02013c0390e66 0x23c07c8a110146 0x1d42024c24901fa) (w 0x83c0de8ac70376 0x1e72031c7c902d6 0x6542ed82690562 0xef40a886230346))) (q (q (w 0xe4013804900c6 0x2f741518c4e8093 0x126c08a815b01be 0x9a40a8862305be) (w 0x2e413f8af105c6 0x2fd2031c027077a 0x2744f68191007e 0x9fc172806317ee)) (q (w 0x3402482e30172 0xfe01c8027077a 0x1d4454883cd041d 0x2bc410089ed0546) (w 0x1f243eb80350fb2 0x9c1de800d193a 0x1252031c03f0072 0x25406f82e108be)))) (q (q (q (w 0x171c09583cd02b6 0x56c0da82f2810b 0x45c0eb829f0a96 0xb04027848b022a) (w 0x176c3118b230936 0x9a411186a902a2 0x68c17d819d02de 0xf3a04cc1510c46)) (q (w 0x276098825b01be 0x3cc0ad811513b9 0x2745fb89ed17ea 0x176c31180a50132) (w 0xa9c006808502a2 0x2124164884a810b 0x12bc3998063010a 0xef400684e30092))) (q (q (w 0x3601f8039004e 0x28201fca370ea1 0xd416f8b3f1552 0xf4a031c0390f92) (w 0xa7c1cd814707c2 0x56c0eb80df0822 0x4540a482c1009e 0x6740cb82e509e2)) (q (w 0x18c13481a302de 0x138c02484af05c6 0x23b40a885db0c46 0xef411186a90a92) (w 0xe4399800d004e 0x24e41498044809f 0x1f643e3855d0402 0x88c4768c9d0fae)))))) (q (q (q (q (q (w 0xa7c08a8358808b 0x18e06f80eb02b6 0xbc416e8259188d 0x2c8c17084950546) (w 0xe8439a4085877a 0x20e4415883b010a 0x1a0403184f1080a 0x5bc0ce848b091e)) (q (w 0x13c02281a3038a 0x54411186230d52 0x12415384af0e66 0xef400684e30072) (w 0x36013857b004e 0x171c1e6805d0ea1 0x272c01f404588aa 0xfe4f68045041e))) (q (q (w 0x45449383450f85 0x1f1c24b80df02b6 0xb7410740458e66 0xbbc5eb8a91167e) (w 0x80415182f1041a 0xd4022803f0fb2 0x2c464e87c90fae 0x54419e85db122e)) (q (w 0x1240068439004e 0x3601383bd0072 0x36006857b004d 0x62013ca330869) (w 0x3600687a50042 0x12ec38e4019917e 0xfe01a83bc8073 0x11600682c7031d)))) (q (q (q (w 0x1c6a024c2c70019 0x6ac37a873b02c6 0x22fc61d813d0092 0x13e006801b12fa) (w 0x17603b80e906c1 0x2c344268c7f0e36 0x1ccc02280490356 0x6c4be88bf1876)) (q (w 0x323a022c04f001a 0xaca024c867042a 0xc64328829d0886 0xec418d84cb0746) (w 0x8f413382610832 0x191411082ad08b2 0x1cec0248c830e36 0x21ac436880b10ce))) (q (q (w 0x6b45be876b109a 0x34204897d015e 0x1b0c022801b0e66 0x1260888a6b03fa) (w 0x1ccc08d8043031d 0x6c2027c00d0036 0x124006804301fe 0x29c65b4043808a)) (q (w 0x95409e8b5b0916 0x3450f811114d6 0x1a240fe86b50112 0x18e00d87330446) (w 0x26c60c82e10471 0xf1c4858cf30e76 0xe641c8831b0642 0x1914110823d03ce))))) (q (q (q (q (w 0x21b44188c830e36 0xa9c066884d10d6 0x287c04480bd00c6 0x1a24024804f0086) (w 0x88c35a8a6b0c46 0x138c0fe811102a2 0x11400d8733001a 0x1c6c083826e8087)) (q (w 0x1b0c32485db034e 0x7f408881510102 0x2134436880b0dea 0x1bc0348c950f9e) (w 0x1ccc02184c1020a 0xd2021c00d0036 0x1fc14a826f0332 0xef403280b9192a))) (q (q (w 0x1f5a022c043001a 0x7f436187d90816 0x341de80650172 0x48c08940498086) (w 0x1140a08048809f 0x88c31185db0d52 0x1941de80b902a2 0x32021c00d0086)) (q (w 0x294021857b0176 0x22fc61d80548087 0x1ad409d82df0646 0x192453588cd03fa) (w 0x10c11186890222 0x11600d8733001a 0x1c6c5868c7f00b9 0x1f3c432812105ca)))) (q (q (q (w 0xf6415080cb050e 0x11417188bf0912 0x3402181fd0d6a 0x7a2022c01b0e66) (w 0x124422c404983b2 0x65c19a850b07ce 0x12a425c839f1772 0x202c418886d03c2)) (q (w 0x1c43e7886b10ca 0x11e402b812d02aa 0x44432481fd0d86 0xcf434a81510bb6) (w 0x6c399800d0086 0xe0c3f9401b808a 0x1041488263002e 0x1f043ee87ef0fda))) (q (q (w 0x10c00d800b01b2 0x341638034802f 0xf200dc017077a 0x286461d8329118a) (w 0x5c14d82771332 0x7a01ac043001a 0xb1c1ec871d0976 0xd405888730912)) (q (w 0x188c0d181af032a 0x3402181510bb6 0x5c1de80190036 0x21cc03680388033) (w 0x7c1ec801b0162 0xb8c14383bd0912 0x10c0a885db0032 0xd200cc017001a))))))) (q (q (q (q (q (q (w 0x2c40ca82e3050e 0x1fbc0ec83bd0346 0x188c00c80d90f82 0x3402181510bb6) (w 0xb3c1004019802e 0x41de801b80be 0x7f435086c30003 0x1f4c00685090fae)) (q (w 0x5c00c87d10fb2 0x225424440358086 0xa6c13b8999097e 0x9e4068831c8073) (w 0xfbc0f1801b075e 0x1fc5be82fb0e3a 0x5bc0fe86b5067a 0x1aa4134899510de))) (q (q (w 0x21cc43a855d0446 0x68c0ca80390162 0x54431185db046e 0x6c14088328037) (w 0xe4058887310ea 0x8dc0d781a3032a 0x640a885db0c46 0xd40068043002e)) (q (w 0x6c1de80168037 0xdc41bb80728037 0x47408c815d00ee 0xd142178051022a) (w 0xe243e3872d003e 0x1d3c08888cd00fe 0xfc00687c30f96 0x1f643e88c950dc6)))) (q (q (q (w 0x10c00c800d0036 0xdf41c54035802e 0x80c20b83910686 0x1bdc08f8795053a) (w 0xe641988750e7a 0x68c0588195009d 0x5442ed8623035e 0xfe6438286807b)) (q (w 0x78404080d701b9 0x7c01c8109007e 0x121c1138c95084a 0x1b0c19e807f0712) (w 0x1844088864903fa 0x6c29481510bb6 0xd40218019001a 0x10c00d84d3187a))) (q (q (w 0x6e00c8017001a 0x1fec3f985090001 0xf41de40018ffe 0x6c3e087ef0002) (w 0x1a8436180170032 0x6006804303fa 0x1a00bc00d061e 0x5c00680010af6)) (q (w 0x1c2bd80d2800f 0x122003c001001a 0x10c00381110c92 0x1843f94017801a) (w 0x331c04b87e28033 0x1ffc00c829103c2 0xbf417f87f3002e 0x1a543f787dd0f82))))) (q (q (q (q (w 0x5e0218007067a 0x15ec3f6804104c5 0x3643e087ef002e 0x60218001000e) (w 0x165a003c38d0911 0x1ad437082c70286 0x1e943d381fd0706 0x5e00680010f6e)) (q (w 0x11441c78285066d 0xc7c3228b7b04a6 0x7c1ec85b50286 0xec3d2848900fe) (w 0xdec5358c051146 0x1b840fe86b50f7a 0x343d0806b0706 0x1eec3db87a7002e))) (q (q (w 0x31a00cc0010f66 0x643d5811f086e 0x1924361802d054e 0x5c3de837b03fa) (w 0xec39587a10f6e 0x3200cc001001a 0x161200dc00100d6 0xd042438501084a)) (q (w 0x1b0c3d38081040a 0xa9c26087bd03fa 0x3254370802d0f52 0x1ecc00687a50032) (w 0x47c2b940198002 0x30d43de402d8f56 0x1ed400687b7002e 0x400c81fd0d86)))) (q (q (q (w 0x22fc0168286802f 0xec39587a105c6 0xb600087b5001a 0x45403f822504dd) (w 0x1c425c85b10f56 0x176c00b802d0f7a 0x4440a886c30c92 0x1e8400c87b503fa)) (q (w 0x3401d872b0f4a 0x6c21440178002 0x1c1de4017802e 0x400b800d0076) (w 0x1e048815e8003 0x1c3c38986650e35 0x5e15e8000801b 0x200cc2d90001))) (q (q (w 0x15e41a9401b85ae 0x455382d10342 0xd61698000805b 0x201cc0b30001) (w 0x4dc000403b843a 0xfe0998000807b 0x2020c1290001 0xb440004043825e)) (q (w 0x12616a8000808b 0x2027c2730001 0x241c00040559186 0x176524800080af) (w 0x202fc19b0001 0x119c0004061920a 0x1960d0800080c7 0x200bc0171699)))))) (q (q (q (q (q (w 0x33c00040698392 0x1b60f2800080d7 0x2037c51f0001 0x328c0004071994e) (w 0x2160ff800080e7 0x2044c2170001 0x269c0004091846a 0x2661208000812f)) (q (w 0x204dc2db0001 0x934000409d9206 0x28e12780008143 0x2053c14b0001) (w 0x4e400040af954a 0xe00180008163 0x2059c26d0001 0x2a9c00040b7837e))) (q (q (w 0x2ee4f780008173 0x205ec2710001 0xa2400040bf84fa 0x7600e8000818f) (w 0x201bc0370001 0x49400040cb851e 0x60258000819b 0x1a2025c9b700d1)) (q (w 0x19617c804b00ca 0x1a6091898b00d9 0x1b625284a308c9 0x7d400180930199) (w 0x28cc12e8000819f 0x2ea000c03d07c2 0x1c13d809303de 0x109406f841f00c2)))) (q (q (q (w 0xe9c00080c9088e 0xf4067801f007a 0x33c1f5400192fa 0x601e800112fa) (w 0x6040c1801b03f1 0x1e7c04981df0ec6 0x30410d815d000f 0x25f401e80cf0002)) (q (w 0x5f404980b28003 0x7d406780430096 0x32600080b392fa 0x692068c0f10179) (w 0x7f4339801f006e 0x3241f580010032 0x86c01b879c8193 0x2de05b80ca806f))) (q (q (w 0x1cc02b80510eb1 0x146021803f022a 0x6f4019826b004d 0x44432489bb00a2) (w 0x57c020893b022a 0x57c05b802b011e 0xfc021807b011e 0x6400080370082)) (q (w 0x7cc3b140018192 0x1c5402a81bd002e 0x44418f8a6b047a 0x44208849100a) (w 0x600f80c90042 0xc5c2d682751755 0x15e404c80a1083e 0x33c04880b905f2))))) (q (q (q (q (w 0xae01e80010072 0xf4016879f0179 0xce00084290056 0x90c223808714f9) (w 0x1841c780df003e 0x14049825d06a6 0xce01e802b0066 0x2d41a9838f052d)) (q (w 0xb431e80c703aa 0xc7c42187ad007a 0x29ac420801f100a 0xac00084290222) (w 0xf8c072402d8066 0x3406880448067 0x31c0ad80df02f6 0xb4019811114d6))) (q (q (w 0xde0008429003e 0x10a4006c0330019 0x24c12e816101be 0x4088803714d6) (w 0x345a01bc02d003e 0x10408a805714ce 0x32030c043007e 0x1ee15280df01e6)) (q (w 0x444324806114d6 0x10a400f802d006e 0xce404f40378002 0x3b407480eb0666) (w 0x90c14588cd0c92 0x6dc42181110c7a 0x20f43d68065072e 0x201418f882b0ec2)))) (q (q (q (w 0xdc21480659082 0x42c0801f005a 0x5740158006805b 0xb401e80c10436) (w 0x6c0b481f8800f 0x341fe80350556 0x1940ad821b01be 0x4445358581003e)) (q (w 0xac03d80608057 0x1940888a6b0c92 0x1c214801f0b02 0x7ea000c001005a) (w 0x44a003c06b048a 0x1c00180310352 0xe01c80cd0172 0x3d2003c8e303b9))) (q (q (w 0xae0ad815d0126 0xc000807f074e 0x2cc001c03d12fa 0x15405e8044805b) (w 0x24bc0498c3d0076 0x6405f815d0036 0x7cc003815c8063 0x2003c055037a)) (q (w 0xc6001897d0062 0x15c3298c210eb1 0xfc08a8001037a 0x6462640378086) (w 0x44432480370073 0x10401680030002 0x24c29040018062 0xe0fa80cd0122))))))))) (q (q (q (q (q (q (w 0x1264001803d0095 0x12400940038002 0xd4155802b005b 0x40348001000e) (w 0x2fa4119877e800f 0x311c5fd8be515f2 0x91c34b84290092 0x6401a82ab01f6)) (q (w 0x1c0008003007a 0x72001c3bd0003 0x600080030092 0x252001c17900c5) (w 0x1e0ae815b005e 0x18c128818d02ad 0x22c0ae401d810a 0x10ac0b684128057))) (q (q (w 0x3b41bc81b7072e 0x1c3c38d87130e4a 0xcc00687030e12 0x36088864914d6) (w 0x1c5442080e90cc9 0x3440287ad1056 0x29ac2bd849900ce 0x29c00140318222)) (q (w 0xe4a68002806f 0x12e00f8a330531 0xeaa030c0c30109 0x18a032c0a300de) (w 0x27ac055405b80b6 0x95c186832903a6 0x174009807508d6 0x30c01a85cb012e)))) (q (q (q (w 0x6c024815b018a 0x221a033c01900aa 0x2bfc5b982eb03c6 0x6c0538067012a) (w 0xdc02a80190096 0x112033c57b0002 0x30c00980af009a 0x1240ad8035018a)) (q (w 0x15ec00c804b00ce 0x136000803700aa 0x4c62a84530425 0x56c062803516e6) (w 0x643ce80010036 0xadc2cd4067803e 0x11ac1df83c509b2 0x31401a80970026))) (q (q (w 0x6c0248a8d02b6 0x2184036883c80d3 0x25f403480311276 0x13400c82f900ce) (w 0x6c0568055003e 0xbc2018c0370092 0x18a026c25b16c2 0x11a431840038006)) (q (w 0x18e3ac88f302a6 0xa2c00d805f16e5 0x10e4402882b072e 0x40518019003e) (w 0x17c2bd800c80bf 0x154051804b0a92 0x88c3548003015a 0x40188019003e))))) (q (q (q (q (w 0x1401580068007 0x11a001c0010006 0x643bf8051157a 0x6040c2818302fa) (w 0x10c01f801702f2 0x22002c003007a 0x1e740c48c87006a 0xcc389400d946e)) (q (w 0x12c2bd810f1056 0x6400f893b001a 0x45401e8041000a 0x1c8a001c0010006) (w 0x78c42487430902 0x31540258a330a36 0x31401a8b730026 0xdc00d800700aa))) (q (q (w 0x6400080a70092 0xc0ad815d005e 0xd462a802c800b 0x1d9c581804b000e) (w 0x72006c15b0032 0x34078801780b6 0x574000800500ca 0x59c376400582b6)) (q (w 0x36399810f0e6a 0x340b28a370e25 0x43c02b882b0e6a 0x45401e80411276) (w 0xc3998019000a 0x160bc80448007 0xbc450f81cf1a51 0x6c053825718aa)))) (q (q (q (w 0xdc02480350026 0xc0ad815d005e 0x182006c00104de 0x400680f51606) (w 0x360ad815d005e 0x3402a8037002d 0x40ad815d005e 0x5f40bc8abc801b)) (q (w 0x14446a4013807e 0x5e021803f0ca6 0x12462a83931579 0xd4006803d007e) (w 0x11c200ec57b05f2 0x3401f8001012a 0xa0c392402d803a 0x94072808d0e26))) (q (q (w 0x1924244801f07b2 0x960a886110222 0xc64d08c870011 0x15ec00e802d004a) (w 0x10401e81150002 0xc01a8019001a 0x12462a8008803b 0x15ec012402d806a)) (q (w 0xb402081150002 0xf400c801d002e 0x5c0188003001a 0x640068035003a) (w 0x4e01e8012803b 0x10401e80390005 0xa00ec01d001a 0x78a012c01d118e)))))) (q (q (q (q (q (w 0x1cc46a8071086e 0x34021803f00ae 0xfd2012c0250032 0xfcc06d810b0092) (w 0x3cc0af8029021a 0x340218041004a 0xe001801d006a 0xc1de400d8852)) (q (w 0x9601583c8803b 0x2ec0ae820703e1 0x2a40114029807a 0xa402787668047) (w 0xa60018001007a 0x9bc2d580b10049 0xc000803d090e 0x8c4244025989a))) (q (q (w 0x7a011c7151082 0x8c0e0803d09be 0x6400f8a33003a 0xae00d8001001a) (w 0x574581802f0111 0xb6001800102b6 0xb6016803d1899 0x3400c801b0049)) (q (w 0x6400d802d004b 0xae015802d801a 0x7c3de83e30835 0x1cac38487ad0032) (w 0xae016801b0056 0x13c062805d03ed 0xbe01e876702b6 0x4109893b004d)))) (q (q (q (w 0xbc00d80190e66 0x3400e80030056 0x3453f804c804f 0x2fdc0114027804e) (w 0x1ccc000800d004e 0x74015801b0042 0x97a012c029004a 0x317c0e880e902ca)) (q (w 0x42148a330046 0x9401087330032 0xac001801b003a 0x286c0444021805a) (w 0xc0008a37002e 0xec00240178042 0x28dc00180131436 0x1bd2002c02100aa))) (q (q (w 0x1be465f86e9067e 0x2c4401f8a1a8047 0x1e740108055146e 0x10e40288088804b) (w 0x2a440028159013a 0x321c0018001146e 0x2fca002c021004a 0x44433c846f006a)) (q (w 0x3400f801b0032 0x940c48c87000a 0x7e45f9400d8042 0x321c002800d006a) (w 0x8400d80250312 0x1403f8020800b 0x2f1455e8016801b 0x2aa4024800f0726))))) (q (q (q (q (w 0x3401080350032 0x7c01186fc802f 0x231c00082230d12 0x740108005002e) (w 0x8fc2678b9c8033 0x6e000801d0032 0xf5402984c50105 0x203c58f8ab50a4a)) (q (w 0x40c00d88670842 0x1a240888a6b119a 0x88c44883d90542 0x8ac24482cd06aa) (w 0x2d0c0a88611001a 0x231c00e801f0032 0x40108005002e 0x1d5c06f85608037))) (q (q (w 0x1f403c815f1016 0x29ac00f80770102 0x22441ec82a10222 0x122416683550446) (w 0x1844006801d0456 0x1400b88c702a2 0x1600c80010042 0x64002801b00b1)) (q (w 0x18c0098652800b 0x321c0078009000e 0x40028189077a 0x5c00f8055006a) (w 0x2c000c0210006 0x1617f80008007 0x2003c0110001 0xbf40004009802a)))) (q (q (q (w 0x3605280008017 0x87c533809b0ffd 0x19e405787e30a8e 0x43f283e10222) (w 0x140048003000e 0xf7c145400f8016 0x15ec3fd800f08fa 0xd1400f82050fda)) (q (w 0x1fbc3ee80af0fc6 0x400287e5001a 0x299c23a400f8016 0x1dc0ae81150082) (w 0x192405787e3001e 0x1f7400687ef0222 0x40048003000e 0xa2a001c00b000a))) (q (q (w 0x1fb41de83970dba 0x1f8c1a287e1040a 0x1f7400687ef015e 0x2c00280010006) (w 0x574212878a800f 0xc0038077090e 0x1f8c1a281110c92 0x343f787dd015e)) (w 0x580050002 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h40 h55 h59 h61 h79 h80 h91 h94 h95 h96 h103 h107 h111 h123 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576930 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4103 u103 103) u107 107),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1076,(R Z2271 u107 107),Z3500⟩,⟨⟨Z310,Z4167,Z310,Z310⟩,(R Z1311 u30 30),Z2458,Z3773⟩,⟨Z594,(R u98 (R u65 Z1695 65) 98),(R (R Z2750 u119 119) u125 125),Z3918⟩,⟨(R u82 Z901 82),(R u40 Z2020 40),Z3071,(R Z4017 u91 91)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4119 u107 107),(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1154 u55 55),(R (R Z2326 u111 111) u125 125),Z3578⟩,⟨(R Z400 u80 80),(R Z1367 u59 59),(R u34 (R u18 Z2557 18) 34),Z3826⟩,⟨Z637,Z1764,Z2794,Z3937⟩,⟨Z936,Z2088,Z3194,(R Z4034 u91 91)⟩⟩,⟨⟨⟨Z186,Z4135,Z186,Z186⟩,(R u96 Z1210 96),Z2345,Z3642⟩,⟨(R u65 Z443 65),(R (R Z1469 u30 30) u61 61),Z2647,Z3868⟩,⟨Z678,Z1852,Z2912,Z3958⟩,⟨(R u82 Z997 82),(R u98 Z2157 98),(R u63 Z3270 63),Z4052⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4151,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1236,Z2374,Z3725⟩,⟨Z515,(R u96 (R u94 Z1540 94) 96),Z2699,(R Z3901 u91 91)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z1937 98),Z2969,Z3999⟩,⟨Z1038,Z2229,Z3372,(R Z4082 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4107 u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1108 82),Z2276,Z3536⟩,⟨Z329,(R u94 (R u82 Z1325 82) 94),(R (R (R (R Z2486 u80 80) u104 104) u111 111) u128 128),Z3787⟩,⟨Z611,(R u98 Z1732 98),Z2755,(R Z3923 u91 91)⟩,⟨(R u82 Z907 82),(R u40 Z2030 40),(R Z3092 u59 59),(R Z4022 u103 103)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4123 u107 107),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1167,Z2331,Z3593⟩,⟨(R (R Z404 u80 80) u104 104),Z1402,(R u98 (R u82 Z2583 82) 98),Z3837⟩,⟨(R u79 Z647 79),(R (R Z1794 u103 103) u107 107),Z2859,Z3943⟩,⟨Z949,(R Z2112 u107 107),(R (R Z3201 u30 30) u61 61),(R (R Z4039 u91 91) u107 107)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4139,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1214,Z2357,Z3684⟩,⟨(R u65 Z450 65),(R u94 Z1478 94),Z2664,Z3879⟩,⟨(R u94 Z703 94),Z1868,(R (R Z2933 u59 59) u61 61),Z3982⟩,⟨(R u82 Z1007 82),(R u98 Z2163 98),Z3323,Z4056⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4155,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1248,Z2380,Z3738⟩,⟨Z522,(R u63 Z1566 63),Z2719,(R Z3906 u103 103)⟩,⟨Z795,(R Z1955 u104 104),Z2989,Z4004⟩,⟨Z1051,Z2235,Z3437,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4111 u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z1115 82),Z2289,Z3543⟩,⟨(R u79 Z340 79),Z1343,Z2512,Z3794⟩,⟨(R Z616 u80 80),(R u98 Z1739 98),Z2776,(R Z3929 u107 107)⟩,⟨(R u82 Z914 82),Z2065,(R u123 Z3099 123),Z4026⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4127,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1180 u95 95) u119 119),Z2336,Z3613⟩,⟨(R u1 Z417 1),(R u96 Z1432 96),(R (R Z2615 u55 55) u59 59),Z3848⟩,⟨(R u79 Z657 79),(R u34 Z1803 34),Z2877,(R Z3949 u103 103)⟩,⟨(R Z967 u91 91),(R u34 Z2125 34),(R u63 Z3235 63),(R Z4043 u91 91)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4143,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1218,Z2362,Z3703⟩,⟨Z471,(R (R Z1499 u95 95) u125 125),Z2678,Z3883⟩,⟨(R u94 Z717 94),(R Z1900 u103 103),(R u123 Z2941 123),Z3986⟩,⟨(R u82 Z1011 82),(R Z2191 u59 59),Z3328,Z4060⟩⟩,⟨⟨⟨Z289,Z4159,Z289,Z289⟩,Z1267,(R u63 Z2390 63),Z3756⟩,⟨(R u79 Z539 79),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R (R Z2726 u55 55) u61 61),Z3910⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1984 u55 55),Z3004,Z4008⟩,⟨Z1063,Z2261,Z3458,Z4095⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4115 u107 107),Z88,Z88⟩,Z1129,(R Z2302 u61 61),Z3572⟩,⟨(R u40 Z362 40),Z1358,Z2538,Z3813⟩,⟨Z625,Z1746,Z2783,Z3933⟩,⟨Z924,Z2077,Z3117,Z4030⟩⟩,⟨⟨⟨Z159,Z4131,Z159,Z159⟩,Z1186,Z2341,Z3635⟩,⟨(R u1 Z424 1),(R u96 Z1439 96),(R u123 Z2622 123),Z3860⟩,⟨Z663,(R u98 Z1827 98),(R (R Z2907 u119 119) u128 128),Z3954⟩,⟨(R u18 Z983 18),(R u34 Z2134 34),(R u63 Z3265 63),(R Z4047 u91 91)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4147,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u96 Z1226 96),Z2368,Z3719⟩,⟨Z488,(R u96 (R u94 Z1530 94) 96),Z2691,Z3895⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R u34 Z1911 34),(R Z2963 u125 125),(R Z3994 u103 103)⟩,⟨Z1026,Z2223,Z3337,Z4064⟩⟩,⟨⟨⟨Z303,Z4163,Z303,Z303⟩,(R Z1285 u91 91),Z2435,Z3762⟩,⟨Z571,(R u34 (R u1 Z1669 1) 34),Z2745,Z3914⟩,⟨(R u82 (R u65 Z862 65) 82),(R u40 Z2016 40),(R u127 (R u123 Z3045 123) 127),Z4012⟩,⟨Z1070,Z2267,Z3491,Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4104 u103 103),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1083 18),(R Z2272 u107 107),Z3506⟩,⟨Z316,(R u82 Z1316 82),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3774⟩,⟨Z595,(R u34 (R Z1729 u2 2) 34),(R Z2751 u125 125),Z3920⟩,⟨(R u82 Z902 82),(R u40 Z2021 40),Z3086,Z4018⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4120 u107 107),(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1155 u55 55),(R (R Z2328 u111 111) u125 125),Z3579⟩,⟨(R (R Z401 u80 80) u104 104),Z1394,(R u34 (R u18 Z2560 18) 34),Z3830⟩,⟨Z638,Z1765,Z2802,Z3938⟩,⟨Z937,Z2089,(R Z3198 u61 61),(R Z4036 u91 91)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4136,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1211,Z2349,Z3661⟩,⟨(R u65 Z446 65),(R (R Z1470 u30 30) u61 61),Z2652,Z3873⟩,⟨(R Z694 u30 30),Z1854,Z2920,Z3959⟩,⟨(R u82 Z998 82),(R u98 Z2158 98),(R u63 Z3272 63),(R Z4053 u103 103)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4152,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1239,Z2375,Z3733⟩,⟨Z516,(R u96 (R u94 Z1541 94) 96),Z2700,Z3902⟩,⟨Z788,(R u98 Z1948 98),Z2971,Z4000⟩,⟨Z1039,Z2230,Z3412,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4108 u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1109 82),Z2277,Z3538⟩,⟨(R u79 Z331 79),(R u94 (R u82 Z1331 82) 94),Z2488,Z3789⟩,⟨(R Z612 u80 80),(R u98 Z1735 98),Z2762,Z3924⟩,⟨(R u82 Z909 82),(R u40 Z2031 40),(R Z3093 u59 59),(R Z4023 u107 107)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4124,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1176 u95 95),Z2332,Z3594⟩,⟨(R (R Z405 u80 80) u104 104),Z1403,(R u98 (R u82 Z2586 82) 98),Z3840⟩,⟨(R u79 Z648 79),Z1799,(R u40 Z2871 40),(R Z3944 u91 91)⟩,⟨Z950,(R Z2114 u107 107),(R u94 Z3222 94),(R Z4040 u91 91)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4140,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1215,Z2358,Z3686⟩,⟨(R u65 Z452 65),(R u94 Z1479 94),Z2665,Z3880⟩,⟨Z704,Z1875,(R (R Z2934 u59 59) u61 61),(R Z3983 u91 91)⟩,⟨(R u82 Z1008 82),Z2166,Z3324,Z4057⟩⟩,⟨⟨⟨Z275,Z4156,Z275,Z275⟩,Z1251,Z2381,Z3739⟩,⟨Z528,(R u63 Z1568 63),(R (R Z2721 u55 55) u61 61),(R Z3907 u107 107)⟩,⟨(R (R Z802 u15 15) u32 32),(R u40 Z1959 40),Z2990,Z4005⟩,⟨Z1052,Z2242,Z3439,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4112 u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u94 (R u82 Z1119 82) 94),(R Z2297 u61 61),Z3559⟩,⟨(R u79 Z343 79),Z1344,Z2513,Z3799⟩,⟨(R Z617 u80 80),(R u98 Z1740 98),Z2779,Z3930⟩,⟨(R u82 (R Z916 u66 66) 82),Z2067,(R u123 Z3105 123),Z4027⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4128,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1181 u95 95) u119 119),Z2337,Z3620⟩,⟨(R u1 Z420 1),(R u96 Z1433 96),(R (R Z2616 u55 55) u59 59),Z3854⟩,⟨(R u79 Z658 79),(R u40 (R u34 Z1810 34) 40),(R Z2881 u55 55),(R Z3950 u107 107)⟩,⟨Z970,(R u34 Z2126 34),(R u63 Z3236 63),(R Z4044 u91 91)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4144,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u96 Z1222 96),Z2363,Z3704⟩,⟨Z472,(R u96 (R u94 Z1527 94) 96),Z2679,Z3884⟩,⟨(R Z719 u80 80),(R Z1901 u103 103),(R u123 Z2952 123),Z3990⟩,⟨(R u82 Z1012 82),(R Z2193 u59 59),Z3331,Z4061⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4160,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1280,(R u63 Z2394 63),Z3758⟩,⟨(R u79 Z543 79),(R u34 (R u1 Z1663 1) 34),Z2732,Z3911⟩,⟨(R u18 (R u1 Z838 1) 18),(R u40 Z2013 40),Z3015,Z4009⟩,⟨Z1064,Z2262,Z3473,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4116 u107 107),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1141,Z2309,Z3574⟩,⟨(R u40 Z372 40),(R Z1363 u59 59),Z2539,Z3816⟩,⟨Z626,Z1751,Z2787,Z3934⟩,⟨Z926,Z2080,(R Z3123 u128 128),Z4031⟩⟩,⟨⟨⟨Z172,Z4132,Z172,Z172⟩,Z1188,Z2342,Z3637⟩,⟨(R u1 Z426 1),(R Z1444 u91 91),(R u123 Z2629 123),Z3861⟩,⟨Z664,(R u98 Z1839 98),(R (R (R Z2909 u104 104) u119 119) u128 128),Z3955⟩,⟨(R u18 Z985 18),(R u98 Z2145 98),(R u63 Z3266 63),(R Z4048 u91 91)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4148,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u96 Z1228 96),Z2369,Z3721⟩,⟨(R Z510 u66 66),(R u94 Z1536 94),Z2692,Z3896⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u40 (R u34 Z1916 34) 40),Z2965,(R Z3995 u107 107)⟩,⟨Z1027,Z2224,Z3339,(R Z4079 u103 103)⟩⟩,⟨⟨⟨Z304,Z4164,Z304,Z304⟩,Z1288,(R u40 Z2446 40),Z3763⟩,⟨Z574,(R u98 (R u65 Z1689 65) 98),(R (R Z2747 u119 119) u125 125),Z3915⟩,⟨(R u82 (R u65 Z864 65) 82),(R u40 Z2017 40),(R u127 (R u123 Z3049 123) 127),Z4013⟩,⟨Z1072,Z2268,Z3493,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4105 u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1103 82),(R Z2273 u107 107),Z3515⟩,⟨Z319,(R u94 (R u82 Z1319 82) 94),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3784⟩,⟨Z599,(R u98 Z1730 98),(R (R Z2752 u119 119) u125 125),Z3921⟩,⟨(R u82 Z903 82),(R u40 Z2025 40),Z3088,Z4020⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4121 u107 107),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1158,Z2329,Z3589⟩,⟨(R Z402 u104 104),Z1397,(R u34 (R u18 Z2561 18) 34),Z3833⟩,⟨(R u79 Z645 79),Z1766,Z2804,Z3939⟩,⟨Z938,Z2096,(R (R Z3199 u30 30) u61 61),(R Z4037 u91 91)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4137,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1212,Z2354,Z3670⟩,⟨(R u65 Z447 65),(R (R Z1471 u30 30) u61 61),Z2655,Z3874⟩,⟨(R Z695 u30 30),Z1866,Z2922,Z3960⟩,⟨(R u82 Z999 82),(R u98 Z2160 98),Z3317,(R Z4054 u107 107)⟩⟩,⟨⟨⟨Z249,Z4153,Z249,Z249⟩,Z1242,Z2378,Z3735⟩,⟨Z520,(R u96 (R u94 Z1542 94) 96),Z2706,Z3904⟩,⟨Z790,(R u98 Z1949 98),Z2977,Z4002⟩,⟨Z1043,Z2231,Z3413,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4109 u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u94 (R u82 Z1113 82) 94),Z2281,Z3539⟩,⟨Z332,(R u94 (R u82 Z1332 82) 94),Z2499,Z3791⟩,⟨(R Z613 u80 80),(R u98 Z1736 98),Z2767,Z3927⟩,⟨(R u82 Z910 82),(R u40 Z2037 40),(R Z3094 u59 59),Z4024⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4125,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1177 u95 95) u119 119),Z2333,Z3595⟩,⟨Z406,Z1404,(R u98 (R u82 Z2587 82) 98),Z3841⟩,⟨Z651,(R u40 (R u34 Z1800 34) 40),Z2872,Z3945⟩,⟨Z962,(R u34 Z2119 34),(R u94 Z3223 94),(R Z4041 u91 91)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4141,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u96 Z1216 96),Z2359,Z3691⟩,⟨Z455,(R u94 Z1481 94),Z2670,Z3881⟩,⟨(R u94 Z705 94),Z1886,(R (R Z2935 u59 59) u61 61),(R Z3984 u91 91)⟩,⟨(R u82 Z1009 82),Z2179,Z3325,Z4058⟩⟩,⟨⟨⟨Z287,Z4157,Z287,Z287⟩,Z1254,(R u63 Z2385 63),Z3741⟩,⟨Z532,(R u63 Z1571 63),(R (R Z2722 u55 55) u61 61),Z3908⟩,⟨Z830,(R u40 Z1962 40),Z2997,Z4006⟩,⟨Z1053,Z2243,Z3451,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4113 u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u94 (R u82 Z1120 82) 94),(R Z2299 u61 61),Z3560⟩,⟨(R Z349 u103 103),Z1347,Z2525,Z3803⟩,⟨Z618,(R u98 Z1742 98),Z2781,Z3931⟩,⟨Z917,Z2070,(R u123 Z3107 123),Z4028⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4129,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1182,Z2338,Z3632⟩,⟨(R u1 Z421 1),(R u96 Z1437 96),(R (R Z2619 u55 55) u59 59),Z3858⟩,⟨(R u79 Z659 79),(R u40 (R u34 Z1811 34) 40),Z2898,Z3951⟩,⟨(R u18 Z972 18),(R u34 Z2128 34),(R u63 Z3246 63),(R Z4045 u91 91)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4145,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u96 Z1223 96),Z2365,Z3716⟩,⟨(R Z484 u2 2),(R u96 (R u94 Z1528 94) 96),Z2680,Z3885⟩,⟨(R u79 Z761 79),Z1905,(R u123 Z2953 123),Z3992⟩,⟨Z1023,(R Z2195 u59 59),Z3333,Z4062⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4161,(R Z298 u66 66),(R Z298 u66 66)⟩,(R Z1282 u91 91),(R u63 Z2396 63),Z3759⟩,⟨(R (R Z562 u91 91) u107 107),(R u34 (R u1 Z1666 1) 34),Z2733,Z3912⟩,⟨(R u18 (R u1 Z840 1) 18),(R u40 Z2014 40),Z3016,Z4010⟩,⟨Z1065,Z2265,Z3475,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z4117 u107 107),(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1151 u55 55),(R (R Z2323 u111 111) u125 125),Z3575⟩,⟨(R u40 Z373 40),(R Z1364 u59 59),Z2541,Z3817⟩,⟨Z627,Z1754,Z2788,Z3935⟩,⟨Z934,Z2083,Z3177,Z4032⟩⟩,⟨⟨⟨Z173,Z4133,Z173,Z173⟩,Z1189,Z2343,Z3639⟩,⟨(R u65 Z434 65),Z1447,(R u123 Z2635 123),Z3863⟩,⟨Z669,(R u98 Z1840 98),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3956⟩,⟨(R u18 Z986 18),(R u98 Z2148 98),(R u63 Z3267 63),(R Z4049 u91 91)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4149,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1231,Z2370,Z3722⟩,⟨(R Z511 u66 66),(R u96 (R u94 Z1538 94) 96),Z2696,Z3899⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u40 (R u34 Z1917 34) 40),Z2966,(R Z3996 u107 107)⟩,⟨Z1032,Z2226,Z3341,(R Z4080 u103 103)⟩⟩,⟨⟨⟨Z306,Z4165,Z306,Z306⟩,(R u18 Z1297 18),(R u40 Z2450 40),Z3764⟩,⟨Z588,(R u98 (R u65 Z1692 65) 98),(R (R Z2748 u119 119) u125 125),Z3916⟩,⟨(R u82 (R u65 Z866 65) 82),(R u40 Z2018 40),(R u127 (R u123 Z3055 123) 127),Z4014⟩,⟨Z1074,Z2269,Z3495,Z4101⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4106 u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u94 (R u82 Z1107 82) 94),(R Z2274 u107 107),Z3521⟩,⟨(R u79 Z328 79),(R u82 Z1322 82),(R (R (R (R Z2485 u80 80) u104 104) u111 111) u128 128),Z3786⟩,⟨Z601,(R u98 Z1731 98),Z2753,Z3922⟩,⟨(R u82 Z906 82),(R u40 Z2028 40),Z3091,Z4021⟩⟩,⟨⟨⟨Z113,(R Z4122 u107 107),Z113,Z113⟩,Z1161,Z2330,Z3591⟩,⟨(R (R Z403 u80 80) u104 104),Z1398,(R u98 (R u82 Z2577 82) 98),Z3835⟩,⟨(R u79 Z646 79),Z1769,Z2805,Z3942⟩,⟨Z940,Z2109,(R (R Z3200 u30 30) u61 61),(R (R Z4038 u91 91) u103 103)⟩⟩,⟨⟨⟨Z194,Z4138,Z194,Z194⟩,(R u96 Z1213 96),Z2356,Z3683⟩,⟨(R u65 Z449 65),(R Z1473 u61 61),Z2656,Z3875⟩,⟨Z702,Z1867,Z2932,Z3981⟩,⟨(R u82 Z1000 82),(R u98 Z2161 98),Z3318,Z4055⟩⟩,⟨⟨⟨Z261,Z4154,Z261,Z261⟩,Z1247,Z2379,Z3737⟩,⟨Z521,(R u94 Z1551 94),Z2710,Z3905⟩,⟨Z792,(R u98 Z1950 98),Z2978,Z4003⟩,⟨Z1046,Z2233,Z3422,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4110 u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1114 82),Z2283,Z3540⟩,⟨(R u79 Z334 79),Z1342,Z2511,Z3792⟩,⟨(R Z614 u80 80),(R u98 Z1737 98),Z2768,(R Z3928 u103 103)⟩,⟨(R u82 Z912 82),Z2064,(R Z3096 u59 59),Z4025⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4126,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1179 u95 95) u119 119),Z2335,Z3596⟩,⟨(R u1 Z414 1),Z1414,Z2594,Z3842⟩,⟨(R u79 Z656 79),(R u34 Z1802 34),(R u40 Z2876 40),Z3948⟩,⟨(R Z964 u91 91),(R u34 Z2122 34),(R (R Z3224 u125 125) u128 128),(R Z4042 u91 91)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4142,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u96 Z1217 96),Z2361,Z3697⟩,⟨Z460,Z1490,Z2673,Z3882⟩,⟨(R u94 Z716 94),Z1898,(R (R Z2938 u59 59) u61 61),Z3985⟩,⟨(R u82 Z1010 82),Z2185,Z3327,Z4059⟩⟩,⟨⟨⟨Z288,Z4158,Z288,Z288⟩,Z1260,(R u63 Z2388 63),Z3745⟩,⟨(R Z533 u15 15),(R u96 (R u94 Z1643 94) 96),(R (R Z2724 u55 55) u61 61),Z3909⟩,⟨(R u18 (R u1 Z833 1) 18),(R u40 Z1965 40),Z3001,Z4007⟩,⟨Z1058,Z2249,Z3456,Z4094⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4114 u107 107),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z1121 82),(R Z2300 u61 61),Z3564⟩,⟨Z353,Z1355,Z2537,Z3806⟩,⟨Z624,(R u98 (R Z1745 u66 66) 98),Z2782,Z3932⟩,⟨Z922,Z2076,Z3111,Z4029⟩⟩,⟨⟨⟨Z146,Z4130,Z146,Z146⟩,Z1185,Z2339,Z3633⟩,⟨(R u1 Z423 1),(R u96 Z1438 96),(R (R Z2620 u55 55) u59 59),Z3859⟩,⟨(R u79 Z660 79),(R u34 Z1813 34),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3952⟩,⟨(R u18 Z974 18),(R u34 Z2131 34),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R Z4046 u91 91)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4146,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u96 Z1225 96),Z2367,Z3718⟩,⟨Z486,(R u96 (R u94 Z1529 94) 96),Z2690,Z3886⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R u40 (R u34 Z1906 34) 40),(R u123 Z2954 123),(R Z3993 u103 103)⟩,⟨Z1025,(R Z2196 u59 59),Z3335,Z4063⟩⟩,⟨⟨⟨Z300,Z4162,Z300,Z300⟩,(R Z1283 u91 91),(R u63 Z2399 63),Z3760⟩,⟨Z565,(R u34 (R u1 Z1668 1) 34),Z2736,Z3913⟩,⟨(R u82 (R u65 Z859 65) 82),(R u40 Z2015 40),Z3017,Z4011⟩,⟨Z1069,Z2266,Z3488,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4118 u107 107),(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1153 u55 55),(R (R Z2325 u111 111) u125 125),Z3577⟩,⟨Z385,(R Z1366 u59 59),(R u34 (R u18 Z2551 18) 34),Z3823⟩,⟨Z628,Z1763,Z2793,Z3936⟩,⟨Z935,Z2086,Z3188,Z4033⟩⟩,⟨⟨⟨Z175,Z4134,Z175,Z175⟩,Z1192,Z2344,Z3641⟩,⟨(R u65 Z437 65),Z1464,(R Z2643 u119 119),Z3866⟩,⟨Z671,(R u98 Z1841 98),(R (R Z2911 u104 104) u128 128),Z3957⟩,⟨Z995,(R u98 Z2154 98),(R u63 Z3269 63),Z4051⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4150,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1235,Z2371,Z3724⟩,⟨Z512,(R u96 (R u94 Z1539 94) 96),Z2697,Z3900⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u98 Z1936 98),Z2968,Z3998⟩,⟨Z1037,Z2228,Z3349,(R Z4081 u107 107)⟩⟩,⟨⟨⟨Z307,Z4166,Z307,Z307⟩,(R u18 Z1303 18),(R u40 Z2453 40),Z3765⟩,⟨Z590,(R u98 (R u65 Z1694 65) 98),(R Z2749 u119 119),Z3917⟩,⟨(R u18 (R Z900 u2 2) 18),(R u40 Z2019 40),(R u123 (R (R Z3068 u91 91) u107 107) 123),Z4016⟩,⟨Z1075,(R Z2270 u107 107),Z3496,Z4102⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
