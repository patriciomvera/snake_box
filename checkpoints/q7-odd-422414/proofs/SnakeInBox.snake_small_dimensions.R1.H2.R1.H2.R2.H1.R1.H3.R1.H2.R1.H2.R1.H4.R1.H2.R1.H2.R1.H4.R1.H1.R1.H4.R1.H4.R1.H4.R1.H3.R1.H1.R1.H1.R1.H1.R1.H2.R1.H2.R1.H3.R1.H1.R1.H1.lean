import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 128657893703776) (lf 155655) (lf 155655)) (lf 129204361715851) (lf 114363102478478) (lf 16712016057)) (node (lf 927837190414786698) (lf 133602945179827) (lf 48934106488855) (lf 3473723)) (node (lf 14563877013) (lf 136901614280857) (lf 123709890928797) (lf 3178861)) (node (lf 123155906789528) (lf 5436416071) (lf 1925227) (lf 119857237147676))) (node (node (lf 109962438312073) (lf 15906250925) (lf 114912858284177) (lf 3449251)) (node (lf 10403111059) (lf 4094107701) (lf 53332287348809) (lf 3293509)) (node (lf 85232590957988797898440714) (lf 103916399648923) (lf 6376054815) (lf 3309941)) (node (lf 56628540137479) (lf 58829979639883) (lf 7315742765) (lf 1294366))) (node (node (lf 13624369291) (lf 96768768688270) (lf 118211795902611) (lf 3473695)) (node (lf 47830836387863) (lf 31339772796951) (lf 136904298930391) (lf 3359063)) (node (lf 120409073868939) (lf 103916399665309) (lf 194621209362531) (lf 3539327)) (node (lf 3825606697) (lf 129207314768011) (lf 1666395641519816754) (lf 128655075131446))) (node (node (lf 25840603750407) (lf 97318524493969) (lf 6241853525) (lf 3359023)) (node (lf 100615985488019) (lf 3825655861) (lf 990912328639266970) (lf 3473761)) (node (lf 1288081172555055118) (lf 47834058006599) (lf 127558852821190) (lf 86871619387416)) (node (lf 58827831877675) (lf 14832738445) (lf 136905641320661) (lf 133054732320846)))) (node (node (node (node (lf 1006706695) (lf 128658296356966) (lf 1006706695) (lf 1006706695)) (lf 1053937981860438154) (lf 53331750412365) (lf 3129438)) (node (lf 9731956873) (lf 102816619585683) (lf 12617996332616565440534) (lf 3350935)) (node (lf 17044376608779) (lf 1116994424494424216) (lf 1008927827197329564) (lf 3285391)) (node (lf 368681) (lf 7047159881) (lf 1630362445917470762) (lf 1277980))) (node (node (lf 2885804043) (lf 26941189349391) (lf 1008921229187940496) (lf 3383707)) (node (lf 14161240211) (lf 12416622771) (lf 66526963769429) (lf 3293511)) (node (lf 120407194837147) (lf 103366643826858) (lf 1585320401457348696) (lf 3424633)) (node (lf 100617059377319) (lf 12175256455500821782538) (lf 15906717868) (lf 119858445107246))) (node (node (lf 86321394720907) (lf 3288719405) (lf 133605361377491) (lf 3195173)) (node (lf 47832446984211) (lf 1396146674501828630) (lf 136903762043033) (lf 3539287)) (node (lf 1286173) (lf 103916332482716) (lf 16242229475) (lf 95667175669776)) (node (lf 12416524455) (lf 1679437) (lf 134706483716275) (lf 117660227125306))) (node (node (lf 87420906365067) (lf 1466419) (lf 14832804051) (lf 3162419)) (node (lf 819742003801809042) (lf 66524279136281) (lf 1810525) (lf 3162467)) (node (lf 10671546511) (lf 56630151012359) (lf 1908841) (lf 113259898847256)) (node (lf 58827831861259) (lf 44535523139599) (lf 136355885252788) (lf 123159664394326)))) (node (node (node (node (lf 4764852231) (lf 136355146301546) (lf 4764852231) (lf 4764852231)) (lf 7315234859) (lf 5436465169) (lf 3187075)) (node (lf 1812111379) (lf 837769598330101906) (lf 118211661586583) (lf 3473729)) (node (lf 32437673615379) (lf 33539064422427) (lf 6510338139) (lf 3506545)) (node (lf 1482925) (lf 15638012103) (lf 129207851638955) (lf 113260301500446))) (node (node (lf 9597722763) (lf 1360113478899417102) (lf 63228026216531) (lf 3490065)) (node (lf 117108525703317) (lf 12685090997) (lf 53332287234073) (lf 3342667)) (node (lf 120407060603019) (lf 102816283967642) (lf 15101305049) (lf 3219847)) (node (lf 100067236446375) (lf 129206509478091) (lf 7047094321) (lf 136351119769646))) (node (node (lf 17043571204107) (lf 401455) (lf 981902380739747986) (lf 3326245)) (node (lf 47832446984199) (lf 101717107859607) (lf 1794139) (lf 3473755)) (node (lf 103914386186381) (lf 21475328048) (lf 1612345848116297798) (lf 117657408552976)) (node (lf 15637815465) (lf 7315529805) (lf 134156727894194) (lf 128655343566906))) (node (node (lf 113810124972175) (lf 63225878470707) (lf 16443449557) (lf 3424567)) (node (lf 1253401) (lf 8120639529) (lf 53332555767837) (lf 3424615)) (node (lf 15100797085) (lf 118211393167559) (lf 66527500754985) (lf 126454038577176)) (node (lf 102816082665643) (lf 12322848423588720623630) (lf 66527500640313) (lf 1753174)))) (node (node (node (node (lf 9740205152083657170950) (lf 2031736) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 11879686315) (lf 101553310987325458780586000) (lf 3285391)) (node (lf 3422773267) (lf 1482805) (lf 118761685827734) (lf 3178821)) (node (lf 50031738740763) (lf 1414163272303001626) (lf 6376087639) (lf 3506547)) (node (lf 56628540153895) (lf 15638143177) (lf 129758144315562) (lf 126454441230366))) (node (node (lf 10403045515) (lf 96218744414351) (lf 12470512451469814947858) (lf 3244315)) (node (lf 1237015) (lf 16443154581) (lf 123709622509781) (lf 3539279)) (node (lf 102815008776331) (lf 4094124061) (lf 1843409) (lf 3408255)) (node (lf 1384489) (lf 129206375243915) (lf 202317119488048) (lf 117659958689846))) (node (node (lf 43432789811215) (lf 3288670225) (lf 1744981) (lf 3326247)) (node (lf 118207768879251) (lf 101167352135830) (lf 12765570287955624935450) (lf 3342685)) (node (lf 8117414155484147122316) (lf 1745097) (lf 128108608643271) (lf 128652524994576)) (node (lf 8560118009301034123400) (lf 15906480331) (lf 66528306159701) (lf 119860592590926))) (node (node (lf 113811198697611) (lf 11289920813158069854226) (lf 9003002018649834406036) (lf 3211577)) (node (lf 10268893333) (lf 136901614297269) (lf 123709890977997) (lf 3359083)) (node (lf 10537345169) (lf 117661570236615) (lf 136904835915977) (lf 86871887822876)) (node (lf 129205167038635) (lf 114912858267791) (lf 1693419987324829752) (lf 133055537627226))))) (node (node (node (node (node (lf 141838208024582) (lf 133055940280416) (lf 141838208024582) (lf 141838208024582)) (lf 129205167022219) (lf 114363102445710) (lf 16711884985)) (node (lf 1187857) (lf 102816485367955) (lf 12617996333166656897094) (lf 3506491)) (node (lf 14564139161) (lf 136901614182553) (lf 123709890863261) (lf 3244397)) (node (lf 123155906789520) (lf 5973286983) (lf 59930565173291) (lf 123155772080156))) (node (node (lf 1138699) (lf 15906349229) (lf 123709085573265) (lf 3482023)) (node (lf 12013723795) (lf 7852204085) (lf 66526963769431) (lf 3342661)) (node (lf 87421711769747) (lf 103916399583387) (lf 6375989279) (lf 3342709)) (node (lf 10846928735012546469894) (lf 50033081278475) (lf 7315497005) (lf 100067235512366))) (node (node (lf 13624500363) (lf 96768768655502) (lf 133605361361107) (lf 3490079)) (node (lf 47832447000599) (lf 31339772698647) (lf 123709622509721) (lf 3408215)) (node (lf 6862900449933387776138) (lf 103916399599773) (lf 194621209395299) (lf 83572547584016)) (node (lf 3288670217) (lf 981897982156300426) (lf 1666395641519685682) (lf 136351656640566))) (node (node (lf 43432789794823) (lf 97318457409680) (lf 7852466261) (lf 3457327)) (node (lf 118208171532435) (lf 3825655849) (lf 120960977617050) (lf 3490145)) (node (lf 1288081172555022350) (lf 56630687899719) (lf 127558852821158) (lf 95667712540696)) (node (lf 32438747488267) (lf 15906480269) (lf 136905641320629) (lf 136353267253326)))) (node (node (node (node (lf 2617319431) (lf 133056342933606) (lf 2617319431) (lf 2617319431)) (lf 1053944578930204810) (lf 53331750412361) (lf 2040033)) (node (lf 14027202705) (lf 133603213631667) (lf 119311441748167) (lf 3375425)) (node (lf 32437673631771) (lf 1531963) (lf 1008927827197264028) (lf 3375473)) (node (lf 160532187676712) (lf 5973286921) (lf 1630362445917274154) (lf 95668115193886))) (node (node (lf 5033287691) (lf 26941189316623) (lf 1728595) (lf 3211529)) (node (lf 14161436819) (lf 12685058227) (lf 53332287332377) (lf 3342663)) (node (lf 102814874558611) (lf 103366643826842) (lf 1585320401457348688) (lf 3449251)) (node (lf 127005338443943) (lf 12175328513094859710474) (lf 15906472108) (lf 123156980039726))) (node (node (lf 112709673787531) (lf 3288719401) (lf 120410953375891) (lf 3227941)) (node (lf 30238650327047) (lf 1396146674501730326) (lf 136903762026649) (lf 3211609)) (node (lf 51129237069837) (lf 103915929829532) (lf 16242262243) (lf 100065222246416)) (node (lf 11342766217) (lf 5436448843) (lf 134706483585203) (lf 119859250413626))) (node (node (lf 96216999387275) (lf 32439284441139) (lf 16443416787) (lf 3277107)) (node (lf 963857191877664914) (lf 3825639449) (lf 53332555817045) (lf 3309923)) (node (lf 87421510402190) (lf 56630687883271) (lf 8121032807) (lf 117657945423896)) (node (lf 10994520702001000833034) (lf 44535523106831) (lf 2039929) (lf 126458199326806)))) (node (node (node (node (lf 2617434119) (lf 1917034) (lf 2617434119) (lf 2617434119)) (lf 4094042157) (lf 6510223437) (lf 3195139)) (node (lf 1812127763) (lf 1089971177462849682) (lf 118761685926086) (lf 3506497)) (node (lf 50029859659795) (lf 32439015923739) (lf 6510338135) (lf 3539313)) (node (lf 12081004712) (lf 13490512009) (lf 129758144512202) (lf 117658348077086))) (node (node (lf 10403029131) (lf 1360113478899384334) (lf 50033618214931) (lf 3522833)) (node (lf 954862087250813074) (lf 16443187381) (lf 66526963769369) (lf 3359055)) (node (lf 120409073885339) (lf 1548349) (lf 15101305041) (lf 3416479)) (node (lf 126455515512999) (lf 113813212455051) (lf 202317388120144) (lf 1425454))) (node (node (lf 17043571204103) (lf 3288719377) (lf 1089988771796639890) (lf 3162407)) (node (lf 84023517546404981246148614) (lf 100617327796375) (lf 51133398212635) (lf 3490139)) (node (lf 121508719730843) (lf 21475295280) (lf 1612345848116297766) (lf 119856431841296)) (node (lf 12416524425) (lf 7315628109) (lf 134156727763122) (lf 136351925076026))) (node (node (lf 113811198713999) (lf 63225610002451) (lf 14564368533) (lf 3473719)) (node (lf 48929945346057) (lf 8120639513) (lf 53332555702301) (lf 3457383)) (node (lf 10671562897) (lf 127007486189767) (lf 8121032777) (lf 128653061865496)) (node (lf 96218878664843) (lf 12322848423588720590862) (lf 1693419988130267224) (lf 123159932829786)))) (node (node (node (lf 110511187435657) (lf 12684992683) (lf 123709085573325) (lf 3293443)) (node (lf 5570256915) (lf 3825639475) (lf 118211594469526) (lf 3195205)) (node (lf 50031738707987) (lf 1414163272302936090) (lf 6376087631) (lf 3178869)) (node (lf 30239724199943) (lf 1663051) (lf 129207784521898) (lf 128653464518686))) (node (node (lf 11476787339) (lf 792729753094504590) (lf 12470512453668838203410) (lf 3359007)) (node (lf 17044108140563) (lf 9002857885867424759956) (lf 136903762043093) (lf 3342673)) (node (lf 120407194820747) (lf 4094074909) (lf 1859683) (lf 3441023)) (node (lf 3288670247) (lf 129207314800843) (lf 1990771) (lf 119858981978166))) (node (node (lf 43433863553039) (lf 401449) (lf 5973385299) (lf 3162411)) (node (lf 100615985504407) (lf 101167352037526) (lf 12765570287405265141786) (lf 3318163)) (node (lf 1302559) (lf 1745101) (lf 128108608643239) (lf 136349106503696)) (node (lf 1400875) (lf 14832771277) (lf 66528306159669) (lf 123159127523406))) (node (node (lf 113811198828687) (lf 11289920815357093109778) (lf 1761367) (lf 3326265)) (node (lf 10268893321) (lf 101717107875993) (lf 123709890977949) (lf 3391851)) (node (lf 15100780697) (lf 126457663258823) (lf 136904835915945) (lf 100066027552796)) (node (lf 129204227498123) (lf 113813078204559) (lf 16712114393) (lf 136354072559706))))) (node (node (node (node (node (lf 1204363) (lf 136354475212896) (lf 1204363) (lf 1204363)) (lf 837765199746654346) (lf 113813011087502) (lf 136904835801273)) (node (lf 10035389090457605750796) (lf 133603213615283) (lf 12617996333166656897046) (lf 3522875)) (node (lf 7969822186296669536392) (lf 833265998702641304) (lf 1008927827197329612) (lf 3309933)) (node (lf 123155906756752) (lf 5973352521) (lf 59930564976683) (lf 128653330300956))) (node (node (lf 1812045835) (lf 15906218125) (lf 1008921229322190992) (lf 3514795)) (node (lf 14161207443) (lf 4094074901) (lf 53332287348761) (lf 3162439)) (node (lf 87421711769739) (lf 102816351084699) (lf 1843297) (lf 3252619)) (node (lf 10847144907794660253702) (lf 58829174300683) (lf 1639370194860736556) (lf 113261375242286))) (node (node (lf 7453250302387237781643) (lf 96218677297294) (lf 120410819158163) (lf 3522847)) (node (lf 30238650327059) (lf 30239992635415) (lf 136903762043081) (lf 3424599)) (node (lf 8043492070650799079562) (lf 103916332548268) (lf 133606435250403) (lf 85771570872336)) (node (lf 7046897705) (lf 1053955576194228362) (lf 1666395090623021106) (lf 1490998))) (node (node (lf 43433863667727) (lf 97318457376912) (lf 7852499029) (lf 3506479)) (node (lf 118209782145171) (lf 3825655833) (lf 120960977551514) (lf 3514795)) (node (lf 10671579287) (lf 56630687948871) (lf 127558852591782) (lf 100065759117336)) (node (lf 58827831894059) (lf 8707854109071898132620) (lf 136905641074869) (lf 1687630)))) (node (node (node (node (lf 1543626759) (lf 136354877866086) (lf 1543626759) (lf 1543626759)) (lf 3288703019) (lf 6510223439) (lf 2031840)) (node (lf 7674638247921714299016) (lf 133602945163411) (lf 119311441748119) (lf 3408193)) (node (lf 50029859676187) (lf 33539064487979) (lf 995415378645057692) (lf 3457393)) (node (lf 1417385) (lf 14027399367) (lf 1630361895557480490) (lf 100066161770526))) (node (node (lf 2885902347) (lf 25841409253391) (lf 50033618231379) (lf 3326221)) (node (lf 7748434236364146507923) (lf 12148170901) (lf 66526426865689) (lf 3162443)) (node (lf 120407060603027) (lf 103366643761306) (lf 1585320401457315920) (lf 3473785)) (node (lf 127005875314855) (lf 12175328519691929477130) (lf 7315726417) (lf 126455514972206))) (node (node (lf 918828892453707914) (lf 3288719401) (lf 133605092909203) (lf 3260709)) (node (lf 47830836371463) (lf 1396146124410372118) (lf 136903761928345) (lf 3359067)) (node (lf 12684861595) (lf 4094107697) (lf 1892455) (lf 102264245534736)) (node (lf 15637749927) (lf 6241755211) (lf 133605898215603) (lf 123157785346106))) (node (node (lf 113809185431691) (lf 63225610018867) (lf 14295916693) (lf 3309875)) (node (lf 963870386017198226) (lf 8120639541) (lf 53332555817037) (lf 3342691)) (node (lf 10671595673) (lf 12027664488512367419398) (lf 7047274569) (lf 119856968712216)) (node (lf 10994736874783114616842) (lf 43435743043599) (lf 66528306077753) (lf 128657222615126)))) (node (node (node (node (lf 4764917767) (lf 136355683172466) (lf 4764917767) (lf 4764917767)) (lf 7315267629) (lf 6510223433) (lf 3227907)) (node (lf 3422740499) (lf 1089973376486105234) (lf 118761685926038) (lf 3522881)) (node (lf 32437673615371) (lf 11584825526706189451290) (lf 6510338127) (lf 3391859)) (node (lf 1368103) (lf 14564335817) (lf 129758144512170) (lf 119857371365406))) (node (node (lf 11476770955) (lf 1360112928808026126) (lf 63227757748243) (lf 3211543)) (node (lf 954862087519248530) (lf 12685058197) (lf 66526426767385) (lf 3457359)) (node (lf 102815008776339) (lf 4094124085) (lf 1843421) (lf 3359103)) (node (lf 126456052383911) (lf 129207314784459) (lf 202317388120112) (lf 102266795671606))) (node (node (lf 43431850270727) (lf 3288702993) (lf 1089990970819895442) (lf 3211559)) (node (lf 87421443301523) (lf 828762948696850582) (lf 12765570287955625001034) (lf 3539291)) (node (lf 12684861589) (lf 178126521466952) (lf 1612345848116068390) (lf 123154966773776)) (node (lf 15637881001) (lf 14027432139) (lf 133605831098546) (lf 1523770))) (node (node (lf 96217938911371) (lf 63225878437907) (lf 16443482325) (lf 3506487)) (node (lf 10330573028832560988180) (lf 94300641405253634983526424) (lf 12839352759550854397980) (lf 3309929)) (node (lf 15100797081) (lf 127008023060679) (lf 8121032745) (lf 136349643374616)) (node (lf 129204361732267) (lf 12322848423038629232654) (lf 1693419988130267192) (lf 126458467762266)))) (node (node (node (lf 109961364504713) (lf 15906218155) (lf 114912858316945) (lf 3326211)) (node (lf 10134659219) (lf 4094074931) (lf 1777753) (lf 3227973)) (node (lf 50031738707979) (lf 1414162721943142426) (lf 6376087583) (lf 3228021)) (node (lf 56628540203047) (lf 50033081294923) (lf 1941613) (lf 133051511095326))) (node (node (lf 13624270987) (lf 96768768688294) (lf 120410953392339) (lf 3408159)) (node (lf 17044108140551) (lf 1499191) (lf 119311441764505) (lf 3162451)) (node (lf 120409073901723) (lf 4094009373) (lf 63229100089443) (lf 3473791)) (node (lf 3825541159) (lf 120410416439435) (lf 63228563054643) (lf 123157516910646))) (node (node (lf 25840603750411) (lf 401425) (lf 6241820755) (lf 3244331)) (node (lf 118208171548823) (lf 100617260679318) (lf 121510733439179) (lf 3375457)) (node (lf 17044242358287) (lf 14228750536) (lf 128108608413863) (lf 1179664)) (node (lf 32438747504683) (lf 15906513101) (lf 1675403390463148084) (lf 126457662455886))) (node (node (lf 783713206245908618) (lf 102816619602099) (lf 48934106587207) (lf 3359035)) (node (lf 12416393367) (lf 136901614297257) (lf 121510733455517) (lf 3457387)) (node (lf 15100780689) (lf 126458200129735) (lf 128108541313192) (lf 102265050841116)) (node (lf 102816082649227) (lf 114363102478534) (lf 16712114361) (lf 1785946))))) (node (node (node (node (node (lf 1196170) (lf 1835104) (lf 1196170) (lf 1196170)) (lf 1053944579064430763) (lf 1712209) (lf 1121530463204868280)) (node (lf 10035389090457605750792) (lf 133602810945683) (lf 12617996333166656798742) (lf 3277117)) (node (lf 1269787) (lf 1116994424628740264) (lf 8265136760400524181660) (lf 3342701)) (node (lf 123155772539024) (lf 7047094345) (lf 1630362445917470794) (lf 136349911810076))) (node (node (lf 1812062219) (lf 1433647) (lf 1008921229322158224) (lf 3547567)) (node (lf 12013756563) (lf 7852236853) (lf 66526426882073) (lf 3211591)) (node (lf 102815008792731) (lf 846779546229620890) (lf 53332555800657) (lf 3375481)) (node (lf 10847144912192706764806) (lf 58829979607051) (lf 130307900154029) (lf 117659421818926))) (node (node (lf 9887797121271134789642) (lf 1450033) (lf 133604958691475) (lf 3178789)) (node (lf 47830836371475) (lf 1396146674501828646) (lf 119311441666201) (lf 3490135)) (node (lf 8043618172539877081226) (lf 103916332548252) (lf 15705358563) (lf 86871082516496)) (node (lf 11879653543) (lf 1053962173263995018) (lf 134706483716307) (lf 113262180548666))) (node (node (lf 81605370723237347941498886) (lf 97318323159184) (lf 14564368595) (lf 3522863)) (node (lf 118209782210711) (lf 8120639543) (lf 120410617757850) (lf 3539297)) (node (lf 10671579279) (lf 47834057990151) (lf 127008761233574) (lf 102264782405656)) (node (lf 58827026554891) (lf 1695823) (lf 134706416484532) (lf 119861129461846)))) (node (node (node (node (lf 2617368583) (lf 1884262) (lf 2617368583) (lf 2617368583)) (lf 4094009387) (lf 53331750412305) (lf 3162371)) (node (lf 1204243) (lf 133603213598867) (lf 119311441649815) (lf 3440961)) (node (lf 50031738724379) (lf 33539064487963) (lf 1008927826794610844) (lf 3482023)) (node (lf 1482921) (lf 14564270279) (lf 130307900137643) (lf 102265185058846))) (node (node (lf 5033385995) (lf 1360113478899417126) (lf 63227757764691) (lf 3244303)) (node (lf 86321931657363) (lf 16443154611) (lf 66526963769417) (lf 3293515)) (node (lf 102814874558603) (lf 846779546229620890) (lf 15101305049) (lf 3187075)) (node (lf 127005875364007) (lf 120410416455883) (lf 7315726385) (lf 133052584837166))) (node (node (lf 1171471) (lf 3288719377) (lf 133605361344659) (lf 3309861)) (node (lf 47832447049751) (lf 101717107957911) (lf 9150593986187708924056) (lf 3391835)) (node (lf 14832345243) (lf 21475328056) (lf 57731273482311) (lf 113259361976336)) (node (lf 12416589993) (lf 6241787981) (lf 134156727894226) (lf 126456320278586))) (node (node (lf 96217938927759) (lf 32439284424723) (lf 14832836821) (lf 3359031)) (node (lf 963870386419851410) (lf 3825541145) (lf 53332555816989) (lf 3359079)) (node (lf 10671595665) (lf 12027736546106405347334) (lf 7047274537) (lf 123155503644696)) (node (lf 10994736881380184383498) (lf 12322848423588720623686) (lf 66528305946681) (lf 136353804124246)))) (node (node (node (node (lf 4765048839) (lf 1982578) (lf 4765048839) (lf 4765048839)) (lf 7315365933) (lf 6510223377) (lf 3260675)) (node (lf 5570224147) (lf 1089973376620322962) (lf 972895731106496662) (lf 3547567)) (node (lf 50029859659787) (lf 1414163272303001642) (lf 6510338079) (lf 3424627)) (node (lf 56628003282983) (lf 15638077641) (lf 1062978719843958954) (lf 123155906297886))) (node (node (lf 13624254603) (lf 97318524510375) (lf 63228026183699) (lf 3490073)) (node (lf 954862087519273109) (lf 16443220149) (lf 103972048106303450790821912) (lf 3490127)) (node (lf 120407194820755) (lf 4094124077) (lf 1843417) (lf 3383707)) (node (lf 126456052433063) (lf 120410282221707) (lf 202317387923504) (lf 113261912113206))) (node (node (lf 25840603766799) (lf 401453) (lf 1089990970954113170) (lf 3309863)) (node (lf 100615582834835) (lf 101167352135846) (lf 12765570287955625000986) (lf 3244381)) (node (lf 14832607389) (lf 1679561) (lf 1612345298024710182) (lf 126453501706256)) (node (lf 15637749897) (lf 14832738507) (lf 2007157) (lf 117661569302606))) (node (node (lf 113810124955787) (lf 11289668611578937106450) (lf 16443416725) (lf 3522871)) (node (lf 10330573028832560988168) (lf 101717107974297) (lf 123709890978005) (lf 3342697)) (node (lf 15100797073) (lf 127008023109831) (lf 13282196222757367775272) (lf 1245208)) (node (lf 102815948431499) (lf 114912858300615) (lf 1693419988130136120) (lf 128657491050586)))) (node (node (node (lf 109962438246537) (lf 12685025453) (lf 123709085573321) (lf 3350935)) (node (lf 14161191059) (lf 7852171315) (lf 53332287348821) (lf 3260741)) (node (lf 85231410240267290920763402) (lf 103916399648939) (lf 6376054863) (lf 3277173)) (node (lf 56628003266567) (lf 58829174317131) (lf 7315742797) (lf 136350046027806))) (node (node (lf 11476885643) (lf 792729753094504590) (lf 133605092925651) (lf 3440927)) (node (lf 30238650343447) (lf 31339772796967) (lf 123709622509769) (lf 3342675)) (node (lf 120409073868947) (lf 11658617006051033448476) (lf 194620672491619) (lf 3506559)) (node (lf 2751782921) (lf 129206509461643) (lf 1666395641519816786) (lf 126456051843126))) (node (node (lf 43432789794827) (lf 97318524526737) (lf 7852433491) (lf 3309867)) (node (lf 118209782161559) (lf 1515577) (lf 120960977617098) (lf 3440993)) (node (lf 1288081172555055126) (lf 1630279) (lf 127008828350631) (lf 85772107743256)) (node (lf 58827026571307) (lf 15906611405) (lf 1675405039931916340) (lf 128656685744206))) (node (node (lf 927828394321764490) (lf 100617462112403) (lf 48934106587159) (lf 3391803)) (node (lf 14563877015) (lf 136901614297241) (lf 121510733389981) (lf 3539307)) (node (lf 15100747921) (lf 1646665) (lf 136355079848104) (lf 113260167282716)) (node (lf 129205167055019) (lf 936862535504150670) (lf 16712016089) (lf 126458870415456))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1eaa40dc4490925 0x1d2240ec75504a6 0xfba3a4c25d04a2 0xd7240fc40d0a2a) (w 0xe342004821872a 0xd7c2a84823880a 0x209e02b8230904b 0x18ea377c7370ddd)) (q (w 0x20a6345863b8e6e 0x20ae3ff856b1009 0x1a2a416c4b30ee1 0x4640af482f8e6e) (w 0x20ce050832a9063 0x1cb241ac41d0801 0x1cb637985f50c46 0xd4c41bc6270d29))) (q (q (w 0x203441687fe9073 0xd4c3128692905b 0x41c195483b8c86 0x1ca63958728907b) (w 0xefc003483f8d1e 0x210e12e83529083 0x1582422c1190f99 0x131c1ae48478a8a)) (q (w 0x212639b8660898f 0x17ca425c5170a59 0x28c003484d8ad6 0x214631d86dc909f) (w 0x1894429c73f0c11 0x58c42bc64310ab 0x18a439a860890b3 0x1b7242ec72710b7)))) (q (q (q (w 0x1cdc39a485f8e6e 0x14b4430c6090dba 0x2196377872690c7 0x1d1a433c7370cf9) (w 0x1b6c3274869882e 0x21ae1aa818b0d42 0x155c436c6230de5 0x21c60e482d890df)) (q (w 0x1982426c85d1099 0xeec26f4661905e 0x1cb63968552905f 0x137a439c1cd0afd) (w 0x29c00348758892 0x21e601e800690ef 0x100c43dc3d51041 0x1cd439b870a90fb))) (q (q (w 0x21fe2b586090b72 0x107620e842106b9 0x584322c6270c89 0x220630487410232) (w 0x192c381c7250e05 0x1a72441c18b0b4a 0x1c0e1aa85a50e06 0x1c44318c6e50c61)) (q (w 0x221e0ff8244910b 0xb62444c19d045d 0x2124385488b8516 0x223e1458328911b) (w 0x1902448c25106a5 0x1e02449c6630e1e 0xb6244ac34f0672 0x65416e48978172))))) (q (q (q (q (w 0x105c29648998aae 0x227609b84e29137 0x101244fc11902c1 0x75416b487d90fa) (w 0x8c2450c1ad0aca 0x17c42dc48a383ca 0x1c2c1a9852d0be3 0x1a452c68b0dba)) (q (w 0xddc3fa48a7851e 0x1cbc33448a98fce 0x19a60c582790c8e 0xb1a455c0e702d5) (w 0xacc2f448ad85ce 0xe341ca8498915f 0x22ce44981609163 0x58a41ec3331079))) (q (q (w 0xaa414848b5817e 0x22e6433868a916f 0x22ee31186630465 0x158a45ec1630c82) (w 0x20a40b148bf835e 0x1d400348c186a2 0x1b8a462c7b31187 0x232634988c78dca)) (q (w 0x1c3c35a48cb8a56 0x1ade37286b68d6b 0x188433848cd8cca 0x19c639b86cc8c43) (w 0x189434146cd8dba 0x233e399867e8d07 0x1a341c6830da5 0xd42468c12b025e)))) (q (q (q (w 0x14643f848cb9196 0x107c1ae48d38ffa 0x235e1bb83fc91ab 0x182246ac4f911a9) (w 0x12f4263473b8e76 0x23663118662898f 0x1a45dc8bb0d21 0xb7c16548db80ee)) (q (w 0x237e20d835c91bb 0x23863d085210fe1 0x4dc471c13b000d 0x201c28887fc91cb) (w 0x23a639b866e91cf 0xd42475c83f0bed 0x23a434548ed906e 0x19d2478c2cb11df))) (q (q (w 0x190c16588f38c4a 0x1b1639586c491eb 0x1cdc36048f78c7e 0x23e6310863e8d83) (w 0x1a542dc86270e25 0x190c47982cc8d2b 0x23ee42d868a91e7 0x1c3c39e48fd86a2)) (q (w 0x8cc331c6090cc6 0x199e313866691ff 0x1f0a480c1af05b9 0x240e3de87b90946) (w 0x190a482c6c10db9 0x19f418c46258c4a 0xd44321c68b0c52 0x1ef417388048cfb)))))) (q (q (q (q (q (w 0x19e43988648920f 0xbfc16c46798316 0x242e03d82409213 0x193413d86190cd5) (w 0x243634c83548c33 0x187e0c5861f0ca1 0x139c328c4910809 0xcac01f8328921f)) (q (w 0x244e430852a9223 0x8cc48ac8490db9 0x24664648350922f 0x1a48dc13d02d5) (w 0x112c24a491d83fa 0x248609a8006923f 0x1d40b549238272 0x1662493c139124b))) (q (q (w 0x1ec0b5492983fe 0x24b62a285949257 0x1aca497c137000d 0x24c636e86b38e6e) (w 0x1b0c499c7330d9d 0x24d62a285d48d87 0x190249bc3710805 0x14843d349398d6a)) (q (w 0xf403e478b8f16 0x137a3d3c40307fa 0x6bc2b2493b877a 0x24fe0d78244927b) (w 0x100c200837d0086 0xce43c4494180f2 0x25160fe82449287 0x1f8a4a3c56b0aa9)))) (q (q (q (w 0x1fba4a4c79f0a46 0x58a4a5c79f0a42 0x19e417a494d9076 0x253e29e879a8cf3) (w 0x1fca4a8c53d1001 0x9024a9c783021a 0x255e03c895583fa 0xec40fa85a70b2d)) (q (w 0x1cfe372873e8b2f 0x35c4acc28905b1 0x1c36311870c92b7 0x257610d82230b31) (w 0x10a24afc3dd0b55 0x1be24b0c35906b6 0x10ac27346f98e6e 0x1c5e395871692c7))) (q (q (w 0x1fd24b2c2890655 0x1c9a4b3c7bb033a 0x101c201496990ce 0xaa4158832a92d7) (w 0x190e321834e92db 0xcac198821b0411 0x25c6397860e92df 0x25ce0c580030c8e)) (q (w 0x17d24bac1df03ce 0x17642fb49778ad2 0x1c5639987148bb3 0xd424bcc1950aad) (w 0xa4bdc2310cc2 0xdf2307c6110c1e 0x18462028401071a 0x143a4bec2190415))))) (q (q (q (q (w 0xb9c3ba497f88d2 0x22e418d498185ca 0x1f4c0f287b09307 0x1f9428a8806930b) (w 0x2626138831c930f 0x155a313c6270d09 0x188c3394685833a 0xfc020859a8c47)) (q (w 0x262e1dd84048ce7 0x263601d803d0b35 0x17e24c7c2e706a5 0xce432149918ad6) (w 0x264e0ff82408c87 0x139a321c2710c85 0xb224cac13f0896 0x26661a7899791de))) (q (q (w 0x1bf24cdc13f09c5 0x87c12046fd8e1e 0x71c120470f8436 0x188e31186f2933b) (w 0x1bea379c2710631 0x14f42c646fb8e66 0x26863138316933f 0xcc2446c88d0461)) (q (w 0x67416349a3827a 0x1f2c28887cc934b 0x1ffc28887f4934f 0x200428887f69353) (w 0x1af639786bc9357 0x1cbc35649ad8d32 0x26be061876e8d5b 0x23524d8c92f0ff5)))) (q (q (q (w 0xeec27348d589ee 0xe4c1c881d89367 0x26de25385f8936b 0xd724dcc53509c9) (w 0x126c24a83710972 0x26f61b884989377 0xacc18449bf897e 0x270e22484e69383)) (q (w 0x1252378c72b0de1 0x21c40d9472b8a6e 0x27161bb840490e3 0x10024e3c4f909c9) (w 0x13e41ae49c98072 0x273627c84de9397 0x10024e7c46f06b9 0xf5c27149d180f6))) (q (q (w 0x275609b816a93a7 0x99a4ebc0a109c5 0x12fc1ae49d98322 0x11bc27149db8972) (w 0x63418449dd86ba 0x2786234835c93bf 0x98a4f1c4f71395 0x124a131c265031a)) (q (w 0x804122426587ee 0x279e0d8856293cb 0x16da46fc41f11bd 0x2364118488d911a) (w 0x27ae03d840493d3 0xb724f6c1c90365 0x25c434c49ef90e2 0x25ca34cc3550006))))))) (q (q (q (q (q (q (w 0x17a2135c26b04de 0x146c3fd4971856e 0x146c3b649f18fc6 0xa2c16e49f38ed2) (w 0x27de145833093eb 0x1d3a4b4c9691321 0x1eba3a8c7510a3e 0xb2c138880b033a)) (q (w 0x1a2c314866f0592 0xe3c1bc462986a6 0x202e48c85288f5f 0x1426284835b0a15) (w 0x1252285c6e50e21 0x11d42e747118892 0x27e622184e31233 0xff24fdc3390cf9))) (q (q (w 0x23bc1a949fd8776 0x15c3a549ff8592 0x18640c547a38f46 0xf6c1f0808c8c33) (w 0x280e07280069403 0x281612382410e91 0x57a4e9c9d309cd 0x1752503c5210182)) (q (w 0x157c2a44a098516 0x283613f82d89417 0x14a2507c7330c79 0x24cc39c486190c2) (w 0x284e30484d51423 0x28561ce83a30d31 0x285e1cb838d0ac9 0xf1250cc5450b9d)))) (q (q (q (w 0x286e27184df0082 0xcaa475c8eb069d 0xe4c0104a1d827a 0x2414296402183a6) (w 0x283c36741d3890e 0x10cc21686988d9f 0x10ce42a86d2885b 0x215615782b70651)) (q (w 0x126a482c10b02bd 0x26741224a0f86ee 0x272602089c8933b 0xeac30e86890d61) (w 0x1c42014a1f8006 0x217642e85f89443 0x1742285c50b0dc5 0x215c0af46e38516))) (q (q (w 0x23e647c82c890af 0x14b2511c20313ed 0x10342964a258816 0x1cd439b86dd144f) (w 0x13a443047358c12 0x28a608c88568e6f 0x1cfe304873f0d8d 0x1ce43044a2b890e)) (q (w 0x1a8e35183548e73 0x5aa337c85f0cdd 0x1cf4304485f80ee 0x28b606781628e7b) (w 0x28aa363c6e50d8d 0x80c4534a2b819e 0xa440028204945f 0x28ce0ba80ec9463))))) (q (q (q (q (w 0x182418e86270e81 0x1cce3998738946b 0x1d0433bc6970ced 0x124a51bc6090592) (w 0x10342954a3986f6 0x28f61be83fc9477 0x14aa51fc1b305ad 0x1b342954a41882e)) (q (w 0x290e067815e8d9b 0xb62522c56b0aa1 0x6b42b14a47814a 0x1742525c57b1493) (w 0xd52526c5e30502 0x1034489469d8d3a 0x29461bc8560949f 0x21ce2b088730acd))) (q (q (w 0xc6c33fc7330cfd 0x294e15b832a8e67 0x125a18ec1190639 0xed44e6449786be) (w 0x29560e6857c939b 0xd5252bc11909b1 0xabc2f446a18d42 0x1c0a52cc5cf0baa)) (q (w 0x26b41aa4215842a 0x1b4e37286d2935b 0xb2252dc14109cd 0x2c423c4a5d819e) (w 0x19fe33f831894bf 0x16542c980430785 0x298e274891294c3 0x28463048a1109ad)))) (q (q (q (w 0xd9440f4a65821e 0x29a62bf89e694cf 0x182c52c4a6b831a 0x29be1bb849294db) (w 0x582538c84f0929 0xb941a94a7380b2 0x29de43c840294eb 0x20c245ac5171169)) (q (w 0x1d44f248318a3a 0x74e28981d293cb 0xa30dc61b0005 0x184c001461d8c3a) (w 0x185630a80028c27 0x62a001c6170005 0x19240c546178c8e 0x1926325818a8c8f))) (q (q (w 0x62a325c64d0315 0x1a6c1aa418b8c9e 0xd5634f83548c9b 0x18da304c7410c11) (w 0x1a5c31946378dca 0x193e39786e88c67 0x194a34bc72f0d49 0x1cbc32d46538e5e)) (q (w 0x184e39886128cb7 0x1932323c7310c8d 0x1c9438e464d8e62 0x185639286148d37) (w 0x1a72324c7250c91 0x1c24001469d8e4a 0x192e384864a8007 0x1aa21aac70906a9)))))) (q (q (q (q (q (w 0x1b6c357469f8db6 0x186e36d861a8d4b 0x18b2350c6db0d41 0x1a2432c462d8d12) (w 0x19ee344867a8cb3 0x290a30ec6890c39 0x148451546898a42 0x1abe05480068d53)) (q (w 0x1a36dc2cf116d 0xce41a746e5877a 0x1c261d08a128dd3 0x1c7622880ab0ba1) (w 0x25ba392c0a513dd 0x19b2397c0050152 0x19dc16447318c36 0x22de23489188e83))) (q (q (w 0x24662e8846b0ba9 0xff4509c03d078d 0x31c30e4a2b8806 0x290e0b180cd819a) (w 0xd9e1b383610d31 0xd4a53cc0e1000d 0x20fc2fc4a7b91f6 0x187435f483f86a6)) (q (w 0xa3407082d894fb 0x2a06226849a94ff 0x2a0e02a836907e5 0xfd2542c8fb069d) (w 0x8742d54a878d6a 0x1212545c59b1513 0x4f42724a8d8186 0x12540508006951f)))) (q (q (q (w 0x1874355836e9523 0x2a5621584949527 0x1c9234ac69506a5 0x26b421c47258156) (w 0x2a5e06e8494935b 0x115254cc42b09a9 0x2a6e24c8493014a 0x126254ec3750ac1)) (q (w 0x151452c4a9f81ba 0x2a8e2a285929543 0x17cc2fc82a30bb9 0x177606f84988547) (w 0x17ce1e783cd07dd 0xfbc015800d0c39 0xd7c2b04aa587e6 0x1a7436b84f4954f))) (q (q (w 0xfbc01583ac8d3b 0xf0400346d787e6 0x16e41e982149553 0x126210ac56b0b66) (w 0xf342c34aab86be 0x187c37b4aad87a6 0x2abe1ba84928def 0x1392558c8c90a51)) (q (w 0xe442b14ab38782 0xf5c5304ab58ace 0xa4a55bc5451546 0xcc455cc32d0556) (w 0x2af634583529577 0x114a55fc12f0659 0xb62560c4e50152 0xe6c54c4ac3814e))))) (q (q (q (q (w 0x2b161b284829533 0x2a6a397c0ab0e5d 0x2a52563c35906ea 0xa2c16b4a958172) (w 0x13fc27e835c9593 0x166c1ef8a8889ff 0x19740f64a898b26 0x1ab448646498c92)) (q (w 0xa52566c6d71597 0x2b3e16e82db0552 0x122243dc46710f5 0xd72568c435018e) (w 0x1582569c4c50976 0x15e454e4ad58af2 0x15841c78a50953b 0x11bc1ed882094a3))) (q (q (w 0x2b0656084de9043 0x3ce04380f302c5 0x60256bc12d09c5 0x1340464ad981be) (w 0xcb40538292809b 0x18743584adb8652 0xfcc36b805f00c6 0x7aa36bc36515a2)) (q (w 0x16fa56ec6170cb6 0x253256fc73b0e2e 0xa2416e4ae180b2 0x2b9615b85e695c7) (w 0x2b9e302855b05b5 0x2b1250ac0c91429 0xca239fc73f0862 0x1752562c28b03f2)))) (q (q (q (w 0x2fc0af4ae9889e 0xf7c1ec84de95d7 0x2bbe1ed835c95db 0x174a578c28b0655) (w 0xcb2579c5e3050a 0x1c742e74af5827a 0x2bde1bb85608e3b 0xd7257cc467105d)) (q (w 0x8741024afb8762 0x2bfe036840495fb 0x2c0648686ad0755 0x16fc2e2829f0bbd) (w 0x16fe2528a8c853f 0x29de1bb8a7711ad 0x290a546c2df0c0d 0x16da084c1610212))) (q (q (w 0x13fc272450b8a16 0x120c00a836e9607 0x29424c4b05890a 0x29de537837714ee) (w 0x2c1e1ac83711535 0xefc2cd803b0801 0x2be62378af89613 0x187a585c37307f9)) (q (w 0x154a586c25704b6 0x181a2b8c5710332 0xf5c4e74b0f891a 0x2c4e0a08a229623) (w 0x125258ac3bf0801 0x173a58bc44d01ca 0x4fc2734b198bc2 0xec441a4b1b889e)))))))) (q (q (q (q (q (q (q (w 0x2c761d883fc906b 0x1b9a58fc44d0929 0x284c20148399072 0x20c2509c37711ae) (w 0xdc45154b21819e 0x2c9615582909647 0x2782593c28f0661 0x19ac13b49e187ae)) (q (w 0x19ae350872084ef 0x1382594c4a30a59 0x138a595c49b07f6 0x119c22a4b2d888a) (w 0x2cc61998350965f 0xddc24c80a514dd 0x2a40508a0e9667 0x15841cc8872966b))) (q (q (w 0x1c663638718966f 0xc6a59cc37315a9 0xf741ae4b3b8672 0x17e42d88352967b) (w 0x231c394868b0a5a 0x16c6429873b10b6 0x2a7a59fc4310909 0x120a54fc377098e)) (q (w 0x229c1954b418862 0x135436184889687 0x2d1608784d68d87 0x16aa5a3c54510e5) (w 0x1a5a4c5e90322 0x196c0f74b4b814a 0x5bc3a54b4d8c2e 0x2d460fe832c969f)))) (q (q (q (w 0x139a5a9c4c30931 0xce447e4b55889e 0x126c1fd84e696af 0xbcc3e14b598896) (w 0x2d760ff833096b7 0x166a5afc33906a1 0x76c1204b618a8a 0x26443df4b638636)) (q (w 0x2d9e101833096cb 0x18725b4c0790801 0x185a5b5c111022a 0x186a5b6c2490496) (w 0xd3a5b7c113022e 0xcc25b8c33505d6 0x2dd61968b738556 0x2dde23884670b9d))) (q (q (w 0x2dda5bcc1ff0659 0x3540b54b7b8a8a 0x1e42024b7d826e 0x2e06233845096ff) (w 0x2e0e4ce81b50489 0x282a5c2c02b143d 0x11bc4e54b878b76 0x90c4be82449397)) (q (w 0x139405484de92fb 0x2e2e0d585629713 0xf1a5c6c07b0805 0xf641e14b8f87aa) (w 0x2e4e2cd8b918b2a 0xcaa151c66b0545 0x15ac41f466b851e 0x15525cac251107f))))) (q (q (q (q (w 0xbcc2b585f910ca 0x2a8c2a28a8a8bf3 0xa142f185d090cb 0x2e5e0d5823c9517) (w 0x2e6619680a70651 0x2e6e086851d02c1 0x1a5cec37306b9 0x13243b74b9f8072)) (q (w 0x1a5d0c2e5120e 0xf6c2144ba38896 0x2e9e03c8006974b 0x12625d4c5d70c0d) (w 0x201a5d5c4931696 0x155a5d6c7a10a2e 0x91c59846238c46 0x2ebe33382309663))) (q (q (w 0xe3c4eec9d313b9 0x27525d8c49b092a 0x260c1a849d581c6 0x91c0ed83391307) (w 0x27ea5d9c243048a 0xb944cc49fb848e 0x2ed6155834a9333 0x9a44cc4bb7843e)) (q (w 0x266619683310666 0x27fa5dcc2d30661 0x7f442749ff85ca 0xd4a5ddc32d0656) (w 0x11a457748f191e2 0xe34577c4e709ca 0x2ef64f589d1071b 0x2e0c0da818d0415)))) (q (q (q (w 0xabc1484bbf92fa 0x5aa5e0c5d50b9e 0xfc5df4bc391ca 0x4940034bbf9706) (w 0x2e3c2014bc58246 0x61a5e3c9eb171f 0xfc4be4bc985fe 0x21ec24c4bcb848a)) (q (w 0xdea5e6c40310f7 0x2f3e24d8495071e 0x11242ea4bd18896 0x173c15785d497a7) (w 0x83c4b94bd58892 0x2f5414885d497af 0x7f455d4bd98892 0x2f760d782da97b7))) (q (q (w 0x139a5dec3bd1779 0x2ef44c34bdf8922 0x144c3f84bbd975a 0x27540034be1900e) (w 0x261c03d8bbd17c2 0x2ef65d688e5175a 0x40c4d885f90ed9 0x29c5c182d90c06)) (q (w 0x126c1af8b351352 0x6540548495093a 0x1e0449187cb1766 0x144c3f380070246) (w 0x41c4038511177a 0x2eb44c3807b02d6 0xd6c0c8804c97c3 0x842678309030e)))))) (q (q (q (q (q (w 0xb640d486030206 0xba44b489888043 0x17543b689b10ff2 0xec42c884c715a6) (w 0x8dc01087bb177e 0x41c5d98be103b6 0x26a405389230f96 0xfdc0918781166a)) (q (w 0x125424e849b06e2 0x5ac02080070152 0x1f9c5d6898700f6 0x201c2898511177a) (w 0x22a41af85f88043 0x125424e802113d6 0x261c03d816b0152 0x1db428987e7175a))) (q (q (w 0x1365de88070a22 0x2b4c2d9856b1361 0x1a042ce83dd0e1a 0x1fe42a489890b26) (w 0x101c49187cb020e 0x11c42fd85e8846f 0x6d40c782370ba6 0x248c03d87bb177e)) (q (w 0x29c4f5837713a2 0x26c211bc0070152 0xb643018103009a 0x2f840ca81db046e) (w 0x2a43c084951766 0x41c0038123014e 0x1ec0b589230f96 0x844f588a90fce)))) (q (q (q (w 0x14445de8513175a 0x27ea026c987100e 0x248c3e5810704d2 0xfc12081250f02) (w 0x261c03d816b009a 0x201c2888bbd175a 0x1a2c37789468207 0xb7c5e487fb06a6)) (q (w 0x91c045810305b2 0x9145c18241032a 0xddc0268125007e 0x27ac4e8835f1152) (w 0x1f9c03d816b0042 0x201c2888bbd0a26 0x2e0a010cbad130e 0x100c20083770086))) (q (q (w 0x9c42ea87f8809b 0x1db405c89ff04d2 0x7f43e587bb01ba 0x27ac24882010a8e) (w 0x1ec0738b830086 0x2eb44c380e3000e 0x14445de87e70042 0x40e12388070a26)) (q (w 0x65411bc2e511e1 0xddc4f58043048a 0x2e403d82470206 0x39c3dd80dd0eda) (w 0x1f9c01080e3000e 0x201c2888bbd0a26 0xb32081cbad130e 0x1fe4138853d0c46))))) (q (q (q (q (w 0x151c0c782910baa 0x22a41bb8491036a 0x10c3fb89eb06be 0x9043e581950402) (w 0x1ec08189570486 0x1c07387bb0172 0x144c3f3802101c6 0x261c4038511177a)) (q (w 0x7340d84021975a 0x1ef2081c5610ace 0xf7c2d543099742 0x166c57e8592899f) (w 0x188e07180068bf3 0x1002340c3770acd 0xd721c6c405071a 0xddc08147f986ea))) (q (q (w 0x72414a82d89153 0x25a656781b3031e 0x239a4c4c251045d 0x25ca4d8cbad11ca) (w 0x2e520cbc19f032e 0x196c30b49fb85e6 0x8de12882368cb7 0x2eb44d888ab0f89)) (q (w 0x2bf638a85c293ff 0x243e4d883bd121d 0x8da5cac667045d 0x8de4ff819d0172) (w 0x27fe3b785110ed9 0x1ea63d585110f51 0x8448789ff046e 0x38c0038bad01ba)))) (q (q (q (w 0x9c41634237975a 0x2eb411b816a921f 0x1b944e242379362 0x94417286289743) (w 0x10142488a5b0f9e 0x1dc43d687bf0172 0x1c1de89c301ba 0x275401088ab1742)) (q (w 0x26c45d6823702d6 0x27561288a748c53 0x7942c686ff106e 0x27fc1cd8999134e) (w 0x2e420183d5153e 0xefc4d5853b0086 0x22ac08180e3000e 0x841bb8bad1362))) (q (q (w 0x8dc31489a9138a 0x1ef428887ba8dff 0x8601087a89333 0x8437f887b141d) (w 0xddc4e284031332 0x22ac11b86291352 0x283a010cbad1362 0x8de1bb89c5179a)) (q (w 0x18a6233848b10f9 0x1592330c661045d 0xe4424c46ff86ee 0x5cc3b747a98732) (w 0x9444c1487b8eaa 0x8601089869307 0x1124ccc3750205 0x13924d3c21d044a))))))) (q (q (q (q (q (q (w 0x88c2d549a99512 0x26c624e8aaa9357 0x126c24a837513b9 0x27fe1ba849893bb) (w 0x29d60ed833312f5 0x5a40b38b5911b5 0x239c5d68021130e 0xd5c4588b228043)) (q (w 0xcc453a832a9163 0x4dc052816a91cf 0x144c01087f0930f 0x2a7e1de838c8043) (w 0x296c229846909c9 0x2c8e00280ec9557 0xb5a010c021100d 0x2eb616d8ba1909e))) (q (q (w 0x1ffa229c46908a5 0x2942e94bb3833a 0x2efe28c87fc977b 0x5aa5e4c60b0041) (w 0x129c41f4bcd9246 0xf642cd483f85e6 0x1943a34be18b2a 0x15c3a74be380b6)) (q (w 0xfca5f1cbe30f22 0x10442dc4be586ca 0x198e331823497cf 0x23fa5f4c06510b1) (w 0x2ecc3de48ff833a 0x2fae06784849767 0x1eca4e3c3b5138d 0x2fc4a649a5934a)))) (q (q (q (w 0x2fbe20683f097db 0x2f842ca89ab0659 0xe541cb86069357 0x26864d0860897e3) (w 0x7ac32fc61b0cbd 0x2fce5cf824083d7 0x2fca5fac1390659 0x22ba5fbc32d1732)) (q (w 0x5aa5fcc5d11232 0xde25fdc0d5026a 0x15142b34bfd956a 0x30062a2856297ff) (w 0x174a601c2b10651 0x72411e4c058152 0xd7c2b34c07839e 0x302e23484509813))) (q (q (w 0x30360f8870f0659 0x8ea601c2a91805 0x1e22607c1cf0392 0x6bc0404c1189de) (w 0x12cc3b64c13979e 0xe841f74c158ff6 0x30662268bce982f 0x306e27389d30789)) (q (w 0x13541af8a870da1 0x2a1e220835c8da3 0x1ff260ec069000d 0x14f43df4c119822) (w 0xe8c1ce842c983f 0x2e4e0ff8b928747 0x1432610c1ff0b35 0x201a611c35706b2))))) (q (q (q (q (w 0x30143354c259822 0x309e0748494980b 0x30a61e0813109c9 0x30ae2ca80430b25) (w 0x2e1c5800b0031 0x662128357084d 0x1096121803b0415 0x73c0e4818d180e)) (q (w 0x30b62b585b4884f 0x1040a14c2f84a2 0x149401088608287 0x30ce1d087949863) (w 0x138a61ac3a109b1 0x7942c441338266 0xe641c78846986f 0x30ee2bd85629873))) (q (q (w 0x30f60c681f514d1 0x8ca61fc44d000d 0x2fe416c4c41919a 0x311616d82909887) (w 0x51a623c2270205 0xeec20041478082 0x108c03984009893 0xd1c0c883489897)) (q (w 0xd261728a7a868f 0x21be29e886f0e79 0x1d92361c4310d85 0x15fa626c7c3094e) (w 0x129c3b74c4f872e 0x12944024c518946 0x1daa629cc510eea 0x1d8262ac7e90966)))) (q (q (q (w 0x2ac14a4c578966 0x15f262cc2af0b96 0x31543f74c5b872e 0xe844094c5398a6) (w 0x1da425287d698bb 0x124c1c88a3898bf 0x2004252877298c3 0x31962a385d498c7)) (q (w 0xa52633c03b0479 0x31a616d82d70146 0x90a026c0790099 0x1c642e24c6798ce) (w 0x90a38cc431167e 0x22aa635c1d1039a 0xf1c4114c6d9246 0x3844ac4c6f86ae))) (q (q (w 0x31c603a895492b3 0x74a639c2830655 0x138c6124c7586ca 0x1943db4c7789d2) (w 0x232e19c88ca98f3 0x2b924e5c4bf1395 0x314462a4c7b88ea 0x2e0df800a98a3)) (q (w 0x2faa0dfc51d14ad 0x146459f4a578a42 0x29ce2918a72967f 0x2b4244fc51d113d) (w 0x14845164ad18a42 0x1cfe28d873e945b 0x289a521c5211485 0x148c36b4a278a2a)))))) (q (q (q (q (q (w 0x16fe28985be8daf 0x2c1a5a0c5191681 0x14545f74b07898a 0x28ee28a8a3a97d7) (w 0x2f6a5f7c28f1809 0x146c3844bdb800a 0x2f1e03d8bc68e13 0xfca361c5190d85)) (q (w 0x144c1b2840f00b6 0x18543178066980b 0x24642f485d080cf 0x315627484e28c5f) (w 0x154a63ec379108d 0x167c4354c7f8a7a 0x103c3ae4c818b42 0xd944074c838fca))) (q (q (w 0xdec24c4c858fca 0x38414682dc990f 0x322e637837c9913 0x10c3084bc7978e) (w 0x323e01f8bf2991b 0x32462b18ab50afd 0x2062649c40d18e9 0x152264ac80f0ad6)) (q (w 0x10c1024c978b9a 0x68a64cc5950b26 0x1bdc2bb4c9b8caa 0x32760d982da8def) (w 0x1f6a216c3630859 0xb5a64fc7550822 0x2f842d54ca184fe 0x2ff42b34ca38b2a)))) (q (q (q (w 0x2b0e0708ac297fb 0x24aa652c3bf0c21 0x329e0038a791586 0x32a62a585cd09cd) (w 0x1fa2655c0e102d5 0x200c656c7f3167e 0x32c61d0858c995f 0xcaa63ac40f18e9)) (q (w 0xe403f4cb38256 0x32de06f82d8996b 0x276a5fcc28b17f1 0x22140434cb98a06) (w 0x32ee13e8192910b 0x1a1a65ec46b0bcd 0x1040a246878c96 0x1ee265fcb99065a))) (q (q (w 0x15ac2fa4c4d989a 0x33060ff8bf68beb 0x173a661c0a90ba9 0x2f430e4cc58892) (w 0x331e1e08a5a817b 0xcc465d83430659 0x332e05083309993 0x273a666cb0d0d45)) (q (w 0x273e24a849b071e 0x179a667c039127d 0x1c3a668c28b04fa 0x334e19483310072) (w 0x165266ac2890651 0x1d1a66bcca30442 0x191c64d4cd984a6 0x336e1cd84e69937))))) (q (q (q (q (w 0xb5a66ec0e505b1 0x10ac62a4cdf835e 0xec021840099c3 0x339609f8bf299c7) (w 0xb22673c0e717b9 0x301c0c94ce984e2 0xbf40c94c039806 0x294c3714ceb85f2)) (q (w 0xfc02189c294a7 0x33be29a802099db 0x12fc20181690931 0x220602c888099e3) (w 0x1eda679c1f11731 0x1e0267ac7dd033a 0x58444f8cf78216 0x1f6c1d087f299f3))) (q (q (w 0x33de08c8cf699f7 0x1dae06780bf0ed5 0x33f63da81e50f81 0x33fe08781190ef1) (w 0x340628d851d0f21 0x1f22681c10d0ef9 0x34163b3878f0182 0x1dac3b280c10f71)) (q (w 0x1ee648a82308ed7 0x233611888cd07e1 0x203248acb950c11 0x227a5cac7c3033a) (w 0x11245d84d0780ae 0xe441cc881a9763 0x1c1de8c608733 0x206c2e985590146)))) (q (q (q (w 0xd745888475116e 0x274c5d889c30732 0xb2a630c44909c6 0xa45eb4d09819e) (w 0x23ca685c233045e 0x325c19848f3819e 0x296c0a082030b36 0xcc42c88a08992f)) (q (w 0x343609f8b1b089e 0x343e5fc85fd0dc5 0x22ba688c5fd0ba5 0x9441a8447188e2) (w 0x3456172834e9a27 0xb6268bc26f0599 0x2ef268cc28d177a 0xf8c2d54bbd909e))) (q (q (w 0x346e03287da87c7 0x58a68ec0651179 0x1b1c6574d1f80ca 0xd941d088089a43) (w 0x29ea691c3f307e2 0xa2c2e94a7b85ce 0xb944cb89d49a4b 0x2ac0518494932f)) (q (w 0x277e0c889de9a4f 0x7ba694c28f15d1 0xf042cd4d2b8052 0x8bc69582329a5b) (w 0x2d2c10188549a57 0xa2c504888b0c5e 0x2892371cbf90dc6 0x319c5d04855895e))))))))) (q (q (q (q (q (q (q (q (w 0x2e860d78a2597ba 0x69a697c5bb18d1 0x34c61178231001e 0x692639c12b18e5) (w 0x31ac6484d338026 0x7f46694d358ac6 0x7440ea8a2499a7 0x289645f81af1922)) (q (w 0x34c630b86531a61 0x16ca69bc06d1629 0xf4c3814d39879e 0x34ee27789128e07) (w 0x16224aac06b12a9 0x1e41204d3d8dfa 0x35061dd8b889a7f 0x2d2a64bc3c1192d))) (q (q (w 0xef42004d43877a 0x6a446182449a8b 0x351e08a860e9187 0x151461dc1ab1875) (w 0x352e28b8a849a93 0x11426a6c25d17cd 0x90a6a7c5d51232 0x65411d4d51809e)) (q (w 0x183a6aac04f1aa7 0x76c11f4d578196 0x25de2eb8976847f 0x2d126acc4131999) (w 0x117c2ef4d5b89de 0x194e329861688bf 0x10026aec2710cfd 0x351a5d2c823174a)))) (q (q (q (w 0x357e30b8d478222 0x26826abc0c51aad 0x117c2e249a183ca 0x1c8c29f845f8b82) (w 0x358630b861f0c9e 0x358e030805d0c35 0x15da0eec1dd045d 0x85c2db85b5070e)) (q (w 0x1dac3c94d658426 0x263401f838c8f27 0x1b2c25b4d678b36 0x8842cc44b78c9a) (w 0x79418b464d8432 0x35a605c88308d97 0x1a6b5c53d0b89 0x7545244d6d81ae))) (q (q (w 0x23ee47d88909493 0xffa00dc01b0209 0x1bec2c64d6f8736 0xb5a6b8c53d0e72) (w 0x2ba2155c2ab0562 0x6a46344d73851a 0x35de173877a9aeb 0x64a13dc73104f5)) (q (w 0x2afa398c3410686 0x86c1a54abf83fa 0x4826bcc32b0662 0x1eca090c6150c72) (w 0x6541158d7b8486 0x9ea6bec247009e 0x9641a9427b8132 0x33c47c86889aff))))) (q (q (q (q (w 0xcfe343833e9b03 0x562343c0791339 0x15c4604d83806a 0x169e2d385989b0b) (w 0x185a6c3c3650d09 0x18c0904d8985c2 0x2ed4198412180be 0x74a6c5c1ff065a)) (q (w 0x74e1b084a10816 0x36121b0c1f90b4d 0x15c3a24d85849e 0x20646418b289b1b) (w 0x363e2bd85649653 0xcaa6c8c06116dd 0x364e0ab814f829e 0x1d526cac47519a1))) (q (q (w 0x97c1204d9782f2 0x1e326cdc1f11b33 0x2d6c3b24c7998f2 0x30c3b04b5b9302) (w 0x90a6cec47b0ed6 0x23f26cfc2610352 0x11fc26b4da184a2 0xf3450f4da38da6)) (q (w 0x214c6d18856943f 0xb9c3a54da390c2 0xb9c5424da58eb6 0x36a61e085989b4f) (w 0x22426d5c0390289 0x1a8a6d6ca3b1192 0xd3a279c4f309e2 0x369c3cf433b8676)))) (q (q (q (w 0x4646d14da78f1a 0x6746208be49b47 0x31a60d68c689883 0xd4c0ca82df05b5) (w 0x33c3dd4daf8466 0x18945cd4db18fce 0xdbe1c1836e9737 0x244c49983cb09b1)) (q (w 0x1ed26d9c4ed0e72 0x26144084db58232 0x34e31a80d2930b 0x1a31ac25114f5) (w 0x16ac2cc4db78256 0x36ee2ce8c2e9b73 0x47a6dec1c90ac5 0x47e04d86150c72))) (q (q (w 0x64a183c1cf060d 0x35dc3c346158682 0x1edc17387e28c73 0x36fe170861e9aef) (w 0x47608d811d0c35 0x10b6242842d090d 0x136a18ec1e50639 0x64a1d3c117074e)) (q (w 0x67463f4dc18432 0x1f4c0f288109b87 0x371e0d88c909b8b 0x37263ea889f0f41) (w 0x1e3a07dc0fb03b1 0x7626e5c7c700ca 0x16744464dcd832a 0x12cc3f1488d83b6)))))) (q (q (q (q (q (w 0x12cc3e94dcf8ed2 0x374e25987429ba3 0x3ce322863301e5 0x20626eac0570e99) (w 0x1d9a6ebc7770966 0x12943f84dd19ba2 0x12943b84dd98eee 0x37761dd85f89bb7)) (q (w 0xf3c39484650545 0x1cec2b5884d082a 0x3292232c86310c2 0x1514371484d931a) (w 0x377e4af85988dc7 0x126a6e4cdc90ff9 0x4643fe4de18abe 0x2cdc24c4de38faa))) (q (q (w 0x1d4c08c874c9bcb 0x379e0b1815f00ae 0x37926f4c13109c1 0x7944094de586ee) (w 0xefc57f4deb8faa 0x2b1c6a188d695ff 0x2cdc4398c4f14de 0x31a2563c37715ee)) (q (w 0xddc24c4c69831e 0x37be101859a9bdb 0x1f2a6f8c56b10b9 0x28326f9c77d021a) (w 0x20c43c04a0d81ae 0x7442b14df5920a 0x22cc1184df7835a 0x318e63187ec9167)))) (q (q (q (w 0xf8a6fcc0771629 0xd046394225844a 0x31ce15e8d9c87c7 0x305a5f2c51f17c9) (w 0x14446ad4c178a36 0x145e28b89048a23 0x20ca1d3c51d074d 0x148c68e48338146)) (q (w 0x294e13e8a529a3b 0x343228ac51510a9 0x14646914855851e 0x6260c48d649a1b) (w 0x29025f4c52317d1 0x14840844a418a26 0x144e2898b288213 0x2e7a216c5190859))) (q (q (w 0x146c61a4b298142 0x146628c8718973f 0xfc238cc51b1101 0x103c5f24881881e) (w 0x348e01e8aaa986b 0x356e3a984ef0e89 0xb526b2c21d0325 0xa340a14d9d832a)) (q (w 0x37ee2ea84e309be 0x1f1a6fec6b517c9 0x1e226ffc74d0822 0x325442e4e01821e) (w 0x38161b287f49c07 0x328a703c487167e 0xa2400342238446 0x382e0d78c909c13))))) (q (q (q (q (w 0x1f263e484a30f99 0x3292001c00304ed 0x128c3f8427780f2 0x1aac1b64e0d900e) (w 0x383e20b875c8d57 0x2b1a6bac18f1ae9 0x2bdc3408de5039a 0x37960858318958f)) (q (w 0x2962557caaf06b9 0x37ee2248dfb116e 0x19a432a8001034d 0x109411e40018c8e) (w 0x19a63e487d2884b 0x23323e4c4ef0ff5 0xa2466e4e118742 0x38560f881929c27))) (q (q (w 0x377e1df8ddf1629 0x247a70bc28d19b9 0x4ec272491f81ca 0x294c3174e19877a) (w 0x386e1458a230a8e 0x21c6145887113e9 0x257a70ec1391c35 0x9042cc84010442)) (q (w 0x88610083bf00f2 0x2b3a70fc4750ba5 0x2c0a710c2dd0156 0x14943064b038262) (w 0x209637788249c47 0x1e42712ce090655 0x1c942714e27881a 0x198633083509c53)))) (q (q (q (w 0x127425184950fe1 0x34b61008d2c9c57 0x1cb2716c2890661 0x175c0ca82df0a76) (w 0x174c16e82d90baa 0x1934133472d8ad6 0x2d8e3138b629c5f 0x105422d829b1999)) (q (w 0xd3c4308db30cfe 0x2d5c0878d3b0a22 0x216c345833909de 0x562430c8530da6) (w 0xcdc30f42ad855a 0x38c603a88aa999b 0x1842719c0e11255 0x11dc0ac4e358776))) (q (q (w 0xd642338c8688ef 0x335c120445588aa 0x10c46b54c87931a 0x115622a8bce9ad7) (w 0x321a6bfc2f11afd 0x1c942ea4c878402 0x5e43a94e37851a 0x10c0028aaa9c73)) (q (w 0x389271dcaf51c4a 0xf045554b5196a2 0x2ac5234e3d800a 0x1c963928968948f) (w 0x38fe1c783930209 0x2fca70dce1b000d 0xe43084e41848e 0x29c6614e438082))))))) (q (q (q (q (q (q (w 0x39162e689ee9987 0x1412723c53d1961 0xb7c6ce4e49916e 0x2bd401d88aa9b3b) (w 0x270c3084e4b9c76 0x1b2a726c3bd00f2 0x1a2c16e886704d2 0x7943308351032a)) (q (w 0x1e6c29087ec9c9f 0x1e5429187d89ca3 0xce47274d019a02 0x206441f87769c9f) (w 0x39561dd838c9ca7 0x1f7272bc28b1141 0x385272cc7990a46 0x396e1218245039e))) (q (q (w 0x19f272ec5370041 0x14743d0467d9286 0x146c3ee451d8ffa 0x146c3fe4e5f8fea) (w 0x22e418b451b8fca 0x1de40f2833916be 0x1fc412885210f1e 0xb5c134802102f6)) (q (w 0x18ba5afc0eb1592 0x6cc169818f0c16 0x38dc07580fd16be 0x393207ec78b0042) (w 0x213c574478b9c86 0x394407e878b000e 0x250c36540fd8a8e 0x1e2e1de89b88d97)))) (q (q (q (w 0x38401080070276 0x4ec42f40fd81fa 0x3f447080071373 0x1f9207ec5471ae6) (w 0xcc2574c7f10a3e 0x3f45744b5f83fa 0x1c5948b5481fb 0x1dc4704b558776)) (q (w 0x2d5607e8e3516aa 0x38de003828d13dd 0x1e64146844f0e59 0x1fc44a58521000e) (w 0x38d471b807b0c16 0x14865aa802101fa 0x390c4268e4509cd 0xeec5aa852100f2))) (q (q (w 0x3f657480fd1c6a 0x1b9426f84f714d9 0x14862248d730042 0x29646fd813113f1) (w 0x112450480210c16 0x2f3c0738d73000e 0x1f92290c4490a42 0x36e2291c7a10a46)) (q (w 0x174c5e485e90322 0xf0426f84f719da 0x27344ed8b17000e 0x112401085210a8e) (w 0x36ec2cc472d81fa 0x1eca426c3711cb2 0x1c2c426894b848a 0x181c4a48a450dde))))) (q (q (q (q (w 0x1cb42e482d3059e 0xe4676835f0a76 0xdc472c83991386 0xf0426f84f706ba) (w 0x39c40d8b17000e 0x151c4e689db092a 0x3f422480210a42 0x234c073851c81fb)) (q (w 0xbcc34a439981fa 0x122c1fe45218ad6 0x1cb605981588917 0x26ea426c0fd0a39) (w 0x252620d88df087e 0x17524e6c4b9115d 0x22aa536c28d089a 0x29b400380771392))) (q (q (w 0x29b642680fd11a6 0x1e1a5aac5390041 0x2f263e988111c9e 0x174a536cb5514d9) (w 0x113458b8a7f139a 0x1a4e6c021051a 0x252430589cd1bf2 0xe640108a6d0a8e)) (q (w 0x213642680fd11a6 0x281433e8dff0a41 0x41c092803f13e6 0x3404455817502ee) (w 0x1486010860b13e2 0x1c343ae8be70fc9 0x27cc17983530d22 0x307403a874902ea)))) (q (q (q (w 0x27c4134856b0a42 0x843058c431c3a 0x2f3c22680071cbe 0x2134680839911a6) (w 0x104717452181fa 0x249410088c30482 0x17344f7807502ee 0x1c01085210a8e)) (q (w 0xe644698bcf089a 0x3f607e884d1a02 0xe6600281411555 0x14864df8a871375) (w 0x1482132c26509bd 0x14bc5c4467d875e 0x112c48f8bcf0cfa 0x2384010800701ca))) (q (q (w 0x237c5b4452f8a3a 0x50401c86510e4a 0x8449d84e5087a 0x14bc1de88e101fa) (w 0x27245ef83fc8ca3 0xef447080210a66 0xd72297c6510a5e 0x13e427b852f137e)) (q (w 0x14be47080210ca2 0x148a1dbc3b709bd 0x19cc272452f8a5e 0x14be297851c8a67) (w 0x2b02328c1371659 0x1da233ec35b07b2 0x38cc714483f907e 0x14bc70c8007026e)))))) (q (q (q (q (q (w 0x20fc3f1484d99de 0x9743f8851f0fba 0x840ba81770ea2 0x327228fc84d0a5e) (w 0x392c5da818d13be 0x1c718896913de 0x2f3c225817502e2 0x213428f80e711ca)) (q (w 0x182c29780fd0042 0x1d46469851f8042 0x38cc29b8d2713dd 0x2a4395483f81ce) (w 0x1cae0738021107e 0x1a41fcbc90f61 0x1cae29787510e56 0x1044b4853913a1))) (q (q (w 0x1403b88ab18da 0x843a880e70e56 0x264207ec52f01fa 0x1bbc2b585551362) (w 0x14be34787290d16 0x3f628f80fd0a35 0x139228fc0e517a1 0x22ea377c3bd1392)) (q (w 0x8ca395c89104a2 0x26dc3b1475184a2 0x1a3c42487290466 0x6541a985690d16) (w 0xb7416f8561107e 0x13c1fd872f0a96 0xeec22780ab148e 0x5d40b881770e92)))) (q (q (q (w 0x38cc5c4889d02d6 0x386400380e1026e 0x2384010860b0fe2 0x2ba44698cef01fa) (w 0x20fe59980068e5f 0x152c0038a031501 0x12fc4ed8b1d10e6 0x100c01e883f0982)) (q (w 0x3f401088d706ee 0xedc50d40fd8e5e 0x130607e8522876f 0x21e2426c2510b69) (w 0x8429b84e5123e 0x130439788e51156 0x3f428d80210a6a 0x10f446f40fd96aa))) (q (q (w 0x25f401f84e08983 0x1cbe5248c6889c3 0x23c245dc3af13b5 0x137a461c2e7033a) (w 0x2e24003448b8916 0x275c29048d38dde 0x264601080070896 0x26424dbca9109c5)) (q (w 0x148c37788d3075e 0x276c01046ef91c2 0x264426082649323 0x8429186ef0836) (w 0x106e1de839884cb 0x99628e826511c1 0x1e4a260c17d0ef1 0xecc41f451d98e6))))) (q (q (q (q (w 0x20fa291c8d71426 0x992377c8d7077e 0x2a22132c0210a6a 0x1e4e45b8a5913c2) (w 0x84470c17516b5 0x32024c8c26501fa 0x17dc2ec85b70bb6 0x1ca438685750ae6)) (q (w 0x104434786910d2a 0x1d743f2825d1086 0x9940bb88171026 0x9b445645738042) (w 0x16840ca86a10316 0x15d42db85630b3e 0x23a43868569192a 0x104434586910d2a))) (q (q (w 0x1d743f2825d1086 0x12b425a88171026 0x8413281770ae6 0x9940ba87770a96) (w 0x59427144ad8042 0x12b42248711096b 0x264413280fd0f8a 0x206401089e31cba)) (q (w 0x99425a8494895b 0x4f432187d4896b 0x1e241ae89c7020e 0x3f43e28991102e) (w 0x12d421e826502e2 0x112472e84ad0042 0x844f18e5d096a 0x14ba256cae90a36)))) (q (q (q (w 0x1a297c8c30172 0x15ce07e87b3009a 0x674128852f1121 0x2c7a297c0fd0f8a) (w 0x1766132857581c6 0x5d44c0852f101d 0x148c07e82650f8a 0x15cc40c80210a6e)) (q (w 0x12b401085370bb2 0x2e34412868a8ae7 0x1d743d9853d1086 0x203c2b5852f102e) (w 0x15cc40c881304ca 0x5dc29b89810a46 0x9943e284ad02ea 0x1a291c02101fa))) (q (q (w 0x38c290452f8bb2 0x274400383b10ae7 0x17661328df90042 0x4d43a488e70f65) (w 0x1c02780711a4e 0x37e41d884010bf2 0x176e377854904ca 0x176c13285730041)) (q (w 0x37e429780070bb2 0x148c29b852f84ca 0xd72291c021095a 0x12d421e88d3075e) (w 0x12b4010852313c6 0x15cc45d848a8ae7 0x12b4010852313c6 0x13940b384008917)))))))) (q (q (q (q (q (q (q (w 0x1944003416784ca 0x38640b383af06ba 0x1fc45df802113c6 0x122e13284ad0916) (w 0x28aa256c44f1139 0x1fc425f83710a5e 0x2efc24583570042 0x2e54478451b8a36)) (q (w 0x148e07e87c30f62 0x148c3d988c3101d 0x23c40ca8ab5048a 0x13941e28043140a) (w 0xd5c05c816502d2 0x1f140ba8b5b02ee 0x8429a80fd04ca 0xf41e245238a96))) (q (q (w 0x148c47284e502d6 0x12d4224826506ae 0x148e01084bf0a6a 0x1c297c13b1565) (w 0x14d425a844b0a46 0x122c25f851b04ca 0x99225acae90042 0x12d41b8802119e2)) (q (w 0x97472944bf8916 0x5dc0ba875d101e 0x1a291c02104ca 0x8429a8e19095a) (w 0x12b613284b50a36 0x3f41b98b8d0205 0x148c25a848b04ca 0x59c1dd84ad0a96)))) (q (q (q (w 0x12d428d87f10a6a 0x206a07ec021097e 0x182c07e41678ff2 0x35343a540218042) (w 0x2d5401040fd8f6e 0x9960fe8b828043 0x2ca245c3c70809 0x16c70844ad813e)) (q (w 0x1d743f287fd1bd6 0x1ff225ac0211026 0x12fe40987e5173e 0x12fa28dce010ff9) (w 0x846d345239266 0x176602c875c8ae7 0x97405f82e515c1 0x5ec0be87670e9a))) (q (q (w 0x8429545db8042 0x190e02d88cc8bef 0x194651c842b14c9 0x15141ef88b70a19) (w 0xd64282450d956e 0x93c25a468f86ae 0x12d61858c830eba 0x198e010819d0cc5)) (q (w 0x2adc2a283df1c91 0x10ce21984be8d2b 0x845508a9910c9 0x1b6e05186da8ddf) (w 0x298a3d8c2ff196d 0x244a40dc40d0042 0x146c21948258042 0x10ce01084e90a1a))))) (q (q (q (q (w 0x1c2449986ef1025 0x10ac30580210e72 0x10cc2808503155e 0x10ce3fe87e509d2) (w 0x140601086cd037d 0xd4c281c2e50f89 0x9743d988371c62 0x1ddc3ae84b50dce)) (q (w 0x4940b6816f0bee 0x204c1d085010f42 0x1ff440387e5081a 0x14043d08575000e) (w 0x1a5420688130742 0x13a42198509100e 0x1e22219c7fd0fca 0x1ff42748c230ca2))) (q (q (w 0x1d72219c0210866 0x5c421944b582fa 0x5f438c875c8a1b 0x1f94219850d0f42) (w 0x206c40344338ffa 0x14c4219c7e50866 0x14c620687d88a1b 0x10cc403849d0e6d)) (q (w 0x30c2219c0210a1a 0x216a286c49d09d2 0x14443bf46518042 0x23d40af46cd8fb2) (w 0xbb430b46ef8042 0x8471389128e33 0x206e2a289988e6f 0x14a2421cb5b06a5)))) (q (q (q (w 0x8447e48c38042 0x234e0108a84919b 0x3682284c5350a11 0x6743a548e78042) (w 0xa1470a48f18eae 0x23f655f8b4291eb 0x47a489c4691c3d 0x13545cf802700aa)) (q (w 0x1b74359867107e2 0x841d0840f0a56 0xcaa02ac79b0e8e 0x25ba08fc32d11ea) (w 0x10ac24b452b914e 0x126421586d0892f 0x36da368c021092a 0x23d64478af1007e))) (q (q (w 0x2692384c7091001 0x1754310830904d2 0x1c24215873b1472 0x842a387ff0f7a) (w 0x2afc6db88fc8e13 0x264629a860c91fb 0x26663ea815711f9 0x26624d2c1ab1b1d)) (q (w 0x229a4ccc5090866 0x26ee194832d025e 0x7dc4538cb3000d 0x16c6d68754937f) (w 0xd4c34588490462 0xc0c613816f04a2 0x24442e4860705be 0x2bcc0c988330412)))))) (q (q (q (q (q (w 0x26fc0ed87b3092a 0x15643f288f51376 0x182c4cc87d50926 0x264427484330a12) (w 0x1da455889d49377 0x26fe01087db0f6e 0x32c43e089d50ee5 0x1b9c36e88370df2)) (q (w 0xcb40ed88070a52 0x127429d8007025e 0x4ac33545298042 0x10341f945298a52) (w 0x14a44df46f98042 0x182c27488f50f66 0x1f544dd84c9093a 0x10cc28489911332))) (q (q (w 0x14a42e6814e8a53 0x55c21985090faa 0x327c321414f8a12 0x8440087550742) (w 0x8bc16f8dcc8a53 0x1b9c41b866706a6 0x15ec2948c830bee 0x229c0ed81f70326)) (q (w 0xcb41318251003a 0x49c0b6816f0656 0x5e4294401d8f66 0x19ac19680e903b6) (w 0x1b443d9825111a2 0x20043cb83a100ca 0x36f430345298f66 0x190e2bd8c270b96)))) (q (q (q (w 0x2e41288d1d00a9 0x71c0e584951402 0x181c2b185cb032a 0x64c2bd86430606) (w 0xcb4453803b03ee 0x13a4468866b0656 0x742948a8b0292 0x182c3ea87e51516)) (q (w 0x1f5447a87b309d2 0x1945f6405582ae 0xc243cb876f04a2 0x30c4294c0210f7a) (w 0x23d424e87b3137e 0x1ecc4df801d0992 0x132424e8a8b11ea 0x1540ab860b09d2))) (q (q (w 0x53c45b85050faa 0x2644305868f1332 0x763fe85090866 0x293a02ac60b1321) (w 0x2664384814f8042 0x15434784e90fca 0xa2c6c9401d803a 0x10cc28487d5003a)) (q (w 0x10cc3ea401d8ffa 0x11a42378a3880ab 0x91c1998bf68867 0xf5c4944469869e) (w 0x206c3c945cb87be 0x15ac07e46438a8a 0x18d442187bf02f2 0x94442d870b0d16))))) (q (q (q (q (w 0x1943a846d18042 0x1b443f1879f172a 0x5c4010873d11b2 0x744cc86430f66) (w 0x234470d46438a12 0x190c3718cb9162e 0x190e02a801d0a12 0x1832368c02111f5)) (q (w 0x1b8e30586438c86 0x1c2609381570659 0x5ac00381571065 0x9441184127824e) (w 0x76c1018127009e 0x182433387b30e12 0x1943dc41278042 0x80c61f8a388e13))) (q (q (w 0x1cdc3848a3a8f27 0x26fc093852904a2 0x13a43c9849d0992 0x172c2cc81db0f66) (w 0xf7c321850900aa 0x1a54219850507ae 0x49e371868f003a 0x80c6758a031115)) (q (w 0xf5c2cc805506c2 0x190c219850507be 0x7437186950d1e 0x804501401d824e) (w 0x49e010873a80ab 0x18d21b0c02114f5 0x11a41a944338042 0x8431a880488d3)))) (q (q (q (w 0x14a632886dc8a13 0x1e6a2e5c0211421 0xfc44746359866 0x91c6aa464395e2) (w 0x19dc1a981630596 0x1a3e01088370c8a 0x57a34aca0305b9 0x840b1415f8042)) (q (w 0x120e010848282c7 0x582296c0210a59 0x8444d41618042 0x136601084d88dc7) (w 0x135226bc02109ad 0x8424344d58042 0x12260108488890f 0x136a242c0210909))) (q (q (w 0x8445244db8042 0xfc601083f08e13 0xfba1f9c02107e5 0x841fa43ef8042) (w 0x1cde01088c087eb 0x22f239dc02110b1 0x844a647938042 0x202e010880a8f73)) (q (w 0x28da40dc0211209 0x8430448598042 0x1ce601087388c13 0x1cf2429c02110a5) (w 0x84552473d8042 0x222e0108a3490b7 0x2a0a42bc02110ad 0x842f9489b8042))))))) (q (q (q (q (q (q (w 0x22960108acc8be7 0x218a45ec0211609 0x845a248638042 0x21be010886e9183) (w 0xd2247ac02115bd 0x8446543498042 0x23ee0108aea9197 0x19fa482c02119f1)) (q (w 0x844d0467f8042 0x26460108d3a929b 0x24524ccc0211ae1 0x846d149158042) (w 0x23fe01088fe9343 0x36ca4ddc0211881 0x8439949bf8042 0x271e0108d848e67))) (q (q (w 0x3ca4e6c02116ad 0x846ae40f38042 0x1196010846493af 0x380a459c0211165) (w 0x846f849e18042 0x27ce0108e0693e3 0x37d2440c0211101 0x846f34a018042)) (q (w 0x2176010885c940b 0x16c239ac0210e69 0x8443f45b18042 0x28460108a2890ff) (w 0x2182509c0211a3d 0x2e6c42940218042 0x28a6369885290c3 0x16c51ac2410f65)))) (q (q (q (w 0x1b1c2434a37809e 0x1dac28e878c9493 0x1c742f181928a3b 0x23de47b84888ed7) (w 0x1fb61d08d0d0fd9 0x293e0af88311a05 0x166a531c05902c5 0x1bda532c1ff197e)) (q (w 0x29b62dc85b7042e 0x235a53dc05702c5 0x21442fb4a81875e 0x16412e873690a3) (w 0x12ac25886a28e6f 0x2a0e1af83f28957 0x91c542cba10f65 0xd44689834f05be))) (q (q (w 0x2ff40fa854a950f 0x206a548c25f047a 0x100a54cc68b0c76 0x9fc66e4aa580da) (w 0x17dc1e985b684ff 0x2aae20986dd0e16 0x17da557c06507e5 0x32f2558c40909da)) (q (w 0xabe16c8495055e 0x5822bec7a90af9 0x2ec30e47a98216 0x2ad60e78d749567) (w 0x1a6255bc00501d5 0x8ba55fc45d0136 0x6f45eb422f837a 0x8c4049802d0026))))) (q (q (q (q (w 0x199c0b181610466 0x283a566c2a10c8a 0x24c42fb4adf8896 0x2ba60f285a495c3) (w 0x34c2575c1c50ded 0x2b341a84b05845e 0x57a566c83706a6 0x2440af4b1d8c4a)) (q (w 0x36ba048c0bb01ea 0x181a58fc8370cce 0x295416d42af855e 0xbfc24c82af0722) (w 0x19143044b338992 0x2d1609c8b669687 0x18225aac005191d 0x63c2bf4b57906e))) (q (q (w 0x2da612388cc96cf 0xfca5cdc1e51115 0x103429689319262 0x2efe19988cc976b) (w 0x2f2631f86211a11 0x2f461ca838f13f9 0x332a413c253104d 0x2e3c2024bd78512)) (q (w 0x4fc0528c1a97bf 0x2fb670482d897cf 0x64a60ec1ff1705 0x7f44ce8c23981a) (w 0x30ce0d78566984f 0x90261fc08b0851 0x10c42e54c41976e 0x31b621884da98d3)))) (q (q (q (w 0x31ce3ba817f0eb5 0x1eca640c6cf09b5 0x19140b04c8f8466 0x1e46464c9d8d72) (w 0x64a646c2070416 0x112180c3030602 0xef44e48ce300f2 0xfc449c8a728607)) (q (w 0x327664e83f09273 0x58255ec6511579 0x10c426b4cb380ae 0x332e027873a9973) (w 0x3512677c4310911 0x33c39d4cf180ee 0x340616f8abc99f3 0x1e0a681c0570f65))) (q (q (w 0x215a686c7cd0dd2 0x1f2a4a9c82512a6 0x17da500ca01149e 0x7fc2344d1d89d2) (w 0x34ee12e83509a3f 0x12126a2c70d0e79 0x214a6a6c4a70182 0x9742db4d558d8e)) (q (w 0x2af438685f09abb 0x5ec3b445f18e7a 0x361612e83609ae3 0x366233acb1d0ce9) (w 0x35542444b1d83ea 0x364e33b86089b1f 0xfc26ccc0cf10ad 0x18940b047ed8fda)))))) (q (q (q (q (q (w 0x1ce26d0c06510a6 0x1ad439e4afd95fa 0x1abe3578af29b47 0x8f26d3c6fd0e79) (w 0x21b439e4daf836a 0xebc5ce4db38aa6 0x36de20e84010806 0x17da6dcc0ab0525)) (q (w 0x5fc28e4dbb882e 0xa7404a86188a3b 0x19dc1a782c70596 0x182412d8257106e) (w 0xa7430c4dbd957a 0x379e1af886e9b9b 0x218a6f8c2e711a5 0xccc4694df5880e))) (q (q (w 0x37fe29d8db29bf7 0x10c4700c3a109b5 0x1eec3db87c11c07 0x1e6c701879c9c0f) (w 0x1a623cec7910f2a 0x6fc04b845b0056 0x3436989bf1182 0x215c429862502c2)) (q (w 0x209461883850216 0xe161e583a8837f 0xa400681e112e5 0x189442b81610636) (w 0xc6e39c88cf10a6 0x230624f84a10d45 0x1f0a49cc0591271 0x213c5ae4b6596ca)))) (q (q (q (w 0x43c19c87329c07 0x384612e88cc821f 0xd94524ca4910a5 0x84c15289729c2b) (w 0x24407a81c30012 0x260b180f706a6 0xd3c12a82590e31 0xe3c588409186a2)) (q (w 0x138a07ac4010806 0xd3a07bc4df0286 0xe419840098012 0x99a0a1c1fd181e) (w 0x70e633824500d6 0x6bc5a585471411 0xa960fe81ff1592 0x1e521c7cda70b19))) (q (q (w 0x1c665a084871b62 0x1f2a607c2e70fa5 0x239c3d94895912a 0x2d141018ab89b4f) (w 0x3866138888a9573 0x136a1cac3950851 0x116c21d44298856 0x62a70dc4870912)) (q (w 0x2d0c44f4e1d866a 0xcdc6af81609c3f 0x191406582e105c6 0x182439d8abd119a) (w 0xc6419a86169c4f 0x3622714c15d1aae 0x38a442b88591a8e 0x3626304862704d6))))) (q (q (q (q (w 0x38a61df82010b35 0x38be02f80631b11 0xd4c713833705c6 0x389e328868b06a2) (w 0x12626b3c3bb1acd 0x2fc5084a839506 0x9040e388869c63 0x15245c94e3383fe)) (q (w 0x984039806b172e 0x36aa71ace3303fe 0x30c4cb4dab814e 0x2fd61018bf49c6f) (w 0xb2a722c0570f25 0x9446bd4e4985ca 0x23dc5164e4b848e 0x2fac3f24e4d819e))) (q (q (w 0x25fc2734e4f900e 0x9a433f497f89ca 0x2efc5a84e5185b2 0xb4c01c8c67048e) (w 0x1f746b587d69ca7 0x1f863ec87e10fbe 0x239a4a8c9510ffd 0x14643f94d6b8666)) (q (w 0x1d0a28cc8030fd2 0x33842424e59894a 0x397609386c51862 0x397e3fe8dd9167d) (w 0x16e2677c36519dd 0x11dc6684d459a8a 0x254428c44779b2a 0x1dc4a245199006)))) (q (q (q (w 0xd7c24387f0928b 0x218c3058cae99a3 0x1b146688403080e 0x38240738077024e) (w 0x201a657c28b0172 0x36c3058cd19bb2 0x1f82657ccaf01ce 0x146409387170e6a)) (q (w 0x2e42a58bfd19a2 0xb4c65780db01ce 0x1f6228cc2690516 0x182c28c49f393e6) (w 0x1ecc6b58bf48a33 0x3824169851913ca 0x14646b58e3a8a33 0x382409c80e70516))) (q (q (w 0x1eb42528c9293cb 0x2ff43d587630f4a 0x279430587f1048a 0x152c18f8d230836) (w 0x4e428c8e3d1c76 0xa2414580e701b6 0x146670482d30172 0x2e43d08be90fc9)) (q (w 0x2e442b47638a32 0x7f472982448f4b 0xcb23d5ce0905a6 0x1eac6d347ad9ad6) (w 0x1d8c3d949e58666 0x320c64f47638f56 0x41c42b87a09927 0x32be6088824993f)))))))))) (q (q (q (q (q (q (q (w 0x16e2668c825100d 0x1bc440785550456 0x1944093873b0e16 0x101c2bd87a106be) (w 0x10c6718193080a 0x2e413e803b03ee 0x1eac3d987631c12 0x1eb2691c5690a32)) (q (w 0x365666884071392 0x38ee0a0812f1849 0x1ecc3058d950f5a 0x1eac3b18e091a46) (w 0x2e464f832c8f5b 0x98c07d4c9f8406 0x2574022819300da 0xddc0758c9f0642))) (q (q (w 0x37bc11285490aca 0xa2c10183bf0b32 0xb4c167827d0512 0x14643d587631c12) (w 0x32f458740fb8f5a 0x1e82112ca5b0732 0x272471d840712a6 0x3342131c141025e)) (q (w 0x123c3038477184a 0x10143088225080e 0xec01a804319c6 0x158c167827d065a) (w 0x3ec13187ad0a96 0x382428c87630c16 0x279414580b905a6 0x27141df854a81f7)))) (q (q (q (w 0x19cc4d542258d02 0x103462f42638406 0x1e243d487a084fb 0x2d0c3d442cf8faa) (w 0x11de05c8e508733 0x2baa28cc2510b71 0x9443304387870e 0x7244b681928ec7)) (q (w 0x1eb60d78bfc8f57 0x29e413b8201127d 0x390a13bc07b01ce 0x27224a9c03f127e) (w 0x10924f2cb550116 0x1e82212c1930352 0xf542014b0f8e76 0x1e4c3cb43d5880a))) (q (q (w 0xd5c1e3481d903a 0x11de23b8856878f 0xb6a64fc55d14a9 0x39424d4cbd81f6) (w 0xb72691c377089a 0xa2c5de8d190f56 0x2a457889f70436 0x37fc6874d199a4a)) (q (w 0x34963ee87e30ad6 0x64c6698d19000d 0x27b469282f90bfa 0x34960e481950516) (w 0x24046cac6d10f65 0xb7c1688d250516 0x2f5c10d88329a4b 0xd4472087b29bff))))) (q (q (q (q (w 0x57c31d868b1a26 0x1c08381390f22 0x2e41458bd70662 0x1d8e3b187b29c7b) (w 0xccc71e81db054a 0xa2c69282d9032a 0x394641980069c83 0xb647208e539222)) (q (w 0x23aa692c28b1a4a 0x3942eb87d7094e 0x394c19980071a32 0x1f62475c7e30516) (w 0x2adc0af8ced16de 0x121a720c0b90f22 0x390407387d7094e 0x1b040d3835f0cae))) (q (q (w 0x3c2a688a10c76 0x19842a3868b12f6 0x1ecc6878d1304a2 0x1f8c47581430406) (w 0x6e417d82fd0ed2 0x38f40ed821b0326 0xb7c72983330562 0x34944fa8ac90172)) (q (w 0x37ea0a1c28b057a 0x69e564864305be 0x91c5aa82510f65 0x1e8217dc68b06a2) (w 0xccc17d863b02be 0x2e409c81070c86 0x151c2488a0885f7 0x64a330c4050c22)))) (q (q (q (w 0x19840d6855f14a6 0x86c01d8043080a 0x69c17d89f71446 0x86c3d541a78c86) (w 0x334c4f6421b93ee 0x1014687855f0326 0xac410d80410072 0x69c16e82d90392)) (q (w 0x122a0d3c28b0c86 0x1c3c43889350abe 0x72415981930b8e 0xd6c16e821b027e) (w 0x1c68c85fd115e 0x1e82158c28b05b2 0xd3c345863b02c2 0x4d415882fb809e))) (q (q (w 0xb7c199821b020e 0xb7416c81a7000e 0x13c39542b18516 0x21c42af8bdf05be) (w 0x33cc562813f0f66 0xacc0c982b115e2 0x6540d380071a32 0xa2c16e82d90392)) (q (w 0xac614582d91a1e 0x1e82159cb4b1411 0x8d4332862502c6 0x8242c88611009e) (w 0xa940ca81ad0f66 0x38450180b91592 0x37fc0c98bd703b6 0xacc0038d19056e)))))) (q (q (q (q (q (w 0x122e0d382b11ca2 0x184451e842300f9 0x1f610485450b22 0x1f472d804f161d) (w 0x17f42f4860d06b2 0x37fc15b848b05a2 0x1c68c8bd701c2 0x2e472882b31406)) (q (w 0x1f60a181a70562 0xb6416e821b15e1 0x128c46141438516 0x86e65e82d6834f) (w 0x3942158c83302d5 0x37842a342b38c86 0x1e9a245cbd30892 0x145de4661954a))) (q (q (w 0xbde17b8a0c8e57 0xeda33ec3df0cf9 0x145f343b79276 0x228601c895290e3) (w 0x309a457c07b178d 0x11ec38c48eb8272 0x24ee0028ab88e33 0x23aa4a9c21115d1)) (q (w 0x37c59948eb80ea 0x280e0ff89aa93db 0x1d724f0c5eb13c1 0x5cc3a64a0d82f2) (w 0x28f648587b29447 0xd4c4488a53848e 0x2ba60a08b5e9573 0x3542587c2e70f19)))) (q (q (q (w 0x2cf42004b33848e 0x38143f34b3d9046 0x1db23f6c7ed07e6 0xe4464f4b5f8182) (w 0x17662ec87a08723 0x1fb25decdd910c5 0x25446d947ed9b46 0x218a401c7ff1006)) (q (w 0xf45774bc79906 0x1b6c2e94be78072 0x11ec6ec852c8db7 0x320e17288d2984f) (w 0x135e26b86cf02c1 0x1eea367c5ab14c1 0x12fa64fc76d017e 0x1f4a65ec7a11bc6))) (q (q (w 0x2e5a669c76705e6 0x1eca68ccb8b03a2 0x4643e34d259b36 0x38026a8c7910fb2) (w 0x38c43e64d9b8232 0x1e5c3f987bd0ede 0x24146f981609b67 0x113414785d4920b)) (q (w 0x37ce71887689bc3 0x1ff26ffc00500fd 0x1f947278c5d98ba 0xa6e14d827a9c03) (w 0x17c2702c2cd0596 0x2c3c3cf4e3d84ba 0x303e60787b49c83 0x393e3cc85f50f3d))))) (q (q (q (q (w 0x1f1a0dfc4ef037d 0x1e443ec87b71be6 0x394616f88d29be7 0x1e5a729c25d0e8d) (w 0x373c4fd4d1b9a36 0x27ee3ee87690fc6 0x1f526e7c3490ed1 0x2e9c1224e5b9286)) (q (w 0x398e03681829cc3 0x114e272845309cd 0x35962c98d650b35 0x1dc2581c3bd1605) (w 0xf044db4e658186 0x22924dbc8750892 0x70a733c3ef079a 0x1d2446641c38402))) (q (q (w 0xb410686489cd3 0x1e7a324c319062e 0x39c735c76105e6 0x39b616f82d9196e) (w 0x8263218209111d 0x190e12f82610325 0x319214bc0a3052d 0x3196146844d1a46)) (q (w 0x1bca737ce531199 0x31345b246838d06 0x16c12989ba96cb 0x1f044c788109ce3) (w 0xd9429e8a44931f 0xcb46d583289ce7 0x43467f877c9b57 0x1dfa3beccf70f96)))) (q (q (q (w 0x29cc3a5477f8672 0x214c06786250f6e 0x93c4e64a7390ae 0x33fe0f2873299ef) (w 0x1db273ac17d0ea5 0x36d43dd4e7785ca 0x39e62088d5c9b6b 0x1fd273dc2510b6d)) (q (w 0x1fec3fb87e71ce6 0x39f63be88568fcf 0x235c201803d107d 0x1f8c39a88049cff) (w 0x212c25084f29d03 0x270c00e4e838bee 0x20541b2886e803b 0xb5453f87ef032a))) (q (q (w 0x1e7c07082df1cda 0x1d7e179875e8fdf 0xb8c5b681dd0c2d 0x32468b41dd85c2) (w 0xf2c1e885868193 0x7140de85528797 0xe2c44285b88aa7 0x284480438b8712)) (q (w 0x12f424a4885851a 0x2ddc5384b6d887e 0x1f3a538c43f1232 0x1f025bbc7d10a7a) (w 0x128c4314c1f983e 0x1646fe86409a2f 0x2e0a320ca63081e 0x7944444dfd80f6))))))) (q (q (q (q (w 0x2be45e8835c9d0b 0x2f464538b5c95f3 0x166a726c04f1c99 0x2dfa446c593111a) (w 0x20fc1bb8e87877e 0x15842ff8b369d13 0x2dec61c835c9d17 0x111427f8ad696f7)) (q (w 0x41c1348b9a95af 0x10c408c84da9873 0x3a3e1238d009d1b 0x3a4612780571599) (w 0x1ff2749c6010435 0x218c6904e9598da 0x1d2455e4d2190a6 0x17e61d885f89d2f))) (q (q (w 0x281a74cce910c11 0x3a6e3bb87a11bc6 0x50a74ec25d1399 0x28246a780a9014a) (w 0x4fc7164a098516 0x338c2cc4e2d800e 0x2844d94e9f877e 0x1e41324ea1814a)) (q (w 0x12c671804484cb 0x12e03689c90766 0x180e70b8603162d 0x1eca70bcb550f65) (w 0x13946084ea380ea 0x94451a4ea589d2 0x396c4694ea7848e 0x3aae12e8abc9d53)))) (w 0x218a4ecc18f13b1 0x39322f8c2510be2 0x27e452c4e4d86be 0x756ccc3089e))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,17531416866987303042629638),(4,6491079259499060025380001061978122),(5,1188999232510689289),(12,123159329751184),(13,65289410679054060817121425),(14,8966113033551817031834),(16,53332421337117),(37,936862535705043083),(38,7933036814229268979851),(42,8670938089180433309847),(51,23575750664013640577925126),(62,133603213631566),(72,1747572585400860689),(94,15089576277628300705802),(100,11437373171306787553299),(102,1842020078430904330),(105,118477903405421912725274630),(121,1072082975572320985181528924174),(122,995414828620832910),(123,66499000698567076326113426),(125,1121499123834839191),(126,13577731479838690967606),(129,1040455772025569454),(132,15090724729618677604366),(135,50031738830877),(142,1824007880823758854),(143,8965964399368870363290),(144,222853085496267777941774155791),(147,420),(153,990912328639144093),(161,1094477526070411414),(163,8043694749126906568850),(167,6510313551),(175,157232243359766),(176,157232243359758),(177,157232243326990),(179,73450766923757856256327884),(196,13578425000093626638381),(197,222104838832168),(203,31131758528153741401669642),(211,1585333595798208599),(223,436899195593678877),(225,8670757939147554734219),(233,436896997912944662),(238,117276946601783268303298598),(245,17531121683048928624328710),(260,73450877464594764998754476),(266,911160442831256890379262885960),(269,1121499123901980838),(272,129206509232267),(273,1067482319471222954),(274,73148535450834849361936523),(279,11142090152090762821673),(283,1040449725315334286),(287,792729752825872427),(305,129207784398987),(306,8486434621845811880075),(309,17833685210871661313736710),(315,8670902060383414247575),(317,34456525915544701768908806),(318,7896134288640320413777),(319,968375087236817043),(331,1089973376620322967),(333,34456525938062699905761286),(335,112443752355270242096283730),(337,930967483754975380807849967688),(338,73449143452635238231269527),(341,103916131229862),(342,66497856869826268782346380),(343,616567288136468207895427080342),(344,6936818032266620067982),(345,1094478076094898327),(359,1288131758613823502),(379,100617461899411),(381,711647360232914970),(384,136901614207129),(385,8080610766818475344011),(387,1116994424628740273),(388,8265118744350733107257),(397,264937304471315608136696676370),(398,94904624852840169098043423),(413,175925618974749),(415,2250764014361208225820),(419,12685099164),(420,3691380761),(426,220457719136328),(432,8120623152),(435,26297235985448724523532298),(439,12027736552154121953286),(450,12175256457150223441930),(451,36271648864106050285371436),(453,3283880773225885605902),(454,986402131404865678),(455,58830449360938),(456,15637995687),(458,1008925627570028688),(460,32437673631758),(465,27506272503543844001349638),(467,12765628834200420605963),(475,1053963273782313099),(483,1053962173196869770),(485,1630361895557537869),(490,113813212414094),(497,102816485187731),(503,1504246261309063238),(504,1504246261309063182),(505,1504246261309030414),(506,1504245711217672206),(525,8929210537655454359691),(526,116562259992721),(530,70729023460508926341406892),(531,1053944579802652841),(532,1558361475654434842),(534,6936839127603273488371326264623110),(537,8120623151),(553,8929210537655118545042),(554,73148498570861901555875986),(559,112443752355270242096021554),(562,544998233987620952),(564,1441254696841199672),(568,136355885293753),(571,6789226010846232305690),(577,1540279456911474758),(578,1540279456911474710),(579,1540279456911376406),(580,1540278906820018198),(581,73450877604221746274427030),(587,972895727079022663),(597,1837521980254421017),(598,954879131560116373),(602,15100780560),(603,36271058496239748084465688),(607,12766200861180407021594),(608,1013396787307986972),(611,119311441690777),(615,15906611372),(618,1558296054712647754),(619,3394610782210705539086),(620,1558296054712582170),(621,1558295504352788506),(624,38884381549102805915778324874065657998),(633,1837521980522823709),(639,121510733349021),(640,29319845736435871566487583),(641,12214280217),(644,1117015859333095471),(645,194071050715184),(646,14832836705),(648,12765583798204147130397),(649,12987624833858474352727),(650,1585333595798102089),(651,10551974491763392094230),(652,202317119488047),(653,119857236893723),(654,8301998703555718029335),(655,8486488680436113793171),(656,8302003220902327795859),(657,15385638519647163351066),(660,353),(661,8966171564951662182538),(662,193520556769360),(663,1058466873409265803),(664,981897974974726225),(665,8670987649120252543115),(681,1612345298024603689),(696,13208413748962376736809),(697,1116992773749702686),(698,1094493471136538771),(702,1049465171444301974),(715,8670987641972487217325),(723,1058458625931321514),(728,66526963761208),(735,12618009843415447429145),(741,50583642456090),(748,86871082917903),(749,68008940249226887129653279),(750,972895730301067417),(760,66526963695663),(761,1504253408134668358),(762,1693419988130259000),(763,193520556802128),(764,71032730763038616022532234),(769,1121529912307933331),(772,432),(775,213856219643910),(776,1035945575932575886),(777,216055242899462),(778,851283145454321821),(779,213308745809960),(780,34456525915544702910005266),(781,222652312666118),(782,224851335921670),(783,224853617901608),(784,3449143),(785,118208171532426),(786,3514655),(787,3547451),(788,977399330801049742),(790,3350797),(791,1117026313418735794),(792,3514641),(793,3547409),(794,8634058098081557733406),(795,3514649),(796,1116992773615460380),(797,3383583),(800,31133418915283601272782865),(801,98967926202513),(802,3547423),(803,216057524879400),(804,6368939076971017257972522568499240),(805,220455571390504),(806,129206173704365),(807,3187043),(808,413),(809,162181455118376),(812,3350823),(813,164380478373928),(815,164378196393990),(816,7674777888649368551563),(817,463901001343385614),(819,3547439),(820,9150593984536695742522),(821,1094478076094660755),(823,2892087),(824,3383643),(825,129207784136843),(826,170976138706966),(827,3547447),(828,36269877760486248263516184),(829,3350841),(830,1090001416650145997),(831,32989308665882),(832,1040455773166624934),(833,12802558334100885135386),(834,13208332681418425950255),(835,932341341543014539),(836,1288077325875011610),(839,130872677099352133174812694),(842,968374537145335946),(843,3187015),(844,3099395317538511470598),(845,3252597),(846,3431499767861029175324),(847,3318087),(848,222656742391880),(849,224306009833544),(850,3318091),(852,396364600662482975),(853,15052930516600733884422),(854,3187019),(855,9187573026233292906634),(857,3383631),(858,3481935),(859,3514703),(862,3187027),(864,3383639),(865,34760011924705551143452694),(866,3449175),(867,3514711),(869,11585257898659300130863),(870,856720401243413320762238025787),(871,8670987648019868516524),(872,458799),(873,3514715),(875,465561775549407417097021457150760446427167),(877,9003105598140916899991),(881,193520556769297),(882,120410416439442),(884,175925820325917),(887,2066283055127776673814),(888,3449191),(889,11585073225236054728730),(891,36271648864101102147436584),(892,1504255607157866510),(893,3416427),(894,3481963),(895,1044962121573064870),(897,4021867640762111950892),(900,1855549573440340016),(902,3481969),(903,103915594293390),(904,1094495120471548054),(906,3416435),(907,3449203),(908,846816880043695580120248672326),(910,9003105606939157643476),(914,73148498539320759702372502),(916,3449209),(917,134156727279763),(918,4462655056206179551408873255616652),(919,8929264587446643253417),(920,103916399558813),(921,32989308600346),(922,6510280783),(923,355817357991657489),(924,416),(925,2080555022),(926,424),(927,4243215057748501389391),(928,1950089428668399638),(932,11678122033),(936,166029410222094),(943,702645112874147868),(945,95661538492454),(949,616567590146571189319584022696),(958,8043618172539943247899),(959,927827290380279867),(965,1013430326574399627),(969,1771099121151404851214),(974,7018312956572696246439134701535258),(977,6715398548333900587023),(978,10133692442),(979,7674777888649368551568),(980,1288061931101593614),(981,842274846687944858),(982,8523413693231168676015),(983,119311374598343),(984,1121514516997619865),(988,252227969492369422),(996,9150566911255912357917),(1008,7505090787060779112545627602010162),(1011,7261716727097430492021553269260367),(1014,70730646931632084994351118),(1015,41209779991040946752872336182506627102),(1020,1040449725651321031),(1025,73148646198862627717513254),(1029,436899747295887408),(1037,1288061931101593622),(1038,4543690602109528456742335236194318),(1039,1504255607157899334),(1040,14832836817),(1041,113813011112078),(1042,6510313552),(1043,1360112928807968785),(1044,2629919),(1045,1117019166458323040),(1046,9150621011629736509529),(1047,1058466873409683663),(1048,1288079525166702614),(1049,103366643605651),(1050,1058459725644046478),(1051,3547457),(1052,23689887792),(1053,19260702768),(1054,102816283074587),(1055,1040450275608486026),(1056,129206509461650),(1057,1441288232415461424),(1058,8264979067335235330075),(1059,1094503917638443206),(1060,3383599),(1061,1585320401054597151),(1062,202317388120111),(1063,12013723786),(1064,157786428899408),(1065,428),(1066,8966176086144348250259),(1067,2080587798),(1068,30790016974870),(1069,123624987840968476690931730),(1070,66527433523256),(1071,932332544376094859),(1072,50029859676174),(1073,6510280784),(1074,1094503917571113162),(1075,3383611),(1076,711647912471961630),(1077,3099395317540793450536),(1078,3481959),(1079,517972787932479526),(1080,8634062628076712550547),(1081,1117019716349132998),(1082,1094495670428688586),(1083,12013756554),(1084,13624295567),(1085,1008893734148046864),(1086,977397681265098894),(1087,66527366348848),(1088,12322861933837510909966),(1089,4021867631414115401768),(1090,8966158051953823932563),(1091,1058448728514674830),(1092,11142297321521979711530),(1093,32438948806682),(1094,71032730740451889146880014),(1095,1094478076094898346),(1096,21475295279),(1097,2482463),(1098,11806898094157930905656),(1099,101167352135703),(1100,108205613165563492789141574),(1101,12322888955985366491143),(1102,990912328638914707),(1103,1288079525166702606),(1104,7896138809287613046923),(1105,11142315338119512449038),(1106,6774587278111916776881606179225670),(1107,133603213598858),(1108,8523413693780991590574),(1109,968374535870169230),(1110,1396182408629731366),(1111,579425459663930110099156361354),(1112,8634058129426230091926),(1113,1771099123350428139534),(1114,10551974489564368805902),(1115,133605831188693),(1116,2629947),(1117,8302021240799134081227),(1118,846849518089030855946956030024),(1119,1044962122311065775),(1120,1837521980254511180),(1121,193520556802136),(1122,87420973473838),(1123,3514721),(1124,2892097),(1125,3579082725449796026397),(1126,491568),(1127,3416379),(1128,12550643867),(1129,491576),(1130,1013431426891784399),(1131,1040449725382910154),(1132,3481903),(1133,113810124980367),(1134,1396217593001721878),(1135,123709286916303),(1136,1117016414861123641),(1137,120407194820754),(1138,14698143899),(1139,491567),(1140,3383607),(1141,842272098110136459),(1142,29058629680),(1143,2629943),(1144,8486322008206566809616),(1145,10588822941716789379103),(1146,63779392733266),(1147,1292580927314640918),(1148,1292563883072307222),(1149,1288059732078313497),(1150,1094478076094832797),(1151,463901001410535438),(1152,1040432131183337622),(1153,9150593984536427307062),(1154,10552519497145680912398),(1155,1117015865104793657),(1156,1121496924475826326),(1157,932341891634380959),(1158,213310893555784),(1159,11437499272096421175334),(1160,103366643826827),(1161,133605495578802),(1162,26391433527334),(1163,1589797059895279630),(1164,133605831123122),(1165,986391133402873998),(1166,102816082649234),(1167,986407080079843475),(1168,102815008776330),(1169,12550660251),(1170,788217356300238987),(1171,842269348257251467),(1172,1062978718233223343),(1173,932341340804694166),(1174,1094504467595583658),(1175,120407194820746),(1176,1589814654229069838),(1177,3416411),(1178,1094503917571162290),(1179,968388282987126926),(1180,2951834876848101343249),(1181,73148682898672905106964619),(1182,1044962120432017583),(1183,1040432130981970062),(1184,64685206127272410331078795),(1185,10469482555),(1186,7637794315864481456267),(1187,1612355193964904486),(1188,8966131047950527881366),(1189,93469629595694),(1190,481918149437308975),(1191,8633787858466026315806),(1192,8634112177563386011744),(1193,13429720619805338624043),(1194,842269899086766219),(1195,932347939015483531),(1196,842274297670262931),(1197,842274297670213779),(1198,129206173802669),(1199,15906513068),(1200,123159598211216),(1201,120410080493651),(1202,846779546565034131),(1203,8486484158686758821927),(1204,73148498426729119146492050),(1205,113812742193233),(1206,102816753819802),(1207,8633918497494601515146),(1208,136355885252797),(1209,1918659564040838266886),(1210,32340684347767820887670790),(1211,1693488165703065656),(1212,1612380482732572742),(1213,270242369075757070),(1214,8633913992245169733770),(1215,8265127745504016564378),(1216,136349642858551),(1217,270248416389709850),(1218,9150639005139001606187),(1219,986404327542382734),(1220,166029410254886),(1221,1058466322848465038),(1222,129207784038539),(1223,11807033228536776048688),(1224,53332421509149),(1225,1058448728581857422),(1226,986406529451647123),(1227,247725470450393110),(1228,517972787932512298),(1229,990912328639144083),(1230,96218677321870),(1231,13355960682153647882282),(1232,3579082731498989117471),(1233,986391134678106271),(1234,1121523314097250473),(1235,8744666513181148037259),(1236,1058470171944501402),(1237,1058470169796755610),(1238,34457559077345613054541842),(1239,8264825944947636494359),(1240,118207567044679),(1241,1058466323049865370),(1242,7416487435123968778406),(1243,8966176086696251818199),(1244,986402128519151755),(1245,255041945181199821217651351566),(1246,972895730905194646),(1247,53332421484570),(1248,1117027410178801816),(1249,1094495120404332698),(1250,1040449725315760270),(1251,270241818246037521),(1252,114363102093451),(1253,1013431426891849943),(1254,3959816221),(1255,995413729243398294),(1256,936862535503962271),(1257,120410617782426),(1258,175925551816729),(1259,517946946456313882),(1260,12148154512),(1261,123709622509772),(1262,8523382168583801094294),(1263,136351858401432),(1264,126451958087736),(1265,123709890977992),(1266,932341340536184971),(1267,8560329705972183711912),(1268,1914056233065988110),(1269,932356186829086879),(1270,9187568546275447464089),(1271,1035928531555958934),(1272,66527366414392),(1273,6937153602761000305435512970862614),(1274,1094477526070509718),(1275,1094477526070542490),(1276,1094498968963555482),(1277,74961887246206007857758255),(1278,1058466322915647686),(1279,1040450275608436886),(1280,10552519497145680912406),(1281,1058470169796796570),(1282,86446239720610822038478870),(1283,1288077324264357913),(1284,8966135553199758074039),(1285,133056142303399),(1286,10537345040),(1287,1040449725517127830),(1288,50031738740758),(1289,1288072927291629590),(1290,1845914700889494800027449255190534),(1291,127007620407462),(1292,1099011915513651410),(1293,8634067138824709456076),(1294,986391685037965471),(1295,32039965665507386935296006),(1296,936862535235395729),(1297,837756952133451792),(1298,1117019716348993711),(1299,193520556769359),(1300,347),(1301,8634058125577939419334),(1302,1288077325875011598),(1303,1094503914618118315),(1304,56221766037669437796352171),(1305,8301998703555785187474),(1306,96768432914478),(1307,792726998207307791),(1308,8486475169637500305608),(1309,193520556802127),(1310,932341891298746414),(1311,8486331036855090659496),(1312,1585320401323089937),(1313,15090724729618677481482),(1314,1612355193965133894),(1315,116010826260627),(1316,48384350666774),(1317,1121523315976364201),(1318,1121529913046130869),(1319,10552375365460568563734),(1320,8560329705974532849870),(1321,932338592024764462),(1322,128108541313191),(1323,12617969311018801094687),(1324,1117026313418997970),(1325,986403780672577675),(1326,11437373169657520209951),(1327,73752592536779443454320793),(1328,8707921672962785788108),(1329,1288072926217814033),(1330,581900130816564151434351984796),(1331,12322888965331752706122),(1332,74961924229792541808378024),(1333,74961924229792541808378029),(1334,7464223870583803410796113511710760),(1335,1040450275608510671),(1336,1094498968695120010),(1337,7600878292671192621082),(1338,851274341038809102),(1339,1040450275608494287),(1340,100615985488010),(1341,1288055334031769617),(1342,186368428949510),(1343,1094475876803010707),(1344,8523382168583667310797),(1345,100953275899617767240359950),(1346,1040432681274703918),(1347,175937364090940),(1348,129207784677578),(1349,1121529913046163637),(1350,1121530463204868153),(1351,990912328102273183),(1352,599232802376341099175820443793),(1353,30830486416546749686562822),(1354,118761684885527),(1355,972895731106177177),(1356,1445687918059560982),(1357,8929206035155875692742),(1358,1121523315976626377),(1359,986402128183541899),(1360,9150679564477508780242),(1361,1094504467595583690),(1362,936862535235281035),(1363,127558852821063),(1364,129207314768018),(1365,226505905512496),(1366,1630361895557636173),(1367,12322785372643577421855),(1368,1585320401255915597),(1369,15089576277628300640262),(1370,8929061901823307538601),(1371,963857191877664907),(1372,1441265691621843000),(1373,8929066404872709161106),(1374,458800),(1375,28110587807869520008265734),(1376,8929215044004330766538),(1377,828762947421692051),(1378,8966176069101918019757),(1379,9150675058678522634447),(1380,1094477526137757862),(1381,181974812164168),(1382,1950085030084861966),(1383,8929061901822569136274),(1384,12618090908207934595091),(1385,136903762043084),(1386,1121523315976511686),(1387,986405429805555859),(1388,8265109719557682200727),(1389,8929070911221921120426),(1390,17531343052985563827470346),(1391,8523382168583599734931),(1392,184174707966032),(1393,842273746773524627),(1394,134706416484541),(1395,75264229494205337832972438),(1396,986391134678147211),(1397,36271648864101102483046444),(1398,130306826453197),(1399,986403230916870298),(1400,1094478076094898330),(1401,1121529911972421813),(1402,986391685037899935),(1403,1044962122311327951),(1404,1058466323519627468),(1405,1058462474557808840),(1406,63779392602162),(1407,1058459725174284427),(1408,32039633624114613744893962),(1409,986402131270672523),(1410,6125540257300004097690147737665578),(1411,9187568539678377894089),(1412,1058470171206344843),(1413,1040445877025063113),(1414,27447951409),(1415,819742001720664094),(1416,121510599155912),(1417,8966176086144348250251),(1418,1058460275534053515),(1419,1094493471136735379),(1420,1121529913046376658),(1421,1094495119531794579),(1422,1058442131310518414),(1423,15975704609030874193934),(1424,10551947485560669921311),(1425,963870386017198219),(1426,851282596369686674),(1427,1094477525197996179),(1428,10403111055),(1429,544759813907237043329574289551),(1430,990912328840200339),(1431,1089990971155439762),(1432,21476384945),(1433,96218407903247),(1434,1040449725315375251),(1435,1117019716349272262),(1436,1121523315976560841),(1437,1414162721406165018),(1438,1067469673812541582),(1439,12618090910408166268950),(1440,12618090910408166268998),(1441,287),(1442,1058448728715944075),(1443,9150679564477508681926),(1444,1117027413668823244),(1445,14161207434),(1446,32038674276311596202786826),(1447,819742553892372496),(1448,846779546565206170),(1449,1013428126947156118),(1450,96768768565387),(1451,321),(1452,66196621656182437750923407),(1453,136351656902713),(1454,1058448728716075162),(1455,8043465012764586795031),(1456,1094503917571096746),(1457,130872714015405558066536474),(1458,931005871429888218025383362614),(1459,136355079848117),(1460,1450044),(1461,1842004685268148230),(1462,1094492921246458006),(1463,1824007878944710662),(1464,175925820301337),(1465,851283146058317978),(1466,102816485294234),(1467,8634112156672665083962),(1468,1058449279075868826),(1469,1094503917571219660),(1470,986375739837407374),(1471,932356186829086859),(1472,981904030141407378),(1473,1035927981598785678),(1474,32039412254177976394047494),(1475,124807925784691),(1476,120960977551507),(1477,1044962122311000233),(1478,936862535235526815),(1479,70730204160228680669446282),(1480,71032730812578762820239498),(1481,71032730812578761746538634),(1482,9150620988537844391975),(1483,1040428282691272873),(1484,103366643761299),(1485,481917599077490714),(1486,1040448076048335047),(1487,12765628834750780792858),(1488,1040432681274704047),(1489,120410953375882),(1490,8265136754352538648718),(1491,113811198722191),(1492,1121523865061097589),(1493,118761685827722),(1494,101167352037514),(1495,1950085030084952078),(1496,1094495120403939478),(1497,8486511180284925698087),(1498,436897547668733966),(1499,103915862761628),(1500,6899906535768877908119),(1501,846779546028163223),(1502,117657945514064),(1503,1548336),(1504,8966135548799832473746),(1505,120407194779790),(1506,10671595675),(1507,113259362132056),(1508,10588822942266880737311),(1509,8633913992245169840270),(1510,102815008735374),(1511,1035946125889749142),(1512,8966176068551356661898),(1513,1094498968963571890),(1514,1094498968963571893),(1515,842273747041968275),(1516,73450582456316567458594962),(1517,8929066404873044705419),(1518,1040432681274695830),(1519,8634058125027579117706),(1520,129207784546474),(1521,927828394320977935),(1522,12322888959833724805134),(1523,986403230782185611),(1524,43433863667734),(1525,1504255607157899278),(1526,842274297670189194),(1527,1099011912359174291),(1528,1121530461661241528),(1529,792729753094414482),(1530,1058449279075737739),(1531,846779546095444138),(1532,9150679559526753444023),(1533,842260551761551502),(1534,1040455773099507878),(1535,1094503917571063974),(1536,1094503917638443174),(1537,842274846889312426),(1538,100949106403997718168330257),(1539,101716571013289),(1540,127008760971335),(1541,995415378779332754),(1542,842269349196808334),(1543,1116994974383554617),(1544,119857237205085),(1545,4361238061868040971532107659731082),(1546,9150566928848098377817),(1547,12322906976431257542726),(1548,8966153565948462940307),(1549,8634062630277010899082),(1550,8671005645374336917646),(1551,8634112154473641828406),(1552,1058470170803527855),(1553,6899893027718841974926),(1554,123159933321309),(1555,1585350638228398160),(1556,1058466873409249419),(1557,129758144512139),(1558,1657391190574424112),(1559,1657391190574424111),(1560,6510313560),(1561,1040455772025577647),(1562,100949106403997718168084494),(1563,13355929156955920621615),(1564,806229552631603247),(1565,1121523315976298665),(1566,614089292400864661346956189867),(1567,1008921229187940529),(1568,6973675500414187045006),(1569,9150679559526484951190),(1570,56221839824645732097507474),(1571,1040455772025569327),(1572,1058466322915647630),(1573,1013423729169260689),(1574,9150548930945954291766),(1575,136355079921832),(1576,1008923974476701785),(1577,1117015867252736089),(1578,120410617364573),(1579,5829855740962542395422),(1580,134704335896755),(1581,128108541386920),(1582,128657490829387),(1583,7896134288640320413774),(1584,1094502817254269082),(1585,8634085150470546735193),(1586,8966171580347039801491),(1587,96768768655499),(1588,517964540790104090),(1589,128104850071694),(1590,12765664862997775466522),(1591,8634058125027780444298),(1592,842269899086880907),(1593,1117016410699268112),(1594,31133418919791602167889937),(1595,1008921775722152029),(1596,7600878300365559554063),(1597,134706416558269),(1598,73450914556265487358607560),(1599,13208386729564038815782),(1600,1292583126337929242),(1601,4026982425),(1602,126457662332999),(1603,129207784300683),(1604,1094475325906346131),(1605,579425459663930110100766834826),(1606,70730646913613845308473515),(1607,1360182748199043086),(1608,1117019716348870822),(1609,123159127916625),(1610,16644882537),(1611,1058472370967634059),(1612,8707921672960638042284),(1613,16322417233370934451429382),(1614,2951834876848101343246),(1615,8043600154838469697559),(1616,828762948898177171),(1617,129207784276138),(1618,8671005660219421343883),(1619,7637780809464249835658),(1620,8634098664021563957402),(1621,824246153319178382),(1622,846818694760842776950768074774),(1623,119857237205072),(1624,13355924648408021327914),(1625,1288055334031802385),(1626,927828395059970191),(1627,968375087236792473),(1628,12765664863547799822362),(1629,842273747646120104),(1630,104580717454789900630212700),(1631,65893947393870761792094364),(1632,1058449279075877039),(1633,133605830647955),(1634,1099011914909573335),(1635,1058466323049701515),(1636,6899906535768945041562),(1637,9596821526),(1638,1842005786659029032),(1639,8523220017004298854539),(1640,15033139280),(1641,1116994972370288697),(1642,846779546565165203),(1643,129207784317098),(1644,711647909250457630),(1645,120410617364555),(1646,968375087236792467),(1647,1040432681274720431),(1648,120406858768467),(1649,114363102224523),(1650,8080516174183870578843),(1651,8523364137141049614495),(1652,11437499272096421175318),(1653,136901614297260),(1654,1094495120404078731),(1655,103367400792108542871592982),(1656,986402681496264843),(1657,846779546028318867),(1658,8486430115490425069607),(1659,32438747373585),(1660,47832447049742),(1661,8265123242997524987979),(1662,8633913996085943459883),(1663,481918149437284378),(1664,1515568),(1665,95659592130575),(1666,7896044219949998620695),(1667,10551947470166701629457),(1668,11437373169657520111647),(1669,6125438744705404038538038238920710),(1670,11806925115755695177784),(1671,1094498966815842487),(1672,1121529911972405426),(1673,21475328047),(1674,175925887426585),(1675,66526963753040),(1676,1040455770481967273),(1677,8265069173412978876431),(1678,193528878342224),(1679,1441281085925613624),(1680,73148277209932459366023190),(1681,8966158069548157690003),(1682,842268247806033966),(1683,118761685672083),(1684,1094498968963342483),(1685,747805852612901954708832616486),(1686,1058470171944280203),(1687,6863017558368784269427),(1688,6125540256393235927987932551790632),(1689,10847144907794660253719),(1690,9150625516330419536014),(1691,1058460275534078091),(1692,1657384043480326221),(1693,21475328017),(1694,1914089222441812010),(1695,932341891634380939),(1696,1058466873409659027),(1697,986404330764066967),(1698,6979977264),(1699,1751932692720738310),(1700,9187573052624927580329),(1701,53330340937759),(1702,12618117929806504124441),(1703,8966135553199758000274),(1704,8043708259925788049435),(1705,792729753094307879),(1706,343),(1707,1751930493697449994),(1708,3579046697203405324337),(1709,8043483056850581823504),(1710,202317387923473),(1711,17833574498879822037737478),(1712,7504788693721075031186426613301288),(1713,1823983689688825871),(1714,1058470170803470504),(1715,1058470171944542347),(1716,1288112512663248927),(1717,1548335),(1718,100615582834826),(1719,936862535235256395),(1720,1013423176392753176),(1721,1094498968963309715),(1722,8929061902373466005673),(1723,1117005969499996217),(1724,842272098311438490),(1725,96768164479022),(1726,3288653839),(1727,175929980952593),(1728,3209985700644520189978),(1729,66497856824778177679360139),(1730,8120623121),(1731,108202661326189092844003375),(1732,146093548989188213104221175814),(1733,8670811983992618975386),(1734,5756032695184325312527),(1735,47834259308566),(1736,14942272553111431372815),(1737,311),(1738,1425464),(1739,1008892638462214160),(1740,47832447049754),(1741,104576031409769848825667615),(1742,824256598410469415),(1743,824254950418817166),(1744,43433863667738),(1745,335),(1746,1116992772810154000),(1747,1425468),(1748,1062978719373934731),(1749,65893393987035604224016527),(1750,436899746691874863),(1751,8486322025807343861928),(1752,8043744286519219970071),(1753,67707889516604968001536096),(1754,8043618185727237677083),(1755,8523382166934332252302),(1756,1089987120515678387),(1757,193520556802065),(1758,513442247115989030),(1759,1842003587367272488),(1760,98967926169768),(1761,108203104088588605979025455),(1762,9150639005135377129515),(1763,9150625516330889363624),(1764,1288149352678932494),(1765,7600896314764337471503),(1766,34456636623030742931537938),(1767,927825091356975152),(1768,9150422813660022513722),(1769,5608458783281008812048),(1770,6862837345655286128655),(1771,136349643186265),(1772,117657945514073),(1773,8486186877131357364311),(1774,71032730817082911062605962),(1775,8670902054335764611211),(1776,1094498968694907027),(1777,119859249930267),(1778,11584825526706189361181),(1779,896279554946818086),(1780,8117553796212875042955),(1781,128655343083563),(1782,1040450275608486038),(1783,1058470170803527819),(1784,8120664119),(1785,65894058065325255210238030),(1786,14026547288),(1787,1040455771018895529),(1788,1058460275534192779),(1789,1548344),(1790,8486434619096563007647),(1791,927828394523099279),(1792,12323479006710718906382),(1793,8670811983991410974858),(1794,6287829244992428595538186706436102),(1795,7018293144695921571928420030791706),(1796,102816619585674),(1797,9150625516330956480680),(1798,123159664599129),(1799,9664471121),(1800,491537),(1801,968376736571383955),(1802,463919145969901590),(1803,96767426256942),(1804,517946396431958042),(1805,846853145309220564801958363154),(1806,1819487788522111016),(1807,50031738740750),(1808,8929174493463661822102),(1809,2031713),(1810,846779546565034122),(1811,355816809846669343),(1812,1058470171138973835),(1813,945838393240854617),(1814,986391135013650570),(1815,23878461900911795373334543),(1816,409860005374976025),(1817,1058448728514699406),(1818,73148683038287243408384145),(1819,391843407506825241),(1820,981871040697942032),(1821,1008909131271200861),(1822,66526426824721),(1823,7416487435122425118868),(1824,1116992773749678110),(1825,1035945575932190859),(1826,1771099121151404851217),(1827,109412029908202684592807978),(1828,1396146123604959254),(1829,11141234737),(1830,7342448203917374709791),(1831,113648177664750485858877470),(1832,1515580),(1833,86871082672158),(1834,1058466322848104590),(1835,8966158060200966676649),(1836,5608458770086332391440),(1837,12483526717),(1838,8080367511959618904086),(1839,846816881224260179240499732502),(1840,932341341542989970),(1841,8265073677016633565323),(1842,8486186877130685997079),(1843,6774587279018832520536411041497158),(1844,11678122044),(1845,1116979579207491614),(1846,9150553435097082044446),(1847,86871082762270),(1848,31133049948876931300974609),(1849,108203325485547936780312655),(1850,1013429773462618128),(1851,981868287690743863),(1852,202317387915281),(1853,202317387923503),(1854,8043618172539943247894),(1855,8523368657784785199302),(1856,1117015866715603032),(1857,123323420545417065324077085),(1858,91277847448039477437923375),(1859,1058459725174530187),(1860,8671010164919097745583),(1861,127008761389254),(1862,104576326557677776622018591),(1863,1515697),(1864,238047421784081),(1865,1121524412870746278),(1866,12766128746953534160922),(1867,11678122040),(1868,3154370577),(1869,10552519497145816121431),(1870,3959660561),(1871,1062978718636040331),(1872,1058466322848080019),(1873,87420772114478),(1874,909812896971366493),(1875,11409670193),(1876,12483526712),(1877,458769),(1878,1117026313419055251)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7562b181d51921 0x16c2757c49d13e1 0x88c2ca4eb18946 0x23ac0fe8b728447) (w 0x17ec50c4b739776 0x3ace12e87589433 0x2a5a75ac3d506b9 0x10fc51c4a978992)) (q (w 0xab251cc3590976 0x1d72156c291164a 0xddc75a4b2584ba 0x3ade537843f1d6b) (w 0x1ffa36dc6db0c0d 0x13c1f94ddb9bb6 0x3aee03782409d73 0x304c43783650fe1))) (q (q (w 0x1fbc53f80ab102a 0x1c07088d305be 0x6540d78075101a 0x204475d823d0482) (w 0x242c3f187d30622 0x26143cf81db048e 0x103c0ba88048fdf 0x62c30d801507e6)) (q (w 0x24c3e18b5b05c2 0x65416382cd0382 0x242c3f1823d146e 0x182433b87c3048e) (w 0x3aea00ac73d0d6a 0x1d6c5b4879f03b6 0x20564c287d30622 0x205446687ef0029)))) (q (q (q (w 0x26140f481db0f3e 0xc44189881103c2 0x2dc46af40158fa6 0x88c66b8cc08627) (w 0x13c43047ef83fe 0x23ec17488f8902b 0x245c6dd42e9817e 0x184c315486184a6)) (q (w 0x23e66b38ddc8c57 0x1a8a47dc2e50da1 0x30c443184eb0816 0x214c4638ab10956) (w 0x92c1778abc922f 0x215c04b84da946f 0x304e42986d30226 0xe6c2748ae107e1))) (q (q (w 0x137a570c4e709c6 0x18ec1cd86dd1a3a 0x2b840838161193a 0x12ce25985b095c3) (w 0xb22660c3d11105 0x19dc05f8857061e 0x12041f94d1d8c12 0x3aee39a840d1bbb)) (q (w 0x2f72154c2a91201 0x10c5ef4ebd81b6 0x10c6374ebf880a 0x12aa637c37d0c22) (w 0xbb419d4ab39566 0x3b060d78ae28677 0x15960e881c70ac9 0x1fbc0ff8a0b0479))))) (q (q (q (q (w 0x3b0e10f8c029417 0x215c469830f10b1 0x337c76183289d8b 0x2702761c1af047a) (w 0x228a2fec5d30bfa 0x16bc48a49c184a2 0x3b1e39e886d18fe 0x1d0a60bcda3182d)) (q (w 0x2ffc40b4d859b0a 0x3b2604c85c497ff 0x3b2e27584ed1219 0x10741ae83711441) (w 0x2f4e5e988169443 0x3b363a580590f6d 0x3b3e3ad80590fc5 0x1fea4d7c9af0f79))) (q (q (w 0x1224218876d094e 0x15c40e4487890e 0x1ef45d98755019e 0x1cec0858dd4894f) (w 0x363639d8d8d10ae 0x1bba6eac0bf0eed 0x175440b4ed1821a 0x10ac29d85bd0bab)) (q (w 0x3b4e38b8d608b7b 0x205a64cc2271931 0x174440b462f8c5e 0x3b5e2088e709dab) (w 0x5aa76cc17d0f0d 0x38cc6114edb80de 0x1e1a611c1ff16ea 0x5ec6ea4edd82da)))) (q (q (q (w 0x2c9e59388169dbf 0x19aa60ccc19102d 0x330c2e8891912e2 0x394c55e45d1851e) (w 0x1f92770ce411ca7 0xa043214ee39b42 0x1922772ccdf1742 0x19260e0827105c2)) (q (w 0x37a61de84ff1bd1 0x3b9e478805b19e9 0x1e7a496c92d102d 0x112440b4c5798ae) (w 0xa562dd82948893 0x205a140c281102d 0xa1c40b4285850a 0x178e2f18816850f))) (q (q (w 0x205a2e7c5cf102d 0x151440b45d38ba6 0x179e2dd85e68a8b 0x152a453c8a7102d) (w 0x172440b454b8b76 0x17362e688168b93 0xa4a2e3c5c7102d 0x10fc40b42938b76)) (q (w 0x110e2218816887f 0x115a223c447102d 0x113c40b44578b76 0x11362268816889f) (w 0x205a145c28b102d 0xa3c40b45e18bc2 0xa361468816851f 0x15224e1c9c3102d)))))) (q (q (q (q (q (w 0x27e440b45498b76 0x296652c881693f3 0x205a517ca2f102d 0x2a8440b49f593ea) (w 0x2a6e2dd8a9a9543 0x205a423c847102d 0x22dc40b4a7f94fe 0x246648c8816916f)) (q (w 0x2b02551caa3102d 0x1c7440b4ac18b76 0x2c5e58b88168e3b 0x205a58dcb1b102d) (w 0x16ec5834b47968e 0x2f665ec8816960f 0x205a4b4c5bb12d1 0x16ec5674bd597aa))) (q (q (w 0x21964328816959f 0x2f6a545ca8b102d 0x16ec5724bdb8b76 0x31ee2dd8c7a95cb) (w 0x205a335c66b102d 0x2fe440b4bef97de 0x31f663e881697f3 0x205a662ccc5102d)) (q (w 0x2b2440b488f911e 0x2bce57988169593 0x205a5e0cbc1102d 0x2b1440b4ced99da) (w 0x1c463888816958b 0x205a630cc61102d 0x343c40b4bb19762 0x215642a88169a1f)))) (q (q (q (w 0x205a694cd29102d 0x293440b472b8e56 0x353e6a78816949b 0x205a5b0cb61102d) (w 0x352440b4c439886 0x2b6e2dd8ada9a93 0x35d2563c5bb158d 0x35cc40b4d758b76)) (q (w 0x1c962dd87249ae7 0x388233ec5bb0cf9 0x252440b4e218b76 0x11562dd84549293) (w 0x106a397c5bb0e5d 0x330c40b441b8b76 0x23f647e88169987 0x205a43ac875102d))) (q (q (w 0x59c40b411f823e 0x15d62ba881682cf 0x205a295c52b102d 0x16ec55a49f793ee) (w 0xabe2dd82ae956b 0x205a4f6c5bb13d9 0x1dac40b4d119a22 0x2a462dd8a908ed7)) (q (w 0x38d2357c6af102d 0xa9440b4e358b76 0x30066008816854b 0x1e72578caf1102d) (w 0x16ec49d479d8b76 0x1f603e88169277 0x205a3f0c5bb0fc1 0xacc40b41438286))))) (q (q (q (q (w 0x2aee2dd8aba8567 0x200a597c5bb165d 0x122c40b48038b76 0x8962dd82248917) (w 0x205a691cd23102d 0x16ec2294b199632 0x395e72b881688a7 0x205a14bc5bb052d)) (q (w 0x7440b49b7936e 0x8261048816803b 0x205a632cc65102d 0x2dec40b4de19bc2) (w 0x1b6e36d881696f7 0x205a75bceb7102d 0x29c440b4bd197a2 0x2c4e589881694e3))) (q (q (w 0x205a5b6cb6d102d 0x16ec6dc4885910a 0x180e30188169b73 0x205a51cca39102d) (w 0x16ec6904a099412 0x3ab675688169a43 0x205a50cca19102d 0x16ec5054c899912)) (q (w 0x17f62fe88168b77 0x205a49ac935102d 0x174440b49139226 0x205e77288168ba3) (w 0x2222505c749191d 0x1bd40c585770422 0x16e41e983890d42 0x94438688d91cf6)))) (q (q (q (w 0xc5410683508aef 0xb841608617066e 0xc56313883705c6 0x1d5200dc4cd0035) (w 0x1ec11b44cd9d56 0x1f263e48804991f 0xcb26ebcdd7100d 0x306a772c66b123a)) (q (w 0x16ec24d4ee98892 0x19443458351048e 0x1c5cc833301c6 0x2dd415e83311b72) (w 0x2a5c3b945bb9246 0x234c17382e51022 0xcc41998db90b76 0x248c15e8b9916ea))) (q (q (w 0x1be440045bb800e 0x126c24a853706be 0x214c35b87df009e 0x248c071816b1256) (w 0x2a5e2dd81ff000e 0x2b415a81550695 0xccc75988cc9dd7 0x7fc54b80ab0656)) (q (w 0x38c0b5806f0b76 0x3baa2ddc923000e 0xa3c335844d03e2 0x1c07185bb164e) (w 0xad405b45bb9246 0x2b4080847302aa 0x160470040ad892a 0x1d744408806816f))))))) (q (q (q (q (q (q (w 0x181a080c7e518ba 0x201c5728863093a 0xb9c40c860b1926 0xcac19988d305be) (w 0x55622684410156 0x61a15ac0ad0655 0x11a2220c4c90e62 0x22b417388e90d16)) (q (w 0x8e45cc84411032 0x152c2b18b8b032a 0x14dc15a8269051e 0x24ac0aa8bcf092a) (w 0x5ac2dd858100de 0x556491800701c6 0x182c42986b7016d 0xcac1998df11032))) (q (q (w 0x13c495844b0156 0x2de49180e302d6 0x17fc40c82e710b9 0x2dc2b48495093a) (w 0x1c07185bb02aa 0x19ac22680ac816f 0xc9a056c0e3051e 0x2b8c16f82391bf6)) (q (w 0x5ac3e28e130512 0x248c05b800701c6 0x31c44ce8266816f 0x248c196834302de) (w 0x310405b81fd00ea 0x7f4196833100ea 0x277205bc923016e 0x2e0a0aac1370896)))) (q (q (q (w 0x249215ac0750402 0x2d8c3734441824a 0x11a640588c3048e 0x242a239c925000d) (w 0x1ec4e280070086 0x16ee6c982ca8a6f 0x1dda2ffcb5b1579 0x9c442c466b85ca)) (q (w 0x2a5e01f8d829103 0x2b8e39e853d1a79 0x2d8e05c89011b61 0x34f63cb88690b6d) (w 0x16d26c1c56b18fd 0x25aa1c3c5b7070e 0x370c3da496b809e 0x35626c9c7d10f9e))) (q (q (w 0x1c7c22f4d59882a 0x1f3439a87c69be3 0x3ace1388b9a9c27 0x31b259fcd55167d) (w 0x1bc1214eeb8056 0xd12776c1ab04c2 0x10fc46f4345843e 0x3a9a777c4931cfe)) (q (w 0x1fbc4f34ef183b6 0x3bd62a287ee9de7 0xd3a00ac015062d 0x15c47f4ef785ce) (w 0x34fe0f98d3e9df3 0xb1a77dc9071a19 0x16d2699c2c91a66 0x344c12886910e1a))))) (q (q (q (q (w 0x330c0518bb08b6b 0x1ef25eccbd917a6 0x5fc3a54efd8e6a 0x22f621888bc9dff) (w 0x170c33f82a70bbd 0x64a08dc2750236 0x324c66845c398d6 0x9f461845df984a)) (q (w 0x3bf43db4c6b904a 0x3c0609c8bda9dfb 0x3582781c8870a95 0x1a0c2884f05866e) (w 0x1a0e62f87da8a23 0x2c7a72cce590ea9 0x2e458f4f0780b6 0x3c2e2a58bfc9e13))) (q (q (w 0x31ae6128c6b100d 0xac2786c4310b7d 0x3c3e09a8b990472 0x1f12788c3f10fb5) (w 0x309455e86c31cee 0xe6c4668333143a 0x5dc0b7808b13a2 0x5ac05c824704ce)) (q (w 0xd7c09a8bfb0506 0x159c00385c303a2 0x1ec4a282430ac6 0x127452446c38a96) (w 0x35e44b682b70c0e 0x4d40d58f0f0e62 0x4d40b580b9109e 0x15741af807b000a)))) (q (q (q (w 0x3c4e78080069cef 0x1b0e36188191cee 0x2e34638808b13b1 0x13dc5de88069cef) (w 0x2f7c5fd89871336 0x101c1ae8e77000e 0x2e341ea85c3072e 0x1ec2a586c30ac2)) (q (w 0x64c09a8b748d87 0x7fc7198f01000e 0x2472361c07b0d86 0x24fc4a28a791d82) (w 0x34d24a2c07b035e 0x3bda4cdc54b00f6 0xb2c19988e90d16 0x266c0ca87c50562))) (q (q (w 0x2e42f58bfb16b6 0x4d40b580051c06 0x25143f886c300f6 0x3c2a361c9451e26) (w 0x179c30348e983fe 0x1ebc1bc860d06b2 0x64c0e8856502e2 0x4d46018b751b16)) (q (w 0x1b0c5fe854b000e 0x1b0c474823d00ea 0x64c4918b7483a3 0x7440d582390acb) (w 0x179e5fd800683a3 0xccc63888d316b6 0x1a474c33316d2 0x221c5fa89459e1e)))))) (q (q (q (q (q (w 0xb3428987bc9337 0x49c32886210dba 0x2e40ba817304d2 0x249c09c8b23064e) (w 0x1fc40ca894503fa 0x2e366048a488a27 0x152c3f885e718a6 0x179e12281fd1336)) (q (w 0x216413481650655 0x1fc45ad8b8d189a 0x266c2a585e702ea 0x1f941d087fa82cb) (w 0x381c4c783611d2a 0x24cc0b58107027a 0x179e30488370e72 0x1fc42f380b902c9))) (q (q (w 0x144c12182471336 0x5960e886c311d2 0x144e2a586c317f9 0x179e3e28e490eed) (w 0x31c4591817304cd 0x177c0b98c6a91d3 0x306c4a2860b0682 0x2f3447489231696)) (q (w 0x152c61d81930a26 0x38cc2b245138d86 0x7440b2851303fe 0x6bc78187ac8a27) (w 0x1ecc36181d10a26 0x11de16f847683a3 0x3ac2099c4fb0265 0x3564412451385ce)))) (q (q (q (w 0x1b0e20b8d5c8acb 0x3be21e2c3c512fd 0x106c22b48e984a6 0x3aa20dc3e700fa) (w 0x107455240eb814a 0x1b420e83fe88af 0x266e05c873a928b 0x1cea5c6c04f0f42)) (q (w 0x2e342024bbd80ae 0x2f3608c8c80971b 0x2fee3a9874d140a 0x25d411482eb06a5) (w 0x304c1c780610d16 0x14f439d8651146e 0x1d4c5fd875900fa 0x1c3ab83bd077e))) (q (q (w 0x2ef41cd83e70e86 0x285c75b42eb8856 0x93c7224225844a 0x28dc1988bfa946f) (w 0x104112819505a6 0xbac41f83bd0086 0x2e34201839b0856 0x2943d0848d01be)) (q (w 0x2f3441842eb8172 0xccc193874d107f 0x237a51bc753119a 0x13a40ac818508da) (w 0x10ac26d84d50efa 0x14c1894a299452 0xd4c0b1815f05de 0xcdc30488370c8a))))) (q (q (q (q (w 0xc9c514876d0f96 0x100c01b88cd0666 0x91c12282d3146e 0xef402180410482) (w 0xbac3d980a5000e 0x1e845c6839b01be 0x29443c80b90856 0x9146ca42eb971a)) (q (w 0xbac03682d105be 0x2e345a580431696 0x181c2b4851885df 0x1c5c2e289511c46) (w 0x9a432881270e16 0x91411282d70f66 0x10fc203848d0856 0x15ac40142d788d6))) (q (q (w 0x181c71188050ffe 0x57a189c19514aa 0x146438986451bc6 0x2bdc3d985690662) (w 0xb5c1698313127e 0x11ac203848d0172 0x1074210843f0a96 0xbbc3d084030846)) (q (w 0xefc1de82eb00da 0x1c5c680410086 0x35b407582d7814a 0x1fcc41f87cc81d7) (w 0xbac0bd8e7c85d7 0x316c16886071c46 0x250449f82450d0e 0x1e8455b842b0172)))) (q (q (q (w 0x114423583591702 0xe6c05282d70836 0xbae075803d0086 0x1f2c3c081e51675) (w 0x233c49984db0fee 0xbbe500877d0c7a 0x5e419989c717f5 0xbac3d982ef02b2)) (q (w 0xe6c1df80370082 0x1e8455b842b0172 0x106c228846d1816 0xbae05282d701d6) (w 0x2dfc3d98b431409 0x106c1758e7d02f2 0xb5c0758ab70172 0x2e3216bc0a50f42))) (q (q (w 0x3ae07582d7077a 0x1fc41af842b1b1d 0x3ac16bc4910172 0x1d5c6e1875881d7) (w 0x383440c42eb8e96 0x3ac05280ee85df 0x1074552800681df 0x3bc21f8491014a)) (q (w 0x16dc39d8cd88627 0x16642ce86510e16 0xec1fe87b3080e 0x13c00383bf00f2) (w 0x10865a48ed4864f 0xc4c05280b9064d 0x1012189c0ef0922 0x124405283131082)))))))) (q (q (q (q (q (q (q (w 0x378c42b431381de 0x100c5d387a6864f 0xc4c54d80a512c2 0xc4e077848d0922) (w 0x2d2a235cb5b0da1 0x3bc248831315fe 0x58c66c8d3c8627 0x1b9c37086450e1a)) (q (w 0x16740ca881d0bee 0x13942cc8a1709d2 0xec5f385490f66 0xeec6b38e870072) (w 0x27f4203898b009e 0x10f44fe841d000e 0x29405c83130892 0x1d6a189c0ef0922))) (q (q (w 0x360c2b488f51752 0x23a43ac82eb0a7a 0xbae0ce81270de2 0x182433b819d11ba) (w 0x14665de875688db 0x146423687a30e75 0x2dfc3d988a90f42 0x10ac05c8b4b128a)) (q (w 0x10f4248848d01d6 0xc4c07784490a96 0x2c3c727446d9a86 0x3afc12245198f3e) (w 0x6da370c7b30d0f 0x5e473e8bdb1152 0x258403684050082 0x2e45d580e91456)))) (q (q (q (w 0x152c05287a101d6 0x124454d835b0626 0x6de23680ef091a 0x2802343c0790d0d) (w 0x214c3128a0502f2 0x2e407486870f66 0x11b424880a50f42 0x3ac18980ef036e)) (q (w 0x2aea0dbc0a5000e 0x101442b81070086 0x6dc5a5873b009e 0x124407580a50172) (w 0x38120dbc7a101de 0x1e8c02b806111e2 0xc2c01182650f66 0x1d740d58d028d0f))) (q (q (w 0x5641a083430326 0x39fc4e28225006e 0x1cec33b804f0d0e 0x5e4097860910ae) (w 0x12443d0848d0172 0x29407580e901de 0x19dc34347a7836e 0x1a1e30488570e76)) (q (w 0x10fc3d384570305 0x115e0778491036e 0x115a3d3c3331cd1 0x29407580e901f2) (w 0x115e3d3832c81f3 0x29dc1ff82650086 0xf6c282412f825e 0x5e4665843f025e))))) (q (q (q (q (w 0x251453b8686825f 0x4bc28383b307b6 0x11b424680b901f2 0x12440db843f0f42) (w 0x29407580e901de 0x4be6f5882681f3 0x11b405c80f9064d 0x13c5ef40f98f42)) (q (w 0x11b424880b90e76 0x3bc07c87a10626 0x124429c866081f3 0x6de5a580f901de) (w 0x152c3058ac71705 0x100c02188df087e 0x6dc743807916fe 0x3bc24880f91696))) (q (q (w 0x124451940eb81d6 0x2945a580770806 0x39a2077c53901d6 0x5c41ac8e5b1282) (w 0x33c420d845102ee 0x3bc07380a5000e 0x39c3f840ef81d6 0x6bc64640f981d6)) (q (w 0x3ba0dbc2431a7e 0x6dc48540ef8a72 0x2a7c22841b780f6 0xd6c61f89408627) (w 0x22840db831306b2 0x1ec00382770836 0x3ac07380ef014a 0xc9e6138806836f)))) (q (q (q (w 0x101c6898693118e 0x106c3d980f91cb6 0x36c07780a501ce 0x6de075816f036e) (w 0x2584228813b0625 0x39c07780a5036e 0x29e407541b781d6 0xc4c03b81b68627)) (q (w 0xd7c6c741b781d6 0x3e421580b90806 0x1c07581b700ee 0x5bc3ae40f9814a) (w 0xc4e26e8c0a836f 0x3e4052847b01d9 0x10c5ab8ab887ff 0xb941ff87f10c46))) (q (q (w 0x3bc07587bd0ede 0x188c07543ff81f2 0x11b605c85e68837 0x11b40ce89d50ee1) (w 0x1a2c09386210f8a 0x2e0c3d9446d8ca2 0x1dc07c846d09bb 0x14da236c0eb0836)) (q (w 0x2bdc4548397187e 0xb2c33785f6872f 0x2fc40ac898109d2 0x1f1418284ad0e1e) (w 0x26744ec8267030e 0x10fc20380770a6e 0x1a2c5f88842860b 0x6c412886510392)))))) (q (q (q (q (q (w 0x3adc51083050f66 0xe5c2a585c7087e 0x11b453b8225032a 0x3e407780a50172) (w 0x3ac20d8077091a 0x1041d980370086 0x7261ff841b077e 0x8961ad83af08a1)) (q (w 0x3e405281c901d9 0x1dec2778dba81f3 0x7263de874b0f76 0x28aa182c0a51081) (w 0x10ac6c7835f12c2 0x1fc407780b902e6 0x3e406e822508a2 0x1b9418280a501d6))) (q (q (w 0x5a420240ef814a 0x3ae07580ef05ae 0x3be24784bd10f9 0x24543048ee7175d) (w 0xd6c1da8ac081f3 0x26c53e843a82d3 0xd9470a8d8f08b6 0x1cec42b802700c6)) (q (w 0x33c54c86e88137 0x5840a58046844b 0x214c3188625010a 0x16842cf86a30c5a) (w 0x94c1c584610b6e 0x24c315800a808f 0x58c0b080870026 0x191431980f30466)))) (q (q (q (w 0x17dc02387130cce 0x2e29482530dc6 0x9433286310109 0x94c0f388b3104e) (w 0x2af2005c04f0016 0x3ac6f640258586 0x216569804794de 0x23e2043c20f1699)) (q (w 0x3bd45ec40f38a8a 0xf04299414b8a8a 0xb5e19c8de483cf 0xc16023882111ad) (w 0x19141a98b3302c5 0x12e443e438b906e 0x2eaa1cbc377008e 0x15140818e8b190e))) (q (q (w 0x165411c840287ff 0x219438e83c31692 0x15fc627835706b2 0x211c0e6860b190e) (w 0xffc2a2810317fe 0x2d1c1ac8aa08207 0x182c5a343ff8c16 0xb4c210441b86b2)) (q (w 0x11441ae84990af2 0x2f845bd83ff0836 0x211c5ff8545125a 0x21921ffc0050206) (w 0x29342bf841b86ae 0x15141ff80431aca 0x40c5ff8847039a 0xa340c8862e839b))))) (q (q (q (q (w 0x2eac5048007040a 0x40c0d78545166e 0xffe30581cd17fe 0x108648c828d000d) (w 0x2dec7778b490e39 0x24b45b08be10786 0x734210860b07fe 0x2a82081c5450206)) (q (w 0xf0c00284510c16 0x2d841ae837306ea 0x736081854517c2 0x15fc00383bf18f9) (w 0x10fc1ffc5ab031a 0x2f845b0892d088e 0x182c2a281cd06b2 0xb4c7798bc08843))) (q (q (w 0x63424a8c910afe 0x2d8449685ab07fe 0x24641ac8be116f6 0x10843058545039a) (w 0x335c1208a6a87ff 0xa341e183fb0b56 0x2d8449683ff000a 0x24641ac810317c2)) (q (w 0x7363058545039a 0x1a120c37315f5 0x2a841bc83c3889a 0x90453083570c16) (w 0x2a8c02181030a8a 0x170c5c543ff839a 0xa1c61e8a310326 0x28bc003860b051a)))) (q (q (q (w 0xd6c48c8a6107f6 0x2a8c02183ff06b2 0xffe0e681030a8a 0xffc2c7835b10c9) (w 0xa044f34421839a 0xa4221dc545031e 0x300421d8d65035a 0x63c622443b8a8a)) (q (w 0x10ec1c8857f03aa 0x63c53444518a8a 0x80c228862f1886 0x12442268007190e) (w 0x15143058aa106f2 0x7341ff858f0206 0x163c20d44518842 0x17a220dc1cd07fe))) (q (q (w 0x28240d8818f0c16 0xf7458482390bf2 0x15141bb871d06ba 0x40c20d8451167a) (w 0x10840e683ff0b1e 0x63c2bd85e88363 0x116c3b58c9088b7 0xddc0d8871d0ac6)) (q (w 0x874210841b08a2 0x151408181cd07fe 0x6c62878a1a8207 0x73602f811702c1) (w 0x47a05ec0bb0179 0x534447421d8c2a 0x57c414834e829b 0x1da450387d687ff))))))) (q (q (q (q (q (q (w 0x154424b85c48837 0x114641d81608843 0x1d7422dc17f100d 0x1236101800688db) (w 0xa6a247cabf0909 0x28b41668d09004e 0xa6e32286770d12 0x14b224bc57b1801)) (q (w 0x12b632886dd1c1e 0x12b461384171cb1 0x36ea25cc6510dba 0xd843e244bd9072) (w 0xcfc27785648a0f 0x1fc2294c25704b6 0x14ce1af83770d52 0x3b5229bc0e515bd))) (q (q (w 0x2dec4ff456592ee 0xf0c24a457f86ba 0x218c27785308787 0x29c4550458f9862) (w 0x171e2a28005089a 0x179e1488b670875 0x179c317818f1b8d 0xd5c5f083d90402)) (q (w 0x15145e0843f0afe 0x12522f3c5c7000e 0x2dec2bf843f887e 0xf646f785e68aff) (w 0x171c2bf8545000e 0x9445f1888c87b3 0x75c2f3c08d1926 0x18bc0c9843b1bee)))) (q (q (q (w 0x1ecc2a2898d0206 0x8d4449890483af 0xae454b87e500ca 0x324476a819512e2) (w 0x1e840eb818f0502 0x743d983d91156 0xf74584898d006a 0x8040fd82031546)) (q (w 0x171c003803f0086 0x15fc5f081db06b6 0x29340c941d78a8a 0x179a15cc5451496) (w 0x125c0e381cb02d6 0x263433981030326 0x396c2da41c78a8a 0x279c76a8569055a))) (q (q (w 0xae40e3818f0bc6 0x164c3d9859d07ba 0x7ec1018237003a 0x263401a83b90402) (w 0x15fc5f080050ce6 0x28620e3c1d70a8a 0x71c00383c3089a 0x21dc5e941c783ae)) (q (w 0x2f840e38ced1762 0x1b420e3c5450afe 0x5fc5d941cb9aee 0x21fc2b5840d01fa) (w 0x8cc5ca83610f7e 0x94439e88d90e1a 0x3f63688b5b0396 0x21fc206817f0f79))))) (q (q (q (q (w 0x2d6c12887c30f7e 0x7ee0bf8b5a83af 0x103451d84610aed 0xb8c0fd89071d02) (w 0x16c6d281d70866 0x1cf436882a101fa 0x72c4738853118e 0x75e05c823681fb)) (q (w 0x2af4030822b0535 0x7ee067873b0c12 0xab60b18d9102bd 0x9c08980111525) (w 0x1cec42b8d8f0942 0x68a15cc431167e 0x155c2b78013142a 0x196437585430aa2))) (q (q (w 0xe841b286a30d42 0x5cc6494013873a 0xf0e6ed87ea8773 0x1f8a1ecc5e10ba5) (w 0x11dc46943dd9a2e 0x11de252852c8877 0x73424bcd571d95 0x218c61886250816)) (q (w 0xe0c60b440b90a6 0x34ba2bbc5271d96 0x41c611457f9942 0x16d65168689009e) (w 0x34da2e3c6750591 0x276c1ca45e7883a 0x10141fe849300da 0xff65c789c4872b)))) (q (q (q (w 0x2b1a30ac377166d 0x2b6a315c0470992 0x37fa316c34303f2 0x26aa317ce331c6a) (w 0x80c5b085450082 0x20bc1ed8c488c63 0x1c4460c854715f2 0x2a405380a117a6)) (q (w 0x29241f588628c67 0x395472689fc8cb3 0x199605c8be88cc3 0x19be31e88cf05ad) (w 0x10241b285f31049 0x187432b88c1034a 0x45403186590c36 0x1adc5f488570e76))) (q (q (w 0x11141ae465990a6 0x5a627f84e302d2 0x322228bc66f0a2d 0x38c0e3466f835e) (w 0x174c30184708ceb 0x11342ba8a7f051a 0x1a1e0bf8dd488e3 0x1aa606b828d1211)) (q (w 0x2dca06cc0d90929 0x5344fb46e58272 0x1ecc1238242829b 0x234a38ec3610dd7) (w 0x56c3be47a7907a 0x18b60c8862c8efb 0x5923ebc9211845 0x2cbc5074165816e)))))) (q (q (q (q (q (w 0x3ac27347eb808e 0x20761de813b1372 0x4c4410ce5b11cd 0x22843d983e700fa) (w 0x3a643a248278892 0xe6474c874c9053 0x33dc3bc43999052 0x1ecc1cc87470f1e)) (q (w 0xd4418882308733 0x189441b866702c2 0x81a414c8530c12 0x114181808d0432) (w 0x179c4a280490726 0x1261de806d083a 0x209441484170e99 0x201c1f3807d0f42))) (q (q (w 0x13c03c87490f66 0xf9c03e8049153e 0x1394273844309d2 0x2a7a024c81d077a) (w 0x12640e80491cc6 0x1b43a48deb12f5 0x3a7c1c687b3009e 0xd744a08e5b07be)) (q (w 0x1f40248aef1606 0x139c22189c307ce 0xe62024c3bd09ca 0x2a7c027806d00f2) (w 0xef4272804909f6 0x12640e83e700fa 0x12401c83bd1045 0x3dc1ed89c8840f)))) (q (q (q (w 0x1f4413881d000a 0xc0e024813107ce 0x151c6528ad9139d 0xe4181835d116e) (w 0x4c407b820713c6 0x1f40248827000a 0x2a1a181c81d07ce 0xc6443383998d16)) (q (w 0x9a472d81070faa 0xf6c1ae84750ba6 0xef401c83030802 0x1409880f7040e) (w 0x209c40e83e700fa 0x2da45aa40498092 0x1eca07bce5b1b4e 0x99a103c0791042))) (q (q (w 0x42c3994267956a 0x3dc1038a9e8607 0xef4002845281ef 0x139c0758968840f) (w 0xf6e02483bd000a 0xef423ac0790719 0xe522f3c0f70262 0xef46f4835706e2)) (q (w 0xf6e09883da872b 0x3dc09882070091 0x152c3158184840f 0x1dc2338c2911be) (w 0xc1446b839500da 0xf6c10389c5008e 0x1241de80f70bce 0x1b401d84568093))))) (q (q (q (q (w 0x1240a083bd071a 0xef4024814108ea 0x3de0c681b48093 0x23341a7825d1b49) (w 0x60a0dac609106e 0x4ec0988401083a 0x2582103c3bd00f2 0x1e4200820713ca)) (q (w 0x1e42008539077a 0x23dc3444207877a 0x81c1c64395819e 0x1d2a103c3bd00f2) (w 0xbaa1edc7bd1b76 0x1e5c3ff82df0612 0xf6c3d98dbb1d2e 0x1e5a175c853118e))) (q (q (w 0x282a22bc7b3094e 0x182433382eb11e2 0x1dc036804f0f66 0x15246b3878b153e) (w 0x1241de89c3040e 0xef427284e9060a 0xbae1de84e70856 0x1d2c3e084170015)) (q (w 0x1e640ce88608017 0x33e2182c78d0e8e 0x2a7c036800b009e 0x1ecc02482eb0fe2) (w 0x33e43de400b840e 0x1e2c54f804f0016 0x2e02482eb0fe2 0x2c3cb88691049)))) (q (q (q (w 0x1e2c54f807700da 0x2e1de84e509d2 0xc163d983050f2d 0x1984516840710a1) (w 0x105c129850a88cf 0x1ecc233874b07b6 0x2d84182859d0fe2 0x13a4005803b0b32)) (q (w 0x114c273842b09ca 0x1dc3c582eb000a 0x81c54f804f00da 0x2d8422b83bd0092) (w 0xbac3f884530016 0x1b401d80770f16 0x1241de8005153e 0x6444af400b840e))) (q (q (w 0x2cf443a89130522 0x16646248ca50a92 0x1241de80051ace 0x2c0a08039007e) (w 0x1d64759874c8077 0x18940b08cb30f46 0x582036c7b310a6 0x363431280cf0f46)) (q (w 0x1b45ec87f110a6 0x50409881070092 0x1ecc01d85470016 0x91c4e6406d840e) (w 0x33c046877b0f6a 0x251442b837d0726 0x1fc45e08443083a 0x41c1de800517b2))))))))) (q (q (q (q (q (q (q (q (w 0x1b401980390262 0x2c0a0803b0a8e 0x167c1d440338092 0x187461b838f0d62) (w 0x307c3e08cfd0f6a 0x1ce437d80cf018e 0x1dec59d87b480db 0x189c098810719fa)) (q (w 0x12400581410c12 0x23610387b30076 0x18742b686ab10dd 0x3acc3e78d93033a) (w 0x1e1419c89d684a7 0x23406282530fa2 0x1bc40b0800d00da 0x214c09388570c4a))) (q (q (w 0x8c26883e70066 0x81c3d98131020e 0x12400581410076 0xdac0068e1a8067) (w 0x1fc430b826b0d7a 0x9bc10986c7049a 0x198c48a8bd9053a 0x3acc4458cff10a6)) (q (w 0x1e643c781e5033a 0x151c268878d0f36 0x124011803b0066 0x50408382070f66) (w 0x1e82019c00b0276 0x1f1201dc00b0276 0x1fc401d81071b32 0xe41de8033138a)))) (q (q (q (w 0x1a005c0490016 0x1a72019c00b1a82 0x212c2f984a1093e 0x1b7439e86b5104a) (w 0x2e40b1403b8ca2 0x1b622484e28093 0x3802046cde117b1 0x26c41f942079b46)) (q (w 0x161c10881ea849b 0x8c2108c3a11962 0x3682129c24f00b6 0x1f43328143020e) (w 0x2b34304426b8faa 0xa4613587b284df 0x264c3d9806500f9 0x822175c161009e))) (q (q (w 0xc1616f82099bf6 0x3b0c0fe8a791201 0xea6491814286d7 0xdac18289df01b6) (w 0xc165fc85470516 0xa2c14881f11d85 0xc143d08bf90a8e 0xe2c304436b8faa)) (q (w 0xa2c0d789010172 0x1e841b582090a8e 0x1f545fc82df060a 0x41c17d870e8413) (w 0xca45ae8c030666 0x56c13587b303fe 0x82416f87d50516 0x29e4490814284d7))))) (q (q (q (q (w 0x82413587a1168a 0x2482104c7d50516 0x9ae4fb828b168a 0x18ec13582eb0f41) (w 0x87c083834f0d16 0x7e456289f70666 0xa46185829084d7 0xbae14582b305b1)) (q (w 0x151c62e84290ba9 0x1a2c1a882471326 0x18f431d87fd1266 0x1c0af8ae90072) (w 0xccc4fb8bd7020e 0xbac66f80b9054a 0xa96148828b05b2 0x2f3c3fe8c5d0851))) (q (q (w 0x27d448087f10916 0x1a2c05c80c10ce2 0xccc083834f07fe 0x7c4135832913ee) (w 0xbfc17e81930eee 0xa9416f820905f2 0xa44145830b07ce 0xea43d0426b80fa)) (q (w 0x4e46bc429184d6 0x38415980070686 0xbf40c982910516 0x1e84185820905f2) (w 0x7f43b1420984d6 0xccc09c833103b6 0x2b241758195000e 0x9ac3d0820914fe)))) (q (q (q (w 0x376463a42098516 0x1ddc061826b8fe2 0x5b465742918fe2 0x247402242a5881e) (w 0x2a3c4bf83e1000e 0x2302022cb7d027a 0x218c12a82591b7e 0x204c4e6839f11a6)) (q (w 0x334209ec7d5081e 0x128424f88a5079a 0x1fc41b283ef0a4a 0x396c09e858110c6) (w 0xe6c15284d1008a 0x1e241b2852507de 0xa4473887b302da 0x1166d187f1081e))) (q (q (w 0x13c09ecda317c9 0x1163f8840f008a 0x1143d080cf0c81 0x176409e40458fe2) (w 0x4f63f8840f0106 0xe6c48d8c2118b9 0x2f941f787b3009e 0x8242a48da3180a)) (q (w 0x1fc41b2854d081e 0x95609e80450f8a 0x37640b58b7d11c5 0x46a12ccc5d10c6) (w 0x216c1aa80130e3e 0x1c5c250849f08fe 0x345c43188c110da 0x1ff41ce873d024e)))))) (q (q (q (q (q (w 0x2f941f7804f1786 0x9543ea8da3180a 0x1fc41b2840f0172 0x160412c4013827a) (w 0x17cc1d1804f114a 0x363c5f2889b07de 0x36c24f8da3104a 0x4c13581d318ea)) (q (w 0xd9402287c5027a 0x396a009c40f0fe2 0x1d72022c139024a 0x114466411b9b76) (w 0xe6209ecb55048e 0x5ec3b341d38ca2 0x9660be8be284ab 0x2062135cd0105b5))) (q (q (w 0x2262148c77705e6 0x25e412242a58a76 0xbee1008c870a76 0x1c14682a51885) (w 0xb0442b42a585f6 0x8dc3f842c18cfe 0x121467088c2860b 0x1a2c34986c1118e)) (q (w 0xdae2068ae086ab 0x10121cccec715c5 0x3dc4be439d809e 0x8046d440f78416) (w 0x55607181548417 0x4ec03a89a7099d 0x1d6297820b0782 0x2baa1d1c49d10c5)))) (q (q (q (w 0xd4c51382a10712 0xe2634586dd06a2 0xba2154c2a917b9 0x22e477b42e984e2) (w 0x145424b43a98de6 0xf8631288c7039a 0x35f416187a702c1 0x103e4298625004a)) (q (w 0x10241f883cd1049 0xe22204c8530d6e 0x10a62dc85b7042e 0xfd6031836907e9) (w 0x441c1860f1d95 0x44c26983ef07e2 0x184c0694457839a 0x227c418806301a7))) (q (q (w 0x12a44864475839a 0x18940e68d570816 0x36843d9448b90a6 0x112c09689b2894f) (w 0xa1c2f185d2899f 0x142e6b1818a850f 0x11e2297c1950599 0x11e62748c25087a)) (q (w 0x3be11b80ef008d 0xfe61fd83f907c9 0x14e624c8b2f0935 0x1eca2f3c3ed09b5) (w 0x73c6e0463d92fa 0x275a0e7c243048a 0x107420042459cb6 0x198624e80468c83))))) (q (q (q (q (w 0xaa40d7864318cd 0x8ee11d87b28cc7 0x124a332c25b0c2d 0x1cc3d946ab81d6) (w 0xabc1c88ace8d63 0xe4606f85dd05fe 0x1cd2149c293065d 0x944137424d849a)) (q (w 0x1264314849a8d7b 0x215c54a85ca8c53 0x115c24588568b97 0x209431286b709da) (w 0x1cd42068853095e 0x33c50846c18fbe 0x1c7e0838e5c8de7 0x215a3a3c06316d5))) (q (q (w 0x4443747498226 0xbc1c74763801e 0x9c41664785805a 0x7060e0822e8f17) (w 0x8be063848110b5 0xf0a0f8c1f10f65 0x30343d9448186ca 0x1e8e4d287b28f37)) (q (w 0x361c16682690b79 0x1cfc3df45bd833a 0x2c1239fc7b70f76 0xcdc1a847a7866e) (w 0x20864648a86903b 0x1eca2dac5b50f65 0xd0c08f48279846 0x3bd43d9421d843a)))) (q (q (q (w 0x9c1e7848e905f 0x30c436383810022 0x214c52488570e76 0xf3e59f8d210fe6) (w 0x3b2a247c4431631 0x2d041c088bd0d2e 0x214c61888630d8e 0x20e63d687b28d2f)) (q (w 0x30c3628b3f13e5 0x1eca39fc73f024e 0x186c32b483b9842 0x1fca0d2c1a5107b) (w 0x2e140b0483f908a 0x1b4c31289bf18da 0xd34324484590a6 0x1cbe3978e0a8c93))) (q (q (w 0x1b5a3c5c0cf0f15 0x28ec20683650be6 0x1e7c72085b08daf 0x26fc06688c0908f) (w 0x1f72066c6970572 0x18c34c48518e6a 0x17cc56883a517ca 0xd94533840d0dae)) (q (w 0x105443143a59476 0x1f1459087d48d33 0x3bac70f46d78ffa 0x1ef43da8db5019a) (w 0x20fa430c8530da6 0x218406786890572 0x21863f888530c4a 0x892432c6891c0d))))))) (q (q (q (q (q (q (w 0x1eec3c087fb05ce 0x1e060e78bdc844b 0x3b1243bc4a308c9 0x21a468b487985ce) (w 0x223617f8ebc90fb 0x1f8a447c0cf0f89 0x34ca449ca3b034e 0x8bc46046538ca6)) (q (w 0x2f24516422f8d6e 0x6bc15487809133 0x1dec0df87ba8f03 0xfa426c41bf8f6a) (w 0xbcc37443e9904a 0x6fe0df87bc89b3 0x58405c804f0f01 0x226e429862510ae))) (q (q (w 0x1f4c3da85150915 0x122e42988c71562 0x20442058d570aed 0x214c31281cd0f86) (w 0x20641f087c48817 0x18940b0885707d2 0x122c3e643e190a6 0x122e609860e87d3)) (q (w 0x7343e0890d0742 0x3b3a450c8530c4a 0x38aa452c7c30d0e 0x71c3f848b39c42) (w 0x75a45cc0b9019e 0x287c63641d7809e 0x8dc3f88c69018e 0x2e4027805d00c2)))) (q (q (q (w 0x214c5088e1f0da6 0x19843f848bd8232 0x28440eb8e1e8cc3 0x35fc19b8e1c83af) (w 0x246307861b0122 0x9e613c8d630cd9 0x144029829d04f5 0x234c39d885710b2)) (q (w 0x19b66ad875484f7 0x1c03c8ebf127d 0xaa605c82a89187 0x230e1bb8d231185) (w 0x1adc3d984571135 0x214c2f888250c4a 0x1f4c3e6840d0e6a 0x226a464c7cb0f8e))) (q (q (w 0x46425388cf8232 0x1e0402a893e894f 0x7941d58c1280ab 0x2c1406986ad0757) (w 0xcdc33380cd0c2e 0x18417982ed05e2 0x284430489bf00ba 0x94435e86d111ce)) (q (w 0x129c3f188cf0f66 0x1ab608c82bd0a9a 0x1eca467c1191b41 0x1f6c46bcda11136) (w 0x22ca356c1190d5a 0x1ecc3f880df035e 0x1cd42f88d17182a 0x1f643fd87f3081a))))) (q (q (q (q (w 0x14a2356c8c90d5a 0xfa4469885904da 0x303c3e684a906c2 0x384c3e387d30f6a) (w 0x23266ab86169167 0xcdc19a802904b6 0x222c7138e1f1422 0x4643e182710cfe)) (q (w 0x214c36983e08cff 0x14424b43e18232 0x1d3c12e8451097a 0x1da43bf84af02f2) (w 0xba41d485b10b8e 0x1f8c3db8d7704e2 0x1ab4459811907c2 0x125e12d8d8887c3))) (q (q (w 0x32c70f836100be 0x9c41d485c7066e 0x1f6c3de8907100a 0x1ab4459811907c2) (w 0x305471c889487c3 0x1cd4173883704ba 0x1fcc3dd860906c2 0x1ab41f087d90ff6)) (q (w 0x226c12c87b287c3 0x20dc54382598efe 0x4640ad86091c3e 0x12f61f087d5094e) (w 0x5fc6ea817d149d 0x214c75586250e9a 0x125a356c7b5181e 0x3b340da8361066e)))) (q (q (q (w 0x5fc6ea87c4892f 0x284402f8063092e 0x12f4356867f1c3e 0x35c43bf467f87c2) (w 0x1f8c3db83a905d2 0x12f435681190cfe 0x1c22174c7fd07c2 0x221f0c25d082e)) (q (w 0x3bc3b38cd31ba2 0x1cec15c804f0fe2 0x189431b83e70a9a 0x26304883710a6) (w 0x1af43d980730f01 0x45c00480b902ba 0x1f4c32883e10e9a 0x8dc06687f08013))) (q (q (w 0x1ecc05c804f00ba 0x226c42b8161019b 0x153442986250012 0x11c334400987ce) (w 0x243e642b9893a 0x2e844ec8d2e8013 0x3aac3d982df035e 0x24fa25ec74d1d32)) (q (w 0x1cc2a586378b22 0x334a33fcc4b0e5e 0x19fc3d986d102fe 0xba43e58009097a) (w 0x284444d80cc8013 0x4641f3854d1c3e 0x18ec6b48780819b 0xd4c228868b009e)))))) (q (q (q (q (q (w 0x33440244518232 0x18ee0f28b04897b 0x94445e82ed066e 0x199c3d988911a26) (w 0x1534304889b106e 0x19fe08c82bd07ce 0x127425180470fe1 0x19fc25e46ad8b62)) (q (w 0xf3a25ec00905d2 0x2e43f88abd0bde 0x1e0402a8e4b0b82 0x1cc29d854b061e) (w 0x17be0d7872f1136 0x21ac3fb84590481 0x10540f284030802 0xbc45828aab080e))) (q (q (w 0x1b4412885f1009e 0xcd42f787b30d7a 0x1c545438753066e 0x1ce441b866707c2) (w 0xba42a686090ca2 0x1fcc3fd8009057a 0x3b643ad4241897a 0x1ecc54380570672)) (q (w 0x182470f889b106e 0x2412081190cfe 0x1f32004c7fd05d2 0x9063e98c0f0b62) (w 0x2184023849d03ae 0x2417483e70a9a 0x116615c824083af 0x144c17386610b61)))) (q (q (q (w 0x75c3fd87f30f76 0x17fa0ebc00905d2 0x9744e6878702f6 0x37542e344bd8fa6) (w 0x12f43ad817f16b6 0x1f4c3e1811904e2 0xe540be877c897b 0xe5c1af87f10862)) (q (w 0x1d3421180730806 0x303c21987b31d56 0x240eb84bd0f6a 0x2c843e2439585d2) (w 0x191402783970fe2 0xe5425ec6091c3e 0xe560eb800905d2 0xe5c3f8817d0449))) (q (q (w 0x1ecc755875300e6 0x1fec3dd82e70866 0x240eb83950f96 0x13c077400985d2) (w 0xe242dc41d79c3e 0x1e043d94225881a 0xe262a28a2485d3 0xe563f184a70fa5)) (q (w 0x209432286b708ad 0x235c30488530e6a 0x129e25387cd081a 0x358a2e3c3890f65) (w 0x62c69886a50756 0x17417682f1066e 0x199c36888e704a2 0x226c30489bf0f66))))) (q (q (q (q (w 0x1f1c6a887db1c3e 0x15340ad8395094e 0x198c0034395857a 0x1ecc58b80df0ea6) (w 0x127460a8e3d0fe2 0x1f6439a8d170be2 0xe543f985310ff6 0x12a414e8528872b)) (q (w 0xfa41b088d310b2 0x1f343da87d30e6a 0x22e420543ab981e 0x366c36043e98f86) (w 0x71c24a842b1142 0xfa428a8d170fe2 0x26fc51d849d08c2 0x18c08c840d0e6a))) (q (q (w 0x1b7450880b91c3e 0xfa642986d30ca2 0x355c19b83350cc9 0x241c3de88d3157a) (w 0x387c508805f07d2 0xeae00483950756 0x1b4c3ef83a700cd 0x3445c80c5135a)) (q (w 0x28444df88531d56 0x12bc25487c71c3e 0x72c6bb85130b62 0x35443f187db0f6e) (w 0x241ca815b0756 0x1a741af85f2874f 0x1fc405c83390932 0x1adc24e84af0952)))) (q (q (q (w 0x144c4128ec511a6 0xb9c3e588530e6a 0x1fec3f987bb0a62 0x241ca83a70fb2) (w 0x235c08c87d4872b 0x2a1c12c8e1e874f 0x20dc1d387c71aa2 0x1ff41ca815b0c12)) (q (w 0x34cc065883c84b3 0x96c6098dcd10b2 0x3bdc21983a104ae 0x1ed460787d106c2) (w 0x73433b88370fa6 0x1f021d3c6090c8a 0x223c21c43ab8d0e 0x304c22e861d0d7e))) (q (q (w 0xeac1d08d9b173e 0x284403188a5092e 0x7341d381191c3e 0x214c36986090c8a) (w 0x3aac73a8894874f 0x20dc3fd87bb05ce 0xeae1ca82590c12 0x37cc755817f0e9d)) (q (w 0x9641d583a71aee 0x15340ad83950206 0x185402342598012 0x3b2c580848a872b) (w 0x174209841509d6 0x1af42f88c3100c2 0x1f3415c83890f66 0xe9e2c083e70fa6)))))))) (q (q (q (q (q (q (w 0x183c4df870112a5 0x9444028387160a 0x239c19b86d10542 0x194438586090cce) (w 0xeac17889728757 0x2e40e387f1018e 0xa8419b806100ba 0x1b444738e1f1422)) (q (w 0xe9c08c83890f66 0x16221c4c2bd0a9a 0x187c2d68541041e 0x1a8c1518a870c9e) (w 0x20dc39386fb121a 0xbc4209841509d6 0x1824328873905da 0x1f442d888631862))) (q (q (w 0x15343e987cd0572 0xcdc19a80008547 0xc7412889150382 0x1ecc4c28a871122) (w 0x226c41b86670c4e 0xaf42a688110c12 0x31c4b940018232 0x13c05c82370fe2)) (q (w 0x284417682f1066e 0x944414806100ba 0x226c3d986d111ce 0xe2415181190002) (w 0x142a000c2590012 0x13c1cb87f1018e 0x284417682f1066e 0x1b4447382511052)))) (q (q (q (w 0x46440c889b0f66 0x1ff412c80010faa 0xff400280e88003 0x706039823701de) (w 0x40c000845904b1 0x22e450842a38012 0xa8c00480010f86 0xf840bc8da48573)) (q (w 0x2d6c1738651037e 0xae40008103120e 0x240c2d841bf8012 0x1ca42b2431d8f7a) (w 0x65431f82691802 0x22e43778b211b02 0x1fc408c8545063a 0xa8c15c8395037e))) (q (q (w 0x96400481030a8a 0x373452e41bf8002 0xe6c1cb8c130fe2 0x96c3a68c4b00e6) (w 0x3aac3d9867704ae 0x1164304836111a6 0x1f4c3da8c0f0866 0x2600082590012)) (q (w 0x13c05c80cf0609 0xa8e3e18e1f1422 0x13320ebc1d716b5 0x1b442d887b30382) (w 0x11c1bb849d03ae 0x333418d41c182b6 0x13ac20a80c70d46 0x268468b8a11137e))))) (q (q (q (q (w 0x241c17682f10f82 0xc720ebc11905ce 0x7043f881d70de6 0x6fc00082590546) (w 0x96400484bd0012 0x1cc11b40098002 0x1ecc05c8db10ea6 0xb9c2198ec51d56)) (q (w 0x243e587fb0f76 0x7b2000c2590002 0x18dc39740098cbe 0x6fe02780650f66) (w 0x1a0e0c70b0449 0x7b616f81d78afe 0x17c20e1c1910385 0x1cbc3d94225881a))) (q (q (w 0x95c12d8e2e84b3 0x702151ce270e76 0x1f0a15cc68b103a 0x19435e43058546) (w 0x30043398c608637 0x71c5e982d3109e 0x29c4d943898a8a 0x6bc4808e21159e)) (q (w 0xe5e7508006872b 0xf044ed891f000d 0xbcc1ff43a7876a 0x126408587770172) (w 0xdd43c48e5b0bba 0x44f184fb1396 0x396c49f8da68757 0x1c614803f0072)))) (q (q (q (w 0x1f541d584e51712 0xe9c000860d1032 0x235a1d3c0010c1a 0x13ec3f287890216) (w 0xfc66743ab8002 0x5ec3bf403f800e 0x214c31288e70836 0x41c01f87b31b42)) (q (w 0x1f541d584e51712 0xfe000860d074e 0x1c11e8e8f0afd 0xe9e39781af0b22) (w 0x1ecc1d5c2511051 0xfc1e081bf074e 0x64a0dfc7d50002 0x2ad412f87b90552))) (q (q (w 0x8f40278dff048e 0x16440f68007127e 0x7b60ad872f035e 0x239c3a7817d0efd) (w 0x6fc0f687b31d32 0x183401f83c10faa 0x176c72d403f8002 0x1f1c3da8c0f11a6)) (q (w 0x7b601f860d037f 0x1e2424c810b0f49 0x278c27d89cb06ea 0xea43e242a98002) (w 0xdd63c48e5b0216 0x37542618ba30929 0x30a417388810172 0x430683750f8a)))))) (q (q (q (q (q (w 0x206430681ed0552 0x9cc09041ed807e 0x1cec42c81490243 0x303c0678ea910ae) (w 0xaa626887c70f6a 0x1f141bac0cf10f1 0x20640f687f10552 0x2a8201fc001007e)) (q (w 0x151427b8a890626 0xaa66b9800683db 0x35cc0f681e70a8a 0x1514000860d0712) (w 0x21e43e241e7807e 0x1fc444781bf060a 0xfc0f3854517b2 0xfe3f2860d0002))) (q (q (w 0xcc4f188d51615 0x4306803f0776 0x6fe27f8032807f 0x25f20f3c4911c41) (w 0xb5a0f6c93f0086 0x1f4c3e1878704e2 0x1f1c11287cc860b 0xc4e03283aa844b)) (q (w 0x1a1d3cd1b0d79 0x1e9a1d4c00b0a6e 0xa843d987d3130a 0xd7c21784828757) (w 0x101c20a84030d3a 0x345c0d384a31556 0x214c36386510dba 0x75e0d781d687d3)))) (q (q (q (w 0x42c19c82c10dd1 0x1b2160c6510d16 0x30c442b84e9020e 0x112424e8a0f0172) (w 0x56c1d343fd808e 0xffe0658162874f 0x128c205c71f10ad 0x1cec3a38856882b)) (q (w 0x56c6e586bc8837 0x120e03287e4885f 0x13dc27c89cb02cd 0x13ec72d8a868917) (w 0x2402248c6510d16 0x7b42e6804f1336 0x289408384e509c6 0x1d7224bc1af1136))) (q (q (w 0x5f43048667025e 0x1ecc30688e71cb6 0x5f601f854b0e5e 0x18320e9ce5b03a5) (w 0x2c12248c0010922 0xbcc12a83371bd6 0x94444882a10756 0x1a2c33387b3150e)) (q (w 0x15343288609092e 0xfc24881d3057a 0x5f6000817d0c1a 0x1cec42b81210f8d) (w 0x4860a4888110b2 0xc140a4cef70f89 0x3b7c09041d39cb6 0x74c3e2881905ce))))) (q (q (q (q (w 0x1944304868b0c4e 0x5f4306800109a2 0x375426187108243 0xdd476287f10172) (w 0x1f543e2881905ce 0x5f430680010242 0x1ce0398db68243 0x1f120e9c8bb10e9)) (q (w 0xb9c40c417d82fa 0x33c3ea8ec504ab 0x152c56387f102fa 0x74a182c03f0242) (w 0x19a0e9c0470916 0x216400780270132 0x7ec39d885704f6 0x3b1406783e71b7a))) (q (q (w 0x74c3f880cf04aa 0x1834000830502fa 0xce418140018242 0x4866a987b28133) (w 0x251c0ca8d7d04d5 0x49c378862906be 0xf345c2417d809e 0x346348e8d018e)) (q (w 0x1454254821483a7 0x85620687351476 0x8c1cd8c1300cd 0xf9c1138bdf080a) (w 0x14f4210426b809e 0xc0e31d880884f7 0x16e42c68247047d 0xe9c1f583ed0f66)))) (q (q (q (w 0x13c328870b0fb6 0xc16009875c847f 0x186a1bace23100d 0x5841c7800d0056) (w 0x9d4187830d10ae 0x187c0c5872308be 0x214c3128335066e 0x33021d3c1270e2e)) (q (w 0xd3461685b9042e 0x85e2b582ed05e2 0x221d5c2f30ee2 0x834014800d04ea) (w 0x206c3d482d70452 0x189c42986250132 0x3aac25a40998c12 0x19443858e5b042e))) (q (q (w 0x1e2216bc581101e 0x2643bb875d02f2 0x234c46682f304ba 0x20641ba858105ae) (w 0x106204cc7d50002 0xe040d18da1025e 0x1aec32a8d470b3e 0x191c30b8c2d0b72)) (q (w 0xb9c178834d0c3e 0x182433386510e16 0xcdc19a80171026 0x167c2d9412f8faa) (w 0x1a38796 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,136354945515551),(1,17531416866987303042629638),(4,32038231518424478720802822),(5,14698537099),(9,963826951616323601),(10,52177229451551811489398441050619756571),(12,123159329751184),(13,75263048690874751508447377),(14,8154429267762761384050),(16,53332421337117),(18,30239791308823),(25,129207382008015),(29,240187571662398902717919780892),(31,1117021915707818015),(34,87421577420861),(35,127008090284239),(36,157240296464398),(37,936862535705043083),(38,7933036814229268979851),(42,8671010164367194185870),(51,23575750664013640577925126),(54,990912328974418034),(57,8523382166934332498065),(58,1058466320700661899),(62,102816619053134),(66,1121523315238363340),(67,32038784983802034270830602),(70,8338914727844826472562),(72,96718529946958446448427014),(76,1117021912687337503),(77,34458186293667916167766038),(86,7932942212246935855218),(91,118210050777247),(94,1841989291702673418),(100,11437373171306787553299),(102,571990866813037042330451271711),(105,25993897478173524536410118),(108,972895731106128019),(117,14161666199),(119,1040449725315358862),(121,71032915284523648158122098),(122,995414828620832910),(123,579425458483194356601214582922),(124,69520835506133846121111594),(125,1121499123834839191),(126,1117019165250994223),(128,100953940022974209282146318),(129,1058472921126355058),(132,15090724729618677604366),(135,50031738830877),(141,193523710959708),(142,1824007880823758854),(143,6936818041063652671602),(144,792727002435403815),(147,420),(151,318535202443329485799169076193048943452191),(153,1013430326775996573),(158,96217939009675),(161,842273745968218226),(163,8043694749126906568850),(164,175934075248700),(165,71032915284528045936205938),(166,842273747042017394),(167,6510313551),(170,1040451924875534483),(175,157232243359766),(176,157232243359758),(177,157232243326990),(178,614088081851533396103170089075),(179,69823546729544850863652978),(180,581898015048859899945064489075),(190,64987400580574037196726287),(196,13578425000093626638381),(197,222104838832168),(203,31131758528153741401669642),(209,13578434000146190319693),(210,30829305680793252013359110),(211,1585333595798208599),(216,579423646312085170754906849436),(218,136351656837180),(219,10671595536),(223,1058466322848481437),(224,124523787098304988894855212),(225,8670784962394586398859),(227,1058472920454709362),(228,106393737249317174048325686),(229,1117005969499996207),(230,1288079526508879883),(231,833264898855452814),(232,69823362131476081516896302),(233,470969905621178990970224987483604441554959),(234,1117019716349010086),(235,69822329100303203287777395),(238,117276946601783268303298598),(243,64987548226604016281632883),(245,17531121683048928624328710),(246,579425761341856577561457639566),(248,102815948431406),(253,34457595853725325345546271),(259,1053965472738426894),(260,12550856818),(261,1062978719373975691),(264,60149737269758787654810196241998233606),(266,111234162457367611538415695),(267,13577348632086170804281),(269,1121499123901980838),(270,6899870505871676227698),(272,129206509232267),(273,129207784415402),(274,8265069188807819477039),(279,8701393907235997555872431830458391),(283,1040449725315334286),(285,792727004046802990),(287,492766089863988279527297630607495309549583),(288,9150593969143264510010),(290,6862891420187701469210),(294,100953238713366506984038414),(297,1360130521329647633),(298,16643465271),(300,74961924229784845293609006),(305,129207784398987),(306,8486434621845811880075),(307,56221802917644587175641203),(309,38884340954569409895577405374303690758),(311,26391433437198),(315,8670902060383414247575),(316,282266651374322593258251894799),(317,61484056442545548688442609629353795634),(318,7896134288640320413777),(319,968375087236817043),(320,100617462112370),(322,102816485367922),(323,1121511768084078706),(325,102816619585650),(326,100617327632498),(327,102816350888050),(328,16644243513),(329,465521978768795551508016021619),(330,837768498751094899),(331,837769598262763635),(333,8782565635006407006921443971874822),(335,112443752355270242096283730),(337,355816809846530070),(338,59487983430843824204122647168621011014),(340,1017933924591026290),(341,103916131229862),(342,14943150779229098205206),(343,616564265231618840321659682931),(344,6936818032266620067982),(345,846779546565009522),(346,8671005642625087955083),(348,124523787098304988894945328),(352,32439284260893),(359,1288131758613823502),(372,1040432129304018990),(373,846779546632380530),(375,136354475982937),(379,100617461899411),(381,108207531613431964069847110),(384,136901614207129),(385,411099983824577139094696388581190034382892),(386,963849492007493711),(387,1116994424628740273),(388,8265118744350733107257),(393,43434669105183),(394,130880534912428524561448983),(397,5301985311),(398,74961665921322414646951990),(403,1585390224337985616),(413,175929981050909),(415,2250764014361208225820),(418,103916332548273),(419,12685099164),(420,3691380761),(426,97024377391585950889074710),(432,8120623152),(435,26297235985448724523532298),(437,8080619713538147213326),(439,12027736552154121953286),(442,2031840),(450,12175256457150223441930),(451,911160140673584439623822999596),(452,8671010166568364990578),(453,15975668589030484992022),(454,986402131404865678),(455,58830449360938),(456,616559429491316288716578898035),(458,4766938251352618809032218267271283),(459,1058466322848080010),(460,4243233078741328805926),(462,113813011087375),(465,14563418192),(466,3925396716716939072897929813001560991365398559),(467,297140369993849804640953368607),(468,1040451924875927735),(469,111229661591433461394546745),(475,1053963273782313099),(476,1008919576900214865),(481,8486511197880870289497),(482,579423646312058145855251890314),(483,1053962173196869770),(487,554663031952743786334015184918),(490,113813212414094),(492,1121513419297931378),(493,12987516734273277886518),(494,9150512855415328997454),(496,226507516289041),(497,102816485187731),(500,4198810399501302057133285816270876),(503,1504246261309063238),(504,1504246261309063182),(505,1504246261309030414),(506,12322888955435275247623),(508,71334740857013389673750668),(510,69823546725036846612226079),(511,1288059732078215175),(516,53331616178190),(517,8080110801832988893206),(519,6899883954540231516183),(522,8080218893171848110102),(525,1842015682263506966),(526,116562259992721),(528,61484056442545548688442607980019204146),(530,70729023460508926341406892),(531,1053944579802652841),(532,8357263916844940415671654897131568),(534,6936839127603273488371326264623110),(535,927843781712404511),(537,8120623151),(541,824191721117311002),(543,972895731307430002),(544,788217356501565579),(545,120410819158130),(547,117112149532786),(548,120410953375858),(550,118211661160562),(551,120410684416114),(552,571983612962863342091923488799),(553,8080637785666051260531),(554,69521278376644494559953011),(555,55501069833355360575853292907055538203),(556,74961924220789191112835130),(557,10268844128),(559,112443752355270242096021554),(562,544998233987620952),(563,319901816720906870535434266008458533003278),(564,433321934195562145398305284122),(565,136351656902703),(566,10268442640),(568,968374535870111858),(569,788217356300238994),(570,5800994477726347653479185783128082),(571,1585320400987488281),(572,604182446987125824255425675357),(576,569520125813064405312535650375),(577,113252852031503),(578,1540279456911474710),(579,846825948315481241548315213846),(580,1540278906820018198),(582,129205167022226),(583,1121520566727778418),(597,1837521980254421017),(598,9664471128),(601,66526963499033),(603,36271058496239748084465688),(604,1008889889079173207),(607,12766200861180407021594),(608,1013396787307986972),(611,119311441690777),(614,123154966773816),(615,8670956121173276205203),(618,1558296054712647754),(619,3394610782210705539086),(620,1441218405171699737),(621,1558295504352788506),(622,1035927981263011886),(624,38884381549102805915778324874065657998),(633,1837521980522823709),(639,121510733349021),(640,29319845736435871566487583),(641,12214280217),(643,12214804528),(644,1117015859333095471),(646,14832836705),(648,2332717292293651395036583345496090),(649,66526963753015),(651,3578934090167539179542),(652,113648177664763682817474590),(653,119857236893723),(654,8301998703555718029335),(655,8486488680436113793171),(656,8302003220902327795859),(657,15385638519647163351066),(661,8633918495294235951218),(662,193520556769360),(663,1396207697397170198),(664,981897974974726225),(665,8523328116583991533599),(668,8043748798918967836787),(674,129208120270962),(676,15436898419),(677,15705333875),(681,1612345298024603689),(696,13208413748962376736809),(697,1116992773749702686),(698,972895727683526770),(699,117269752542751101043810383),(702,1049465171444301974),(711,981897974974709789),(715,8670987641972487217325),(723,1058458625931321514),(728,66526963761208),(730,86446866914381592246206495),(733,30790016876566),(734,7261870192064704909931283600498710),(735,12618009843415447429145),(737,1049437680969285774),(739,9150643533478244532270),(740,134705409581170),(741,7969961764346052993050),(742,124808731189362),(743,134155586912370),(744,1117016964952383602),(745,134154512908402),(746,124258908258418),(748,86871082917903),(751,1008926177124122768),(752,136905641074802),(753,136905640812658),(755,104575441073425443669098511),(760,66526963695663),(761,1504253408134668358),(762,1693419988130259000),(763,193520556802128),(764,71032730763038616022532234),(766,7748465774756885626994),(767,136351656902704),(769,1121514516997365874),(772,432),(775,213856219643910),(776,1035945575932575886),(777,216055242899462),(779,213308745809960),(780,34456525915544702910005266),(782,224851335921670),(783,224853617901608),(784,3449143),(785,118208171532426),(786,3514655),(787,3547451),(788,968387732626915470),(789,8523413693780991352947),(790,8670811987840976789619),(791,4766906060981850556087284066836595),(792,1058472918575571058),(793,69521315270104604231188594),(794,8634058098081557733406),(796,1116992773615460380),(798,8633913987295756763182),(800,954876934013198478),(801,98967926202513),(802,3547423),(804,777461105199508220569635397678),(805,220455571390504),(806,129206173704365),(807,3187043),(808,413),(809,6287799533827022899667315317899304),(812,1967609156999509520645767402012690),(813,164380478373928),(815,164378196393990),(819,3547439),(820,9150593984536695742522),(821,10201014327),(822,8265123215512217296912),(823,8523220017003560591474),(824,3383643),(825,129207784136843),(826,8671010164365583343730),(827,3547447),(828,36269877760486248263516184),(829,3350841),(830,1067473522573025395),(832,1040455773166624934),(833,8265105228602035347534),(834,13208332681418425950255),(836,1288077325875011610),(839,130872677099352133174812694),(842,968374537145335946),(843,34760380886610823061626958),(844,6510280777),(845,3252597),(846,3431499767861029175324),(847,3318087),(848,222656742391880),(849,224306009833544),(850,3318091),(852,1121496922798055538),(853,972895730905170071),(854,1040445321497026616),(855,9187320821353880305778),(856,113809185431598),(857,3383631),(858,3481935),(859,3514703),(862,3154370574),(865,202317388062737),(866,3449175),(867,3514711),(869,11585257898659300130863),(870,856720401243413320762238025787),(871,8670987648019868516524),(872,458799),(873,3514715),(875,10552519497147426201631),(877,616567892599378012461369319538),(880,70730204160225929742893102),(881,193520556769297),(882,842269348257259659),(884,175925820325917),(885,91268994965550),(888,3449191),(891,36271648864101102147436584),(892,1504255607157866510),(893,3416427),(894,3481963),(895,1044962121573064870),(897,4021867640762111950892),(902,3481969),(903,103915594293390),(904,986407080079573106),(906,3416435),(907,3449203),(908,846816880043695580120248672326),(910,747675611589697582),(914,69521019991610430659412083),(917,134150553231474),(918,4462655056206179551408873255616652),(920,103916399558813),(921,32989308600346),(922,6510280783),(923,355817357991657489),(924,416),(925,2080555022),(926,424),(927,569518312129322200471960215577),(928,1950089428668399638),(932,50029859618835),(936,166029410222094),(943,702645112874147868),(945,517972787932028935),(949,616562451916671906465533198450),(959,927827290380279867),(962,58830448975883),(965,93695994163116321102151711),(969,1771099121151404851214),(973,842268248410013742),(974,7018293144695921463842028973703194),(977,1121523314097201198),(979,50180425797706665224329715836525076522),(981,842274846687944858),(982,8523413693231168676015),(983,119311374598343),(984,1121514516997619865),(988,252227969492369422),(996,9150593986731289845789),(1003,8670811983991746445450),(1008,7505070978810781986970028349177906),(1011,7261716727097430492021553269260367),(1013,69823509831548701609443443),(1014,70730646931632084994351118),(1015,129207784399023),(1020,1040449725651321031),(1025,70730646958599258543751206),(1029,436899747295887408),(1034,78621188546589),(1035,8523224525002308198514),(1039,1504255607157899334),(1040,194079305949244),(1041,113813011112078),(1042,6510313552),(1043,1058448727105191982),(1044,265738769448296462),(1045,1117019166458323040),(1046,9150621011629736509529),(1047,1058472918575366190),(1048,1288079525166702614),(1049,103366643605651),(1050,1058459725644046478),(1051,3547457),(1052,8523413693231168675886),(1053,1058470170803527726),(1055,8265123232001669980187),(1056,129206509461650),(1057,1441288232415461424),(1058,19109802615014026643901937684893024262),(1059,9150404802560047906846),(1060,3383599),(1061,1585320401054597151),(1062,202317388120111),(1063,12013723786),(1064,1035941170838773848),(1065,428),(1066,8670956105778502721650),(1067,2080587798),(1068,30790016974870),(1069,123624987840968476690931730),(1070,66527433523256),(1071,932332544376094859),(1073,6510280784),(1074,57494912166266088324436146942078345242),(1075,3383611),(1076,711647912471961630),(1077,3099395317540793450536),(1078,3481959),(1079,517972787932479526),(1080,8634062628076712550547),(1081,1117019716349132998),(1082,990912328974811250),(1083,544998233987620951),(1085,1008893734148046864),(1086,5829819712165523415070),(1087,66527366348848),(1089,4021867631414115401768),(1090,8523220017003292156018),(1091,1058448728514674830),(1092,11142297321521979711530),(1093,32438948806682),(1094,9187518980838338584729),(1095,100061396852759),(1096,21475295279),(1097,12987624833855320195159),(1099,101167352135703),(1100,3209985700643714883598),(1102,990912328638914707),(1103,1288079525166702606),(1105,11142315338119512449038),(1107,102816350814322),(1108,8523413693780991590574),(1109,968374535870169230),(1110,1396182408629731366),(1111,579425459663930110099156361354),(1112,8634058129426230091926),(1114,10551974489564368805902),(1115,124259646742642),(1116,8671010108833265868823),(1119,1044962122311065775),(1120,1837521980254511180),(1121,579425761895389517356614410354),(1122,87420973473838),(1123,3514721),(1124,16624648679265192862998538),(1125,3579082725449796026397),(1126,491568),(1127,409871000759820319),(1128,12550643867),(1129,491576),(1131,1040432124538380314),(1132,3481903),(1133,113810124980367),(1136,1117016414861123641),(1138,14698143899),(1139,491567),(1141,842272098110136459),(1142,29058629680),(1143,2629943),(1144,8486322008206566809616),(1145,10588822941716789379103),(1148,8670987648569691291822),(1149,3691372569),(1150,846779546028187762),(1151,463901001410535438),(1152,1040432131183337622),(1153,9150593984536427307062),(1155,1117015865104793657),(1156,1121496924475826326),(1159,11437499272096421175334),(1160,103366643826827),(1162,26391433527334),(1163,1837521980388663321),(1164,124259109585010),(1166,102816082649234),(1167,986407080079843475),(1169,12550660251),(1170,788217356300238987),(1171,842269348257251467),(1172,1062978718233223343),(1173,932341340804694166),(1175,120407194820746),(1176,1589814654229069838),(1177,3416411),(1178,1058472920119394418),(1179,968388282987126926),(1180,2951834876848101343249),(1181,71031291804385585078034547),(1182,1044962120432017583),(1183,1040432130981970062),(1185,10469482555),(1187,1612355193964904486),(1188,8302003222002040750194),(1189,93469629595694),(1190,481918149437308975),(1191,8633787858466026315806),(1192,8634112177563386011744),(1193,13429720619805338624043),(1194,842269899086766219),(1195,932347939015483531),(1196,842274297670262931),(1197,842274297670213779),(1198,129206173802669),(1199,15906513068),(1200,123159598211216),(1201,120410080493651),(1202,846779546565034131),(1203,8486484158686758821927),(1204,69520097640890996886749299),(1205,113812741693455),(1206,102816753819802),(1207,8633918497494601515146),(1208,136355885252797),(1209,1918659564040838266886),(1210,32340684347767820887670790),(1214,8633913992245169733770),(1216,136349642858551),(1217,270248416389709850),(1219,986404327542382734),(1220,166029410254886),(1222,129207784038539),(1223,11807033228536776048688),(1224,53332421509149),(1225,1058448728581857422),(1226,986406529451647123),(1227,247725470450393110),(1228,517972787932512298),(1230,96218677321870),(1231,13355960682153647882282),(1232,3579082731498989117471),(1233,986391134678106271),(1236,1058470171944501402),(1239,8264961083723387428887),(1241,1058466323049865370),(1242,7416487435123968778406),(1243,8670960626972531286130),(1245,255041945181199821217651351566),(1246,972895730905194646),(1247,53332421484570),(1248,1360145915297783822),(1249,986406529451376754),(1250,1040449725315760270),(1254,3959816221),(1256,936862535503962271),(1257,120410617782426),(1258,175925551816729),(1259,517946946456313882),(1260,12148154512),(1262,8523382168583801094294),(1264,126451958087736),(1266,932341340536184971),(1268,1914056233065988110),(1269,932356186829086879),(1270,9187514494831434080371),(1271,1035928531555958934),(1272,66527366414392),(1274,842273746773524594),(1275,842273747041992818),(1276,1017933926604423282),(1277,74961887246206007857758255),(1278,1058466322915647686),(1281,1058470169796796570),(1286,10537345040),(1287,1040449725517127830),(1288,50031738740758),(1289,1288072927291629590),(1293,8634067138824709456076),(1294,986391685037965471),(1297,837756952133451792),(1299,193520556769359),(1302,1288077325875011598),(1306,96768432914478),(1308,9187514494833447780466),(1309,193520556802127),(1310,932341891298746414),(1311,8486331036855090659496),(1312,1585320401323089937),(1313,15090724729618677481482),(1314,1612355193965133894),(1315,116010826260627),(1317,1121523315976364201),(1318,1121520564311597170),(1320,8560329705974532849870),(1321,932338592024764462),(1322,128108541313191),(1323,12617969311018801094687),(1324,1117016966630621298),(1325,986403780672577675),(1326,11437373169657520209951),(1327,73752592536779443454320793),(1329,1288072926217814033),(1330,581900130816564151434351984796),(1334,7464223870583803410796113511710760),(1337,7600878292671192621082),(1338,851274341038809102),(1340,100615985488010),(1341,1288055334031769617),(1342,186368428949510),(1343,828762947421626482),(1344,8523382168583667310797),(1345,100953275899617767240359950),(1346,1040432681274703918),(1347,175937364090940),(1348,129207784677578),(1349,1121520564580032626),(1350,1121530463204868153),(1352,571992983282041853086264336499),(1358,1121523315976626377),(1363,127558852821063),(1364,129207314768018),(1365,226505905512496),(1366,1630361895557636173),(1367,12322785372643577421855),(1368,1585320401255915597),(1369,240187269024894923367306575878),(1371,963857191877664907),(1373,6899902032168378056819),(1374,458800),(1375,28110587807869520008265734),(1377,828762947421692051),(1379,9150625516333104226419),(1380,842274297670320242),(1381,181974812164168),(1382,1950085030084861966),(1384,12618090908207934595091),(1385,136903762043084),(1386,1121523315976511686),(1387,986405429805555859),(1389,6936818044912748806259),(1390,17531343052985563827470346),(1392,66196436693305054948745230),(1394,134704403030131),(1395,75264229494205337832972438),(1396,986391134678147211),(1397,36271648864101102483046444),(1398,130306826453197),(1400,846779546565034098),(1401,1121511768487010418),(1402,986391685037899935),(1406,63779392602162),(1411,9187460451637516640371),(1414,27447951409),(1415,819742001720664094),(1416,121510599155912),(1417,8670956105778502656114),(1418,1058460275534053515),(1420,1121520566325100658),(1421,986399381619105906),(1422,1058442131310518414),(1423,15975704609030874193934),(1425,963870386017198219),(1426,1179697),(1427,842266599142613106),(1428,10403111055),(1429,544759813907237043329574289551),(1430,990912328840200339),(1432,21476384945),(1434,1040449725315375251),(1436,1121523315976560841),(1440,12618090910408166268998),(1441,287),(1447,819742553892372496),(1448,846779546565206170),(1449,1013428126947156118),(1452,66196621656182437750923407),(1453,136351656902713),(1454,1058448728716075162),(1455,8043465012764586795031),(1456,1058472919582457970),(1457,571994192503022884788084400151),(1458,931005871429888218025383362614),(1460,1450044),(1461,1842004685268148230),(1462,968391028141899890),(1463,1824007878944710662),(1464,175925820301337),(1466,102816485294234),(1467,8634112156672665083962),(1468,1058449279075868826),(1470,986375739837407374),(1471,932356186829086859),(1475,124807925784691),(1476,120960977551507),(1480,71032730812578762820239498),(1481,71032730812578761746538634),(1482,9150620988537844391975),(1483,1040428282691272873),(1484,103366643761299),(1485,481917599077490714),(1486,1040448076048335047),(1488,1040432681274704047),(1490,8265136754352538648718),(1492,1121523865061097589),(1494,101167352037514),(1496,986406526230118514),(1497,8486511180284925698087),(1498,436897547668733966),(1499,103915862761628),(1500,6899906535768877908119),(1501,846779546028163223),(1503,1548336),(1505,120407194779790),(1506,10671595675),(1507,113259362132056),(1509,8633913992245169840270),(1511,1035946125889749142),(1512,8670811983991410868338),(1513,1017933926738837618),(1514,1017933926738862194),(1516,8338914727845095194738),(1517,6899902034917157068915),(1519,8634058125027579117706),(1521,927828394320977935),(1524,43433863667734),(1525,1504255607157899278),(1526,842274297670189194),(1527,1098981675721973874),(1529,792729753094414482),(1530,1058449279075737739),(1531,846779546095444138),(1534,1040455773099507878),(1537,842274846889312426),(1539,101716571013289),(1543,1116994974383554617),(1544,119857237205085),(1545,50032745373715),(1547,481935193277063238),(1548,8486470661086043594866),(1549,8634062630277010899082),(1550,8671005645374336917646),(1551,8634112154473641828406),(1554,123159933321309),(1555,1585350638228398160),(1557,129758144512139),(1559,1657391190574424111),(1560,6510313560),(1561,1040455772025577647),(1562,100949106403997718168084494),(1564,806229552631603247),(1565,1121523315976298665),(1568,6973675500414187045006),(1571,1040455772025569327),(1576,1008923974476701785),(1577,1117015867252736089),(1578,120410617364573),(1579,9150296712870456139806),(1580,134704335896755),(1582,128657490829387),(1583,7896134288640320413774),(1584,1049459124130234482),(1585,8634085150470546735193),(1586,8634044614227690414194),(1587,96768768655499),(1588,517964540790104090),(1590,12765664862997775466522),(1591,579425459663930110100767072398),(1593,1117016410699268112),(1595,1008921775722152029),(1596,7600878300365559554063),(1597,134705007009907),(1598,71032952232058840738758770),(1599,13208386729564038815782),(1601,4026982425),(1602,126457662332999),(1603,129207784300683),(1605,579425459663930110100766834826),(1607,8523364149784896331926),(1609,123159127916625),(1610,16644882537),(1611,1058472370967634059),(1612,8707921672960638025775),(1613,16322417233370934451429382),(1614,2951834876848101343246),(1615,8043600154838469697559),(1617,129207784276138),(1618,8671005660219421343883),(1619,7637780809464249835658),(1620,8634098664021563957402),(1621,824246153319178382),(1622,846818694760842776950768074774),(1626,927828395059970191),(1627,968375087236792473),(1628,12765664863547799822362),(1629,842273747646120104),(1630,104580717454789900630212700),(1631,65893947393870761792094364),(1633,124255217016946),(1634,1099002568590942322),(1635,1058466323049701515),(1636,6899906535768945041562),(1640,15033139280),(1641,1116994972370288697),(1642,846779546565165203),(1643,129207784317098),(1645,120410617364555),(1646,968375087236792467),(1647,1040432681274720431),(1649,114363102224523),(1650,8080516174183870578843),(1651,8523364137141049614495),(1652,11437499272096421175318),(1653,136901614297260),(1655,103367400792108542871592982),(1657,846779546028318867),(1658,8486430115490425069607),(1660,47832447049742),(1661,8265123242997524987979),(1662,8633913996085943459883),(1663,481918149437284378),(1666,7896044219949998620695),(1667,10551947470166701629457),(1668,11437373169657520111647),(1669,6125438744705404038538038238920710),(1670,11806925115755695177784),(1671,1017916332539568242),(1672,1121511768352768114),(1673,21475328047),(1674,175925887426585),(1675,66526963753040),(1676,1040455770481967273),(1678,2250768520160596975641),(1679,1441281085925613624),(1682,842268247806033966),(1683,118761685672083),(1684,1017933924859535474),(1685,747805852612901954708832616486),(1686,1058470171944280203),(1687,6863017558368784269427),(1688,6125540256393235927987932551790632),(1689,767611684168065468537604784168),(1691,1058460275534078091),(1692,1657384043480326221),(1693,21475328017),(1695,932341891634405515),(1698,6979977264),(1699,1751932692720738310),(1700,9187537021625127215218),(1701,53330340937759),(1702,12618117929806504124441),(1703,8338910223695174844530),(1706,343),(1707,1751930493697449994),(1708,436895348779548721),(1711,17833574498879822037737478),(1712,7504788693721075031186426613301288),(1713,1823983689688825871),(1714,1058470170803470504),(1717,1548335),(1719,936862535235256395),(1721,1017933924591100018),(1722,6863017558368448749683),(1723,1117005969499996217),(1724,842272098311438490),(1725,96768164479022),(1726,3288653839),(1729,13208413755560050876454),(1730,684626316318138392),(1732,146093548989188213104221175814),(1735,47834259308566),(1739,1008892638462214160),(1741,104576031409769848825667615),(1742,824256598410469415),(1743,824254950418817166),(1746,1116992772810154000),(1749,65893393987035604224016527),(1750,436899746691874863),(1751,8486322025807343861928),(1752,8043744286519219970071),(1753,67707889516604968001536096),(1756,950359589014364275),(1757,193520556802065),(1760,98967926169768),(1761,108203104088588605979025455),(1762,9150639005135377129515),(1764,1288149352678932494),(1767,927825091356975152),(1768,9150422813660022513722),(1769,5608458783281008812048),(1770,83566574952471),(1771,136354475475033),(1772,117657945514073),(1774,100948589850123809736286222),(1775,8670902054335764611211),(1776,1017931725836279922),(1777,119859249930267),(1779,896279554946818086),(1781,128655343083563),(1783,1058470170803527819),(1784,120906233092572646318964786),(1786,14026547288),(1787,1040455771018895529),(1788,1058460275534192779),(1789,1548344),(1790,8486434619096563007647),(1792,12323479006710718906382),(1794,6287829244992428595538186706436102),(1796,102816619585674),(1797,9150625516330956480680),(1800,491537),(1801,1008919578711621690),(1803,96767426256942),(1804,517946396431958042),(1805,846853145309220564801958363154),(1807,50031738740750),(1808,7785363769252576936051),(1809,2031713),(1810,846779546565034122),(1811,355816809846669343),(1812,1058470171138973835),(1814,986391135013650570),(1816,409860005374976025),(1819,391843407506825241),(1821,1008909131271200861),(1822,66526426824721),(1823,7416487435122425118868),(1824,1116992773749678110),(1825,1035945575932190859),(1827,109412029908202684592807978),(1828,1396146123604959254),(1832,1515580),(1833,86871082729502),(1834,1058466322848104590),(1835,8523287577596651708530),(1837,12483526717),(1838,8080367511959618904086),(1839,846816881224260179240499732502),(1840,932341341542989970),(1842,8486186877130685997079),(1843,6774587279018832520536411041497158),(1844,11678122044),(1845,1116979579207491614),(1846,9150553435097082044446),(1847,86871082762270),(1849,108203325485547936780312655),(1852,202317387915281),(1853,202317387923503),(1856,1117015866715603032),(1857,123323420545417065324077085),(1858,91277847448039477437923375),(1859,1058459725174530187),(1860,8671010164919097745583),(1861,127008761389254),(1862,104576326557677776622018591),(1864,238047421784081),(1865,1121524412870746278),(1867,11678122040),(1868,3154370577),(1869,10552519497145816121431),(1870,3959660561),(1872,1058466322848080019),(1873,87420772114478),(1874,909812896971366493),(1875,11409670193),(1877,458769),(1878,1117016967099867250),(1879,119305132630072),(1881,4243233054552609906714),(1882,8523364152535823220878),(1884,1504280895992488006),(1885,12322861938235893014542),(1887,8634058125027579355278),(1888,8523238035801190350995),(1889,8523238035801391882410),(1890,265743168031678486),(1892,13651108582383788711955),(1896,27505128679287941501263894),(1897,8539191583507310222807736428888104),(1898,134155586650226),(1899,3800421135786149535761),(1901,788217356300238993),(1902,1116980129030930460),(1903,1013396231512383511),(1904,1116992773750390814),(1905,113252852031514),(1906,846779546028163186),(1908,70730241089747271422132338),(1910,1040427732532715665),(1912,9529860139),(1915,175929981108279),(1917,96723216163139477241561184),(1918,1008919578443186230),(1919,1013409981984587792),(1920,6899902034917492613235),(1922,61479228978963046655519744161149763624),(1923,130872972157197963894317073),(1924,15975704552955713871886),(1925,8634116675671562698867),(1926,103367400765086945107173401),(1928,100953571006960863132860430)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c3423183830d45 0x4bc55e89e10bea 0x1f543288727066a 0x204c29e8a451b06) (w 0x4be09386f1101e 0xbb417882571935 0x234c4668ef711ce 0x291400b81a3025e)) (q (w 0x264409853d1b06 0x1bc437d880f192a 0x49c39c868b0e16 0xdd429280010ca2) (w 0x1a8438240999032 0x103422b8a3a825f 0x239c10b86d08347 0xbb60678ec485af))) (q (q (w 0x1b42158d4d0fe1 0x5ec27d877709c6 0x28346eb4375900e 0x203c292846507c2) (w 0x214c363878906ea 0x1f5408588190ca2 0x41c04c80011bc6 0x107449b835c86eb)) (q (w 0x96c12b8d888797 0xc521f5ce2700be 0x182475580511aae 0x144048431590ae) (w 0x2c746cf819280a3 0xdf401183c68123 0x89c13580670c22 0x179a1bec04f07ce)))) (q (q (q (w 0x13c5e782a50856 0x49c37888530da6 0x117453e8438854b 0x32f462e8d9b1826) (w 0x1ecc02f82a51026 0x340ad8ee30fca 0x214c36987fd1c3e 0x11ec40788570172)) (q (w 0x2e43fe8e1f02fa 0x1f5440c880f10ae 0x5f6000809906ea 0x21dc152c05108d9) (w 0x5f43f88e9b018e 0x387c006809902b6 0x194434587d50ffa 0x203c42b88530c4a))) (q (q (w 0x5f61ba88190002 0x1e240288a0d0eed 0x1f1416080c5017e 0x215c006868b02fa) (w 0x20643fe8e1f0ca2 0x2f3a028c7d506ea 0x388c402417d8892 0xfb61db8006878f)) (q (w 0x30443b845b0eed 0x1f942ec817d0fe2 0x106605c880f02b6 0x2c5d88633000d) (w 0x21dc15287768873 0x10e43f880c1018e 0x584027800d0832 0x215c34586250172))))) (q (q (q (q (w 0x203c40c865110a6 0xdd404c80010faa 0x13a44db405180a2 0x2665138a3b093a) (w 0xefc1d88521000d 0xd72152c9490802 0x39521bac4c7137a 0x1a245168107009e)) (q (w 0x10e62cf8d388833 0x341f544578d46 0x18c1f5445b9c3e 0x1b6420484f488c7) (w 0x119620687e48813 0x235a236c25b06a5 0x215a245c7e51bc6 0x1ff43e28de308b6))) (q (q (w 0x116e24587e50faa 0x11b2245c40d0f8d 0x18c1ff446d85c6 0x124617c827e87ff) (w 0xdea24bc0e51831 0x2acc24c84b706fe 0x127427580b9001a 0x284470f89bf039a)) (q (w 0x10343128863104a 0x46423d85eb10a6 0x183a1bfc7e50faa 0x15dc1b48c13039a) (w 0x305c41283a10c4a 0x122c3e8885310c6 0xdfa253c7cf0f8e 0x2d021bfc05108b6)))) (q (q (q (w 0x74c1b3861d1182 0x13ac015800d018e 0x3a345088e1f137e 0x16043ea81191342) (w 0xd9e42986d30d8e 0x230442883631681 0x34063861d0d46 0x387c4df84eb0056)) (q (w 0x4644d08e8d1422 0x1b1c3698367094e 0x116c1bf87f110a6 0x1fc425083a48057) (w 0xae01587fc86c7 0x12641af82fb000d 0x1bc405c804f093a 0x49c5088e1f0e6a))) (q (q (w 0xbee3f28497101e 0xbec3d988cf0fc9 0x2844117873485f7 0x2684276840d10a6) (w 0xbec117c7f10fca 0xae015845b0faa 0x304c3128ab308e9 0x18c4298a110e6a)) (q (w 0x140464e84ed00be 0x11ec08c8c5d081a 0x8bc3f287d5057a 0x201c3fe802b0faa) (w 0x341f587c48057 0x1f543f28a111c3e 0x36c41f58a82845f 0x32c24e86b70172)))))) (q (q (q (q (q (w 0x1eec43188530546 0x1f5411785310fb2 0x365c3c1422f8056 0x36cc70f82c100b2) (w 0x1f343ed87f30f7a 0xae0ad802b045e 0x13fc51d8e5b1041 0x70c697422f89d2)) (q (w 0x70e2bd860103ae 0x9442dc8acd0e25 0x6bc0e142a380ca 0x15a420682a30f66) (w 0x13c57041c380a2 0x24f402a81e705f7 0x11845654055835e 0x17dc1c183cd075a))) (q (q (w 0x8c55783f11096 0x2b3400386b90dce 0x194128836b0896 0x70c20680550f66) (w 0x156015858109a2 0x1ae424a86450091 0x10345da83f3093a 0x24fc0f684e08387)) (q (w 0x79c11781c3009e 0x152c0d78c3306be 0x159a0e1c0510af2 0x103415141e783ce) (w 0xac2b481c30f66 0x2a9c55741c380aa 0x10341288acd0d72 0x152c45f87b300ca)))) (q (q (q (w 0x358202ac0550386 0xcdc18781c104b6 0x17ac2c08a87066a 0x194434587d50a9a) (w 0x14446b81270e2e 0xe7c1e9858a8387 0x1284188869d1026 0x1cd45438a3b093e)) (q (w 0x194436e868b09a2 0x70c3f888d70216 0xac02a87390df6 0x59a02ac7e50faa) (w 0x59e1ab8359098a 0x1943d981af03d9 0x8bc43a836b009e 0x1440b383890892))) (q (q (w 0x29345548d648387 0x8be2a28a4b1ae6 0x24fc2e68c9305f5 0x64c6e087ad04be) (w 0x18045d08cdf0502 0xde449e42a38af6 0xc6c3d942a38546 0x70c02882a305f7)) (q (w 0x28ea151c02b00aa 0x337a187c40d1262 0x8640988ceb1952 0x7b449f824312fa) (w 0x13a4287830f009e 0xbfc55b4131835e 0x17340038cdf1202 0xd7c0988a1b089e))))) (q (q (q (q (w 0xd5c0ad88bf127a 0xa8c17d857906b2 0x1540e18051045e 0x187202ac7e50056) (w 0x215c0318abf1d92 0x2ab425580bd02c6 0x34b425887d116ee 0xe4400387670046)) (q (w 0x127441285490a3e 0x214c312848b10c6 0x1bec1b181270e2e 0x118436e86b70d8e) (w 0x194442987390f66 0x122c217882510c6 0x2f626880510f9e 0x115a098c2fd1ae9))) (q (q (w 0x12c44048b0d0dee 0x1c3b88d2d16e2 0x96c12b87b30722 0xc6c51d849d08c2) (w 0x15242f588510572 0x1c2c36e868b0a3e 0x103412641c38ca2 0x214c35b873b0172)) (q (w 0x2acc20d84aa8433 0x204c29e8aad0eee 0x53c39a849d0722 0x53c6968006829f) (w 0x152410c806300be 0x70c39c86fb0a3e 0x1440158055017a 0x53c18987b2829f)))) (q (q (q (w 0x2f60158055017a 0x214c35b8ebb0e75 0x1034741803a829f 0x18741b286510dba) (w 0x2b440a7806300be 0x203c42986c706ca 0xac26880bd0fe2 0x1af201dc7e500aa)) (q (w 0x13a41f640638906 0x125c2248a3b0132 0x1b74015803b00aa 0x216c46040bd8ca2) (w 0xd9404d85f3018e 0x103439a8a3b101e 0x1b7435b80bd0fe2 0x154268865110a6))) (q (q (w 0x201c3f2802b0076 0x15442b783a68077 0x4440de865880ab 0x33c344878b14ba) (w 0x1884429862504e2 0x10a446640bd824e 0x5820a7c6510e16 0x18941ff83eb16d6)) (q (w 0xcdc6c441c390a6 0x1af4473811500c2 0x1944345846d1d66 0x70c23084088433) (w 0x1b7439a8a3b07d6 0x18941ff82c10ca2 0xec3e241c390a6 0x13440e187d4845f))))))) (q (q (q (q (q (q (w 0x1f94015822f0387 0x2f605e87d4845f 0x70e3f281c30f89 0x1dda0d2c1bd0349) (w 0x10f43fc41bd8992 0x1a121c4950932 0x694166424d9d5a 0x6961388ce90222)) (q (w 0x14cc39d896b10c5 0x327c44f876684b7 0x11c11b84c9009e 0x2e406780bf0fe2) (w 0xa8e55588c0846f 0xbee02384bb1d69 0x214c39d8625046d 0x3ac42785d4846f))) (q (q (w 0xc4e2618dd4861f 0x25c153856f12e5 0xc642e285c10842 0x189c09387170de2) (w 0x206218cc0b90c12 0xc6430b81bd0ae2 0x7a42e08d57054e 0x9c470c853d041e)) (q (w 0x49c38b86f113ae 0x6f642b80bf0196 0x13d4556854f0871 0x1afc36c8dbb1c36) (w 0x1c2c36e8b6b00ce 0x1bec42986c70ca2 0x44408a810b0e72 0x2662085c1190136)))) (q (q (q (w 0x83c00441198736 0x275c70c80c50052 0x12bc34c4009801a 0xa7413c816083d3) (w 0x33fc42b8625012a 0x58213cc8531736 0x13a4233429d8012 0x18470242a78856)) (q (w 0x2faa18cc027033a 0xbe02f8161005e 0xdc426386ab06e9 0xc640b1405f86ba) (w 0x58e322867702be 0x103451d83651ccd 0x384a18cc4a1093e 0xf0422943639ba2))) (q (q (w 0x36209dc0050276 0xc643f843678896 0x304451d40998132 0xca18cc853118e) (w 0xdae1dd807b174a 0xdc624e80471059 0x1eca1bacb0705f5 0x3c343fe437f93a2)) (q (w 0x336c1c743898eee 0x49c38b85c50856 0xdc61b88c528723 0x9c467480b90841) (w 0x1bc43048677129e 0x305a1cfc1270e2e 0x1f9464287fd0822 0x6a43d943a58eba))))) (q (q (q (q (w 0x80610087b28353 0x1eca0fac1f50f65 0x89c04041ff83fe 0x8f611e87b28103) (w 0x1eca102c2270409 0x6bc3d941fd83fa 0x1be03787b2835f 0x1eca11cc2390f65)) (q (w 0x1ec3d9407980f2 0x1ae03587b280f7 0x1eca0d5c1ab0f65 0x97c3d9426184c2) (w 0x7ce0f987b284bf 0x1eca1d6c9570f65 0x27ac3d943c18b2e 0xf4e38787b2879b))) (q (q (w 0x1eca1f5c99d0f65 0x89c4b443f39252 0x106e11389ee8813 0x1eca026c04d0f65) (w 0x89c454442197b6 0x10be5cb87b28853 0x1eca21ccbf70f65 0x301c3d9443d97e6)) (q (w 0x115e5c987b288a7 0x1eca233c8870f65 0x319c3d94427884e 0x125e5dd87b288eb) (w 0x1eca253c92b0f65 0x24fc3d944a9994e 0x12be45787b28957 0x1eca25ac8bf0f65)))) (q (q (q (w 0x89c51f44bb99ce 0x131667987b2897b 0x1eca263cc030f65 0x35243d944e199ca) (w 0x13e64aa87b289eb 0x1c9227fce0b0f65 0x89c47c450b844e 0x14865bf87b28a2b)) (q (w 0x1eca110c2210f65 0x2d443d94525924a 0x14ce64387b28a53 0x1eca29bc9270f65) (w 0x1a3c3d9454f91fa 0x47e08f87b28acb 0x25ba2b8cc3b0f65 0x89c295457f844e))) (q (q (w 0x6ce11381b28a57 0x1eca2c4ca650f65 0x31043d9458b96f2 0x167e5ae87b28b2f) (w 0x1eca2d6ca030f65 0x2a443d945b391d6 0x176648087b28b73 0x1eca2edce290f65)) (q (w 0x347c3d945dd9b5e 0x17be57487b28bcf 0x1eca2f9c9e50f65 0x10943d945f59326) (w 0x185666f87b2884b 0x1eca13bc2770f65 0x89c734461b9cc2 0x18de3eb87b28c67)))))) (q (q (q (q (q (w 0x3a5a31dcd190f65 0x37f43d9463f844e 0x19565e887b28c8f 0x1eca32cce890f65) (w 0x1b943d9426584ca 0x198e44287b28cc3 0x17e2332c7ef0f65 0x3b043d945f9844e)) (q (w 0x1a1e76187b28cff 0x1eca347cedb0f65 0x24743d94699902e 0x11ce23987b28d3b) (w 0x1eca351cb630f65 0x11a43d945c38b86 0x1aae64787b288d3 0x1eca35dceed0f65))) (q (q (w 0x34fc3d946438c86 0x1b0677287b28d7f 0x1eca36cce870f65 0x2dc3d942b5856a) (w 0x5960b287b2816f 0x1eca372cf010f65 0x2f2c3d944418882 0x52e0a587b28ddf)) (q (w 0x1eca1c5c38b0f65 0x30743d9421d843a 0x18be31787b28de7 0x1eca337c66f0f65) (w 0x4f43d9426784ce 0x1bde44687b2827b 0x1eca03ac0750f65 0x82c3d941cf839e)))) (q (q (q (w 0x3de07b87b28417 0x3ca1b5c36b0f65 0x2443d940f3844e 0x4c609887b28123) (w 0x1eca113c37d0f65 0x7b43d9426b84d6 0xdf61ca87b283db 0x1eca0ebc1d70f65)) (q (w 0x1cc3d943959186 0x114622887b280e7 0x1fc2380c0771949 0x1443d047059972) (w 0x2af40ca86ea8e13 0x1c3e3048677121e 0x1ec387816d1301 0x974037875a8e27))) (q (q (w 0x1c0a38fcabd0e1e 0x35142db83370ada 0x37422dbc649119a 0x19444f883e11446) (w 0x303c3e987cf0f9a 0x15d40034703857a 0x16c4289849d0fe2 0x76c529451385ce)) (q (w 0xb9c38785128b63 0x1c2438182b500f6 0x144e2198807057a 0x201c3f28215101d) (w 0x144c32886dd0e16 0x17a10ac8190b02 0xec61d8851396da 0x250c612849d08d1))))) (q (q (q (q (w 0x41c09181370aea 0x1ec31184a7000e 0x394c19c84c088d3 0x234c0b88e5a8983) (w 0x15d6384821505ce 0x1ba4381c1710f0d 0xaf447086510d16 0x1443cf87d3042a)) (q (w 0x168c36142158aea 0x20fc1e78d5f1182 0x3c72a8b6b00ce 0x41c0138111009e) (w 0x1a2451680cf0f16 0xae22bac7f107ce 0x34468545a38c92 0x3260ce82cd0192))) (q (q (w 0x23fc4448029010d 0x3246b040878f9e 0xa840438271066e 0x944473846d0da2) (w 0x19dc33386510d16 0x34609387170c12 0x239c23682e1010d 0x194434586d104a2)) (q (w 0x2ea2043c6090cce 0x10ac2aa8afd0ad2 0x2e424c849506be 0x1bc43048677059a) (w 0x351c14e4569824e 0x84c19a80cb0c2e 0x19146a58abd1d8a 0x351c42b42138c12)))) (q (q (q (w 0x15a430b82c30342 0x15d446684c9066e 0xb9417086490eee 0x8bc236821305be) (w 0x189c3d08807101e 0x1a2c38586450cee 0x8542c086510c12 0xca0d0c7d504e2)) (q (w 0x396a109c3bb1512 0xb943bb88cd02da 0xa7603d870f0c92 0x182431381a10b02) (w 0x1bc3ae45758faa 0x16dc55e870f04ba 0x103439a8a3b08c2 0x15d4403880f0fca))) (q (q (w 0x182436e870b0c4e 0x6843ea85810ca2 0x1740308d888343 0x11b419b87a11b92) (w 0x1914328868b1a26 0x13242b445758c12 0x3443bb819d0fe2 0x1b444ea82df101e)) (q (w 0x9c4328868b0bd6 0x68410a8581010e 0x215a068c2150c16 0x1e846e48de30012) (w 0x1fc2004c6090c8a 0x133c00341a18832 0xb043c481a10016 0x68630486450f42)))))))) (q (q (q (q (q (q (q (w 0x1d743bb88350a25 0xc5471887f10172 0x1ff436b804f10ae 0xaf43d08dc91bc6) (w 0x684304864501a2 0x26439a41a18faa 0x1604403880f0fca 0x214c35b86510dba)) (q (w 0xac3d0409989a2 0x3440d080990833 0x139402782a68343 0xa9e1dd8e551366) (w 0x68610a860b0341 0xad403d892f1ca9 0xaf40d080d10132 0x5b40b784b8899f))) (q (q (w 0x843f887890973 0xad440387fd08d2 0x68415e80d10faa 0x2c941a44513899e) (w 0x15a60b6877702de 0x201c3f28a3b184a 0x144c2dbc6510dba 0xe72267c1a1099e)) (q (w 0x94434288ff06be 0xe7609386f1101e 0x133c28a83bb0a76 0xe72289c0d10132) (w 0x150c3f880b90762 0xc3432780c9059a 0x11b40ee82e10eee 0x262436889d511ce)))) (q (q (q (w 0x16044078251033a 0x19dc33386510d16 0x16c0db40c98c12 0x1ff401088ff0f12) (w 0x32440782510fca 0x133c40380870a26 0x182c0d080d10b02 0x41c1534021842a)) (q (w 0x2fc1c540878d12 0x189c14e40c985ca 0x30c3a040d18c12 0xe243bb86c905ca) (w 0x1e2428d85108343 0x10c40d0816d1cb6 0x1f5413888070ffa 0xcdc0cc861e8343))) (q (q (w 0xb946418b71121e 0x19dc328868b122e 0x33c04d41998c12 0x1dda04dc7a1101e) (w 0x347468a41dd8692 0x1a2c3d0877705ca 0x396c64142158ca2 0x5d40b88777053b)) (q (w 0xe260ba87708693 0x1e7c3cb84a3108d 0xec64238796873b 0x1b641d886230d55) (w 0x128e0238377093a 0x1c3c32489cd0c71 0x160430486270e26 0x1fc41ce807b057a))))) (q (q (q (q (w 0xaf4010803f08b2 0x8401f82bd0946 0xd8c71e8a2288b3 0x1f3424587d30482) (w 0x1de2120c03f0f1e 0x394c19c8c5702f2 0x2c3c3cb85730762 0x8401f82bd0f3e)) (q (w 0x55403a800686c7 0x1c7c12e8dd280eb 0x218c0b68b5b0bfe 0x1332251c16f057a) (w 0x324c25184cd920e 0x1e22251c2bd02de 0x324c412866d1d3a 0x5cc5ad870e899f))) (q (q (w 0x128c77d84cf00de 0xd8c03a86510d16 0x8422c82bd0482 0x345c2d1871e80eb) (w 0xe742a6858107ba 0x90430486270ca2 0x8401f82bd08b2 0x324c15e84cd06c7)) (q (w 0xe740b784a388b2 0x1336010803f057a 0xd8c29382e71d01 0x1bc77d88930e1e) (w 0x1944251868b0dba 0x116415e8241073a 0x1fc42668021007e 0x13042b9407580ea)))) (q (q (q (w 0xaf43cf8b0f0f1e 0x234a01fc021007e 0xfc0b88e5b04aa 0x6ec329403f80ea) (w 0x2af44878337066a 0x9c4304867711a6 0xfc21987d280eb 0x906219803e8377)) (q (w 0xb8c17083371da5 0x90436888e7024e 0xfc010854d0b02 0xe1a01fc1bb04e2) (w 0x2d820ddc3371106 0x3ab408142419722 0x1514299860d000e 0x2064010803f0866))) (q (q (w 0x8dc0278374807f 0xfc01082bd08b6 0x1b7451d8d0c846f 0xaec32882df0d16) (w 0x2b5c3f28479068e 0x1c2f28297013a 0x2a74569835d0486 0x2f43e3409d8426)) (q (w 0x358214bc78f0f9a 0xc5c19b807505c6 0x15342c0829704e2 0x182431385eb0042) (w 0xa5e01f81270e2e 0x1c1af8ad502d1 0x396c0b78c9307de 0x38643f28317020e)))))) (q (q (q (q (q (w 0x84c14b87d504e2 0x15c40c9829903b6 0x189c3f880211946 0xfc42986b70c12) (w 0x64c04e85930736 0x16ac64c8c2b0ae2 0x27615e8021007e 0x1a0b4c3b904f9)) (q (w 0x26a45448b890ce6 0x258a04ec09d076a 0x9c470c85c5020e 0x1f5413ec1270e2e) (w 0xa5e29d81db0b22 0xa663e6822f0f1d 0x10ac30385590925 0x17042e282df0bae))) (q (q (w 0x19dc29d827119d2 0xaee09387170c12 0x53c0aa88c51d4d 0x1f343e3848b0532) (w 0x17ac2a682970576 0x90c05c8085013a 0x556010803f15a6 0x122c1a3c251029d)) (q (w 0x201c15d83638f8e 0x2b4c12180b902aa 0xfc2f5854d010a 0x1e3a0aac09d0042) (w 0xdaa043c7cd010e 0x3a8404388e50d1e 0x16640ed800704fa 0x82c30486450776)))) (q (q (q (w 0x1e8405e88068487 0x2f629d82430fca 0x22742748a3b100d 0x1f942e2842b000e) (w 0x90c05e87d504e2 0x194436e853b0416 0x166205ec1270e2e 0x82e00583bb040a)) (q (w 0x90e403822f0f41 0x289a13ec3630f99 0x201c3f2881f08fa 0x214c35b86510dba) (w 0x49c38b82710b8a 0x8142cc839b04fa 0x2f410582430276 0x27429d85eb0a9a))) (q (q (w 0x2f63f88021007e 0x2f209bc137094d 0x166205ec5ab02aa 0x2f41da809d052e) (w 0x9c447282988277 0x139409387170b8a 0x2bb41ef8a810856 0x8409d867d12be)) (q (w 0x2f41da809d0a76 0x262c08008813b 0x2743ea858101a2 0x192415c8806813b) (w 0x18243f280750c4e 0x16043ea80bd8ca2 0xfc2f580210a9a 0xb84782409d813a))))) (q (q (q (q (w 0x9c436888e708da 0x1944093868b0e2e 0x1f542f5854d0b02 0x274068c03f0042) (w 0x21e5a18086813b 0x33c09685170f11 0x9c440387a1054e 0x28f400387f1010e)) (q (w 0xeec2d3864d010a 0x7d401f80210016 0x8dc3d04087813a 0xfc010837500f6) (w 0x21c004409d810e 0x2743f881a10faa 0x2f2004c0d1010e 0x16043f2840d068e))) (q (q (w 0x242a685eb0faa 0x182c4038021007e 0x111c58c4009807e 0x1dac1e0835c810f) (w 0x1c18781c7010e 0x2ce410984f50bb6 0x1f542ba809d8a8a 0x2401f85450426)) (q (w 0x8bc3e640bd8042 0x1cec23187da81a3 0x2f406888b9045e 0x2f601080090f42) (w 0x11b455583350375 0x1a2c12888e70da2 0x1f54068c6510e16 0x15342c0809d100e)))) (q (q (q (w 0x24010803f0bd6 0x5560b9875c8277 0xae4513825d1bb2 0x6ee36e88070fca) (w 0x6ea102c44f0ba9 0xaf42f5854d0296 0xfc3ea85b70ca2 0x4ec05e80090042)) (q (w 0x201c06883628013 0x15342c0813b0012 0x182c010803f0bd6 0x17e41ae4009807e) (w 0xe7a010c005010e 0xec43f8849d0ad6 0x1e643c78e41073a 0x2415e80510f3e))) (q (q (w 0x21e2648366807f 0xfc3ea8007042a 0xb8456e403f8016 0x161c0ed85a10aca) (w 0x9c1c6839b071e 0x28b4344804f020e 0x1f443c7846d019e 0x1914328868b16ee)) (q (w 0x2439c86fb0c12 0x267a05ec03f0fe2 0x36240d2839b03c2 0x13c08a800f0c22) (w 0x33c51686890f16 0x1bec30486770c8a 0x1e84068c7f10e72 0x1944345881308da))))))) (q (q (q (q (q (q (w 0xfe004803f017a 0x1e8415e81c3100d 0x378c0de403f807e 0x204c23680d1101e) (w 0xfc00486510d16 0xfc20c87a10faa 0x41c0948244807f 0x18f405c852e817b)) (q (w 0x2403d800b094e 0x1b7462a8a3a81a3 0x14f42e2842b0ca2 0x1f9413881270e2e) (w 0x19dc0688813101e 0x9c401f80bd0c12 0x4a640387d50012 0x2e940ac89d90165))) (q (q (w 0x10c01a8d7b12c2 0x3dc0ca80e3009a 0x5bc05c82cd18de 0xccc72d84a702da) (w 0x3afc70c8317020e 0xaf403d864703b6 0x2430486270cee 0x4a43ea8271007e)) (q (w 0x6640b6877681c7 0x203c3f287fd0632 0x1f5409480e3007e 0x182c384403f900e) (w 0x2f406840e3807e 0xfc1a480e2817b 0x3bdc00a89d6807f 0x182431386510d16)))) (q (q (q (w 0x37c200ac2710012 0x3464ba864b04e6 0x674742834d121d 0x204a071c271129a) (w 0x38c40740f78012 0x19dc01f87d501ee 0x69201fc6090cce 0x28b43448115001e)) (q (w 0x3b72007c78b019e 0x544c08e410672 0x1d417382bd0002 0x1b8c3a140018a9a) (w 0xbec24e83090d62 0x5654e80470c56 0x543f8800f0f41 0x1b742a582bd0486))) (q (q (w 0x182433b86450ca2 0x153403a82e50012 0x182c01f87d50002 0x3e01f87d50002) (w 0x1ddc15c81731649 0x1944071c8070fca 0x5403a82e505ce 0xb9432886dd057a)) (q (w 0x562a5854d00ea 0x9c430486770179 0x13cc3c440bd8342 0xae40b684a1161a) (w 0x1f943bb8a271476 0x194405e86dd100e 0x1d417282e105ce 0x153400080150fe2))))) (q (q (q (q (w 0x1f540078009007e 0x3c3058000801f 0x204a000c03f0faa 0x43ea87a10432) (w 0x9444c7400f8012 0x3c0b681dc802b 0x9c412886270d96 0x2430487d51026)) (q (w 0xf5404240018002 0xfe03d800f86ee 0xfc203ac0c51a15 0x39e402d84110b0a) (w 0x12cc3a1408584a6 0x2f60b6816f0eaa 0x1e8207bc4c9008d 0x234c12e8e5b017a))) (q (q (w 0x14412a8819157a 0x132c2218a5e817b 0x1ce03985e109fa 0x378c6e483151419) (w 0x151c00082bd17b2 0xb043c486090c8a 0x243ea815b042a 0x1d74057801a8253)) (q (w 0xd740298007061e 0xe3424f83af0216 0x41c005840b13f2 0x1a2436b804f05be) (w 0x1fc451680cf05da 0x405e82bd0252 0x204c30486450a8e 0x8541608789101e)))) (q (q (q (w 0x6e00487d502b6 0x13445ec809b0fe1 0xaf400d802b0fca 0x56c00485470002) (w 0x2dc4258886a8037 0x1ddc23084ed04ae 0x374412886303ba 0x13429287fd080e)) (q (w 0xaf42348bd9027a 0x11b42a387d50002 0x1e8400486510d16 0x34ec3ae402b8036) (w 0x5b40b9804d9cb6 0x11dc22e8d5880a7 0x37646188b710b7e 0x1fc402981dd0eee))) (q (q (w 0x1a2c3ea802b0137 0x214c36386510dba 0xc62015c01b0f42 0x415e8bd90ad2) (w 0x6c3d080090a8e 0x3762057c02b0fca 0x1f9439a80af00a6 0x194434587a10056)) (q (w 0x29b4466401b8036 0x12843ae825d082e 0x1b5c12d82e100e6 0x1e243f880cf05da) (w 0x8bc160821501ee 0x1f5400082bd02b6 0x6c2a680bd0bd6 0x11b430486450e16)))))) (q (q (q (q (q (w 0x26a015c6510d16 0x6c05e87d5007e 0x1b1c32886dd0d16 0xfe01587a110a6) (w 0x1944071816f0539 0x1f9415c825d0eba 0x194401587a1007e 0x153405e85eb0faa)) (q (w 0x203a00dc8070036 0x199c12888131d0a 0x2400d87d50c12 0x4741c288628057) (w 0x222c460858d004e 0x66c15f87f10a82 0x262407b86a50c9e 0x1f940c586170c3e))) (q (q (w 0xb8c4098deb1146 0x1bec15c8335066e 0x1b440ee8aab0cce 0x1944304873911ce) (w 0x2f42f587d50002 0x944015854d0012 0x1e22000c8070036 0x43ea82c102f6)) (q (w 0x263ea87a1042a 0x600483490001 0x1f943ae8c5d1271 0x2143ae40098f42) (w 0x1a015c8130037 0xfe03d800b16fa 0x14e0ef82491111 0x1ce0288e230f2d)))) (q (q (q (w 0x1f34091894311a5 0x12a4711800705be 0x1cc3e28277094e 0x26e2a480010bb6) (w 0x1a057c0010f89 0x1b8205ec4a70246 0xd7c31e83cd077a 0x20ac6c18551032a)) (q (w 0x1ffc40289511002 0x1bc4039807b1c46 0x2f204dc09b024e 0x3bc446640bd8882) (w 0x38e3c48339021e 0x1f3447287f3017a 0x1f1413b84a71c46 0x42e000807300f6))) (q (q (w 0x2172087c00b0499 0x1dbc07382f318a2 0x1fca08ec16d017a 0x20ac08e810f01c6) (w 0x2bc71187cd100a 0x42c2a3807300f6 0xfc3dd40738136 0x240c18e869716b6)) (q (w 0x1ef43e1878d0fe2 0x42c2a58259158e 0x153402883e70002 0x171c3e2403f80e6) (w 0x1fc4358887c8137 0x6bc00583a90c7a 0x1a62071c0010f1a 0x345c356886905be))))) (q (q (q (q (w 0x1e5c07183950fe2 0xfc04d878d0f3e 0x38e000805100e6 0x231c18b852d0f99) (w 0xd44345869310ce 0x18540ac82690666 0x27644b081cf0166 0x101c0458187174a)) (q (w 0xd4671824718a6 0x35ec07380db03b6 0x12ac31e86ef03da 0x2bc0d7866f05d2) (w 0xfc04d80e300f6 0x28d201fc00100e6 0x12440c981f519ae 0x387c3fe4073800e))) (q (q (w 0x1524039409b809e 0x3a343fe40738442 0x1cc3f886110736 0x1e8449987d50136) (w 0x152410981310e72 0x61a039c0af007e 0xbfc048c2f90122 0x9dc05e82210952)) (q (w 0xfc039807b015e 0x16bc1d388cc80e7 0x201a071c5870ade 0x2b4c1d784011bea) (w 0x2c003891f093a 0x204a085c0af007e 0xd7c02a410f8a7a 0x378c3b1826b0876)))) (q (q (q (w 0x18243228dc90ffa 0xe9a02ac1270de2 0x15421d8eab0aa6 0x43c09386f11bc6) (w 0x42c40780559026 0x1cc05787d50bd6 0x1434595410b807e 0x1c04d844b123e)) (q (w 0x58440380b9020e 0x42c02780790e76 0x2bc3ea86090c8a 0x31fc29e80e28217) (w 0x18f40ca8813101e 0x49c37885eb0016 0x1fd2071c7390df6 0xe6c74680e300aa))) (q (q (w 0x214c36985eb0c22 0xfc03980af0faa 0x1b8a02ac10b0fe2 0x1b743ae825d0546) (w 0x58408a86511486 0x1ac440386090c8a 0x42c3f88055009e 0x1cca02ac7a10faa)) (q (w 0x41c72d88cd0b62 0x1ec07388ab017a 0x29e409b800681c7 0x36c72f410b8016) (w 0x12bc72184a70172 0x1b1c07187f1100e 0x42c03988530faa 0x3a6a02ac0af00aa))))))))) (q (q (q (q (q (q (q (q (w 0xeec35486090c8a 0x1c30187f10c22 0x2bc01f80550442 0x38e00582a880e7) (w 0x1e22087c6bf0849 0x17a08acc251196 0x13a40ac81850162 0x51c01b83b30a02)) (q (w 0x3164303405f8736 0x132416d849514aa 0x2c63d882ff01be 0x45402f8823030a) (w 0x1e843fe875d082e 0xd1432187d5100e 0x3194003810f048e 0x1cc2a380e3149a))) (q (q (w 0x17e057803f00aa 0x3423f86e3044d 0x372442b84db1826 0x1b743f88de30ffa) (w 0x1b4c30486450ca2 0xe6c3d0880710a6 0x151c071805f0c22 0x17e02a80af00e6)) (q (w 0x3a842278d1105b1 0xaa2039c007051a 0x1f52039c0730a8e 0x1e403987a10136) (w 0x17c01f8055015e 0x1ce03c800680bf 0x1aa425480bd0121 0x1ec110800704ee)))) (q (q (q (w 0x17cc05881868123 0x22ac00380bd1162 0x42c03d847101ce 0x1414396409b8122) (w 0xb4c2e981870bc2 0x190c4a580eb01b6 0xdc1d984a7068a 0x14721810f0086)) (q (w 0x293404d8611095e 0x2bc08580910a8e 0xfc02a805f00f6 0x370417c81d6806f) (w 0x4c42558d7b0402 0x38845074055835e 0x9743dc80b91a0a 0x2b9a02fc78f0e9a))) (q (q (w 0x1a0400386ff01ca 0xdf2048c1af0cb2 0x11445af409b872e 0x7d411e82470f72) (w 0x1e8402781af0326 0x17c04887f10136 0x75c16f82ff05f2 0x15402786b100f2)) (q (w 0xdc05781af0262 0x22c133405f807e 0x18f46bd81f319c6 0x26e0d784ab0123) (w 0x26c03c860103ad 0x6bc02f854b0ac6 0x17e01f8037015e 0x6bc25580550121))))) (q (q (q (q (w 0xdc02f807b015e 0x109c2fe405f807e 0xa3422786a90c2a 0x1b6a048c00b000e) (w 0x170c2b885c901fe 0xbfc30a82810326 0x18f407581f3156e 0x2441ca82e90956)) (q (w 0xdc05781af013a 0x1822048c03f00be 0x176416f80b90716 0x1e84039828d0c2a) (w 0x2bc0d7805f0122 0xd140ac4073806e 0x27645d281870166 0x338c01a808b12c2))) (q (q (w 0x252c6bd863d03da 0x1ec37b866f0dde 0x2bc0d7809d00e6 0xd601f803700be) (w 0x3aaa01bc7090c16 0x206201fc74d19a6 0x20dc3bb878909b2 0x5dc01f81710c12)) (q (w 0x182c01b803502ea 0x322c5ef4035806a 0x17e22383d8806f 0x1b44328870b042d) (w 0x1f0c3df807391ce 0x22e2c080350002 0x1443cf80730f31 0x1c2c16b87fe80e7)))) (q (q (q (w 0x160471180918ca2 0x102204dc3c7006a 0x39c455841b014e 0x239c1d586d0813b) (w 0xd4328870b02ea 0x31b40838caa8163 0xe6c05887fb000e 0x2743f887010c22)) (q (w 0x214c36985490a2a 0x160404580730136 0x30bc1c4409d806a 0x152417985950b3a) (w 0x2c6333823103b6 0x1c0f1808f032d 0x83c05887d3101a 0x18cc11982310542))) (q (q (w 0x1c403b82510c7e 0x199c04d809d009e 0x1cc32886090e16 0x201204dc0350b02) (w 0x39c15240918122 0x384146841a813b 0x27438080b1800e 0x16040398e230122)) (q (w 0x24604d808b006a 0x26c04880770161 0x22c2c0803500e6 0x1ef41f08b4e80e7) (w 0xce45ad877b02ea 0x1e3447386d10ca2 0x14400087b50f86 0x5e4434408b806a)))))) (q (q (q (q (q (w 0x39ac3bc817b0f2e 0x944368887f139a 0x1443cf878f0f32 0xb5c4044051806a) (w 0x1d7a048c6510e16 0xfc128863f139a 0x26e0b8817502ee 0x1b4404ec2f30eed)) (q (w 0x9444e687028163 0x1b446ce89888167 0x39661c841a817b 0x5aa07fc0e71156) (w 0x13c4e040e581ca 0x24604888108217 0x26e3e9809b0f99 0x26c07280db0161))) (q (q (w 0xd403980911c46 0x2012058c08b00a2 0x14404d80b10166 0x2c7a04dc0351c46) (w 0x42c128803f01b6 0x199c04d804f00e2 0x22c04880510c12 0x334a01fc03500e6)) (q (w 0xf444a9405182ea 0x17042f6884d1a8a 0xc3437687070a7e 0x199c38b8d310c3e) (w 0xcd419b82f10e16 0x1b443288609024e 0x1e9a038c25111ce 0x239c3688667066a)))) (q (q (q (w 0x1f52039c2510c12 0x153401a800100e2 0x40a045c03f0b02 0xfc01a808b01e6) (w 0x144368408b8c1a 0x21cc20f840280a3 0x204c0f280728123 0x153401a800100a2)) (q (w 0x1c24306803f0116 0x142c24a403f9032 0x74c41a87f115a6 0x15c42b875d0172) (w 0x37246f187fd009e 0x1ce442989330c4a 0x160401f80af07ce 0x1e8401a85490a2a))) (q (q (w 0x76c4c140518faa 0x396c2878aed0b32 0x17c4d98107025a 0xcc003828d089e) (w 0xfc01a800b0776 0x2b4c21f83ca80bf 0x1fc40bc8e9a8117 0x2e472d88350116)) (q (w 0x20c4689804f0eba 0x1a2c6e487fd1a0e 0x1e8442986510c4a 0x14402f8035007e) (w 0xb3a028c7d5015e 0x27f40278373037e 0x214c20386250802 0xcc2748807104a))))) (q (q (q (q (w 0x1ff2019c0510776 0x1440578807019a 0xce3d087d50066 0x293401088411ac9) (w 0xcc2a28a4b1672 0xfc057803500a2 0x117a010c03f0c16 0x1746b180030e42)) (q (w 0x65c48a400380c2 0xc0c047805d1bd6 0x1f540038829066e 0x239c36886670542) (w 0xd412880010c12 0xce00580210f42 0x1d2421b80950b89 0x1af438a82a10006))) (q (q (w 0x1b443e5873911ce 0x17ac000878f16ee 0x14601a8021007e 0x1fdc422838106d9) (w 0xc4440185551a8a 0x62c48a856f03ca 0x1a9c09386f1032e 0x1740308d630c26)) (q (w 0x1fc44f6877280bf 0x2e6c42b80c70176 0xd401f82750222 0xcdc02f83028117) (w 0x239c36888290542 0xd41f3800104a2 0x2bc04586090cce 0x1e8401980510042)))) (q (q (q (w 0x1462a380e28067 0x1f546f182791025 0x2bc01a800100a2 0xce3d080330042) (w 0x15340008deb00e5 0x8401987d5006a 0x100c0258b9c8043 0x182c0104033883a)) (q (w 0x182c01f4021807e 0x13ac2b6812e8097 0x1b0c6dd8d450b4a 0x396c0b7875d082e) (w 0x203c6898aab066e 0x231c01082510ffa 0x1944385868b10a6 0x16043ea8807006a))) (q (q (w 0x1462a480350a2a 0x1ff46ec819f0859 0x1b1c4c480730826 0x231c61386090cce) (w 0x1c011800b10a6 0x1fc405c80e101b6 0x42c0f280ff01ca 0x182440386671026)) (q (w 0x2bc01a80210002 0x22aa011c7d500a2 0x1c3808077008a 0x1b4447382df14fe) (w 0x8c01a8021015e 0x1462268286808b 0x3fc0b68dd90959 0x1c409807702de))))))) (q (q (q (q (q (q (w 0x239c72d80210faa 0x1140578035100e 0x8436882df14fe 0x8e01180af006a) (w 0xa8419b84a115d5 0x1b4447388631a8a 0x271420387f104a2 0x1c1df8df900ee)) (q (w 0x201c2a685eb0faa 0x8c01f8021006a 0x13c5618caa808b 0x9443688b1f05be) (w 0x11402fc0e10c12 0x11601080af006a 0x43da8cfd00e5 0xd402280230a9a))) (q (q (w 0x239c25c8e5a808b 0x8403b800f0fe2 0x201c01f8023000e 0x17c01a4023806a) (w 0x12c01080450046 0x1e3411787bc8043 0x1e82011c0210002 0x8e01180210076)) (q (w 0x2af472d825d036d 0x127415782df11a6 0x15f401ac0e710c6 0x8c0738e230262) (w 0x2ed43f2403b815e 0x125424d849d06be 0x6bc02a8e21009e 0x39c71180210076)))) (q (q (q (w 0x8423280af0046 0x1ddc00981548077 0x1b7423b87e5101e 0x8423240138ca2) (w 0x4c37b8dd8807f 0x8c010803f10c6 0x2bc711803b0fe2 0x147c47284728077)) (q (w 0x324c01a404581ce 0x115405488ab00de 0x4c45e7857d008a 0x8c07380211c46) (w 0x181424a4035815e 0x6bc25d84b503ce 0x2bc01180e7006a 0xd601d854b1c46))) (q (q (w 0x4a022c0210fc9 0x20e4009c045081a 0xec2a580350fe2 0x201c05780230042) (w 0xb7c0d982da806b 0x1dfa01dc0e70da2 0x37142f88225081a 0x49429c855f0b36)) (q (w 0xec00388e50082 0x2b0c0ed8295031e 0x13c0ca88ab1312 0x39b43338b1f05b6) (w 0x1b44473860905be 0x2bc073802102b6 0xee01a82510046 0x1dfa025c18f0365))))) (q (q (q (q (w 0x1c1b181c1024a 0xa54107804b0a9a 0x22ac0ca80a71312 0xb7c02782db05b2) (w 0x94436888e7163e 0xd432886090cce 0x8c05780e70042 0x1f1a01dc03b0bd6)) (q (w 0x125451d842b0d9a 0x1a4c24e8671118e 0x396c689880b0d16 0x12e1288021184a) (w 0xd41ee83b913f5 0xec3f880230042 0x129419b867880ab 0x35140e282a10cd2))) (q (q (w 0x1b4447387350be2 0x1fc40008055081a 0x15601a82510076 0x1f8c03981e500e1) (w 0x1c601080010f8e 0x103412885f1029d 0x1542a6807100e7 0x19ec17a4055806a)) (q (w 0x11dc0a788c10ade 0x2aac20687351a8a 0x194436888e70542 0x231c022807184a2) (w 0x1fc402a85eb10a6 0xd601a80010076 0x39c0278251163d 0xd601a88068077)))) (q (q (q (w 0x39c388803f0745 0x1560118035015e 0x20946128441000d 0x11c40738055007e) (w 0xfe0118035015e 0xfc01080130fe1 0x231417440138046 0x1b6c3d787a280ab)) (q (w 0x17342e48dc10b86 0x7cc67586150502 0x1c75184750956 0x6bc337805517fa) (w 0xfc0578e230026 0x4e01a80230042 0xfe01080e702f9 0x1d743048f070fc9))) (q (q (w 0x84073804b02de 0x8c01a80af007e 0x1c201fc01304a2 0x1140008853118e) (w 0x1fc471180018bd6 0x2ec201fc013007e 0x380202ac0e711ca 0x1d7402d8b1f0d72)) (q (w 0x71c022804b02de 0x94405780e700aa 0xfc01080130046 0x43064021806a) (w 0x201c00980210fe2 0x132009c60b0003 0x5c40bb8609106e 0x600980010e12)))))) (q (q (q (q (q (w 0x4e2ce84071cf5 0x1da43a18c350ee1 0x1db467787708043 0x321443740238ed2) (w 0x203a01ac80f1026 0xc2c000403f860a 0xeec58d8006808b 0x1992025c00104ca)) (q (w 0x1f4025404d8a92 0xf9c1dd883b0a92 0x134000404b8002 0x15632a8000809b) (w 0x1c61998b690479 0x1de0008c970ca9 0x22e026804b0131 0x28b4083804f0719))) (q (q (w 0x26641cd87c50d12 0x355c38d40998fe2 0x41c2158857053e 0xe3c1cd84e509be) (w 0xbc29e84e908c2 0x1f9440787351476 0x191432886dd0f8a 0x1c5c39e86b50c12)) (q (w 0x36e460d402f824e 0x45ba83310842 0x191404c880e8137 0x14f440740998c12) (w 0x26541cd838f014f 0x26400081db0d3a 0x26640987a103b6 0xa0c00040af8116)))) (q (q (q (w 0x2ce14280008163 0x205dc3410001 0x80c00040cd83f2 0x3960ff800081c7) (w 0x2073c8a70001 0x4fc00040f38282 0x42e09c800081ff 0x2087c3250001)) (q (w 0x4d400041118642 0x4760958000822b 0x2091c3290001 0xcbc0004125865a) (w 0x4ae19580008253 0x7ba096c3310001 0xa2c000412f808a 0x4d60f880008263))) (q (q (w 0x209bc1fd0001 0xa240004139851e 0x4f618f80008277 0x209fc1f70001) (w 0xc8c00041418686 0x52e4918000828f 0x20aac95b0001 0x25b40004159875a)) (q (w 0x5c6488800082b7 0x20bcc9f50001 0xfcc000417d9636 0x61e5938000830b) (w 0x20cbcb990001 0x2a2c000419994b6 0x67e21080008337 0x20d0c04503d5))))) (q (q (q (q (w 0x259400041a595ea 0x6de21c80008367 0x20ddc4570001 0x119c00041bd97de) (w 0x7063cd8000837f 0x20e1c4970001 0x332400041c79976 0x75e663800083a7)) (q (w 0x20eec8330001 0x2b2400041e1997e 0x7960228d2a83c7 0x20f3caf30001) (w 0x131400041eb99aa 0x7be687800083db 0x20f8c4c70001 0x215400041f387c6))) (q (q (w 0x7de694800083eb 0x20fcc4e10001 0x11419f41fd89f2 0x806692800083ff) (w 0x2101c7310001 0x14dc000420b8a52 0x85e7128000842b 0x210cc9590001)) (q (w 0x153c000422191a2 0x47e08f8000844b 0x2113cd790001 0x14ac000422f8afe) (w 0x90e6f78000846f 0x2122c9f70001 0x2b6c000424997da 0x94e2c48000849b)))) (q (q (q (w 0x212bc58b0001 0x16b400042598b3e 0x9c62d9800084cf 0x2139c8710001) (w 0x2bc400042758d5e 0x9e62f3800084ef 0x213ec93b0001 0x1f4000428197ea)) (q (w 0xa0e2f7800080fb 0x2142c5f50001 0x3ec000421b8436 0xa1e3d5800081f7) (w 0x2144c2b10001 0xacc00041438286 0xa3655d80008517 0x2147c0450c31))) (q (q (w 0x287400042959c76 0xa6672b8000852f 0x214ecdab0001 0x18dc000429f9bc2) (w 0xa9658980008547 0x2132c2650001 0x38b400042a78cc2 0xac63328000855f)) (q (w 0x2159ce930001 0x174400042b98cfe 0xafe34380008577 0x2160cb750001) (w 0x1a7400042cf9346 0xb6e360800085af 0x2099c1330001 0x2dc00040ad815a)))))))) (q (q (q (q (q (q (w 0x5960b28000816f 0x2174c6e50001 0x20bc00041d183a2 0xbd6704800085db) (w 0x210ec21d0001 0x2ee4000414d829a 0xc0e246800085f7 0x2182c6f30001)) (q (w 0x11414d4309904e 0x7ee02281fa8537 0x2185c5b50001 0x18bc000430d8c5a) (w 0xc463188000861f 0x2131c2630001 0x11410842098412 0xbae17580008423))) (q (q (w 0x2149c2930001 0x1140b14001881e 0xe022800282c7 0x1e82022c08b1025) (w 0x17ac0228807005e 0x11605781db0c1a 0x1d2a057c3eb0325 0x83c46643159c22)) (q (w 0x307c2e24317841a 0x2560628095012e 0xa601483170341 0x1cec08380b916b1) (w 0x13740278161000e 0x25e00586090c8a 0x68616081c1015d 0x1a245168107009e)))) (q (q (q (w 0x191404b87f10f8a 0x25e3d080450c12 0x201c4098029005d 0x19140b0800d0bd6) (w 0x41c42b80950c12 0x1e8409387170136 0x22c3068045012e 0xb5c07382048053)) (q (w 0x1160fb8006805f 0x256014808b0a8e 0x2340034097826e 0x2560058094811b) (w 0xeda090c04f0241 0x112404685e9116e 0x6c2046cbd5198a 0x49403689d302ae))) (q (q (w 0x3cc07341c18892 0x2f4c046848f0382 0x25c014808b0a8e 0x1a243d04029812a) (w 0x28b409082cc812b 0x1f1433b8645019e 0x9a459887a10243 0x1f120e0c125025a)) (q (w 0x7040838095812a 0x1914328868b0fe2 0xa604b80290c12 0x139c16f80eb05a9) (w 0x654199839b11a6 0x2544401812b071e 0xbd407f88011056 0xf9c03e82d71c46))))) (q (q (q (q (w 0xe4204bc13703b6 0x1fa434a8269021e 0x25444018e73032a 0x20043ff813703b6) (w 0x20ac154873d10da 0x25c71188050fb6 0x4dc014808b0a8e 0x70600582ae812f)) (q (w 0x34c24c82f31d5d 0x1cec04987850172 0x1fa41af823f02c2 0x39cc5228195002e) (w 0x200441589511b06 0x1e5c40287ff0fb6 0x191443686fd1c46 0x5e15e86090e7a))) (q (q (w 0x4c46b98283000d 0x151c04b81c1002e 0x86a00bc08b0052 0x602045c2fd0352) (w 0xb5c0c981f305ee 0xa400b808b026a 0x25e07f80068127 0x34e049812d0506)) (q (w 0x97412481fd0eb9 0x87c469835105be 0x71c07d81250666 0x606328868b0116) (w 0x24c0c080f305e9 0x5e014801701a6 0x2da2014c9991021 0xfc3f240938666)))) (q (q (q (w 0x191404a403f900e 0x2efc09540958c12 0x606199812281a7 0x7066c188ad0f7d) (w 0x1a0fbc3330249 0x46f341fd830e 0x81614f82d68003 0x6ea11fc0e70245)) (q (w 0x127424a42498ce6 0xaa63f387d88507 0xabe39d80cf0629 0x28b4166c04f006d) (w 0xc5e3048645062b 0x6ee124819f0375 0x132424c8d270001 0x2e44098777000e))) (q (q (w 0x191439d88b50003 0xc662a482b10c12 0xe3c03384d31b75 0x1b74409853d0ec6) (w 0x13c26e81db0ca2 0xac413283e70632 0x1ff408b81130a92 0x2033c80f0f8a)) (q (w 0x57c40787c5017e 0x1824322826500ce 0x1f12000c5490562 0x4033c7f1062e) (w 0x1e842a482b104ca 0x1372000c60d002e 0x18243228161009e 0x41c3d080e5017f)))))) (q (q (q (q (w 0x413280e503fa 0x99418a87c48227 0x81430486450fe2 0xfe41ae41178a8e) (w 0x16a405784991162 0x5440a085fb01d6 0x17546a7891902a6 0x330c08881451daa)) (q (w 0x4460cd81fd047e 0x151c08881170f41 0x5c13280010226 0x304c10840018c1a) (w 0xb0c1c185568223 0x68c2758857096e 0x1f9439a8a3b1562 0x182432287fd101e))) (q (q (w 0x21b442986b70dba 0x9e417286510e7a 0xac429d8609106e 0x43e285eb08f6) (w 0xc2a089c60d002e 0x1f1408987f11686 0x304c30785768227 0x1cd40e683ff1476)) (q (w 0x191440987e518ba 0x1ff432886dd0c12 0x43d081130f8a 0x6ea000c807002e) (w 0x2dbc0b041138a92 0x22b432b80cb1afa 0x19141738d330592 0x14f408841178cee)))) (q (q (q (w 0x1bf4407881318ba 0x182432281cd0e7a 0x152415888128223 0xd7c3b1826a82a3) (w 0x65405c886f0e76 0x71c17c821b05b2 0x20c35882010326 0xa840ff40838116)) (q (w 0x23344c885a10aa6 0x97420b86c31d56 0x21b4328870b0eba 0x1ff4041853d0e7a) (w 0x203c0a885490562 0x54635882008107 0x86a041c0830f41 0x4d411c819305f2))) (q (q (w 0x20c30641538116 0x20e40380170002 0x3ec42b81070259 0xda4088415f8172) (w 0x1ff43f2840d182e 0x5c3d0880f1026 0x68e2a482b10106 0xe8429e83f50421)) (q (w 0x1adc37e81cd0377 0x214c609873d0c4a 0x1fcc4008cfb0fb6 0x20c0d187970ffe) (w 0x82400b85490562 0x18002 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,126458870874158),(1,61479228978960627032952544831557746703),(4,70730204155700338406064154),(5,14698537099),(7,1121523315238363278),(9,202326046023727),(10,11807033228536776048687),(12,123159329751184),(13,111233499189753381537833007),(14,8154429267762761384050),(16,6774894322303017365448324221698062),(17,6937153602761000472082443011293206),(18,30239791308823),(20,74962034432828689017815082),(21,111233499189802862044110895),(23,8338914703652617601070),(25,8523350638984000815243),(26,8634112167667781263398),(27,70730646931632093517693066),(29,15975848742368341778479),(31,1035951073960509584),(34,124259511910514),(35,127008090284239),(36,157240296464398),(37,1058472370967797806),(38,129208052244526),(40,1121514516863148146),(41,11142315362309238022189),(42,1058430584089362478),(47,100615985455151),(49,13824811039),(51,579425459663930110099625951263),(53,79724190720046),(54,990912328974418034),(55,87420906364974),(56,103915258691630),(57,56081603223599),(58,411071235719622812321058979655455657353222),(59,8671005662964643414062),(60,113809051181102),(61,113810124955694),(62,12281856078),(64,927820697673220143),(66,111233499189733038693408785),(67,1121516718168154259),(69,136901479964718),(70,74962034910267431640809586),(72,74961924229806287381643406),(73,1548465),(74,100066162040858),(75,14698111114),(76,4746653365868888549826724497350702),(77,579422134675060176569446064174),(78,10201538617),(83,126451555590243),(86,968361341395034226),(87,810742502336348206),(88,12148170899),(89,12148170866),(91,14429708334),(93,12685058205),(94,11142657677118979563562),(95,8486322022500150796314),(100,15975627995610272227353),(102,15772000427),(104,4125801216374110231535199050606415046567591942),(105,11946639408),(108,972895731106128019),(113,15771984011),(114,15771983918),(115,12013617266),(117,14161666199),(119,1040449725315358862),(121,14698111115),(122,995414828620832910),(123,1121523315238363289),(124,69520835506133846121111594),(125,136901480046743),(126,1117019165250994223),(127,14698111123),(128,100953940022974209282146318),(129,1058472921126355058),(132,15090724729618677604366),(133,10671579275),(135,12013887643),(136,4746653365563262484135353503703046),(137,71032878386531351086915630),(138,10671579283),(139,71946919695987886579020718678766583839),(140,914293953456300074),(141,193523710959708),(142,10537361555),(143,846769099258085422),(144,1072111086639951357404617490463),(145,12617924778),(146,12617859226),(147,420),(148,103366039781530),(149,12617924762),(150,11946770586),(151,1342130966025822218),(152,12282388594),(153,123709756686493),(154,11611234350),(155,11476754478),(156,12013690994),(157,12282388627),(158,12685041835),(159,11611234443),(160,12684992669),(161,100615649935474),(163,12684976283),(164,175934075248700),(165,1302683),(166,100616723734642),(167,4427677998183967481904),(168,113811064496174),(169,1121496924005982254),(170,101167351931027),(172,113811265773614),(173,12416622746),(175,1121496923938938911),(176,157232243359758),(177,130870426294833415283007510),(178,74961924031618763497300014),(179,9187519000632232583282),(180,67707742032711722394656849),(184,12617924747),(188,100616455241842),(190,120410080436338),(192,11946770493),(194,129758144315438),(195,93468824330354),(196,13578425000093626638381),(197,222104838832168),(203,12617859219),(204,120410617757835),(205,136904365744242),(207,819739803905843246),(208,93468824289326),(210,120409141100703),(211,1585333595798208599),(212,100616656707630),(213,127004935774254),(215,127005875298350),(216,579423646312085170754906849436),(217,103366375194771),(218,136351656837180),(219,103365905563694),(221,492784364903084970054206853946507182358538),(222,134153036259442),(223,129203757498414),(224,7261870230451604735226345251291174),(225,103364429013038),(227,100617327837352),(228,106393737249317174048325686),(229,1117005969499996207),(230,1288079526508879883),(231,833264898251276334),(232,8523359626942741372974),(233,824252201572737178),(234,1117019716349010086),(235,129207314825355),(238,12617703571),(240,8043694750227223527580),(241,101167352037490),(242,91284894117780385517895718),(243,136903292002418),(244,8120967241),(245,103366375325843),(246,103365704048686),(247,124257230577778),(248,101716369686574),(249,12147990675),(250,1058466321237434482),(251,11409768509),(252,986385086827159598),(253,4206249492763375951903),(254,93468824256626),(256,95117487751214),(257,12684951709),(258,1017931724762267694),(259,1053965472738426894),(260,1499250),(261,103366375194670),(265,129207784661199),(266,87421241876526),(267,103366375194762),(268,101167351980179),(269,136901547188390),(270,756691059396722734),(272,1286299),(273,129207784415402),(274,103364630036526),(275,98967993155738),(279,1053940179675463727),(283,1053926984461991983),(284,94019452526638),(285,792727004046802990),(286,96768433111086),(288,581901642269121693334019063922),(289,129207784521867),(290,100616723710066),(292,8670987648019868114990),(294,846776797584769139),(297,71032730812568864195575854),(298,16643465271),(299,129205233991726),(300,129204562903086),(301,69823103471688896651452438),(303,97318390079534),(304,97318121644078),(305,15772434571),(306,1035941725963640878),(307,129207784128558),(311,26391433437198),(312,98966717947950),(313,1053962723153600659),(314,1121495823420571762),(315,103366375194738),(316,175937631485998),(317,61484056442545548688442609629353795634),(318,8670789457197181001843),(319,968375087236817043),(320,129205234032779),(321,118211594076249),(322,129204428587054),(323,101716369662106),(324,846764151456030862),(325,103366375170162),(326,819748601005752435),(327,4206091864026900660242),(328,16644243513),(329,56826228947471803238989939),(330,123155705323613),(331,120409141166239),(332,1040440377856041074),(333,1072090531616979522691889545222),(334,8043627186336402997391),(335,124259243548786),(337,1058433333137063982),(338,1058466321237368946),(339,87421308985390),(340,7261716727097430492021559376371802),(341,103916131229862),(342,14943150779229098205206),(343,6715263409009400733710),(344,15772434478),(345,136904835522726),(346,8671005642624014049326),(348,1040432129304059950),(349,136354609651826),(351,1040432131183296558),(352,12148097178),(358,70730646931632093517660175),(359,120408470012063),(363,11476811822),(365,103364428709934),(372,819742552684912686),(373,103366442541170),(374,129208119345198),(375,136354475982937),(378,12282388618),(379,100617461899411),(381,824252201505603735),(384,136901614207129),(385,15771984018),(386,1058472368484237358),(387,1116994424628740273),(388,129202952192046),(389,10552596003906742763551),(390,1058445979601313907),(391,581897712522117480069255290926),(392,129208119550066),(393,8302012232489628852247),(397,5301985311),(403,1585390224337985616),(413,175929981050909),(426,97024377391585950889074710),(432,8120623152),(435,986407080079597715),(439,12027736552154121953286),(440,9150593980686123450457),(447,936862535503831086),(451,911160140673584439623822999596),(454,986402131404865678),(455,58830449360938),(456,66194370739048437453832234),(460,4243233078741328805926),(466,8486484171884522725463),(481,8486511197880870289497),(482,579423646312058145855251890314),(487,554663031952743786334015184918),(489,103915459821614),(490,113813212414094),(493,12987516734273277886518),(500,4198810399501302057133285816270876),(502,1053963273782313106),(510,69823546725036846612226079),(511,1288072927828500487),(522,8080218893171848110102),(532,8523413693780991590447),(535,1040428282355720238),(537,8120623151),(542,792727003308638254),(545,120410819158130),(547,117112149532786),(548,120410953375858),(550,118211661160562),(551,120410684416114),(553,101716235460654),(554,69521278376644494559953011),(559,112443752355270242096021554),(562,13825220689),(565,136351656902703),(566,21475287081),(576,569520125813064405312535650375),(577,113252852031503),(578,1540279456911474710),(579,846825948315481241548315213846),(580,1540278906820018198),(583,1121520566727778418),(595,932332544376094766),(597,1040432130646196270),(599,579425459663930110098082447406),(602,1044962122311065646),(606,8486331036855090610223),(607,12766200861180407021594),(618,1558296054712647754),(619,3394610782210705539086),(621,1558295504352788506),(622,1035927981263011886),(639,9150625516330956423214),(641,12214280217),(643,12214804528),(644,1117015859333095471),(652,113648177664763682817474590),(654,8301998703555718029335),(656,932356186828791854),(657,15385638519647163351066),(664,981897974974726225),(668,8043748798918967836787),(674,129208120270962),(676,15436898419),(677,15705333875),(696,1121523315976249390),(711,981897974974709789),(715,6973675497664468336686),(732,571992983282032842037309366318),(733,30790016876566),(734,7261870192064704909931283600498710),(735,12618009843415447429145),(740,134705409581170),(741,7969961764346052993050),(742,124808731189362),(743,134155586912370),(745,134154512908402),(746,124258908258418),(750,8486322025807008301102),(751,1008926177124122768),(752,136905641074802),(753,136905640812658),(760,66526963695663),(763,193520556802128),(767,136351656902704),(772,432),(781,932338592495321134),(782,224851335921670),(784,3449143),(785,118208171532426),(786,3514655),(788,968387732626915470),(789,8523413693780991352947),(794,8634058098081557733406),(796,1116992773615460380),(797,1040455770146414638),(799,9664135215),(800,954876934013198478),(802,3547423),(803,8486434619096227373102),(808,413),(813,164380478373928),(815,164378196393990),(817,8523220006007638736942),(819,3547439),(821,10201014327),(823,8523220008206661992494),(826,8671010164365583343730),(827,3547447),(833,8265105228602035347534),(839,716157013214765102),(842,968374537145335946),(845,3252597),(847,3318087),(848,222656742391880),(849,571994192503022838055887429655),(856,113809185431598),(857,3383631),(858,3481935),(859,3514703),(861,1040424433326628910),(862,3154370574),(866,3449175),(867,3514711),(871,8670987648019868516524),(872,458799),(873,3514715),(885,91268994965550),(888,3449191),(892,1504255607157866510),(894,3481963),(898,12766110732555360362522),(902,3481969),(907,3449203),(908,846816880043695580120248672326),(910,747675611589697582),(917,134150553231474),(923,355817357991657489),(924,416),(925,2080555022),(926,424),(927,569518312129322200471960215577),(932,50029859618835),(936,166029410222094),(945,517972787932028935),(969,1771099121151404851214),(974,7018293144695921463842028973703194),(977,1121523314097201198),(983,119311374598343),(988,252227969492369422),(996,9150593986731289845789),(1008,7505070978810781986970028349177906),(1013,69823509831548701609443443),(1014,70730646931632084994351118),(1034,78621188546589),(1042,6510313552),(1051,3547457),(1057,1441288232415461424),(1060,3383599),(1063,12013723786),(1065,428),(1067,2080587798),(1068,30790016974870),(1071,932332544376094859),(1073,6510280784),(1074,57494912166266088324436146942078345242),(1077,3099395317540793450536),(1078,3481959),(1079,517972787932479526),(1081,1117019716349132998),(1085,1008893734148046864),(1087,66527366348848),(1092,11142297321521979711530),(1095,100061396852759),(1096,21475295279),(1099,101167352135703),(1100,3209985700643714883598),(1109,968374535870169230),(1110,1396182408629731366),(1114,10551974489564368805902),(1120,1837521980254511180),(1122,87420973473838),(1123,3514721),(1124,16624648679265192862998538),(1126,491568),(1129,491576),(1132,3481903),(1133,113810124980367),(1138,14698143899),(1139,491567),(1142,29058629680),(1143,2629943),(1144,8486322008206566809616),(1145,10588822941716789379103),(1149,3691372569),(1155,1117015865104793657),(1156,1121496924475826326),(1164,124259109585010),(1177,3416411),(1178,1058472920119394418),(1187,1612355193964904486),(1189,93469629595694),(1198,129206173802669),(1203,8486484158686758821927),(1208,136355885252797),(1216,136349642858551),(1219,986404327542382734),(1220,166029410254886),(1222,129207784038539),(1227,247725470450393110),(1231,13355960682153647882282),(1239,8264961083723387428887),(1242,7416487435123968778406),(1245,255041945181199821217651351566),(1249,986406529451376754),(1257,120410617782426),(1258,175925551816729),(1262,8523382168583801094294),(1264,126451958087736),(1268,1914056233065988110),(1287,1040449725517127830),(1289,1288072927291629590),(1299,193520556769359),(1302,1288077325875011598),(1306,96768432914478),(1308,9187514494833447780466),(1309,193520556802127),(1312,1585320401323089937),(1314,1612355193965133894),(1315,116010826260627),(1320,8560329705974532849870),(1323,12617969311018801094687),(1324,1117016966630621298),(1326,11437373169657520209951),(1329,1288072926217814033),(1337,7600878292671192621082),(1338,851274341038809102),(1341,1288055334031769617),(1346,1040432681274703918),(1350,1121530463204868153),(1365,226505905512496),(1374,458800),(1379,9150625516333104226419),(1384,12618090908207934595091),(1385,136903762043084),(1394,134704403030131),(1416,121510599155912),(1418,1058460275534053515),(1423,15975704609030874193934),(1425,963870386017198219),(1426,1179697),(1428,10403111055),(1430,990912328840200339),(1434,1040449725315375251),(1436,1121523315976560841),(1440,12618090910408166268998),(1441,287),(1449,1013428126947156118),(1453,136351656902713),(1458,931005871429888218025383362614),(1462,968391028141899890),(1463,1824007878944710662),(1470,986375739837407374),(1475,124807925784691),(1482,9150620988537844391975),(1494,101167352037514),(1497,8486511180284925698087),(1499,103915862761628),(1503,1548336),(1505,120407194779790),(1506,10671595675),(1507,113259362132056),(1511,1035946125889749142),(1513,1017933926738837618),(1521,927828394320977935),(1524,43433863667734),(1544,119857237205085),(1548,8486470661086043594866),(1549,8634062630277010899082),(1554,123159933321309),(1555,1585350638228398160),(1560,6510313560),(1571,1040455772025569327),(1577,1117015867252736089),(1583,7896134288640320413774),(1584,1049459124130234482),(1585,8634085150470546735193),(1588,517964540790104090),(1593,1117016410699268112),(1595,1008921775722152029),(1596,7600878300365559554063),(1597,134705007009907),(1598,71032952232058840738758770),(1602,126457662332999),(1609,123159127916625),(1622,846818694760842776950768074774),(1626,927828395059970191),(1627,968375087236792473),(1628,12765664863547799822362),(1633,124255217016946),(1640,15033139280),(1643,129207784317098),(1646,968375087236792467),(1649,114363102224523),(1658,8486430115490425069607),(1660,47832447049742),(1668,11437373169657520111647),(1669,6125438744705404038538038238920710),(1672,1121511768352768114),(1673,21475328047),(1683,118761685672083),(1691,1058460275534078091),(1703,8338910223695174844530),(1706,343),(1713,1823983689688825871),(1717,1548335),(1719,936862535235256395),(1723,1117005969499996217),(1725,96768164479022),(1729,13208413755560050876454),(1730,684626316318138392),(1735,47834259308566),(1746,1116992772810154000),(1750,436899746691874863),(1752,8043744286519219970071),(1756,950359589014364275),(1757,193520556802065),(1761,108203104088588605979025455),(1767,927825091356975152),(1770,83566574952471),(1774,100948589850123809736286222),(1775,8670902054335764611211),(1787,1040455771018895529),(1789,1548344),(1803,96767426256942),(1809,2031713),(1819,391843407506825241),(1823,7416487435122425118868),(1824,1116992773749678110),(1825,1035945575932190859),(1827,109412029908202684592807978),(1828,1396146123604959254),(1832,1515580),(1834,1058466322848104590),(1838,8080367511959618904086),(1842,8486186877130685997079),(1847,86871082762270),(1861,127008761389254),(1864,238047421784081),(1868,3154370577),(1873,87420772114478),(1874,909812896971366493),(1878,1117016967099867250),(1884,1504280895992488006),(1887,8634058125027579355278),(1896,27505128679287941501263894),(1898,134155586650226),(1899,3800421135786149535761),(1903,1013396231512383511),(1904,1116992773750390814),(1908,70730241089747271422132338),(1915,175929981108279),(1918,1008919578443186230),(1919,1013409981984587792),(1924,15975704552955713871886),(1925,8634116675671562698867),(1928,100953571006960863132860430)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa8a00bc0291019 0xad4089802980f6 0x68e2778c688107 0x9e202ac2b500a9) (w 0xbd20ffc83705ce 0x84618482591d46 0x1bf4631899f0785 0x17543f8873d1cba)) (q (w 0x1c42781db16fa 0x151c00580b709ba 0xe341cd80b90096 0x239425380eb00f6) (w 0x1524133423f8002 0x9ae00088e500aa 0x41400f83570789 0x89c5e3818f093a))) (q (q (w 0x16fc010816d0602 0x261c347804f0f8a 0x9cc21580ab013e 0xba409a82d71836) (w 0x23943f8860d0136 0x2dc42986c70d6e 0x7e11f826b0002 0xb3c04fc16d0b2d)) (q (w 0x2f0c13982d701da 0x41647282db016e 0x39c22782d7059d 0x7c0828ea31836) (w 0x8fc135800111ca 0x39742408c5e803f 0x201a082c7f11b1e 0xc2401b401f803e)))) (q (q (q (w 0x8fe05b807b04ca 0x44e11f811300a9 0x2092135c4a50e7d 0x840b68c251926) (w 0x1adc0b5804f00de 0x7c11f826b10a6 0x8600080b70fe2 0x8c06a82d70519)) (q (w 0x1fc413580210172 0x8fc05b88530d8e 0x402010c001003e 0x8e0b5804f00de) (w 0x353c0738ea3013d 0x27e05b80d505ae 0x3b409c80a50ba9 0x8416d8023013e))) (q (q (w 0x151c05b88530d6e 0x400f823f0226 0x1fdc08c837e8043 0x209463484070fea) (w 0x191c0ed80b70fe2 0x191c0878c251a9e 0x7c05b80290a8e 0x42c08a8bc5020e)) (q (w 0x30c2011c0010042 0x2dc612882502d2 0x40108bc5003e 0x5aa00fc8070046) (w 0x86c46282d705f6 0x8646982df0432 0x183401083330415 0x40a5801f0002))))) (q (q (q (q (w 0x7e02580988003 0x137419986b10369 0x7e00f82c1049a 0x39416b844b1835) (w 0x1f1477b88188043 0x1a2c09580238666 0x306c32880ab0053 0x7c0cf80e505ae)) (q (w 0x264133809a8133 0xe4200fc01f0a92 0xccc0958269014e 0x1a2c40988190292) (w 0x110c27140998ca2 0x151c017409f89ee 0x12e005804b03fa 0x1772017c137005d))) (q (q (w 0x13ec1a58bb7031a 0xb040d0803d09ca 0xabc77040a5825a 0x1c05282da814f) (w 0x1dc2a3802f030e 0x3b5200fc001003e 0x1944014402f92e2 0x21b46c1880e8053)) (q (w 0x65438e40a58e7a 0x204c3e28819014a 0x12742b5827a814b 0xd8417389e1022e) (w 0x6e440988190f8a 0x9a4058884f0326 0x1e843fe80670052 0x182409b813505ae)))) (q (q (q (w 0x49c38b873d10da 0x203a033c01f009a 0x1f943fe88131c8e 0x13439e86fd03b6) (w 0x141a033c01f00ce 0x7040ca823d048e 0x524199812904d2 0x194434588191026)) (q (w 0x1cf443686090cee 0x29a033c04d00ce 0x1fc401b804f0d62 0xb6c16b8333053e) (w 0x3942a3813700ce 0xffc6bb401f803e 0x33c33b8d090536 0x13c0ca8d7a814f))) (q (q (w 0x1fc43e28a2d014e 0xba053c2d7053e 0x19c05340ab827a 0x214c31286090a8e) (w 0xb6a00fc0e5003e 0x1e8400f8247177e 0x1a2c0a4401f80ce 0x206409283330ca2)) (q (w 0xb5a00fc01f00cf 0x35600f80a781fe 0x41c0b0804f0149 0x1e8407288530c4a) (w 0x335c0fc40a5803e 0x2fc3d040ed8a92 0x29600f80a5020e 0x41c0b0804f0609)))))) (q (q (q (q (q (w 0x182205fcb43003e 0x206405f878d03fe 0x3fe1668160817f 0x151c1028265020e) (w 0x3543d088530c4a 0x35605f801f014a 0x1ac431281611dc1 0x41c26e8853009e)) (q (w 0x215a06ac0d5003e 0x4063f88a730a3a 0x7c085c0f3012d 0x45e76f88568227) (w 0x1e443ca863509b5 0x51421587c5022e 0x214c369829f0baa 0x45e0878137020e))) (q (q (w 0x45c08cc1010f41 0x2fc08980a50a8e 0x400f810701aa 0xbe0178122822f) (w 0xdec71f83071469 0xbc059817b016a 0x1f146ea8b5316da 0x215c0b080b9009e)) (q (w 0x41c42986250002 0xa7c06a8117003e 0x2d605280bf0a8e 0x10ac2e785d70a31) (w 0x1e443ca863509b6 0x1b4c2a380a5016a 0x44c328872710a6 0x35405f801f020e)))) (q (q (q (w 0x7c08380d50232 0x88c12b401f8002 0x296072854901da 0x7a05ac60b0001) (w 0x138a00fc0010c16 0x2394253853501d6 0x26c0ed8098817f 0x447280a5017e)) (q (w 0x20c2574099803e 0x5dc1d240a5816e 0x20c1748813014a 0x2dc3f880010132) (w 0x36143ba4083803e 0x1fc45b280998186 0x1a052c6510e4e 0x363a05fc0b9042a))) (q (q (w 0x296421580bf190a 0x1dc04f85471d5a 0x1fc400088e50096 0x12e041801f016e) (w 0xad402a8115000d 0xd3a02ac083003e 0xb24134812b0666 0x5d45ad80a516ca)) (q (w 0x194441b86770e4e 0x40bb80b70c12 0x5d40004077803e 0x9a46a7409f803e) (w 0x19dc3f880990592 0x1c9c5ad8b650c12 0x404f81770ca2 0x151c0258083016e))))) (q (q (q (q (w 0x7c03b811500aa 0x1f200fc0010c16 0x12e00f83e7009a 0x91417a85491319) (w 0x39400f830904b2 0x82202ac10b009b 0x7c02a82490a92 0xb52025c04d0096)) (q (w 0x4cc0d480eb1ca2 0x82c19980010406 0x13600f800b05ea 0xbd409682f705ad) (w 0x5a02ac01f0016 0x291c273839b013a 0x89c0ad88d300aa 0xb5c0ed820b0666))) (q (q (w 0x1f400582f5025a 0x12c026801f07ce 0x2eb200bc0010c16 0x91c0c981590352) (w 0x50446988cd05be 0x7c10583330176 0x1e8440a8036809b 0x89c16b827f0ffa)) (q (w 0x91c0ac82f5025a 0x1e2446988cd05be 0x5c025820b0666 0x1dda00bc04d003e) (w 0x234c16f82f3196e 0x1d7201bc1290666 0xa1c16e404d82fe 0xb5c17a8273148e)))) (q (q (q (w 0x4dc60d8135003e 0x1dda02ac0170096 0x2334179825d009a 0x2064092833311a6) (w 0x203a026c00100aa 0xb5c04788130376 0x189435b86fd039a 0x1e843f288530e7a)) (q (w 0x13402580170ffa 0x9dc48c80aa80ab 0x151c00f80550262 0x10443f640558096) (w 0x37c22a405980b2 0x234a03bc2f30eee 0xdc09d807703ee 0x1fc201bc2451032))) (q (q (w 0xd61228195006a 0x1de130825f038d 0xd411d806b05e9 0x1f8402c875d00ee) (w 0xdc3d0812d04d2 0x15412281270e2e 0x7c0258017009a 0x1a000c0010c16)) (q (w 0x3442b401799ba 0x36429862502c2 0x278201ac0a70001 0xb7c16880a90506) (w 0x7c34a801705ae 0x5e000810f026e 0x4083804b01fd 0x340884037826e))))))) (q (q (q (q (q (q (w 0x206400b80370fca 0x214c31280350ffa 0x12c00081070f42 0x5c6618006802f) (w 0x409b804b0a8e 0xd7c4a3880e802f 0x206400380410a42 0x225c42b4035832a)) (q (w 0x20dc1a782df0f42 0x408381810c12 0x186a01bc01f002e 0x21b400b8001006a) (w 0x7c01b813b0e7a 0xaa408887e4806b 0x2e417a80f308aa 0x21b40838857001a))) (q (q (w 0xd4000813b0e7a 0x7c02580370f42 0x4c448c802e8003 0x12c2a3801f0002) (w 0x6ca000c0b5002e 0xb5c10c82df1bf6 0x4b400bc001003e 0x91c0fb88cc805f)) (q (w 0x85475182d30476 0x7c00b802f05ea 0x6000814b0002 0x5e466804f0dd5) (w 0x37543f884c31a4d 0x1f14173885914ba 0x183416b88190f42 0xa413486090cee)))) (q (q (q (w 0xa6130842e803f 0x20dc00f80230249 0x1c4092401f8c12 0x35ec2ae8ebe8047) (w 0xb9c44c402f81ca 0xde04a87f0806b 0x3942a58001158e 0x7a025c01f020e)) (q (w 0xc4c42b404d814e 0x1f142c787a1100e 0x2a43c48495093a 0x41c16b80a1023a) (w 0x156026804b003e 0x1543f888650f39 0x214c31286d3009a 0x39400f81070096))) (q (q (w 0x1dec0d187bc8097 0x1fc442b80cf0d46 0xb5c59a8036809b 0x156000801f020e) (w 0x1e8430480c90f89 0x157c30684c30eee 0x28405484950936 0x400f82d71986)) (q (w 0x404306404b8096 0x7c083804b0f42 0x1ac40c1404b80aa 0x186c5c3840480ab) (w 0x94c0cb829d03c2 0x87c01c8dde80b3 0x126a038c43d000e 0xd4a041c0a10152))))) (q (q (q (q (w 0x28d412387c504aa 0x7c0838161009e 0x20dc42986250096 0x2a1200fc7a10c12) (w 0x6bc27f81d51bee 0x152c07280228097 0x400f81af0096 0x1dc09d861b196a)) (q (w 0x3940df823d057e 0x7c02581af0a96 0x25c439540238002 0xa641bc800706b2) (w 0x5e413b815b0326 0x4d403e83e703c6 0x4dc0d781310d2a 0x12c33180068097))) (q (q (w 0x8c09882bf026e 0x1da200fc001003e 0x1adc3e288b50df2 0x1e8442988070c4a) (w 0x111463b8cd08047 0x100c1ea840706ba 0x15842b38239005e 0x15c40c981f30c16)) (q (w 0x400f8b39026a 0x2cb2025c0e50a96 0xebc303835d01ea 0x35ec1c6855d07ee) (w 0x7cc30580550002 0x2c409582b702b6 0x4d42b8819305ae 0x1de000801f1672)))) (q (q (q (w 0x1fc424e8d550e31 0x181c02a802e8133 0xd7c1bb80770132 0x7cc0ad860b0096) (w 0xb5c058812b056e 0x3942a585710326 0xbe09a8001003e 0x28b477e88c10f79)) (q (w 0x2304403404b8212 0x215c00880270c3a 0x12c4478d8f090a 0x1e8442986c70c4a) (w 0x42bc835d0792 0x29443034011803e 0x10ac22287f10022 0x23c09b8c1b0042))) (q (q (w 0x7cc3c4815b0c16 0xb5c058812b056e 0x7c2a585710326 0x39401781350002) (w 0x127408685ca8023 0x201c412858f0a62 0x43429840218f42 0x840268027904a)) (q (w 0x4461287a1100e 0x182c0f98789005e 0x15c40c982d70162 0x400f80e50a96) (w 0x2c40694011826a 0x4d42b8819305ae 0x152c00f8011048e 0x29c008c00101ca)))))) (q (q (q (q (q (w 0x12e02687a0805f 0x30940258b350041 0xbc16b82210f12 0x44305810f020e) (w 0x39ba008c01f0002 0x8602786b1055e 0x156c2378e510c0d 0x64c10185b90a1e)) (q (w 0x306c03f82b10052 0x277463d87f10042 0x36e419984e313a6 0x4940d0860b0146) (w 0xb04146812d033e 0x860088001003e 0xa63f5862b01d1 0x492017c0110519))) (q (q (w 0x1e8c025c1930282 0x23b4364404d86ee 0x2b94303849d0e32 0x91c0c285ab06b6) (w 0x15ec217835f07f6 0xccc10181f10f46 0x1de1848257061a 0x49203fc1210c11)) (q (w 0x1dc2a5863b0406 0x400f804d0fe2 0xc2a026c0210022 0x43426b407791e6) (w 0x1e8403b87bb0862 0x8f43f8819500ef 0x13c5db8c25141e 0x1e241348db9109e)))) (q (q (q (w 0x96418482570c16 0x840088001003e 0xbe026802f000a 0x402383771d15) (w 0x2edc03f40998a96 0x4b409287a104d2 0xbc00880990fe2 0xbe00882c1009a)) (q (w 0xc34146830f0325 0x152c31d804a809b 0x840088001009a 0x1dc3f8404b805e) (w 0x8f40ca8b870936 0x1e240278bb7184a 0x9a46dc884f0c16 0x9641848257033e))) (q (q (w 0x84008801f0562 0x13c103404b8096 0x494026c19307a6 0x44000854b0c76) (w 0x86010802f0096 0xb04010860b003d 0x2cd401440218022 0x182c02a82848053)) (q (w 0x1b5465c87fc805f 0x182c612824711da 0x1c459a87f1005e 0x400f80590666) (w 0x42c11081070022 0xa401b40118042 0x408580110a96 0x14e2008c021020e))))) (q (q (q (q (w 0x13c0df8b870106 0x215c31280b902c2 0x36c2014c10710a6 0x215c01489330e0a) (w 0xac408387a10e72 0x12fa014c60b184a 0x182c42986d3184a 0x42c1108029020e)) (q (w 0x4600f80210022 0x860a886b1015d 0xa635882611af5 0x1e841998017055d) (w 0xddc01480178fe2 0x400f87a30356 0x7640448d7a805f 0x1cdc3ae403784c2))) (q (q (w 0x2e401b87a10fca 0x174c68885fb092a 0x7c2bd81ab089a 0x13c01140378002) (w 0x4d40ec8d7b0602 0x98400b40238c16 0xe4c09a81930046 0xccc017803706f2)) (q (w 0x4416b82db01ce 0xd7c2bd81ab026e 0x7c09a81930f46 0x298c3ae40178002) (w 0x1f1431280cf0fca 0xf92011c7a110a6 0x181c3d78ad3003a 0x1e8c2bd84530b92)))) (q (q (q (w 0x50410185a90ae2 0x64018803d024a 0x39c03c860b00d6 0x60c00081a1025a) (w 0x7c30580e700d6 0x5c0d0812d05da 0x60a00bc0110002 0x51c3058029044a)) (q (w 0x400f80110356 0x8c13089b48033 0x17ec24a87f106f2 0x28405481bd1a22) (w 0x1e8c087814705ae 0x6400081ab003e 0x5c09a81930022 0x48c110834a8033))) (q (q (w 0x76057803901ce 0x740c181410449 0x4400f860b0042 0x252a00ec019002e) (w 0x39c0c980390356 0x86000834b0246 0x7b400380f30011 0x41c12f821f1926)) (q (w 0x7e402681b68013 0x884010818d0012 0x4176801f0c16 0x4400e8019002e) (w 0x135447686d48013 0xe6c6bd82470ffa 0x1ac475f86410abe 0xccc160842b05da)))))))) (q (q (q (q (q (q (q (w 0x113c6128447023e 0x63c10e860b03ce 0x7c00880090336 0x9c04a40178002) (w 0x60c3d08017100e 0x14422787f1184a 0x4dc0f3860b000e 0x63c10e87890582)) (q (w 0x5e008801f0012 0x1014291868d06a1 0x252c12383330abe 0xe470b8171052a) (w 0x9d416b810b0082 0x2cc0cd80010c16 0x5c0f380a9020e 0x44176801f0012))) (q (q (w 0x74c5db40098002 0x12d2008c25904ae 0x8f4008854b0566 0x73c0a982450116) (w 0x7c0d7821b05f2 0x1a008c0090002 0x4401c8b290572 0x7c10d82f9039e)) (q (w 0x260008009035e 0x1aec16d83330369 0x409a81650326 0xf4c09240118012) (w 0x44033401780f6 0x61c13880068023 0xccc0bb81b48033 0x6440b2811f0c1a)))) (q (q (q (w 0x240008011031e 0x760a580088023 0x46004814b0021 0x214c41286b71e21) (w 0x13c0378c9318ee 0xc243058db90736 0x93412c830d12ba 0x7440c88135002e)) (q (w 0x5b4193401f816e 0x214c463816f1926 0x802010c0b70fe2 0x842ef402380de) (w 0x5c00f860b0136 0x4d400e80230022 0x400480b703a2 0x35ec04981c2802f))) (q (q (w 0x6ac004807b094e 0x3ae46bd401f8002 0x233435b82470fca 0x7c649833310a6) (w 0x1aec0d5835f05b6 0x4430581930f46 0x4d40048001002e 0x5ac3958006803f)) (q (w 0x2334592800900de 0x63c2f1811f0666 0x5c0088137003e 0x4416080188023) (w 0x240a580170012 0x84403d8f0a8023 0x74409a801d0956 0x440d78009016e))))) (q (q (q (q (w 0xa9c00340178002 0x6bc00b866f02f2 0x600080090022 0x1f12004c33311ce) (w 0x4600088190866 0x8b4149808f1a15 0x196c0f2401783b6 0x22244074019841e)) (q (w 0x7639e88d904a2 0xb8435e8061002e 0x239c368846d0666 0x2364328868b04a2) (w 0x5e3d087c50e7a 0x7e13682e1058d 0x7200bc0170001 0x400b82c103b6))) (q (q (w 0xb8c00c8988802f 0x6612888e71122 0x5c3e2401d833a 0x101c6b7838e802f) (w 0x291443f822d06be 0x13c39e886d1b06 0x8e4f4873c8043 0x9e016865f025d)) (q (w 0x342a014c5bd0911 0x7c689825108da 0x34062880f033a 0x1a2c00b810710ae) (w 0x188439e88d90ca2 0x1f143d08001024e 0x5e0278022801b 0x11b417082c31a15)))) (q (q (q (w 0x8e4488d1304a2 0xd8455e81c501a1 0x370c38b87630452 0xe640ef81270de2) (w 0x182433b819d003e 0x67430486670ea2 0x215c0628022803f 0x199c328868b00c2)) (q (w 0x6240c540238c12 0xbe5b7802d8dea 0x2018c22b0595 0x199c3a840378852) (w 0x224201cc0010c12 0x194434580390586 0x8ca01cc0010e76 0x1af40004025804a))) (q (q (w 0x10667c87f0807b 0x10d4568836f14ad 0x1c2c016869f1ac6 0x194417182e10d8e) (w 0x18436888e710a6 0x19dc018404b8866 0xc64c086090bfe 0xf2026cbe90001)) (q (w 0xe43d0405198f2 0x8d410680268073 0x120c01c40278466 0x9a01cc7a10002) (w 0x14ec21585c5058a 0x5843f88037141e 0x2e406280cf0196 0x1cec31286670e2e)))))) (q (q (q (q (q (w 0x44298609024e 0xdc02040278b02 0xc2013c0270a96 0xe4000800f01de) (w 0x12a018c04f001a 0xc43f8800107ce 0x1534000802302ba 0x1e840068039004e)) (q (w 0x6b410d400d8f8a 0x3c245f4402785fa 0x9443f280650c12 0x1a018c00d0002) (w 0x12458f403784c6 0xc43d040398c8a 0x98c29d845e8063 0x197413482f50d36))) (q (q (w 0x76c107812f0246 0x17410d81951312 0x9bc16f82a10666 0x17ac12886d111ce) (w 0x199c09387170b02 0x10600680010c12 0xe630482510071 0xc3fe80c70e91)) (q (w 0xe1c00385830016 0x26240ed81df03d6 0xa84199821b032a 0x1fc436888e705be) (w 0x17ac15e881304a2 0x49c38b86510e16 0x13c00786090cce 0x1042a68001007a)))) (q (q (q (w 0x390a024c00d0062 0xd7c0af81250c52 0x2624437800703b6 0x86c0018195011e) (w 0x14f416f82a10666 0x204c40786d111ce 0x49c38b85eb057a 0xe402786090cce)) (q (w 0x3401880490002 0x13c443540038082 0x7a455581a7067a 0x1fec3f983e905e2) (w 0xa8442988c70ca2 0xbd40ee82d88073 0x4c2cc4041800e 0x1041df80e3162a))) (q (q (w 0x1b4447382df0666 0x13c328870b0002 0x4e018800d007a 0x400582f5045d) (w 0x12600580970083 0xb641b880b9079d 0x153400382f502aa 0x239c01c86d08097)) (q (w 0xbbc5a0403984a2 0xcc1ac887306be 0x2b1c42986c70eba 0xb7c0258039009e) (w 0x15c3f8804f0da2 0x152c563803d0092 0x3043bb40338002 0xd7c3ae817f090e))))) (q (q (q (q (w 0x1b1c02780330122 0x12402b87f110a6 0x42a58ac7007a 0xc00680310026) (w 0xce1df82428027 0x76c00381dd0179 0x447383330246 0x1824333803985ea)) (q (w 0x82019c5490066 0x203c40c88130a7a 0xcc00086bd04a2 0x3401880030026) (w 0x2c8c0b540038f42 0x5aa006c17300d2 0x4e0008081109e 0x861678a750255))) (q (q (w 0x49414481db002d 0x1dda018c333002f 0x20dc0b9803393aa 0xc00087c50c12) (w 0x201c2328824807b 0x53c3f24049984a 0x9442a685eb100e 0xf6000803d1926)) (q (w 0xc6128803111cd 0x3a9451d404b800e 0x5bc02187e5100e 0xc0188007051a) (w 0x15642988c70002 0xa3409680050025 0xf400180f903b6 0x16000805504a2)))) (q (q (q (w 0x2394009cbc50091 0x160018005007b 0x182401dc03b1155 0xaac0ca89888093) (w 0x4b4095822703b6 0x5bc034816b01f6 0x4ac09f81c680ab 0x9441a88333024a)) (q (w 0x9c0038609106e 0x2242013c001000a 0x4ec07082d905be 0x43048837004e) (w 0xfa013c0050006 0x199c024803900aa 0xc00280270c12 0x16001803d0002))) (q (q (w 0x1d4a007c8db001d 0x363c21887f31b76 0x311c4638c2506be 0x2c8c2a5885302da) (w 0x9f4005800d0172 0x3c3f8800710be 0x3e00180050002 0x3a013c04f0041)) (q (w 0x3e00180010062 0x217c06e80330f89 0x20dc0018001000e 0x1a019c0050c12) (w 0x7c1ed4039801a 0x203c4098c250a7a 0x9f40058b2302da 0x231c01c800710be))))))) (q (q (q (q (q (q (w 0xc000803310a6 0x2007c00f000a 0x52c001800f0062 0x76c094400f8006) (w 0x217c0ca82d31312 0xccc16f80070436 0x447386d100be 0x1400186090cce)) (q (w 0x16001814b001e 0x72c3688073120d 0x14007c0fd0a9a 0x374235401f8002) (w 0x94400b403190be 0xccc0188017800e 0x14001800111ce 0x2c0254031803e))) (q (q (w 0x2902019c0030002 0x241c6d284330f92 0x5b455e81c90c72 0x217c0068b2304a2) (w 0x5c42988c70fe2 0xc401988e70666 0x7c00280030002 0x17dc2f887c8801b)) (q (w 0x231c36889070c72 0x105c6d2401790a6 0x1b442ff890702e6 0x23945e2801704a2) (w 0x140018001001a 0xbcc042887a801b 0x388c3ed88051002 0x1c2c19982170502)))) (q (q (q (w 0x1b4447386b70cce 0x442986090ca2 0x5e00680050006 0xbd472a8251004d) (w 0x7e000800b0082 0x44738333042d 0x101c6718124804f 0x36c6298cad10c6)) (q (w 0xec013885f0172 0x182447386c70666 0x7c002800110a6 0x16001800d002e) (w 0x8c419981db0349 0x3641b86671a26 0x16001814b0009 0x5e67a8e490ed1))) (q (q (w 0xf0c25285bd0ec9 0x1fc40828e5d0d06 0x49c37886090cee 0x9e1b28028803f) (w 0xa600181770009 0x1f92018c60b0009 0xa4431f402b8056 0xa600080290062)) (q (w 0x72c55e80851b49 0x214c35b8251002a 0x1c2c3048667106e 0x5d401440318ca2) (w 0x1a001c003000a 0x41c0a140058576 0x450981610172 0x4032800300fa))))) (q (q (q (q (w 0x1eda014c00300fa 0x72a019c76905ca 0xe63d08001009a 0x201dc6d10001) (w 0x1e32019c0330636 0xec019876105ca 0xf60b186088067 0x417280270ee1)) (q (w 0x9e37886c50c42 0x291c17583030445 0x4c42a2893503de 0xb942dd40418006) (w 0x12e172803a8093 0x214c31280290f41 0xccc17540298066 0x19d401b403385be))) (q (q (w 0x1a01bc0030a8a 0x1124056804d83ae 0x35ac140405591ca 0x13c53a40598c46) (w 0x40b5812b025a 0x17344c6800680bf 0x9440b58bcf00be 0xa401b8c190002)) (q (w 0x402c80130006 0xde001802900aa 0xc2a283110089 0xa40048296808b) (w 0x239400f80008013 0x1dbc4cb87bc803f 0x40048269003e 0x289a004c0b90052)))) (q (q (q (w 0x1fc4206801f1bba 0x94400686e70d72 0x38dc3de400d8002 0x17c134800d0ede) (w 0x13c3f8800104a2 0xa400488e51786 0x30c1aa89d48013 0x1f6c3b487b70d06)) (q (w 0x447280450012 0x3601480370fe2 0x64c1ab857b18f9 0x15140cd80cd0d9e) (w 0x7e2a283110482 0x1b7c41b80271121 0x43e28c270c12 0x2ecc0244027881a))) (q (q (w 0x4013876f0f7a 0x1f144dd8e64804f 0x5ac02789af081a 0x412880270172) (w 0x1f94009c0130052 0xdc3f8800d003e 0x3630680290006 0x2c442f08a8d1b59)) (q (w 0x31844e9835d09d2 0x11244e1816700da 0x9e001800111ca 0x1acc386816f0035) (w 0x1a444098c111092 0x6e4488dad0d16 0x9c00d85030eed 0xa400688070002)))))) (q (q (q (q (q (w 0x55c0d240278fca 0x3ba44e980430362 0x239422489c300da 0x6e335801a806f) (w 0x373a021c8fb0edd 0x1f1401b80430036 0xa412880271472 0x36001800d0002)) (q (w 0x1f94128840d029d 0x24009401b900e 0x17ac014801b0a9a 0x1f9400687f10002) (w 0x245ad803a8013 0x23c402d80208013 0xb2400b82cb04d2 0x1d0a006c8e50002))) (q (q (w 0x30c3b487711dae 0x5e30580088027 0xc2a283110009 0x210c477800c800b) (w 0xa45ad82510026 0x1543f881770002 0x2400b80050006 0x40c07e40058052)) (q (w 0x24001800d8002 0x163e28005002e 0x1400481770061 0x1600b80290002) (w 0x14004c0030411 0x4e2a28212800b 0x5e1dd817d000d 0x1dda00dc00b0006)))) (q (q (q (w 0xf9c03e87c50096 0x5a002c003000a 0xb8400c40178016 0x2e00582368043) (w 0x9e001800111ca 0x18245f481630fb9 0x2014c0010006 0x39a01bc003007a)) (q (w 0x15142248bd303ae 0x21c026403d8006 0x10e00180050892 0x8646c868b0041) (w 0xa63f880cf0051 0x142024ce910e95 0x11402180010052 0xc00b860d0f42))) (q (q (w 0x7d415280068053 0x82014c0030052 0x194439e86d1033a 0x1a010c78d0f32) (w 0x10e0018545053e 0x128424f86a10059 0xb8c170870b1556 0x1b44473865104b6)) (q (w 0x12e067854d04a2 0x1fc43d085eb0002 0xc1888043003e 0x7e01488070f8a) (w 0x6744b382ad0059 0xb8c17080190586 0x1894345870b11b2 0x194439e86d111ce))))) (q (q (q (q (w 0x42f5858110a6 0x1e69b80068033 0x7c01480190f89 0x1604000801f0042) (w 0x7e06780388033 0xd2a008c0190021 0xc0c0c7818d029a 0xbfc06b828b097a)) (q (w 0x4c400280011212 0x4430680410006 0x7c00cc60b0023 0xf43f880130f8a) (w 0xd9c02640138006 0x1400184c30892 0x1e4c1278c72803f 0x2f8c407819d006a))) (q (q (w 0x1407880cf02fe 0x1fc400b87c50002 0x440018013003e 0xc00680138032) (w 0x2e52006c0190022 0x5e3dc879305ce 0x23c46d28ed10e89 0x93c00b401f8ea6)) (q (w 0x36200bc01f00ae 0x860018005089a 0x130c0108423000d 0x10cc3ad4007800a) (w 0x8402b826e8043 0x340008251000e 0x12003c0110032 0x5fc00b400d82fe)))) (q (q (q (w 0x1c3f880cf02f6 0x40c00c80050002 0x1f1400880030026 0xcc55e40078f42) (w 0x40038251119a 0x12c3f240078006 0x463f880cf17d2 0xfb40cc83d70a1d)) (q (w 0x11240438bd301ce 0x4e001848f000a 0x400280f700c5 0x201c00085eb0022) (w 0x67403a80368023 0xb8446c8061101e 0x239c39e826f05c6 0x4400082510da2))) (q (q (w 0x3a008c7a10f8a 0x3e001800107fa 0x10545f4804b0395 0x400787f1019e) (w 0x8a007c0010a12 0x1fec1708061005e 0x10cc36886bd08da 0x1c2c34588e70a9a)) (q (w 0x4400780010ca2 0x14c464400f8f8a 0x2034170805d006e 0x10cc36886bd08da) (w 0x2364328868b002a 0x3c00380010e7a 0xea007c7c50022 0x24008800f1c82))))))))) (q (q (q (q (w 0x7ec53d8da4801f 0x214c3128003019e 0x43f880490002 0x92c14740118c12) (w 0xcec02980c5115a 0x23c43ac874506c2 0xc3ad8757003e 0x49c31086510d16)) (q (w 0x56000873d11b2 0x15c127802514f5 0x189439e88d9002a 0x3a00ac00110a6) (w 0x182c007400d801a 0x460068010802f 0x3400380170061 0x1426180470002))) (q (q (w 0x3600b8011001e 0x151c001808d0021 0x460068017000e 0x140bd817f0029) (w 0x3400b80070022 0x3a6477f4007801e 0x3c0008005000e 0x201a003c0090f42)) (q (w 0x309432886dd0236 0x360b9816d0013 0x3e0038005008a 0x1c2c46c86b50055) (w 0x140b986510e7a 0x4472800b0002 0x2e003800f0006 0x2c006c00d0009)))) (q (q (q (w 0x5cc002400b800e 0x5b4002400f800e 0xa8400e87c48023 0x199c4488351101e) (w 0x42fb86e7106e 0x5b402a8c25100e 0xc2c08007000a 0xfc000800b04a2)) (q (w 0x56005800f1926 0x1c00a801b0019 0x5b40098008801b 0x1c01f8547000a) (w 0x4e007800d0016 0x3c00380110011 0x9c00980fc8013 0x1c000800d0012))) (q (w 0x1c00281750016 0x36c0a581428003 0x1400180070002 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h55 h56 h59 h61 h62 h67 h80 h95 h96 h123 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u97 := (R (R Z4102 u62 62) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4136,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1065,(R (R Z2008 u111 111) u119 119),(R u128 Z3115 128)⟩,⟨(R Z349 u67 67),Z1265,Z2179,Z3594⟩,⟨(R u80 Z604 80),Z1436,Z2368,Z3810⟩,⟨(R (R u80 Z826 80) u96 96),(R u34 Z1800 34),Z2700,Z3951⟩⟩,⟨⟨(R (R Z191 u66 66) u67 67),(R u82 Z1115 82),Z2044,Z3333⟩,⟨(R u65 Z443 65),(R u18 Z1299 18),Z2228,Z3639⟩,⟨Z643,Z1479,(R u63 Z2401 63),Z3848⟩,⟨Z937,Z1866,(R u56 Z2757 56),(R (R Z3980 u62 62) u126 126)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1179 u95 95) u119 119),Z2094,Z3464⟩,⟨Z519,Z1344,Z2255,Z3716⟩,⟨Z664,Z1532,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3886⟩,⟨(R u18 Z981 18),Z1898,(R (R Z2934 u59 59) u61 61),Z4045⟩⟩,⟨⟨Z317,Z1214,(R u34 Z2128 34),Z3536⟩,⟨Z550,(R u32 Z1395 32),(R Z2324 u111 111),Z3761⟩,⟨(R (R Z748 u16 16) u31 31),Z1751,(R (R Z2641 u119 119) u123 123),Z3919⟩,⟨Z1032,(R u98 Z1949 98),Z2994,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4153,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1072 u81 81),Z2013,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨(R u80 Z384 80),Z1273,(R Z2196 u59 59),Z3613⟩,⟨Z620,(R Z1446 u96 96),(R Z2378 u126 126),Z3823⟩,⟨(R u18 Z890 18),(R u34 Z1813 34),(R (R Z2722 u55 55) u61 61),(R (R Z3960 u62 62) u126 126)⟩⟩,⟨⟨(R u1 Z206 1),Z1132,(R Z2063 u120 120),Z3341⟩,⟨(R u65 Z450 65),(R u82 Z1316 82),Z2235,Z3649⟩,⟨Z648,(R (R Z1495 u95 95) u125 125),(R (R Z2458 u16 16) u64 64),Z3860⟩,⟨Z948,(R Z1874 u33 33),(R (R (R Z2801 u114 114) u120 120) u126 126),Z4024⟩⟩,⟨⟨Z275,(R u32 Z1184 32),Z2102,Z3489⟩,⟨Z528,(R (R Z1364 u31 31) u59 59),Z2259,Z3724⟩,⟨Z671,(R (R Z1550 u96 96) u126 126),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3900⟩,⟨(R u82 Z998 82),Z1905,Z2947,Z4054⟩⟩,⟨⟨Z328,Z1235,(R u98 Z2148 98),Z3553⟩,⟨(R Z559 u67 67),Z1404,Z2329,Z3765⟩,⟨(R u80 Z755 80),Z1765,Z2647,Z3928⟩,⟨Z1043,Z1962,(R (R Z3017 u114 114) u126 126),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4160,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1083 18),(R u56 Z2021 56),Z3318⟩,⟨(R u1 Z411 1),(R Z1282 u81 81),Z2211,Z3617⟩,⟨Z630,Z1455,(R u63 Z2385 63),Z3831⟩,⟨(R u82 Z910 82),(R u98 Z1828 98),Z2745,Z3969⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1153 u31 31) u55 55),Z2076,Z3397⟩,⟨Z498,(R u82 Z1325 82),Z2241,Z3670⟩,⟨Z653,(R (R Z1499 u95 95) u125 125),(R u80 Z2474 80),Z3868⟩,⟨(R (R Z964 u67 67) u81 81),Z1881,(R u56 Z2878 56),Z4032⟩⟩,⟨⟨Z302,(R u56 (R u32 Z1191 32) 56),(R Z2112 u97 97),Z3496⟩,⟨Z532,Z1375,Z2276,Z3738⟩,⟨Z705,(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),(R (R Z2615 u55 55) u59 59),Z3907⟩,⟨(R u82 Z1009 82),(R u34 Z1917 34),(R (R Z2960 u123 123) u125 125),Z4060⟩⟩,⟨⟨Z335,Z1248,(R u98 Z2157 98),Z3575⟩,⟨Z565,(R u32 Z1412 32),Z2342,Z3787⟩,⟨(R u80 Z807 80),Z1777,Z2656,Z3934⟩,⟨Z1051,(R Z1982 u55 55),Z3091,(R (R Z4123 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R Z165 u2 2),(R (R Z4167 u62 62) u126 126),(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1103 82),Z2033,Z3324⟩,⟨(R u1 Z423 1),Z1288,(R (R Z2221 u111 111) u123 123),Z3632⟩,⟨Z634,(R (R Z1470 u31 31) u61 61),(R u63 Z2394 63),Z3840⟩,⟨Z926,(R u98 Z1839 98),(R (R Z2750 u119 119) u125 125),Z3975⟩⟩,⟨⟨(R u65 Z231 65),Z1167,(R Z2088 u33 33),Z3445⟩,⟨Z512,(R u82 Z1334 82),Z2250,Z3688⟩,⟨Z658,(R u32 Z1503 32),(R u128 (R u80 Z2481 80) 128),Z3882⟩,⟨Z970,Z1888,(R (R u56 (R Z2884 u55 55) 56) u64 64),Z4039⟩⟩,⟨⟨Z309,(R u32 Z1199 32),Z2117,Z3506⟩,⟨Z542,(R (R Z1390 u95 95) u123 123),(R Z2300 u61 61),Z3749⟩,⟨Z722,(R u98 Z1736 98),Z2623,Z3913⟩,⟨Z1021,(R u98 Z1937 98),Z2968,Z4104⟩⟩,⟨⟨Z342,(R Z1259 u17 17),Z2166,Z3582⟩,⟨(R u80 Z592 80),Z1424,Z2357,Z3801⟩,⟨(R u80 Z814 80),(R (R Z1794 u67 67) u97 97),Z2681,Z3940⟩,⟨Z1058,Z1991,(R (R Z3096 u59 59) u64 64),Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4138,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1069,(R (R Z2009 u111 111) u119 119),(R u128 Z3116 128)⟩,⟨Z353,Z1267,(R Z2191 u59 59),Z3595⟩,⟨(R u80 Z610 80),Z1440,Z2370,Z3813⟩,⟨(R (R u80 Z827 80) u96 96),(R u34 Z1801 34),Z2707,Z3952⟩⟩,⟨⟨Z194,(R u82 Z1120 82),Z2046,Z3335⟩,⟨(R u65 Z446 65),(R u18 Z1303 18),Z2229,Z3641⟩,⟨Z645,Z1481,(R u63 Z2402 63),Z3849⟩,⟨(R Z938 u17 17),Z1867,(R u56 Z2769 56),Z4017⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1180 u95 95) u119 119),Z2096,Z3465⟩,⟨Z522,Z1349,Z2256,Z3718⟩,⟨Z665,Z1534,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3895⟩,⟨(R u18 Z982 18),(R Z1900 u97 97),(R (R Z2935 u59 59) u61 61),Z4048⟩⟩,⟨⟨Z318,(R (R Z1232 u96 96) u120 120),(R u34 Z2131 34),Z3540⟩,⟨Z551,(R u32 Z1399 32),(R (R Z2325 u111 111) u125 125),Z3762⟩,⟨(R (R Z749 u16 16) u31 31),Z1754,(R (R Z2642 u119 119) u123 123),Z3922⟩,⟨Z1037,(R u98 Z1950 98),Z2995,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4155,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1074 u81 81),Z2016,(R u128 (R u127 Z3296 127) 128)⟩,⟨(R u80 Z399 80),Z1274,Z2198,Z3614⟩,⟨Z621,Z1447,(R Z2379 u126 126),Z3826⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1814 34),(R (R Z2724 u55 55) u61 61),Z3963⟩⟩,⟨⟨(R u1 Z207 1),Z1135,Z2064,Z3352⟩,⟨(R u65 Z452 65),(R u82 Z1319 82),Z2236,Z3651⟩,⟨Z650,(R (R Z1496 u95 95) u125 125),(R (R Z2459 u16 16) u64 64),Z3861⟩,⟨Z950,(R Z1875 u33 33),(R (R (R Z2805 u114 114) u120 120) u126 126),Z4025⟩⟩,⟨⟨Z277,(R u32 Z1187 32),Z2103,Z3491⟩,⟨Z529,(R (R Z1366 u31 31) u59 59),Z2265,Z3726⟩,⟨Z680,(R (R Z1552 u96 96) u126 126),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3901⟩,⟨(R u82 Z999 82),(R u34 Z1906 34),Z2948,Z4055⟩⟩,⟨⟨Z329,Z1236,(R u98 Z2151 98),Z3559⟩,⟨(R Z560 u67 67),(R u32 Z1406 32),Z2330,Z3773⟩,⟨(R (R Z776 u95 95) u111 111),Z1766,(R u56 Z2652 56),Z3929⟩,⟨(R Z1044 u17 17),Z1965,Z3071,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R (R Z4161 u62 62) u126 126),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1087 18),(R u56 Z2025 56),Z3319⟩,⟨(R u1 Z417 1),(R Z1285 u81 81),(R (R Z2217 u111 111) u123 123),Z3618⟩,⟨Z631,Z1464,(R u63 Z2388 63),Z3832⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1829 98),(R (R Z2747 u119 119) u125 125),Z3970⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1154 u31 31) u55 55),Z2077,Z3399⟩,⟨(R Z509 u66 66),(R u82 Z1329 82),Z2242,Z3680⟩,⟨Z654,Z1500,(R u128 Z2475 128),Z3875⟩,⟨(R (R Z966 u67 67) u81 81),Z1882,(R (R u56 (R Z2880 u55 55) 56) u64 64),(R (R Z4033 u62 62) u126 126)⟩⟩,⟨⟨Z305,(R u56 Z1192 56),(R Z2114 u97 97),Z3498⟩,⟨Z536,Z1381,Z2285,Z3739⟩,⟨Z707,(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),(R (R Z2616 u55 55) u59 59),Z3908⟩,⟨(R u82 Z1010 82),(R u34 Z1922 34),(R (R Z2961 u123 123) u125 125),Z4063⟩⟩,⟨⟨Z336,Z1251,(R u98 Z2158 98),Z3577⟩,⟨Z574,(R u32 Z1413 32),Z2344,Z3789⟩,⟨(R u80 Z808 80),Z1778,(R u56 Z2664 56),Z3935⟩,⟨Z1052,(R Z1983 u55 55),(R (R Z3092 u59 59) u64 64),Z4124⟩⟩⟩,⟨⟨⟨Z185,(R u82 Z1107 82),Z2039,Z3325⟩,⟨(R u1 Z424 1),(R u18 Z1290 18),(R (R Z2222 u111 111) u123 123),Z3633⟩,⟨Z637,(R (R Z1471 u31 31) u61 61),(R u63 Z2396 63),Z3842⟩,⟨Z934,Z1852,(R (R Z2752 u119 119) u125 125),Z3976⟩⟩,⟨⟨(R u65 Z232 65),(R Z1176 u95 95),(R Z2089 u33 33),Z3460⟩,⟨Z513,Z1337,Z2252,Z3696⟩,⟨Z659,(R u32 Z1512 32),Z2488,Z3883⟩,⟨(R u18 Z971 18),Z1892,Z2912,Z4040⟩⟩,⟨⟨Z310,(R u56 (R u32 Z1200 32) 56),(R u34 Z2119 34),Z3517⟩,⟨Z544,(R (R Z1392 u95 95) u123 123),(R Z2302 u61 61),Z3756⟩,⟨Z724,(R u98 Z1739 98),Z2624,Z3916⟩,⟨Z1023,(R u98 Z1942 98),Z2969,Z4105⟩⟩,⟨⟨Z346,(R Z1260 u17 17),Z2170,Z3587⟩,⟨(R u80 Z596 80),Z1428,Z2359,Z3803⟩,⟨(R u80 Z816 80),(R (R Z1795 u67 67) u97 97),Z2682,Z3944⟩,⟨Z1059,Z1997,(R u128 Z3109 128),Z4131⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4139,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1070 u81 81),(R (R Z2010 u111 111) u119 119),Z3117⟩,⟨(R Z377 u16 16),Z1268,(R Z2193 u59 59),Z3596⟩,⟨Z615,(R Z1441 u96 96),(R Z2376 u126 126),Z3816⟩,⟨(R (R u80 Z828 80) u96 96),(R u34 Z1810 34),Z2710,Z3956⟩⟩,⟨⟨(R u1 Z199 1),(R u82 Z1121 82),(R Z2061 u120 120),Z3337⟩,⟨(R u65 Z447 65),(R u18 Z1305 18),Z2230,Z3642⟩,⟨Z646,Z1490,Z2435,Z3854⟩,⟨(R Z940 u17 17),Z1868,(R (R Z2778 u50 50) u62 62),Z4022⟩⟩,⟨⟨Z244,(R (R Z1181 u95 95) u119 119),Z2097,Z3467⟩,⟨Z524,Z1355,Z2257,Z3719⟩,⟨Z666,(R (R Z1548 u96 96) u126 126),Z2525,Z3896⟩,⟨(R u18 Z985 18),(R Z1901 u97 97),(R (R Z2938 u59 59) u61 61),(R (R Z4049 u62 62) u126 126)⟩⟩,⟨⟨Z320,(R (R Z1233 u96 96) u120 120),(R u34 Z2134 34),Z3542⟩,⟨Z554,(R u32 Z1400 32),(R (R Z2326 u111 111) u125 125),Z3763⟩,⟨(R u80 Z751 80),Z1763,(R (R Z2645 u119 119) u123 123),Z3923⟩,⟨Z1038,Z1955,Z3007,(R (R Z4113 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4156,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1077 18),(R u56 Z2019 56),(R u128 (R (R (R Z3316 u96 96) u120 120) u126 126) 128)⟩,⟨Z402,Z1277,Z2200,Z3615⟩,⟨Z622,Z1452,(R Z2380 u126 126),Z3829⟩,⟨(R u82 Z906 82),(R u98 Z1826 98),(R (R Z2726 u55 55) u61 61),Z3964⟩⟩,⟨⟨(R u1 Z211 1),Z1141,Z2065,Z3380⟩,⟨Z455,(R u82 Z1322 82),Z2239,Z3661⟩,⟨Z651,(R (R Z1497 u95 95) u125 125),(R (R Z2460 u16 16) u64 64),Z3862⟩,⟨Z952,(R Z1877 u33 33),(R u56 Z2871 56),Z4028⟩⟩,⟨⟨(R Z298 u66 66),(R u56 Z1189 56),Z2106,Z3493⟩,⟨Z530,(R (R Z1367 u31 31) u59 59),Z2269,Z3733⟩,⟨(R u80 Z700 80),(R u32 Z1617 32),Z2594,Z3902⟩,⟨(R u82 Z1000 82),(R u34 Z1910 34),Z2958,Z4056⟩⟩,⟨⟨Z330,Z1239,(R u98 Z2152 98),Z3560⟩,⟨(R Z562 u67 67),(R u32 Z1407 32),Z2331,Z3774⟩,⟨(R u80 Z804 80),(R Z1768 u33 33),(R u56 Z2653 56),Z3930⟩,⟨(R Z1046 u17 17),Z1971,Z3086,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4165,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1089 18),(R u56 Z2028 56),Z3321⟩,⟨(R u1 Z420 1),(R Z1286 u81 81),(R (R Z2219 u111 111) u123 123),Z3619⟩,⟨Z632,(R Z1468 u31 31),(R u63 Z2390 63),Z3835⟩,⟨Z917,(R u98 Z1836 98),(R (R Z2748 u119 119) u125 125),Z3971⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1155 u31 31) u55 55),Z2080,Z3424⟩,⟨(R Z510 u66 66),(R u82 Z1331 82),Z2243,Z3684⟩,⟨Z656,(R u32 Z1501 32),(R u128 (R u80 Z2477 80) 128),Z3880⟩,⟨(R (R Z967 u67 67) u81 81),Z1886,(R (R u56 (R Z2881 u55 55) 56) u64 64),Z4034⟩⟩,⟨⟨Z307,(R u32 Z1196 32),(R Z2115 u97 97),Z3500⟩,⟨Z539,(R Z1388 u95 95),(R Z2297 u61 61),Z3741⟩,⟨(R u80 Z709 80),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2619 u55 55) u59 59),Z3909⟩,⟨(R u82 Z1011 82),(R u98 Z1932 98),(R (R Z2964 u123 123) u125 125),(R (R Z4064 u62 62) u126 126)⟩⟩,⟨⟨Z340,Z1254,(R u98 Z2160 98),Z3578⟩,⟨(R Z588 u16 16),Z1418,(R Z2354 u62 62),Z3799⟩,⟨(R u80 Z810 80),Z1780,(R u56 Z2665 56),Z3938⟩,⟨Z1053,(R Z1984 u55 55),(R (R Z3093 u59 59) u64 64),Z4127⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R u82 Z1109 82),Z2041,Z3327⟩,⟨(R u65 Z434 65),(R u18 Z1293 18),Z2223,Z3635⟩,⟨Z638,(R (R Z1473 u31 31) u61 61),(R u63 Z2398 63),Z3845⟩,⟨Z935,Z1854,Z2753,Z3978⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1177 u95 95) u119 119),Z2091,Z3462⟩,⟨Z517,Z1341,Z2253,Z3697⟩,⟨Z660,(R u32 Z1514 32),Z2499,Z3884⟩,⟨(R u18 Z972 18),Z1893,Z2932,Z4041⟩⟩,⟨⟨Z314,(R u56 (R u32 Z1202 32) 56),(R u34 Z2122 34),Z3521⟩,⟨Z545,(R (R Z1393 u95 95) u123 123),Z2307,Z3758⟩,⟨Z735,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2630,(R (R Z3917 u62 62) u126 126)⟩,⟨Z1025,(R u98 Z1943 98),(R (R Z2990 u50 50) u62 62),Z4108⟩⟩,⟨⟨(R Z347 u67 67),Z1262,Z2172,Z3589⟩,⟨(R u80 Z597 80),Z1429,Z2362,Z3806⟩,⟨(R u80 Z818 80),(R (R Z1796 u67 67) u97 97),(R (R Z2696 u114 114) u120 120),Z3945⟩,⟨Z1063,(R (R Z2005 u111 111) u119 119),(R u128 Z3110 128),(R (R Z4132 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),(R (R Z4140 u62 62) u126 126),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,(R Z1071 u81 81),Z2011,(R Z3121 u123 123)⟩,⟨(R Z378 u16 16),Z1271,(R Z2195 u59 59),Z3602⟩,⟨Z618,(R Z1442 u96 96),Z2377,Z3817⟩,⟨(R (R u80 Z829 80) u96 96),(R u34 Z1811 34),(R (R Z2721 u55 55) u61 61),Z3959⟩⟩,⟨⟨(R u1 Z205 1),Z1129,(R Z2062 u120 120),Z3339⟩,⟨(R u65 Z449 65),(R u18 Z1306 18),Z2233,Z3644⟩,⟨Z647,(R Z1494 u95 95),Z2446,Z3858⟩,⟨(R Z941 u17 17),Z1872,Z2789,Z4023⟩⟩,⟨⟨(R Z272 u2 2),Z1182,Z2100,Z3488⟩,⟨Z525,(R (R Z1363 u31 31) u59 59),Z2258,Z3722⟩,⟨Z670,(R (R Z1549 u96 96) u126 126),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3897⟩,⟨(R u82 Z997 82),(R Z1903 u97 97),Z2946,Z4053⟩⟩,⟨⟨Z323,(R (R Z1234 u96 96) u120 120),(R u98 Z2145 98),Z3543⟩,⟨Z557,(R u32 Z1401 32),(R (R Z2328 u111 111) u125 125),Z3764⟩,⟨(R u80 Z752 80),Z1764,(R (R Z2646 u119 119) u123 123),Z3924⟩,⟨Z1039,Z1958,(R (R Z3016 u114 114) u126 126),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z4157 u62 62) u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1081 18),Z2020,Z3317⟩,⟨Z406,Z1280,Z2205,Z3616⟩,⟨Z628,Z1453,(R Z2381 u126 126),Z3830⟩,⟨(R u82 Z907 82),(R u98 Z1827 98),Z2736,Z3965⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1151 u31 31) u55 55),Z2067,Z3385⟩,⟨Z486,(R u82 Z1323 82),Z2240,Z3668⟩,⟨Z652,(R Z1498 u125 125),(R u128 Z2473 128),Z3866⟩,⟨Z961,Z1880,(R u56 Z2872 56),Z4031⟩⟩,⟨⟨Z300,(R u32 Z1190 32),Z2109,Z3495⟩,⟨Z531,Z1370,Z2275,Z3735⟩,⟨(R u80 Z701 80),(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),Z2597,Z3906⟩,⟨(R u82 Z1007 82),(R u34 Z1916 34),(R (R Z2959 u123 123) u125 125),Z4059⟩⟩,⟨⟨Z334,Z1247,(R u98 Z2154 98),Z3572⟩,⟨(R Z564 u67 67),(R u32 Z1411 32),Z2333,Z3784⟩,⟨(R u80 Z805 80),(R Z1769 u33 33),(R u56 Z2654 56),Z3931⟩,⟨(R Z1048 u17 17),(R Z1979 u55 55),Z3087,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R (R Z4166 u62 62) u126 126),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1094 18),(R u56 Z2031 56),Z3323⟩,⟨(R u1 Z421 1),(R Z1287 u81 81),(R Z2220 u123 123),Z3620⟩,⟨Z633,(R (R Z1469 u31 31) u61 61),(R u63 Z2392 63),Z3837⟩,⟨Z924,(R u98 Z1837 98),(R Z2749 u119 119),Z3972⟩⟩,⟨⟨(R u65 Z227 65),Z1156,Z2083,Z3437⟩,⟨(R Z511 u66 66),(R u82 Z1332 82),Z2247,Z3686⟩,⟨Z657,(R u32 Z1502 32),(R u128 (R u80 Z2480 80) 128),Z3881⟩,⟨(R (R Z969 u67 67) u81 81),Z1887,(R (R u56 (R Z2883 u55 55) 56) u64 64),Z4038⟩⟩,⟨⟨Z308,(R u56 (R u32 Z1197 32) 56),(R Z2116 u97 97),Z3505⟩,⟨Z541,(R (R Z1389 u95 95) u123 123),(R Z2299 u61 61),Z3745⟩,⟨(R u80 Z713 80),(R u98 Z1735 98),(R (R Z2620 u55 55) u59 59),Z3912⟩,⟨(R u82 Z1012 82),(R u98 Z1936 98),Z2965,Z4103⟩⟩,⟨⟨Z341,(R Z1256 u17 17),(R u98 Z2163 98),Z3579⟩,⟨(R Z590 u16 16),Z1423,Z2356,Z3800⟩,⟨(R u80 Z812 80),Z1789,(R Z2671 u50 50),(R (R Z3939 u62 62) u126 126)⟩,⟨Z1057,Z1985,(R (R Z3094 u59 59) u64 64),Z4128⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R u82 Z1113 82),Z2042,Z3328⟩,⟨(R u65 Z441 65),(R u18 Z1297 18),Z2224,Z3637⟩,⟨Z639,Z1478,(R u63 Z2399 63),Z3847⟩,⟨Z936,Z1855,(R u56 Z2756 56),Z3979⟩⟩,⟨⟨(R u65 Z237 65),(R Z1178 u119 119),Z2093,Z3463⟩,⟨Z518,Z1343,Z2254,Z3706⟩,⟨Z663,(R Z1525 u62 62),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3885⟩,⟨(R u18 Z973 18),Z1894,(R (R Z2933 u59 59) u61 61),Z4044⟩⟩,⟨⟨Z315,Z1211,(R u34 Z2125 34),Z3524⟩,⟨Z548,Z1394,(R (R Z2323 u111 111) u125 125),Z3760⟩,⟨(R (R Z747 u16 16) u31 31),Z1746,Z2636,Z3918⟩,⟨Z1027,(R u98 Z1948 98),(R (R Z2991 u50 50) u62 62),Z4109⟩⟩,⟨⟨(R Z348 u67 67),Z1264,Z2174,Z3591⟩,⟨(R u80 Z598 80),Z1430,Z2364,Z3809⟩,⟨(R u80 Z821 80),Z1799,(R (R Z2699 u114 114) u120 120),Z3949⟩,⟨Z1064,(R Z2006 u111 111),(R u128 Z3114 128),Z4135⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
