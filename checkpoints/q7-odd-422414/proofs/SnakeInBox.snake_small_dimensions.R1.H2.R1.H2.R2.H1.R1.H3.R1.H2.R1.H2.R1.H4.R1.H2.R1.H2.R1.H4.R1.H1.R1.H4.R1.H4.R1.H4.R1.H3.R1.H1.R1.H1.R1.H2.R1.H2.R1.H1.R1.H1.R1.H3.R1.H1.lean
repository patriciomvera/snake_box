import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1396146674501828646) (lf 6376087631) (lf 3285391)) (node (lf 1225023080250851340) (lf 47834057990151) (lf 130307900137643) (lf 133051376877596)) (node (lf 1302559) (lf 12322848423588720590862) (lf 13872528070709319761976) (lf 15435874371)) (node (lf 15637815465) (lf 16443416787) (lf 3424567) (lf 15637815465))) (node (node (lf 9597689991) (lf 136901614297269) (lf 133606435250403) (lf 3252619)) (node (lf 14161240211) (lf 7047159881) (lf 16175177901) (lf 136350046027806)) (node (lf 15100780689) (lf 62128917192781) (lf 25636634718) (lf 15435874390)) (node (lf 7315234829) (lf 66526963769431) (lf 3227973) (lf 7315234829))) (node (node (lf 1812045835) (lf 4094074909) (lf 127008828350631) (lf 83572547584016)) (node (lf 84023517546404981246148614) (lf 50033081278475) (lf 132506722107568) (lf 16107044899)) (node (lf 10773348927599370633250) (lf 132505178579089) (lf 3482023) (lf 136354475212896)) (node (lf 132503030800529) (lf 136903761928345) (lf 3178833) (lf 132503030800529))) (node (node (lf 918828892453707914) (lf 21475885112) (lf 132506789404841) (lf 100065759117336)) (node (lf 17044376608779) (lf 1679437) (lf 13724904574675183108148) (lf 133053121708086)) (node (lf 127004935774343) (lf 102158438002440724053245970) (lf 3227941) (lf 127004935774343)) (node (lf 1482805) (lf 14698496154) (lf 3490145) (lf 1482805)))) (node (node (node (lf 1204363) (lf 12282388647) (lf 6375989279) (lf 3482023)) (node (lf 7674638247921714299016) (lf 127007486189767) (lf 129207784521898) (lf 100066161770526)) (node (lf 1288081172555022350) (lf 936862535504150670) (lf 136905574121656) (lf 13825130574)) (node (lf 7181000715) (lf 16443416725) (lf 3211577) (lf 7181000715))) (node (node (lf 11208351879) (lf 136901614182553) (lf 827491) (lf 3506553)) (node (lf 1237015) (lf 14564270279) (lf 62129722695761) (lf 1523875)) (node (lf 123155906756752) (lf 101553901283135817486237712) (lf 8657969249) (lf 16643981398)) (node (lf 15906218155) (lf 66526963769429) (lf 3211591) (lf 15906218155))) (node (node (lf 2885902347) (lf 12685107373) (lf 127558852591782) (lf 100065222246416)) (node (lf 819742003801809042) (lf 120410416455883) (lf 1666395641519816754) (lf 16643981347)) (node (lf 1417385) (lf 132506252353681) (lf 3326217) (lf 16241279077)) (node (lf 1466419) (lf 1117012018828214424) (lf 3424599) (lf 1466419))) (node (node (lf 5301739535) (lf 811075) (lf 136905372803241) (lf 123155503644696)) (node (lf 50029859659787) (lf 6241787981) (lf 136905641320629) (lf 1523798)) (node (lf 1035920284480454790) (lf 133605361344659) (lf 3309863) (lf 1035920284480454790)) (node (lf 7852204085) (lf 53332555817037) (lf 3424615) (lf 7852204085)))) (node (node (node (lf 1105927) (lf 3825655849) (lf 12987084341976450695248) (lf 3424627)) (node (lf 5570224147) (lf 113263121064070) (lf 13429720636300764741676) (lf 10603905054)) (node (lf 1302671) (lf 1712209) (lf 1121530463204868280) (lf 126457662455886)) (node (lf 129205167022219) (lf 12617996333166656897094) (lf 3375425) (lf 129205167022219))) (node (node (lf 13356032135) (lf 12685107355) (lf 1892455) (lf 3416479)) (node (lf 47830433718279) (lf 15638077641) (lf 1657395039200673872) (lf 704547)) (node (lf 352291) (lf 123709085573321) (lf 3187075) (lf 128657491050586)) (node (lf 15906349229) (lf 66526963769369) (lf 3244363) (lf 15906349229))) (node (node (lf 10403045515) (lf 851282596235411612) (lf 62129454243913) (lf 119856431841296)) (node (lf 48929945346057) (lf 120410282221707) (lf 134706483585203) (lf 113261912113206)) (node (lf 1368103) (lf 1728595) (lf 3359007) (lf 133056342933606)) (node (lf 11289920812058490978322) (lf 50033349713947) (lf 3211609) (lf 11289920812058490978322))) (node (node (lf 5301854223) (lf 1679561) (lf 1117020816129196200) (lf 136349643374616)) (node (lf 120409073901723) (lf 15906480331) (lf 16712114357) (lf 15436562534)) (node (lf 3825541129) (lf 1744981) (lf 3440943) (lf 3825541129)) (node (lf 16443154611) (lf 53332555702301) (lf 3309929) (lf 16443154611)))) (node (node (node (lf 2617368583) (lf 8120639541) (lf 1859683) (lf 3178869)) (node (lf 14161191059) (lf 5973286983) (lf 132507057873069) (lf 126454441230366)) (node (lf 15100797081) (lf 62127843434569) (lf 1933500) (lf 136353267253326)) (node (lf 4094009387) (lf 1777753) (lf 3522881) (lf 4094009387))) (node (node (lf 110511187370119) (lf 12550824107) (lf 1612345848116297766) (lf 3441023)) (node (lf 47832446984211) (lf 1663051) (lf 132506789224625) (lf 1335397)) (node (lf 1400995) (lf 123709085573265) (lf 3293443) (lf 126458870415456)) (node (lf 20267221006) (lf 136903762026649) (lf 3440975) (lf 20267221006))) (node (node (lf 13624369291) (lf 12483739806) (lf 108807751456828358694338600) (lf 131951059927056)) (node (lf 12416393353) (lf 129207314768011) (lf 134156727763122) (lf 12214640694)) (node (lf 6912532487) (lf 63228026216531) (lf 3490079) (lf 133057014022256)) (node (lf 133603213598867) (lf 12765570287405265141786) (lf 3244381) (lf 133603213598867))) (node (node (lf 113810124955787) (lf 1630279) (lf 1630362445917470794) (lf 10469687324)) (node (lf 1286173) (lf 1062963875027697804) (lf 66527500640313) (lf 16644522104)) (node (lf 12416524455) (lf 6241853525) (lf 3277107) (lf 12416524455)) (node (lf 1499191) (lf 6510338135) (lf 3457387) (lf 1499191))))) (node (node (node (node (lf 1138823) (lf 1396146674501828630) (lf 6376087583) (lf 3375473)) (node (lf 1225023080250851336) (lf 56630687883271) (lf 129758144512202) (lf 136349911810076)) (node (lf 17044242358287) (lf 12322848423038629232654) (lf 136905641238745) (lf 16107044931)) (node (lf 15637881001) (lf 14295916693) (lf 3473719) (lf 15637881001))) (node (node (lf 11208302727) (lf 136901614297257) (lf 128658297348258) (lf 3375481)) (node (lf 14161436819) (lf 5973286921) (lf 15906480301) (lf 12214255651)) (node (lf 15100747921) (lf 62128917192777) (lf 8658034801) (lf 15704342614)) (node (lf 11879686315) (lf 53332287348761) (lf 3293509) (lf 11879686315))) (node (node (lf 1812062219) (lf 4094009373) (lf 127558852821190) (lf 85771570872336)) (node (lf 100615582834835) (lf 58829979607051) (lf 1085497268139327664) (lf 16107462768)) (node (lf 1384611) (lf 132506252353737) (lf 3514795) (lf 15435874405)) (node (lf 97318323159184) (lf 1117015867454554312) (lf 3277139) (lf 97318323159184))) (node (node (lf 1171471) (lf 581699) (lf 136904835915977) (lf 12483493912)) (node (lf 50029859676187) (lf 5436448843) (lf 13724918087123332661300) (lf 136351656640566)) (node (lf 127005875298439) (lf 133605361361107) (lf 3260709) (lf 127005875298439)) (node (lf 3825639475) (lf 120410617757850) (lf 3514795) (lf 3825639475)))) (node (node (node (lf 1335435) (lf 828762948696850582) (lf 1843297) (lf 3506545)) (node (lf 1204243) (lf 113812943986823) (lf 1941613) (lf 12483543070)) (node (lf 10671579279) (lf 114363102478478) (lf 136905573990584) (lf 119860592590926)) (node (lf 10994736873683535806474) (lf 1098997070630109332) (lf 3309881) (lf 10994736873683535806474))) (node (node (lf 13355835527) (lf 833265998702641304) (lf 860261) (lf 3539321)) (node (lf 47830433718291) (lf 15638012103) (lf 13577380161132188991568) (lf 1335363)) (node (lf 123155772539024) (lf 123709085573325) (lf 1056881) (lf 123159932829786)) (node (lf 12685025453) (lf 53332287332377) (lf 3293511) (lf 12685025453))) (node (node (lf 5033385995) (lf 12685107357) (lf 127008761233574) (lf 12483428368)) (node (lf 819742003801809030) (lf 129206509478091) (lf 1666395641519685682) (lf 16644333688)) (node (lf 1482921) (lf 8265082710607389065360) (lf 3375377) (lf 16643981413)) (node (lf 63225610018867) (lf 1117015867454455960) (lf 3473751) (lf 63225610018867))) (node (node (lf 2080497675) (lf 630857) (lf 132506789159081) (lf 126454038577176)) (node (lf 120407060603019) (lf 7315529805) (lf 16443662549) (lf 14631256154)) (node (lf 1384489) (lf 119860996235410) (lf 3162411) (lf 1384489)) (node (lf 12416622771) (lf 53332555816989) (lf 3457383) (lf 12416622771)))) (node (node (node (lf 1543577607) (lf 3825655833) (lf 12987084341976450662480) (lf 3473779)) (node (lf 3422773267) (lf 126457260597382) (lf 13429734148748914294828) (lf 119857371365406)) (node (lf 10671595673) (lf 53331750412365) (lf 1999084) (lf 128656685744206)) (node (lf 837764100167843978) (lf 12617996333166656897046) (lf 3440961) (lf 837764100167843978))) (node (node (lf 7305658333200028598407) (lf 103916399648939) (lf 57731273482279) (lf 3359103)) (node (lf 47832447000599) (lf 15638143177) (lf 132507057856721) (lf 1335382)) (node (lf 417827) (lf 132505178595529) (lf 3195139) (lf 131956025983066)) (node (lf 15906218125) (lf 103972048137830297449857048) (lf 3342667) (lf 15906218125))) (node (node (lf 11476787339) (lf 1532087) (lf 62129454243881) (lf 123154966773776)) (node (lf 48932092846103) (lf 129207314800843) (lf 133605898215603) (lf 12214517814)) (node (lf 3691323431) (lf 50033618231379) (lf 3408159) (lf 136354877866086)) (node (lf 133602945179827) (lf 12765570287955625001034) (lf 3359067) (lf 133602945179827))) (node (node (lf 113809185431691) (lf 1745097) (lf 1117024664621220008) (lf 100066027552796)) (node (lf 120409073868947) (lf 13758980237) (lf 16443416757) (lf 15704997994)) (node (lf 7046897705) (lf 5973385299) (lf 3457327) (lf 7046897705)) (node (lf 12685090997) (lf 12839352759550854397980) (lf 3342697) (lf 12685090997)))) (node (node (node (lf 4764852231) (lf 8120639529) (lf 63229100089443) (lf 3277173)) (node (lf 10403111059) (lf 7047028807) (lf 15906726093) (lf 128653464518686)) (node (lf 15100797073) (lf 62128917192783) (lf 16376496316) (lf 14630469718)) (node (lf 7315234859) (lf 53332287348821) (lf 3547567) (lf 7315234859))) (node (node (lf 110511187435657) (lf 12550824091) (lf 1612345848116068390) (lf 3473791)) (node (lf 30238650327047) (lf 50033081294923) (lf 132506990739664) (lf 15435874339)) (node (lf 1466531) (lf 132505178595473) (lf 3326211) (lf 128657893703776)) (node (lf 20267188238) (lf 136904298930377) (lf 3457359) (lf 20267188238))) (node (node (lf 13624500363) (lf 21475328056) (lf 108807751488355205353373736) (lf 133050571571216)) (node (lf 7969822186296669536392) (lf 981897982156300426) (lf 1099011914909499570) (lf 126456051843126)) (node (lf 88859811120682653817520134) (lf 50033618214931) (lf 3522847) (lf 136355548954736)) (node (lf 6863008549520194945170) (lf 120410684874907) (lf 3318163) (lf 6863008549520194945170))) (node (node (lf 113810124955783) (lf 47834058006599) (lf 1630362445917470762) (lf 123155772080156)) (node (lf 51131384569883) (lf 1695823) (lf 13872528070710125199448) (lf 13825065027)) (node (lf 15637749927) (lf 7852466261) (lf 3309875) (lf 15637749927)) (node (lf 31339772796967) (lf 6510338127) (lf 3539307) (lf 31339772796967))))) (node (node (node (node (lf 1204359) (lf 1396146674501730326) (lf 6376054863) (lf 3441009)) (node (lf 9731956873) (lf 98530627489893313900199942) (lf 129758144512170) (lf 10603487262)) (node (lf 1288081172555055126) (lf 114912858300615) (lf 136905641238713) (lf 16241279043)) (node (lf 1400875) (lf 16443449557) (lf 3506487) (lf 1400875))) (node (node (lf 13355786375) (lf 136901614297241) (lf 133056343859362) (lf 3424633)) (node (lf 954862087250813074) (lf 7047028745) (lf 1080994218401956012) (lf 12215148598)) (node (lf 86871888822416) (lf 53331750363153) (lf 8658034785) (lf 16107044950)) (node (lf 12684992683) (lf 48934106505241) (lf 3342661) (lf 12684992683))) (node (node (lf 2885804043) (lf 1423171020843745308) (lf 127558852821158) (lf 86871082516496)) (node (lf 100615582834823) (lf 99739700883462732043010058) (lf 1990771) (lf 16241279011)) (node (lf 1417379) (lf 123709085524113) (lf 3547567) (lf 15704342629)) (node (lf 131953275011216) (lf 1008925627771322520) (lf 3359063) (lf 131953275011216))) (node (node (lf 2080514063) (lf 614467) (lf 136904835915945) (lf 113259898847256)) (node (lf 50029725442059) (lf 6241755211) (lf 16712114419) (lf 1523779)) (node (lf 819747502366670982) (lf 120410819158163) (lf 3309861) (lf 819747502366670982)) (node (lf 7852171315) (lf 120410617757850) (lf 3539297) (lf 7852171315)))) (node (node (node (lf 1335443) (lf 1515577) (lf 53332555800657) (lf 3539313)) (node (lf 1812127763) (lf 127007083520135) (lf 62129722712141) (lf 10603749406)) (node (lf 1302683) (lf 114363102445710) (lf 1121530463204868280) (lf 123159127523406)) (node (lf 129205167038635) (lf 48934106587207) (lf 3277117) (lf 129205167038635))) (node (node (lf 11208417415) (lf 12685107379) (lf 893029) (lf 3187075)) (node (lf 30238650343447) (lf 13490512009) (lf 1657395039200706664) (lf 13825064995)) (node (lf 1335331) (lf 132505178595533) (lf 1056865) (lf 14630559834)) (node (lf 11879686285) (lf 66526963769417) (lf 3342663) (lf 11879686285))) (node (node (lf 11476770955) (lf 12685058205) (lf 1908841) (lf 113259361976336)) (node (lf 819742003734659206) (lf 113813212455051) (lf 1666395090623021106) (lf 12483739702)) (node (lf 1482925) (lf 8855378520966094717072) (lf 3490065) (lf 128658296356966)) (node (lf 63225610002451) (lf 1794139) (lf 3490135) (lf 63225610002451))) (node (node (lf 43432789794827) (lf 696393) (lf 136904835670185) (lf 131951596797976)) (node (lf 120409073885339) (lf 7315628109) (lf 16443662517) (lf 15033909344)) (node (lf 3825541159) (lf 133055135768722) (lf 3244331) (lf 3825541159)) (node (lf 12685058227) (lf 51133398229021) (lf 3539303) (lf 12685058227)))) (node (node (node (lf 4764803079) (lf 8120639543) (lf 15101272273) (lf 3506547)) (node (lf 5570256915) (lf 1646665) (lf 16175177963) (lf 123155906297886)) (node (lf 15100797085) (lf 62127843434573) (lf 16376496316) (lf 131955220676686)) (node (lf 1053936882281627786) (lf 12617996333166656798742) (lf 3473729) (lf 1053936882281627786))) (node (node (lf 9740205152083657170950) (lf 103916399648923) (lf 57731273252903) (lf 3383707)) (node (lf 30238650327059) (lf 15638012041) (lf 132507057856689) (lf 15033172003)) (node (lf 811043) (lf 114912858284177) (lf 3227907) (lf 133055537627226)) (node (lf 2886000655) (lf 136904298930389) (lf 3359055) (lf 2886000655))) (node (node (lf 13624270987) (lf 1532063) (lf 66527500755017) (lf 126453501706256)) (node (lf 12416393367) (lf 120410416439435) (lf 134156727894226) (lf 119858981978166)) (node (lf 6912548903) (lf 63227757764691) (lf 3440927) (lf 131957099724906)) (node (lf 133603213615283) (lf 12765570287955625000986) (lf 3391835) (lf 133603213615283))) (node (node (lf 113809185431687) (lf 1745101) (lf 1925227) (lf 12483526684)) (node (lf 120409073868939) (lf 15906513101) (lf 1117027414004367540) (lf 16107651184)) (node (lf 7046766601) (lf 6241820755) (lf 3506479) (lf 7046766601)) (node (lf 16443187381) (lf 12839366271999003951132) (lf 3391851) (lf 16443187381)))) (node (node (node (lf 2617434119) (lf 8120639513) (lf 106993846205060452603936802) (lf 3309941)) (node (lf 14161207443) (lf 5973352521) (lf 15906726061) (lf 131951999451166)) (node (lf 10537345169) (lf 53331750412305) (lf 16376496316) (lf 15033172054)) (node (lf 4094009357) (lf 48934106603545) (lf 3178821) (lf 4094009357))) (node (node (lf 756688309946753158) (lf 846779546229620890) (lf 1612345298024710182) (lf 3506559)) (node (lf 47830836371463) (lf 58829979623499) (lf 132506990739632) (lf 15436374118)) (node (lf 1859747) (lf 132506252353741) (lf 3350935) (lf 131956428636256)) (node (lf 166029074677774) (lf 123709622395033) (lf 3490127) (lf 166029074677774))) (node (node (lf 774704907479523466) (lf 175930450870328) (lf 136905372803303) (lf 136349106503696)) (node (lf 1269787) (lf 1053955576194228362) (lf 133605831098546) (lf 128655075131446)) (node (lf 100616656707719) (lf 63227757748243) (lf 3178789) (lf 136355683172466)) (node (lf 8929043885775664726162) (lf 14698561738) (lf 3375457) (lf 8929043885775664726162))) (node (node (lf 711647915559436422) (lf 56630687899719) (lf 1630362445917274154) (lf 126454307012636)) (node (lf 12684861595) (lf 12322848423588720623686) (lf 13872528070710125199416) (lf 704579)) (node (lf 12416589993) (lf 7852499029) (lf 3326259) (lf 12416589993)) (node (lf 31339772796951) (lf 6510338079) (lf 3178861) (lf 31339772796951))))) (node (node (node (node (lf 1335431) (lf 1396146124410372118) (lf 6376054815) (lf 3457393)) (node (lf 11879456911) (lf 98531217785703672605851654) (lf 129758144315562) (lf 10940039198)) (node (lf 1288081172555055118) (lf 114363102478534) (lf 136905574121688) (lf 16643981379)) (node (lf 7181017131) (lf 14564368533) (lf 3522871) (lf 7181017131))) (node (node (lf 10134610055) (lf 136901614280857) (lf 133056612294818) (lf 3449251)) (node (lf 954862087519248530) (lf 14027399367) (lf 1974385) (lf 1523747)) (node (lf 123155906789520) (lf 62128917192721) (lf 1056889) (lf 16241279062)) (node (lf 11611234445) (lf 66526426882073) (lf 3162439) (lf 11611234445))) (node (node (lf 5033287691) (lf 12685107381) (lf 1044962122311188646) (lf 10939924496)) (node (lf 711652314142883974) (lf 99740291179273090748661770) (lf 1666395641519816786) (lf 16241680498)) (node (lf 1482915) (lf 132505178546321) (lf 3383707) (lf 16107044965)) (node (lf 131953274978448) (lf 1117015867454554264) (lf 3408215) (lf 131953274978448))) (node (node (lf 43432789811215) (lf 680003) (lf 136905372803273) (lf 10201251864)) (node (lf 50029859659795) (lf 7315497035) (lf 136905641320661) (lf 13825949774)) (node (lf 1035927981128999074) (lf 133604958691475) (lf 3326245) (lf 1035927981128999074)) (node (lf 4094107701) (lf 53332555817045) (lf 3162467) (lf 4094107701)))) (node (node (node (lf 89070240874630) (lf 3825655861) (lf 12987084341976450695256) (lf 3391859)) (node (lf 3422740499) (lf 127007486173319) (lf 62129722712109) (lf 113260301500446)) (node (lf 1302679) (lf 113813011087502) (lf 136904768684216) (lf 13825253454)) (node (lf 129204227498123) (lf 48934106587159) (lf 3350935) (lf 129204227498123))) (node (node (lf 13355901063) (lf 12685107371) (lf 958565) (lf 3219847)) (node (lf 47830836387863) (lf 14564335817) (lf 1657395039200706640) (lf 13825761358)) (node (lf 319523) (lf 114912858316945) (lf 3162371) (lf 126458467762266)) (node (lf 15906250925) (lf 53332287234073) (lf 3162443) (lf 15906250925))) (node (node (lf 13624254603) (lf 12684992669) (lf 66528037642343) (lf 9664380944)) (node (lf 1253401) (lf 129207314784459) (lf 134706483716275) (lf 12214362166)) (node (lf 98967590600866) (lf 8855446076609772716176) (lf 3211543) (lf 131956831289446)) (node (lf 11289650596080848748562) (lf 51133398278171) (lf 3539287) (lf 11289650596080848748562))) (node (node (lf 2080497671) (lf 11953940565911115726914) (lf 1080992019110232232) (lf 133051108442136)) (node (lf 120407194820747) (lf 14027432139) (lf 16712114389) (lf 1523813)) (node (lf 7046766631) (lf 133055538421906) (lf 3359023) (lf 7046766631)) (node (lf 12148170901) (lf 53332555767837) (lf 3178857) (lf 12148170901)))) (node (node (node (lf 1543626759) (lf 66524279136281) (lf 15101264080) (lf 3539315)) (node (lf 12013707411) (lf 5436416071) (lf 132507057873101) (lf 10604027934)) (node (lf 10671562897) (lf 53331750412361) (lf 1999036) (lf 133054732320846)) (node (lf 1417261) (lf 12617996332616565440534) (lf 3506497) (lf 1417261))) (node (node (lf 92918464454791) (lf 103916399583387) (lf 1612345848116297798) (lf 3408255)) (node (lf 47830836371475) (lf 8560262142083443769480) (lf 132507057660081) (lf 15033720928)) (node (lf 1368227) (lf 132506252353743) (lf 3260675) (lf 136354072559706)) (node (lf 20267221030) (lf 123709622493337) (lf 3408207) (lf 20267221030))) (node (node (lf 11476885643) (lf 1499295) (lf 108807456308923179341512744) (lf 128652524994576)) (node (lf 12416393365) (lf 129206509461643) (lf 134156727894194) (lf 123157516910646)) (node (lf 6912663591) (lf 63228026200147) (lf 3473695) (lf 136355146301546)) (node (lf 133602945163411) (lf 12765570287955624935450) (lf 3490139) (lf 133602945163411))) (node (node (lf 113810124972175) (lf 14228750536) (lf 59930564976683) (lf 113260167282716)) (node (lf 6862900449933387776138) (lf 15906480269) (lf 2039929) (lf 16241868914)) (node (lf 11879653543) (lf 7852433491) (lf 3522863) (lf 11879653543)) (node (lf 16443220149) (lf 6510338139) (lf 3441003) (lf 16443220149)))) (node (node (node (lf 4764917767) (lf 94300641405253634983526424) (lf 106994141352965631956762658) (lf 3342709)) (node (lf 12013756563) (lf 7047094345) (lf 16175177933) (lf 133051511095326)) (node (lf 15100780697) (lf 62127843434513) (lf 1056863) (lf 827478)) (node (lf 7315365933) (lf 53332287348809) (lf 3195205) (lf 7315365933))) (node (node (lf 1138699) (lf 1548349) (lf 128108608643239) (lf 3539327)) (node (lf 47832447049751) (lf 58829979639883) (lf 132506990543024) (lf 15704809578)) (node (lf 368681) (lf 123709085556881) (lf 3449251) (lf 133055940280416)) (node (lf 132503030833297) (lf 136904298930329) (lf 3539279) (lf 132503030833297))) (node (node (lf 918828891648401546) (lf 21475885116) (lf 132506789404873) (lf 86871619387416)) (node (lf 17044376608787) (lf 1053962173263995018) (lf 2007157) (lf 131953610063926)) (node (lf 127005875314855) (lf 63228026183699) (lf 3195173) (lf 127005875314855)) (node (lf 8929061900174174208146) (lf 14698561690) (lf 3473761) (lf 8929061900174174208146))) (node (node (lf 1187857) (lf 56630687948871) (lf 1630361895557480490) (lf 131951865233436)) (node (lf 846763051944411276) (lf 12322848423588720623630) (lf 13872528070710125068344) (lf 15033172035)) (node (lf 11879653513) (lf 14564368595) (lf 3359031) (lf 11879653513)) (node (lf 31339772698647) (lf 6376087639) (lf 3244397) (lf 31339772698647))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d7e1318269086d 0x1d8609781350871 0xc2a3b1c2af04ed 0xa9c18547658622) (w 0x18d42a84767861e 0x15c23b4c5910aa3 0x1da412f476b8c4e 0x1dbe197830a8edb)) (q (w 0x165a2ccc5450b31 0x1dc62ac82610a86 0x164c312c6270c49 0x1dd613084fd0ee7) (w 0x15ba3bbc4210885 0xff4209456f8c6a 0x1dee22784fa8ef3 0x14823bec5510bb9))) (q (q (w 0x15642a1877f8c7a 0x14823c1c1090f03 0x188c2a3c5470c66 0x177431a86328f0b) (w 0x1e2620987878a42 0x5042d185db0ac9 0x1e1427f478b84de 0x17ae2a085ea8f1b)) (q (w 0x1e143bd478f887a 0x1e1616983dc8ef7 0x1d8a3c8c17b08e5 0x1e4e186876385de) (w 0x18cc3cac6350c05 0x18ce22785210962 0xcbe197833504ed 0x17fa2adc5450ab5)))) (q (q (q (w 0x50424885610c42 0x15362f1854c8923 0xc322b0c157036d 0xc9c20945ff84f2) (w 0x1e4e3c9830e8f2f 0x12c23ccc44f0961 0x98420984f989f2 0x1e6e2c885dd0c06)) (q (w 0x1e7609d81d9001d 0x76a3cfc2150401 0x6a428a47a183d6 0x125425d47a3834a) (w 0x15042b981ba8f4b 0x1ea608485570f4f 0x141a3d5c4e509b1 0x1acc00747ad88ce))) (q (q (w 0x1ec62f185e08f5f 0x18242dd45978b2e 0x1ece29686948b77 0x16f23dac52d0cd1) (w 0x1ede2ba85bd8bc6 0x104229fc53f0b01 0xffc34947b98efa 0x174e31a85d28f77)) (q (w 0x1caa3dec52d0dd9 0x1adc00747bf8a5a 0x1aa6354800e8d6f 0xf8231cc6390a41) (w 0x101438d47c18592 0x15042b947c38802 0x1e9e3d385948f8b 0x1c223e3c32b04ed))))) (q (q (q (q (w 0x1a423e4c68f080e 0x1f263e48409080a 0x16442bfc6350afd 0x167a3e6c2050f97) (w 0x167e13785d10c5e 0x156410285430b09 0x172631385c88ba3 0x1f461ca87cf8aaa)) (q (w 0x188c2e2c6350b89 0x12c42a2860c8fa7 0x1f5e2a385908fab 0x1a9400747d984be) (w 0x15cc304863a8d4b 0x1f6e0dd85738a42 0x6ec2a2c5450aed 0x16e23efc5cf0fbb))) (q (q (w 0x85439447e18b92 0xe8437147e38da6 0x17723f2c6d70da6 0x150c2ac47e78b8a) (w 0x1b5c10a87408a87 0x1624317855e8ab3 0x1acc0a7455f8282 0x1ace2ce826e8b13)) (q (w 0x14f60a0853d0acd 0x142a2b3c2d507c1 0xfe434a47e989ca 0x1e1c20847eb880e) (w 0x1bb41fc86e88fdb 0x1fc624f84ba8fdf 0x12123f9c4e509ad 0x1e9c12f47f58842)))) (q (q (q (w 0x177431a85b48fef 0x175631885d48c6b 0x105a3fcc5270d41 0x13bc2338277067a) (w 0x1ff629387288ff7 0x155a3ffc4e50a0d 0x200e18088018b76 0x2016392845d0e41)) (q (w 0x201e29185290e81 0x1d02404c49f097d 0x1602405c52d0a4e 0x160610281bb0ed6) (w 0xc34183805500f9 0x20363e881088ed7 0x1a42407c6270b71 0x100c38d47bb8f76))) (q (q (w 0x1ca23ddc7bb080e 0x422408c6a1080e 0x157c10f47718ee2 0x1abc007455f8e96) (w 0x1c741fe86908d5f 0x106c34d47eb8fd6 0x29e0f780a69027 0x19ee33d80e30e55)) (q (w 0x13020b4c13702d1 0x11c240ac17702f6 0x205e25f84bd0562 0x1d6a31ec5e30c79) (w 0x201e403873d0a4a 0x206615782b30981 0x121a2a0c5410c0d 0xc32303c1a50362)))))) (q (q (q (q (q (w 0x1e9c130481b851e 0x189c308481d8a3e 0x207e0be81c28c23 0x20720b3c17902cd) (w 0xc44186481d82ae 0x208e316852e9043 0x20960a080010aba 0x183a413c1870312)) (q (w 0x14bc000460f8c62 0xa9c149452f8a62 0x20a6017830c8a63 0x14c618785310615) (w 0x20ae10982150ce1 0x9da416c0f107bd 0x55c21e482f8666 0x109609e84249063))) (q (q (w 0x1222419c2d3061d 0x98241ac05300aa 0x113c2804837842a 0x20ee24a84849073) (w 0x144a2dac7950b69 0x8fc28b479589be 0x1254289483d89be 0x21061c284f4907f)) (q (w 0x1e52421c1f10a2d 0x145a422c4c70916 0x3cc1ef484789be 0x17e630485f89093) (w 0x182628c81f70a25 0xdb22fac6310be9 0xccc18646318702 0x213624585189097)))) (q (q (q (w 0x117c25d484f847e 0x214e0a8844690a3 0x16ba42ac48b08f1 0xcdc20b45af8c5a) (w 0x216628f826090af 0x20e242dc4ef0a2d 0xa2418648398a3e 0x189e31385e890bb)) (q (w 0x217e1f080510615 0x12ec25f818108e1 0x21861dd827688e3 0xf82431c2a904ed) (w 0x2841ee4865821a 0x18ae3ee862a90cf 0x712434c3a709fd 0x11e20e2c1c70292))) (q (q (w 0x7ac11541c7908a 0x142c0c1846e908b 0xcc43e3486b8a0e 0x21be3e281b890db) (w 0x20e2438c337060d 0x15da315c1570c56 0x208c2ce45778faa 0x3a2cec26f0002)) (q (w 0xd0c13b41438286 0x208e20c84d68fab 0x1f0c38583ff0e11 0x20e61c285128f87) (w 0x21ce39284050e29 0x21d637483ff0dd5 0x182a43bc2a90521 0xb3c1f0460b8bc6))))) (q (q (q (q (w 0x21ee1b183de90f3 0x142a43ec2d3060d 0x98243fc5070306 0x1922440c2030f96) (w 0x6843c5488380ca 0x101c05781048343 0x1e1e3c3840e910b 0x221e15d82c10b39)) (q (w 0x222615882a70891 0x144a445c42109a9 0xb72446c5170362 0x223e1ef83dd00b2) (w 0x13460f884d109e9 0x9cc20b81210699 0x137c27d489184ea 0x11742604893889a))) (q (q (w 0xe543f38412912b 0xd6c1a9859c912f 0xd6e31d852086a7 0x18ee1de83b704ed) (w 0x218244cc21d04c1 0xcf43ea4861876a 0xc34014876a8fab 0x14ec2c785b29137)) (q (w 0x120a2d9c001058e 0x227e165889d8936 0x4122f0c60b0bc1 0x1f3c084460b8f02) (w 0x1f4408247818726 0x57c23084448fa3 0x148431e85cc9143 0x18dc290463d872a)))) (q (q (q (w 0x16962d2826e8c6f 0x141a451c4eb09a9 0x2fc08448a58966 0x17362f185cc914f) (w 0x1e7231ec0bf0c79 0x166c2c348a98322 0x1436112850c8b0f 0x166e185802b060d)) (q (w 0xc6c20848ab866e 0xc1c2cd8292915b 0x22c618d84ae915f 0x412459c49b04ed) (w 0x113c21b48b5817e 0x11140bc850e916f 0x57c22248b988ca 0x74c26b48bb88ca))) (q (q (w 0x168413748bd89d2 0x111401882908b43 0xa3c22548bf8886 0x110c3c8844a9183) (w 0x230e22e85068f23 0x144a462c0290619 0xb3c1ee48c789ca 0x232e16588ae9193)) (q (w 0x1362466c17b08dd 0x9ba467c4e903a6 0x5bc22d426f8b46 0x175a0b7c437087a) (w 0x16c16d45a38bc6 0x17a22ebc4850906 0x13ac28945e3901e 0x8cc0d281928bd3))))))) (q (q (q (q (q (q (w 0x234622e84ba901f 0x982469c067020d 0x200c08348d58426 0x25c053480380ce) (w 0x29e09e8422812f 0x5920efc13b03bd 0x4f42134165826e 0x77609d81dc8847)) (q (w 0x6520c9c1390325 0x4ec0ed41958272 0x109e09d87a083b7 0x203a0b3c13702cd) (w 0x10ac22b47a18276 0x138621784e088af 0xb1a3bcc52d0ef1 0x99416242c784ca))) (q (q (w 0x62e098818a858b 0x116a22cc42b08b1 0x10bc271445b8856 0x74609981d089c7) (w 0x124a0e7c133039d 0x99c1b04493885a 0x56e097815a86c3 0xa12143c263050d)) (q (w 0x4d420f428584c6 0x107609a841c883f 0x157a3cbc5290f2d 0x9942d9455f8d92) (w 0x203e09888268b67 0x221a413c3f9112d 0x99c1a9488784ca 0x200e204880286a7)))) (q (q (q (w 0x23cdc5270f35 0x14ec00045398a72 0x14ce29980008a77 0x229ac5350001) (w 0x15740a040018a6e 0x15762b181408a6f 0x14820a0c5650281 0x18b42f345218c7e)) (q (w 0x159631685a68ac7 0x14ca2b5c62d0ad5 0x188429a45338c5e 0x168631085a08a6b) (w 0x1572000c6010001 0x176c2d5455d8c02 0x14e62ed85388b4f 0x1522137c5db04dd))) (q (q (w 0x163c2be45498b1e 0x14ee2c7853a8afb 0x3a09bc137001d 0x4f40074147828e) (w 0x4b6096800e827b 0x3a09cc139001d 0x514007413b8276 0x163e355800e828b)) (q (w 0x3a2d5c6b9001d 0x1af400745db8d0e 0x1806363800e8bcf 0x3a310c6c3001d) (w 0x1afc007462d8d96 0x3e323800e8c5f 0x53a003c007029d 0x340a7400b8016))))) (q (q (q (q (w 0x53e134841e801b 0x53a20ec2690839 0x10a420e414f8852 0x107e1c084d0883b) (w 0x1e62268c4071169 0x101c31e463f8a46 0x191e051836a8c7b 0x228a343c8a50a25)) (q (w 0x1c09d46ab86c6 0x191c26b46b98016 0x1af624f84708c8f 0xf8235fc5390af5) (w 0x1f4c1c942d185a2 0xb2445746c389fe 0x1b2e27284d48d8f 0x13723ccc0e309a1))) (q (q (w 0x41a3e9c4d70702 0xb7a44bc3031002 0x22d6186830700aa 0x144c28b81b10949) (w 0x236608683de91af 0x98246dc4e71185 0x1dcc28048dd8fae 0x12ec226877384c2)) (q (w 0x2386071888491bf 0x1462411c1c91045 0x6ac0e148e385e2 0x12ec25f851908c2) (w 0xd441ef48e5893e 0x236e1da88da91cf 0x1b0a3f8c45d0fe1 0x1f5c12e46c38166)))) (q (q (q (w 0xc149830c91d3 0x23ae16f805580aa 0xe0428b48ed915e 0x23c611f87d891df) (w 0x172a361c2170d85 0x106c1c884790bf2 0x23ce1ac82bf04fe 0x17fa47ac0f107c1)) (q (w 0x16b414348f780c6 0x13bc46b48f98a76 0x23f606e83e091f7 0x13bc28948ff8572) (w 0xd4415c83dc9203 0x24160fb85189207 0x144c28c81f709e9 0x11e40cd849283ef))) (q (q (w 0x115e0b98456920f 0x12f2484c83903ed 0x120a485c4bf0562 0x7a4270490d8842) (w 0x57c22444e18a02 0x138627084fa921f 0x223a488c4ed09ad 0xb72489c495093e)) (q (w 0x115c27f491585e2 0x7f40e7445789f6 0x16842ec83f283fb 0x13fe18d878887e7) (w 0x245e24b82cf0905 0x17ca48cc31b0825 0x6940c9491b8a7a 0x247e16c83e0923b)))))) (q (q (q (q (q (w 0x248622582ab0889 0x1e92491c2310a31 0x135a492c2af0566 0xdb2493c4ed03aa) (w 0x2324494c3e10142 0xdaa464c275059e 0xe42495c2db0012 0x24a41ee492d84fe)) (q (w 0x7da497c2f11253 0xf820fbc275093e 0xdb400480a105ba 0x20f412e4931911e) (w 0x972499c78d107b 0x137c2844935841a 0x24e60188164926f 0xf841a882b9038d))) (q (q (w 0x24e422141c787be 0x3542854939888a 0x8341cc850a9277 0xd7405b8396927b) (w 0x250624b8482927f 0x22fa4a1c4630885 0x9da4a2c4430552 0x12ea4a3c3c10772)) (q (w 0x181c28c4949892e 0x11744a24607893a 0x13c411085089297 0x2276167889c929b) (w 0x253e24e82490a31 0x254627882470a2d 0x21e643c849b1245 0x131a4a9c2ef1251)))) (q (q (q (w 0x14624aac6390c22 0x143a4abc49d049e 0x5f428749598446 0x12544adc469097a) (w 0x257e3ea87a492bb 0x24b24b0c49b0a25 0x1f544a4492d86b2 0x258e1b484dc9293)) (q (w 0xf724b2c48b0a29 0x128428a496785e2 0x9dc24f88c692d3 0x13524b6c36312d7) (w 0xdfc49446478c8e 0xaa4457496f8f0a 0xdfc3c24971860e 0x25d6164892892e7))) (q (q (w 0xa1a4bbc2cb04ed 0x14ec2d985ad04d6 0xf5400f804b011a 0x12e1c9839107a6) (w 0x21aa135c1a90325 0xb1a4bcc27309de 0x138a163c6b30b5e 0x16be26384cd03ca)) (q (w 0x1e124bdc4ef04ed 0x23ec13b497d8702 0x25d613a897491f7 0x36a4bfc90104ed) (w 0x2606149802f004a 0xe4c1c8801f050d 0x12e1ac804a9307 0xcb413b8385107d))))) (q (q (q (q (w 0x14c1854985855e 0x261e16b848900a7 0x125449288390785 0x250616589409313) (w 0xf7a4c5c2b90615 0x139c26a498d813e 0xda407983e4931f 0x1dbe165876e9323)) (q (w 0x20ba4c9c2cb060d 0x9c4465482f865a 0x265641c82769197 0x13024cbc495124a) (w 0x9d41e1499982fa 0xacc1e1499b84e2 0x26760f681da8787 0x145c26d823507bd))) (q (q (w 0x12a26dc4eb06c6 0x103c2ee85c50ba6 0x15e62bc81ce8097 0x23022e9c26f0c39) (w 0xa3c22448c182c6 0x5dc224499f82c6 0x110c15987909343 0x1194114850e9347)) (q (w 0x250e1448942934b 0x5924d3c20b04b1 0xbd413b49a982ee 0x119411185089357) (w 0x26be13a84a4935b 0xc322f0c5e10961 0xd641c949b18516 0x26d61ac83909367)))) (q (q (q (w 0x1e0605783590f01 0x9c415489251169 0x73c2be85a4924b 0x21b420b41cf83ca) (w 0x15f6278851683cb 0x14524dbc3850a11 0x12cc28949b989e2 0x141c3ea84ef1377)) (q (w 0x140c28949bd89de 0x21824dfc49f0976 0x14e430e49c18656 0x17862f084129387) (w 0x1e4202fc2f300bd 0x27409b42f38842 0x15ac0c549c5805a 0x92c33949c78a6e))) (q (q (w 0x87437149c987d6 0x273621084889397 0x273e07380e90a71 0x1a92404c3411011) (w 0x26a24e8c00d0016 0x1c4e849a98052 0xe141bf84d493a3 0xdaa4eac42113a7)) (q (w 0xbd424349d786fe 0x1f9e3f3877893b3 0x25ba2d9c0470b65 0x219c1f0496f85a6) (w 0x276e126851690cf 0xb7a406c0af1019 0x9cc1e549dd85de 0x174c27043c7878e)))))))) (q (q (q (q (q (q (q (w 0x174e296877e8797 0x14623b9c44f0ee5 0x1a924efc1ab035e 0x9da4f0c07500e6) (w 0x1e744b149e38566 0x13a426b49e58d4a 0x6ac25f49e783aa 0x38c201810693d3)) (q (w 0x27b6144827693d7 0x131a4f7c48b1071 0x1d418647958f2a 0x1760d6805c93e3) (w 0x6ea0d6c9ef08f1 0xbbc1a545778aee 0x1f363e6826093df 0x137426a81f103b5))) (q (q (w 0x27764ee830c93e7 0x1f324fac1991049 0x5ec0b247cd8426 0x120a0b2c4430896) (w 0x1122135c48904d6 0x55441249f78566 0x7c4284415582b2 0x15ac29b415983be)) (q (w 0x132e30784ca8ad7 0x20924fcc545036d 0x8aa134c2690852 0x2096285887f03e6) (w 0xae014802b0895 0x212a4fdc1570e71 0x21ec13b484b8516 0x23be47783de90f7)))) (q (q (q (w 0x1fae3f582550fdd 0x1f323f7c45d0889 0x206a4fec51f0166 0xa244fb407b80f6) (w 0x27fe251851893ef 0x21d63dd825510e9 0x2806436841512f1 0x105a501c4ef0a15)) (q (w 0xaa41494a0590c2 0x281e23384ba8527 0x8e4242849d0d71 0x142c43f842703d6) (w 0x135c11685169413 0x278c2844a0b89ca 0x28c5048a0b084e 0x278e27284d709aa))) (q (q (w 0x1ae424e82490a29 0x142c43f842703d6 0x109c4e989e2884f 0x135c26a80a312c2) (w 0xbc4244442789ca 0x1c432249e3890a 0x1943264a0980d2 0xc02326ca090d1e)) (q (w 0xc7c2584a0b84fe 0x15ce2b981bc941b 0x1f6a507c0710f05 0x27ec36b47db82ae) (w 0x284605f839293f7 0x180248cc5291231 0x1aa2509c00b000e 0x2856006800b000e))))) (q (q (q (q (w 0x34003800b0bb5 0x28664908290942f 0x223250dc4210895 0xfac33a4a1d883e) (w 0x125425e4a1f8dda 0x4ae07f812a9443 0x1b6a511c4e50a29 0xaec1a94a258836)) (q (w 0xd1413b42c18582 0xacc4664345867e 0xd2a466c5090a16 0x9fc0b74a2784ea) (w 0x28a64e9841682df 0x2052515c44f0959 0x11ac2228443054e 0x6fc0e08a16945b))) (q (q (w 0x78c04781fc945f 0xa8c00a803483fb 0xc7404184130602 0x1254482883e802b) (w 0x241622e84bc8547 0x1a2a518c4a10a31 0x28ce25085190492 0xf741ef805901ed)) (q (w 0x13c41238514946b 0x26662348998946f 0x8a451cc24b0249 0xd2427785110a2e) (w 0x28f63ea84169477 0x197c51fc21311b9 0x102c3f5849f128e 0x1f5a520c6890a5a)))) (q (q (q (w 0x8fc12f840b0fd6 0x94c2968a410a32 0x14645178a388faf 0xefc19e849f0986) (w 0x11a43eb869510c2 0x1e241d186908987 0x1a5429684c10622 0x5f432f8a3d0fd6)) (q (w 0x21fc28784ef0452 0x254450b84690986 0x7cc28b44c38d16 0x125428a47d789e2) (w 0x13c43eb850a945f 0x290627885129473 0xf7a521c34704ed 0x178c21b4a4581da))) (q (q (w 0xacc15487768bc7 0xb2c24d890c948f 0x1224454868a9493 0x1f4c1b385db05ae) (w 0x292413b88a30842 0x228e210828f0512 0x1462454c05b0325 0x12044548a49834a)) (q (w 0x293635582769497 0x120452582330a31 0xa44002836a8467 0x293e13b82cf1497) (w 0xa342eb83690bb5 0x13743e98a4f04e2 0x1084240805b0466 0xb642ed42339146)))))) (q (q (q (q (q (w 0x6ea16cc92b06d2 0x22450483030f6e 0x1ede15c8835009e 0x1edc16d898d0bb5) (w 0x7c424e8a1702ee 0x54416c84d509ba 0xa3415689210f92 0x1a3c13c8273054e)) (q (w 0x8cc4f184851146 0x278c52682d98842 0xa423dbc4210466 0x1edc16d892b8006) (w 0x108411989e305b2 0xc541e542339146 0x150431184ab0632 0xe9c1c885cb0b8a))) (q (q (w 0xd441c180db0cbe 0x11cc26a85230306 0x275424a84eb0d3a 0x9401788b306e2) (w 0x1a4445f8291089a 0x1a5c34686930802 0x1a3c13c8421098a 0x243424586a11146)) (q (w 0x1aac45940258466 0x942108233121a 0xc7c260869c804b 0x2243228a090602) (w 0xc560e9891085b3 0xb640bb8a171272 0x1340db85750b7a 0x6a43478279106a)))) (q (q (q (w 0x8cc2448185121a 0x1f2415682ab054e 0x9449081511146 0x27c1f1404d8842) (w 0x1b0a155c36909ba 0x26406d865f074e 0x76426e8351138a 0x5e40af868904d6)) (q (w 0x13b434e8a170a46 0x122448681a9092a 0xaac32384df0842 0x1a443e4804d0bb6) (w 0xaa414682ad1242 0x1a84119802504e6 0x1fd2012c8a30842 0x22ec50b849d0f46))) (q (q (w 0x139421384d703a6 0x96012804d8842 0x63c0b28315142d 0x1084225817b0006) (w 0x64a04cc0250eee 0x63e27684d703aa 0x112c0bd81a9142e 0x26401287770842)) (q (w 0x10840a6818e83ab 0x75428c40998132 0x5ec04c8a17034a 0x943bb84210896) (w 0x160c2a084ac8133 0x36c32f82170402 0x112c0a88165005a 0x7ac0f786890a46))))) (q (q (q (q (w 0x13b426b81c903a6 0x11cc4d18a17056a 0x125424e86a10d3a 0x112c0bd844d009a) (w 0x121424580250eee 0xc2a012c4210132 0x143c350404d85a6 0x63e2968a3e8133)) (q (w 0x74e20d878f06b5 0x75637c83a70cc5 0x19a20f7c2b108e5 0x1d0210bc3a1074e) (w 0x85e10b86710746 0x8ce38e83b10ccd 0xa3613982750699 0x85e10b82330e51))) (q (q (w 0x1a2a012c0250d3d 0x1b42119c25304ae 0x1b42155c6df0636 0x1ac29d42ad80e2) (w 0x13cc13b42b58b4a 0xc6617a851705b3 0x1ae202fc04f00bd 0xccc50343e3801a)) (q (w 0x12ae2038a1088e7 0x234a2e2c3ff1365 0x100449645cb8812 0x1aae203893e8803) (w 0x229a35cc2af1249 0xff42e946c3880e 0x9a609a826887fb 0x28aa2e9c5291159)))) (q (q (q (w 0x994163478f8a46 0xb1e291877a84cb 0x1e02363c2710d8d 0x4bc0aa477b8806) (w 0x1e06203880c82ab 0x24623d1c52711bd 0x149c44c47b787f6 0x12e1fb804a901b)) (q (w 0x32a00ac3fb0029 0x26d2064c0c9000a 0xfec2e940cb87fe 0x174e29588d487f7) (w 0x1dca41ac40511e5 0x67c3c547738a56 0x226620d84388f17 0x10ea451c2d307c1))) (q (q (w 0x22a4241443b84fe 0x246c22c48a7890a 0x22b612885169153 0x1c005800d0c59) (w 0x22ce50c844a8c5b 0x182469c2bf08fd 0xd64263406185ee 0x2c006813c85ef)) (q (w 0x3409b48d5800e 0x16362ae858c91bf 0x25c2479c2c91409 0x113c27e4919882a) (w 0x249607683e09237 0x145c28c89af09e9 0xac4157850e89eb 0xf9615c83e4925b))))))) (q (q (q (q (q (q (w 0x24fe110822311a9 0x18ba3eec1570fb9 0x2636006800b000e 0x268e00680070271) (w 0x3400580070d5d 0x1c440ab86d08d5f 0x26ce22e8938935f 0x14524dac4e50a11)) (q (w 0x2b433345058a0a 0x1c35b4a05817e 0x1e2235bc00b001a 0x38c33a4a098a4a) (w 0x1a2c05786e89423 0x2bc3694a178cc6 0x179a502ca050cc2 0x179e005800d000e))) (q (q (w 0x1482509c00d1425 0x55c3a949f993f2 0xcec2604a198dc6 0x225e20488969457) (w 0xc0a51fc2a7082d 0x812526c27f00e2 0x1144fa4a4f817e 0x208a528c1bb036e)) (q (w 0x13f43cf843909be 0x1e7e312853f0c4e 0x502411c185036d 0x7a6217816d03d2) (w 0x1c32529c4f11015 0x1c43d44a5580e2 0x2966038810894af 0xbfc13f82bf0e99)))) (q (q (q (w 0x149c3ad474d8602 0x85446e4a5b8a56 0x89c11486ae94bb 0x2986032869094bf) (w 0x62a531c1230ccd 0x29960db81bb008a 0x299e12482470b11 0x206a534c3691091)) (q (w 0x18c4c54a6b80ea 0x29b62fc847a9317 0x166a537c2d310cd 0xb4c2cd4a718622) (w 0x1cc16a830a94e7 0x29d608f871c80e7 0x121a53bc45d0a11 0x1eea53cc4970596))) (q (q (w 0xdaa53dc7c905a6 0x1b1a53ec4dd0fa6 0x2ec2974a7f8656 0x2a0e2308a209503) (w 0x138a542c4e50a2d 0x7b4421437786ee 0x10f414d845a89c7 0x40c103445b8872)) (q (w 0x2d45404843837a 0x2a1e277882e9503 0xdde26483770999 0x14f42b1861f083a) (w 0x1084213441d8a6e 0x9cc13a88fa8c3f 0x1bc03585389513 0x2a3605181da9517))))) (q (q (q (q (w 0x1162547c4eb0a2d 0x67c25784ad053e 0x2a4e24a84be9523 0xf8254aca050d21) (w 0x121a54bc48900ae 0x290a54cc1a3035e 0x6fc2c44a438682 0x245c4bf4a9b8382)) (q (w 0x30e06187ae953b 0x130254fc1a51461 0xc22550c45f068e 0xd044bf4aa38572) (w 0x2a9e2358276954b 0x11f24b1c1d712c5 0x250c47d447d9316 0x2aa603481b89317))) (q (q (w 0x742555c2150ce5 0x118451541d18d7e 0x274423486de8d7f 0x98c1338396955b) (w 0x4cc04981d0955f 0x2ac6108826083a3 0x109a122c58d0489 0x6ac48244d389a6)) (q (w 0xe843ad458d8362 0x2ace208840f064e 0x273a1d9c59f0765 0x704260459f80de) (w 0x1a2255ac33b08d2 0x272c33042ad855a 0x2cc32f49cb9056 0x2c4d14ab7940a)))) (q (q (q (w 0x13c4113850a9347 0x2aee27286469573 0x24e255ec9770905 0x1bc15a4abf82ee) (w 0x27ac1af837305c6 0xa742ad83d507ae 0x1fb429087870baa 0xa7607183eb0c6e)) (q (w 0xe4a15ac2430a79 0x1e1c30585cd079e 0x85432443738efe 0x85447443cf8cba) (w 0x16c24089149583 0x2b0e0e08a82922b 0x2b1633f80e30e65 0x1692563c52f0bf9))) (q (q (w 0x1a82564c3f107de 0x1c72560c6891582 0x10ac27d4acb8a5a 0x117428744fb885e) (w 0x1c6c05f86d4959b 0x14bc0b88536959f 0x1f2e3e58a4e82e3 0x982143c299050d)) (q (w 0xf5a3e5c52d0f96 0x18dc3f685d505c6 0x149c52e42e387d2 0x1afe0e086be94bb) (w 0x11ae0e0846b1455 0x142a515c52b0fb1 0x10ea113c22709d2 0x2aac341443b82ae)))))) (q (q (q (q (q (w 0x1b4410a87189557 0x274410a862c95a3 0x8a4232850895a7 0x93c1268a1495ab) (w 0x1c006862095af 0x126c55e4ad98016 0x11542704abd84ee 0x3a416183d895b7)) (q (w 0x6040d189a28587 0x2b7e0ab889895bb 0x1bc437a891b0df1 0xfac3dc89ea9237) (w 0x1b9c038868a8f73 0xe8c057837295c3 0x198c1d886f886e7 0x2b8e169826a8763))) (q (q (w 0x191a572c3e30fe5 0x11b41e24ae793a6 0x11b64da87e913a6 0xba4312837d0795) (w 0x18e422782c70646 0x1dea574ca090f0e 0x12544534aeb80ca 0x424032864a95db)) (q (w 0x6460c8848895df 0x237e005800711bd 0x2332578cae10211 0x287c37548cd89ca) (w 0x2bce0318792943f 0x2bd633a80e30dd5 0x122257bc03102d1 0xe8c3744af98272)))) (q (q (q (w 0x1a438c43a38cc6 0x6cc0304afb8cba 0x6ce09781e880c3 0x2b5a0f4c1f9156d) (w 0x10145054ab78496 0x28362958a0c9417 0x2932161c4030585 0x102452b4403880a)) (q (w 0x295e2958260949b 0x1d32454c42b1151 0x4fc54843ff87fe 0x10262048a0e827f) (w 0x1ee21fcc3f91565 0x13ec1e5474d87ee 0xa761fb829c8797 0x22c21fbc4eb11ad))) (q (q (w 0x149c41b47b98a56 0x93e1278a309163 0x289a507c31d05fd 0x32c37e4a2784e6) (w 0x268a548c2630e0a 0x7dc16c4ab38352 0x68c0ca42d98a2e 0x12c42da8a0a8347)) (q (w 0x19a457586528b6b 0x19741d3864095af 0x7560ea86e88c83 0x1bb2557caaf0df9) (w 0x15e2575c6e90742 0xe8435b45798002 0x1cf257ec5890c5a 0x2bfe3ad87250742))))) (q (q (q (q (w 0xf82580caeb0df1 0x1e3a581c2d501de 0x180c26f823f12ca 0xb1e2a382c70fb2) (w 0x19f4397829d0ea1 0x1aec38087430d32 0x864216878a853b 0xc843af87610436)) (q (w 0x1e6c3138a570f1e 0x18e451585910c06 0xea41d6844f0a8e 0xe8437442c7858e) (w 0x94c16386f08753 0xb1c12986f4858f 0x19f611f8934858f 0xb1c380c2530df1))) (q (q (w 0x4cc09a84cc858f 0x2dc13e85a50a76 0xd642e280cb017a 0x14e02d8052826b) (w 0x4d620081350d1d 0x32c13c88b50de2 0xc4412b81f70dee 0x2a4427d83e707d2)) (q (w 0x1ba41d087871412 0x18943bf85cd007e 0xb1c12986390c22 0x1d7e4ab8aec8ea3) (w 0x1d7c14e47618d02 0x95c4c38761026a 0xfa41888a9109f6 0x189430883e707d6)))) (q (q (q (w 0x18e43c38a090b9a 0xe84212803f0efe 0xb1c12987510dd2 0xd4c14186f0826b) (w 0xe541c982970d4e 0x2b6c35942838dd2 0x2f405b852f0c32 0x13ec37286a70466)) (q (w 0xf9c31c8625053b 0x1bc41d0878707d2 0x13ec1f482838506 0x173431287871412) (w 0x1ba43bf86390742 0x9da30cc4c5007e 0x186409a47518d7a 0x224c3d2413584a6))) (q (q (w 0x28243128311107e 0x186616383a90c72 0x13344aa8297039d 0x1dfc2e683590196) (w 0xfa437486390c22 0x7e4207841307ce 0x1b9437785470bba 0x1bc4379841b0116)) (q (w 0x102c35486f71602 0xa720e7c253026a 0x1ba411983930586 0x1bcc0eb84dd06a2) (w 0x131405386f10d52 0x177420783e707d2 0x188c3bf85cd0b46 0x94c09a81cf0a8e))))))))) (q (q (q (q (q (q (q (q (w 0x20ea09ac2530752 0xa7657681cf953e 0x1d7e09e81391075 0x4d609a82530c31) (w 0x186613a832d0ea1 0x4d612981350dd5 0x1d862a385911265 0x145a3c5c81502d1)) (q (w 0x82c20f881591e2 0x2a43b0820d0f16 0x1dfc2e686e90726 0xc441ef835104a6) (w 0x94c37483a10f12 0xc1a449c2c7026a 0x18c440a48f1905e 0x224c354805907ba))) (q (q (w 0x82a40ac253026a 0x1d84499c20d0f16 0x1e24188809b013e 0x20561638893102a) (w 0x24d602c80510a61 0x20524b2c1f304a1 0xa0a40ac2530752 0xb8c26286a9007e)) (q (w 0x1bac3c485c901ba 0xe8431c862509f6 0x28426e42838dd2 0x29c1418a91813e) (w 0xa0e12988151126 0x82c20f8a1d1159 0xe4c0548761041a 0x16407583dd06a2)))) (q (q (q (w 0x1724188878b0d52 0xc541d086390f12 0xa0c12986e9014e 0x2a441638893102a) (w 0xa0e4498815014e 0x1e243c683111265 0x15c24a8486862b 0xb1c449875f00b2)) (q (w 0x137c18a40578506 0x28407984d90752 0xb1c02b809f0136 0x15e09a88151126) (w 0x21b2039c33b00e5 0x2234456409b86c6 0x1c8a050c4e5013f 0x218209ac69b080e))) (q (q (w 0x23cc1f042838592 0x1f0447d43158fd6 0x21b44d88276883f 0xcac1fb886c8ebf) (w 0x1ba420382328f17 0x3b407f478d84a6 0x121c54c819281db 0x105c3f540ff897e)) (q (w 0x1ebc20385da902b 0x1c8420386988bb7 0x1c94203869c8f5f 0x6c442085169127) (w 0x1292420c909029a 0x25d4484884112de 0x210613a892e894b 0x217a168c0ef05a1))))) (q (q (q (q (w 0x1e9c52b485f85aa 0x9bc0c381408f4f 0x1a2a37dc6fb0e26 0x13f2456c6e9080e) (w 0x18142cc8625107a 0x1b4a27ec51f0c1a 0x101e3c68689080e 0x145c03a83850ebd)) (q (w 0x22b45228231024a 0x1f243f589750c76 0x2124456460587be 0x1f2442f86050bb6) (w 0x1d7e043876a8c0b 0x141548819061a 0x18141bf836d0792 0x25d431d8861094a))) (q (q (w 0x1fac20b87eb0f92 0xf741828790894b 0x129419b84230662 0x13f2302c7c90fd6) (w 0x1ebc227863f042a 0xc4446b83810c0a 0x21b444984070656 0x1fac25283371022)) (q (w 0x8c445644fd8f92 0x25f4302c3e10a2e 0x129443684fd14f6 0x181227ec7eb0f92) (w 0x13f447d84ef14f6 0xcdc198832b10da 0x1eec3f587c9094a 0x13f610a8406894b)))) (q (q (q (w 0xa42ed8a6904b1 0xf2415489f70f26 0x12943e4885f0f1a 0x161c0f482028c0b) (w 0x72411d85fb0dd2 0xe1420c84d908f2 0xb2431d860513a6 0x1fac1ef83dd0572)) (q (w 0x13f420387c9094a 0x166c2ed42039022 0x176e3e4885f10ce 0x1e8c1b1848b0405) (w 0x105c1cc84a50c0a 0x80e40887eb09fa 0xaa43c980631039 0x1ebc05389d304ee))) (q (q (w 0x176c164863b0406 0x4d420387c9094a 0x20443f584fd082e 0x18c31587ae826b) (w 0x13f420387930c0a 0x9dc154863b1126 0xe642ed82c907ee 0x129409a87c91022)) (q (w 0x2a5209ac7eb082e 0xcdc3c541e983d2 0x12943f587c9026a 0x105c14185da826b) (w 0x80e3f581350f92 0x13640f580d70455 0x139c285887f0716 0x80c43689c106c6)))))) (q (q (q (q (q (w 0x1e343f581350f92 0x26c2ed40d7894a 0x35c3e48a7b0f0a 0x26e3dd84a50fd6) (w 0x35e13a8363111d 0xb7a09ac2550dd1 0x236443a41eb8006 0x26c08c83c906fe)) (q (w 0x4f2101c8150fd6 0x247a03dc0a700f6 0x11244d7438b81de 0x1b4433289fd02a2) (w 0xaa412a86e9080a 0x1fac08c88150566 0x101e101809b0f1a 0x1e4a252c1110099))) (q (q (w 0x9cc20b82a90222 0x1fac04d84070406 0x1b4c20286d08407 0x101433344078f1a) (w 0x211426b44fd8cca 0x26d22edc50b10fe 0x15040f984ad089a 0x97407885950142)) (q (w 0x8fc109887307c2 0x2184245849f05e2 0x2a143e1840709fa 0x45428f8417118e) (w 0x80c3f5809b0232 0x2840f687f2880f 0xc5443380f100f6 0x21d42528b030506)))) (q (q (q (w 0x80c2038417150a 0x2863f5809b022a 0x1b443248a0d0dbd 0x1ba420286e6862b) (w 0x24a2202c09b04aa 0x105c1da84050506 0x21d405087eb0406 0x13944128a848143)) (q (w 0x101e16f830e8407 0x1be428f88690cc5 0x216437485930c4a 0xf7c08c80f11396) (w 0x235c43684df0702 0x1fac202832b066e 0x21d4050809b0f1a 0xcdc19888fa81e3))) (q (q (w 0x1fac07880a10656 0xa3c41940a1880a 0x129624a85d681e3 0x101443a82d310c9) (w 0x2b0404dc09b0142 0x101604d877e8143 0x26c3c344fd8f62 0x165627488c28a3f)) (q (w 0x15ce04d81570ae5 0x1fb2302c46912b1 0x149c38c462b8136 0x1dae29387368c7f) (w 0x4122a3c09b0a8d 0x242a2e8c09b0ba2 0xc6c34e477f892a 0x26c20747878d1e))))) (q (q (q (q (w 0x1e2e04d87d8881f 0x28aa3c6c09b11d1 0x55c32447918136 0x70450a47af8caa) (w 0x2b452c47bb837e 0x26c36f869d0cda 0x1e7e10a879e8f87 0x1b7a3e4c09b11b9)) (q (w 0x1f323ecc74f02ae 0x26c31c40ad815a 0x1f3604d8a5c8c73 0x1fae04d8a5d0e81) (w 0x2b923f6c4950a31 0x11a425d481191aa 0x41604d8104902b 0xe42084c09b0211))) (q (q (w 0x26c20943918136 0x41e04d81068827 0xf5a3cbc09b0f2d 0x26c1ea43d78136) (w 0xf4e04d83d287ab 0xe52208c09b0821 0x26c1cb43958136 0xe4e04d8392872f)) (q (w 0x1e6a1ecc09b07b1 0x26c17f479b8136 0xc0604d830085ff 0xc0a17ec09b05f9) (w 0x26c3c143038136 0x1ea604d87a88f07 0x14823b8c09b0ee1 0x26c31b45218136)))) (q (q (q (w 0xd6e04d835a8c6f 0x260a305c09b0c15 0x26c3c4481d8136 0x74e04d81d28f13) (w 0x63a41ec09b12a9 0x26c504418f8136 0x216604d89f8908b 0xb8a3edc09b0fb5)) (q (w 0x26c1b942e38136 0x219604d8ae886e7 0x2bba434c09b141d 0x26c57848738136) (w 0x224e04d8aae90eb 0x15a2f0c09b0bc1 0x26c16340578136 0x13fe04d84fe858f))) (q (q (w 0x1f42319c09b0c65 0x26c52c47d18136 0x26e04d8760915b 0x1ea23b0c9bf10c1) (w 0x2bc3e848d982ae 0x23763b084168fa3 0x26f2343c4ef0d0d 0x237646e87d5076a)) (q (w 0x1a22474c5cd0729 0x25c20f4ca0503d2 0x492141c3370506 0x1f7c1ca48f384aa) (w 0x25aa3efc0b302ae 0xc0a3d6c4e50f5a 0x12fa2f1c27f0bc6 0xe5a48fc4991532))))))) (q (q (q (q (q (q (w 0x12cc2eb492f8f9e 0x28440824933867a 0x1b4c46c872092ab 0x298432748d98d22) (w 0x260e033810892df 0x1692456c55b1159 0x8aa1d5c3ab075e 0xcf43f841f583ea)) (q (w 0x206c16a86008457 0x47434043af8616 0x104417684ae8fe3 0x26f619085dd0c06) (w 0x27de18983e90821 0xc024fcc3270105 0x2406348019002 0x177420949fd8006))) (q (q (w 0x4c0b84a098aa2 0x41c0468041033a 0x19408480810106 0x5b44fa404183ce) (w 0x6e40468049003a 0x151408481070376 0x284a00ec1e70ab6 0x12844f440498942)) (q (w 0x5b627788c28107 0x5c646881af1129 0x22a20cec1bf1425 0x7412f48a982e6) (w 0xc0200ec59904c2 0x18d618d84130c6a 0x26a4f4c23f0f15 0x94c37b409b8a4e)))) (q (q (q (w 0x5e44db827693eb 0x26de23284451286 0x261624a898511a1 0x21f615782a910f9) (w 0xc3a506c52906e5 0x1f8420049dd93ba 0xcdc0b847e19416 0x22b645685ce941f)) (q (w 0x1d421a3c3471549 0x9d419e894908c2 0x2a9c4af494984e2 0x28462e680ca92bf) (w 0x1a8250ec35907b1 0x106c3ab4a2b8986 0xafc3038754948b 0x124a52cc3d90572))) (q (q (w 0x156c0834493958e 0x240c1cb4a5d8b7e 0x16142dd85cd05fa 0x20044c142fd8b06) (w 0x13c030458380ce 0x492027c30b0112 0x1ada030c22504ae 0x215c40545858a5a)) (q (w 0x141c52985848d6f 0x11cc23388018942 0x14b4295873c94c3 0x145a548c1e514f7) (w 0x9242c24a95904a 0x1be251bca370a2a 0x149c3ae4a998a4e 0x1ade35b8a5a953f))))) (q (q (q (q (w 0x1ce251bc469146d 0x14ac3ac4aa58a5a 0x2abe20b8a7a954f 0x20bc13b88d11195) (w 0x14b439d48cb88e6 0xccc196897e9583 0x9dc27788a50d6e 0xcce35b8333065a)) (q (w 0x130424f846711d9 0x23b654984bf112a 0x2b1e04181f30b09 0x141647684b50a09) (w 0x2b1c28288010975 0x215c35b83331332 0x2006296873e8a0b 0x143a56dc52d0dad))) (q (q (w 0x20c2c244b5896a 0x105c572c5190c12 0x141425a84bb08d2 0xcce35b833311da) (w 0x2aba25ac52b15b1 0x18428545058666 0xcac13b86b709de 0xccc53d85050662)) (q (w 0x13bc08c8a9480c3 0xcc419582770d6e 0x2a561998a7b0a0a 0x21fc55c849d15b1) (w 0x49427788d70a26 0x9dc35b8061152a 0x29ec28283310656 0x216a030c3330a56)))) (q (q (q (w 0x29ec08f84ef104a 0x12d44ab88fa904b 0x21fc28588250442 0x9dc35b84ef00c2) (w 0x29ec28283310656 0x222c1fb40618666 0xcae1a88359154e 0x181c28b81f30969)) (q (w 0x161442b84b48667 0x21fc285888d03e6 0x143a282c4ef0a2e 0x119c53088259332) (w 0x1eb449482c904ee 0x2a442828857105e 0x18635b80610a0a 0x141652d83bb14f5))) (q (q (w 0x9cc3c981110249 0x1ade03083bd0552 0x3b2530c5270ead 0x140528a990496) (w 0x2960e1807d0296 0x292076c5270c59 0xeec1de86b7022a 0xaa413987931032)) (q (w 0x12ec250805f05aa 0x18428282af0566 0xf040888128814b 0xaa413987931016) (w 0x2b1a052c061014a 0x1ae2094c80b1332 0xaa428288f1014a 0x1ef2052c06104e6)))))) (q (q (q (q (q (w 0xdfc1ef85170462 0x9dc03083b5070a 0x1eca118c0a50592 0x42c09243bd820e) (w 0xcdc31d830d01fa 0xe1428b82311016 0xb2413b837f07be 0x492085c0a500c2)) (q (w 0x202c31d80fd021a 0x1ef2118c3850a2e 0x1f443da46b7905a 0x251c56586b70f66) (w 0x42c13c8231076a 0x9dc1bf83df01ba 0xb2405280610732 0x296c4308a7a8217))) (q (q (w 0x42e03082c90216 0x1ec12884e309ad 0x128c09288f505a2 0x1394542896101fa) (w 0x21b44948277118e 0xefc1da83e110ce 0x2940308a5b14f6 0x25b41b6407b8216)) (q (w 0x1841ee886706fe 0x3f603d810b014a 0x5140a1814701d9 0x22ac42f88670463) (w 0x1ec07e880b066e 0x149c338407b8216 0x92c374878101fb 0x18ec1c281250a2e)))) (q (q (q (w 0x1e447287f904ee 0x29403180610732 0x1a8203cc80b066e 0xedc33887810222) (w 0x42e29380630732 0xbe408f805d097d 0x17613b83c9093e 0x174293810b0e51)) (q (w 0x9e4457806100f2 0xcdc052830b10e2 0x8ac13b405d9016 0x1e619b83b5115e) (w 0x9dc1c2881f14ed 0x23b44688171093e 0x29402e807b115e 0x8b43de410b80c2))) (q (q (w 0x1ef2168ca8509b2 0x163428e42f992a2 0x26dc17c85850942 0xcb44cb82d10846) (w 0x184417837f070a 0x1ade00f89c28947 0x9543d9852d15ad 0xe644008acb0f7a)) (q (w 0xcb44a3807b0f7e 0x18405280790216 0x128c05384d500ba 0x20bc4cb838506fe) (w 0x17403c810b065a 0x29ea02ec0a500c2 0x44434e40798f8e 0xc2c13c80630f02))))) (q (q (q (q (w 0x14ac392866d060e 0x29ec1da83bf00f2 0x1841cc805d14b6 0x7c249405d814a) (w 0xbb40c381890156 0x11fc2e280cb07a6 0x17e42e685a308f2 0x7e1ac86130c2a)) (q (w 0x9dc52d83b514f5 0x29403082cb132e 0x26fc16f407980ba 0x1864475410b80aa) (w 0x202c52d833700f2 0x44602e807b014a 0x124e088876100c1 0x1c0c360801f0f29))) (q (q (w 0x2a9c20d83590eaa 0x1ccc3a7866d0eaa 0xbc446384930e4a 0x1ec1cc807910c2) (w 0xefc295805d0572 0xed43e3811100c2 0x7e08880a500c2 0x32c2d780ab0d6d)) (q (w 0xd642e486110b8a 0x124c2fb81ac8927 0xfc26a88010836 0xdfc1dc82df0cd2) (w 0x1d8c1968371070a 0x44429382b90732 0x1ec3df8acb14f6 0x17435a86ff154a)))) (q (q (q (w 0x1e439d80a700c2 0x1e4085801f0a5a 0x184088801f14f6 0x7e02e807b014a) (w 0xe1c53b81290255 0x9dc4a38059070a 0x5c424f805f05be 0x29ec251898511a2)) (q (w 0x1ec05280611016 0x1a0a01fc01f00ba 0x92c47940598a4e 0x2a6403cc51700bf) (w 0x1841c283b5076e 0x239452d407b807e 0x296c1e483370c76 0xfc00f80a500c2))) (q (q (w 0x14ac37a407b80f6 0x42e295867e814b 0x1a72088c52b0e65 0x17c05241298a56) (w 0x218411582f10a32 0x7c01f807b077e 0x19b200fc06100ba 0x1f04088403f8a56)) (q (w 0x1c9202ec0dd01c6 0x1dec553405f8a56 0xbc40318111118e 0x9e418387930592) (w 0xfc02e805f0fa2 0x2184115810b0252 0x46c20b8399076a 0x18600f81230242)))))))) (q (q (q (q (q (q (q (w 0x1ee13882750791 0x1e4a095c8511329 0x2a8415481ad810e 0x91c54c422b84ee) (w 0x3b411583850a2e 0x1afc03d812b0942 0x48c20b806114b6 0x7040274061803e)) (q (w 0x8c40768075006e 0xb7c54c8849048e 0x1544cb85170942 0x9d41c2837f1072) (w 0x246400f812104e6 0xde030841714b6 0xf2415481ad1031 0x48c20b8a5b006e))) (q (q (w 0xd645534037803e 0x29fc1788111118e 0x15542e483931232 0x484085805d110a) (w 0x2bc1dd83b504ee 0x46c0948123007e 0x1d841cc805f003e 0xde20b8061006e)) (q (w 0x1284027c2f90b09 0x7c53d8ab515ca 0x29ea01bc0371016 0xdc00f833b0672) (w 0xa4c0f58970803f 0x14b43864037916a 0x13945734055803e 0x26fc4cb405d9002)))) (q (q (q (w 0x12ec2818a3680c3 0x17203dca7b1016 0x202c1cc87bf106a 0xe5202ecacb00aa) (w 0x9543d981e9115a 0x4ae565805504a6 0x4aa0d6c4e51261 0x127c4a38acb04fe)) (q (w 0xe6455287bd00f6 0x1ee02a8a7b1016 0x26d40be8ac70a2d 0x1e944a2842309ca) (w 0x7c03d845d112a 0x194a03dca7b1016 0x4ae02a80690a5a 0x16fa0f5c2530f79))) (q (q (w 0x111417f8aa50fba 0x121c5608423057e 0x5dc1f0822f0f7e 0x14640d585851246) (w 0x2904463831100aa 0x202c53d84b9096e 0x7c03d82af13de 0x7ae3de81eb15b6)) (q (w 0x7ac0e081bf0b09 0x29ec40584b71482 0xd1c40541bf80f6 0x252c55241eb94f6) (w 0x11e420c805d0457 0xafc17f85b70bea 0xc4402a801f0f7e 0x122c1a089971582))))) (q (q (q (q (w 0x1ec53d880b03d6 0xd041bf8997111e 0x1ec53d801f1486 0xef447a87bc80bb) (w 0x106c26386170ab6 0x2b041a880dd09be 0x245c1ee83e10a26 0x20041a582f513de)) (q (w 0x29ec00f8a2712d6 0x1f8456541eb9016 0x2a9421281eb0f7e 0x25ac17a8801120a) (w 0x6fc02e8a270696 0x29ec4058399003e 0x1ec157831100aa 0x122c41a822a80bb))) (q (q (w 0x2b0456580550732 0xd044cb888f0f7e 0xe1426a8801003e 0x29ec03d8a4306fe) (w 0x1ec52188391016 0xb4421141bf94f6 0xe141bf8997037e 0x1740958a430682)) (q (w 0x17603d8a7b1016 0x1ee02e886114c1 0x17400f88610c7d 0x6fe46e8a9e8257) (w 0x17429388610ea5 0x8c620a805c8457 0x136428b822d1531 0xdfc02e83b5070a)))) (q (q (q (w 0x19c405986e2855f 0x70403c42d18a4e 0x3b411584610982 0x122c2508247106a) (w 0xe6454c89090a2e 0x4ac11883b7070a 0x1ff415781bf00f6 0xdfc4cb888f0ed6)) (q (w 0x1741da801f04ea 0x1ee29386e280f3 0x237403c84310ea1 0x4ae159805d0462) (w 0x3b2157c5270ea5 0x4ac15784610106 0x182402e88dd0462 0x3b611884bb0a32))) (q (q (w 0x1602095c27f0fbd 0x4ac115844902a2 0xacc00f863f0732 0x1ec03c82770552) (w 0x18ec3fe82d11396 0x1fe203cc05d11ba 0x18fc57d80710236 0x1e4338407b803e)) (q (w 0x17446e807b0c76 0x17446e870080f3 0x149c076849f00f2 0x1ee12a80a480f3) (w 0x1b7a076c52b0e9d 0x4a4295812b84ae 0xefc01f80af0166 0x1e402e8a5b00be)))))) (q (q (q (q (q (w 0x95412987c28457 0xe4c2e7855b077e 0x1e402e8a5b00be 0x8ac052852b0732) (w 0x8ae03c805f06b2 0x84c36f82530149 0x8fc1df803f04b6 0x1e402e8a5b150a)) (q (w 0x11e42fd85990a56 0x231c55d848b0832 0x296c1da822b154e 0xafc1e6805d00f2) (w 0x95403c80a48457 0xe4c3e781048463 0x259c1f0835101ba 0x110c07642b385e2))) (q (q (w 0x183c263841b05a3 0xe4c00285c710ee 0x2a9c00f835106da 0x137c23a88c70846) (w 0x2bc15985130a06 0x8c409483bf007e 0x8ac088839900be 0x17428283b504ee)) (q (w 0xb421a0c07914b6 0x3743e8827904fe 0x108c281834107be 0x2bc15988c70a26) (w 0x17c1cc82310252 0xed413b83bf007e 0x11d402e850514b6 0x8ae03c822b0222)))) (q (q (q (w 0x8c600f852b0e29 0x4aa159c0710ef5 0x173c2cc825b0426 0x2cc095425b8a56) (w 0xacc094825b0b8a 0x2a9c464823f0222 0x1d5424d88c70a32 0xfc02f83990a56)) (q (w 0x296c1da8277077e 0x8c4115805d0a0a 0xb0417f405d80f2 0x9ec2e485bb0726) (w 0x160c2aa85570502 0xf5203cc0670212 0x168407385d907ea 0x16ec17f82bb110e))) (q (q (w 0x296425a412b8baa 0x9ec07682c1134a 0xbfc02f827f0502 0x154c2ab85d50b76) (w 0x2b1403389eb1006 0x2ae409486590216 0x296c08c8123023e 0xc4429587470d82)) (q (w 0x44453d805d082e 0xe341ce812a8457 0x260c03c85530aae 0x494057806701f2) (w 0x1c0c360852d0252 0x17420b83110e8e 0x8ac01f811114f6 0x14ac32c827b0502))))) (q (q (q (q (w 0xccc3aa407980f6 0x17541ec82b9057e 0x2384285887f0aa6 0x42c56284ef0656) (w 0x48419f83450252 0x9fc07680790236 0x17420b852b14b6 0x8ac01f811114f6)) (q (w 0x2bc49788e080f3 0x42c27789790656 0x48419f83450252 0x17420b8a5b0236) (w 0x2bc2c1407b94f6 0x96e03483008257 0x233c0c181b111a9 0x2aec4638a850406))) (q (q (w 0xd6455387e90ffe 0x44402e8a5b06a2 0x3941f6859c8407 0xe7444383d907a6) (w 0xe4405580b1074a 0x17542e48203072e 0x42c12d85b70b72 0xa340958129022a)) (q (w 0x7c03c807b0cb2 0x14ac3a387030d82 0x29ec02e84170622 0x1e6115803f0222) (w 0x254428b82490969 0x1e4392407b94b6 0x253c05240798a56 0x139449482ef1262)))) (q (q (q (w 0x7c3eb84b5111a 0x17420b807914b6 0x254c1a640a594f6 0x2943f480ab925a) (w 0xd1403c8a5b003e 0x29653d805d082e 0x105c00f82290155 0x17443f84e514f6)) (q (w 0x55c10240ab94b6 0x2cc076827f05fa 0x8340bc86df0892 0xa9c158892d12b2) (w 0x17c49482ef04ee 0x21fc27280ab007e 0x14ac52d8345014a 0x29ec02e84170622))) (q (q (w 0x1ec4b2403f80f2 0x145c446850b10fe 0x7c01f889109de 0xfe53d8a5b00ba) (w 0x105a02fc2551531 0x141a03cca3d0d0e 0x6ac25e407b89de 0x9543de40a58a32)) (q (w 0xbbc40a8ae48157 0x202c00f8483094a 0x39625984168163 0x2ac02e8a3d007d) (w 0xfc05580e500f6 0x240451e407b80ba 0x24043ea84ba81cb 0x3b601f80ab00f6))))))) (q (q (q (q (q (q (w 0x1ec07687fb0a25 0x17c02e803f0156 0x1ee1a4841680bf 0xbfa055c5270cb9) (w 0xf7c15c80dd14ba 0x22fc15740ed87ba 0x374401827f0217 0xd2405587fd003e)) (q (w 0x12cc41f83630846 0xd0c07683810a26 0x1f5402f87f90622 0x42a088c03f1016) (w 0x17d430781c70836 0xf8415c82ff0b6e 0x108c53084b30222 0xd8c41f8513037e))) (q (q (w 0x1fe400f80ed0702 0x1f541a1831100be 0x162085c80b007e 0x27ac05780fd023e) (w 0x6fa02cc80b0212 0x17a426f841905ee 0x298424a883f094a 0x183c2dd82ff057e)) (q (w 0x1dac02c85530aae 0xc4419e87d50216 0x202c02f87f9003e 0x202c20b87fd007e) (w 0x1ec055405980ba 0x202c3fc805900ce 0x16602f803f00ba 0x1eca03dc03f11ba)))) (q (q (q (w 0x1ee02f807b00e2 0x1dfa055c4670981 0x2534498858513be 0x9c413984670f5a) (w 0x17402c8605003e 0x128405240fd807e 0x164302894d0b0a 0x7aa052c03f00ba)) (q (w 0x12cc5528425068e 0x3b44b680a508ba 0x1ec02c803f01fa 0x3b6188805f0f66) (w 0xf7446184e50c61 0x282c15c8aa510ce 0x1b0c2ab85bb05fe 0x17418880ed15b6))) (q (q (w 0x1ecc03d8059007e 0x127c0d640ed80be 0x5b422e88d10f4a 0x240c181410b9186) (w 0x155c2e485bb072e 0x44636180bf0aaa 0xf7c15c80dd112d 0x125454e412987ba)) (q (w 0x156c06e81068257 0x10dc15c85ed07c2 0x4ac560841b0bc6 0x4a44b68801084a) (w 0x2b6c07e80a5089a 0x42c552827f0222 0xfc02e801f01da 0x17c3d9807b00b2))))) (q (q (q (q (w 0xfc02e80791596 0x16ec1ff407980b2 0xc442778557107e 0x1b6c20b8a3d0d86) (w 0x1ec552872f0e42 0x130c02e860500f2 0x16401f805f0292 0x38c08f8672814b)) (q (w 0x41c56781e915b6 0x1e403d81090d86 0x524261805d0c0a 0x3b602c803f00be) (w 0x1e943df82bf1581 0x282c1818311082e 0x9fc07685570b76 0x11a403c807b00ba))) (q (q (w 0x105a076c059007e 0x2b2c3748a3d1476 0xfc234805f00ba 0x257421140fd80b2) (w 0x42e23487ff1172 0x42c07e80ed0149 0x29602e803f00b2 0x276a076c24f0b09)) (q (w 0x29401f80ed14a6 0x3f617c805881db 0xafc20d85e31595 0x200421280b11582) (w 0x3f42c284a1118e 0xfc226845d154a 0x1efc052807b00b2 0x14b433d40b180f2)))) (q (q (q (w 0xf641ac8aca81fb 0x2c43ff88010f7e 0x154c2ea805900ba 0x1e407680fd020e) (w 0x17e02f87b300f6 0xae415f86071581 0x13c03c87bf00be 0x16446e80a500b2)) (q (w 0x26ec288403f807e 0x15402e80e4809f 0xfc118801f0c7e 0x105c51e84ef114a) (w 0x8c402a801f0c7e 0x146200fc05d007e 0x42c35784a10b1a 0x9da01fc8c309e2))) (q (q (w 0x234446a849f1286 0x13c401f882f02e2 0xfe461816d0216 0x83402ac01f0f91) (w 0x1f2202ec50f00b3 0x9dc277850b041a 0x174233801f093e 0x2ab41298a1480bf)) (q (w 0x18e4313843902ae 0x284c20d844d003e 0x18bc46a83e30fe6 0x268c46a883b000e) (w 0x129c234800b001a 0x3602e84690bce 0x146202ec065020d 0x28e402f800d0106)))))) (q (q (q (q (q (w 0x17e239897e801b 0x1baa006c03f0019 0x229402f407992aa 0x17e0068a87065a) (w 0x175a03dc003080d 0x1b9a052c48305de 0x1aba058c05f04a6 0x39628c824912b6)) (q (w 0xd4427886e71226 0x1c5c00f84df107a 0xa5437d40ed80be 0x1abc13b82bd02d6) (w 0x128424f847908f6 0x1c2c1ab80e50916 0x17d4356870f01da 0x13c437384750c6e))) (q (q (w 0x13240e5883d09de 0x7c31c861109be 0x17c05886d10e2e 0x11344d7843881cb) (w 0x189c38880e50a0e 0x17c01f80b10c72 0x9240ed40e5803e 0x2ae452f80a312d2)) (q (w 0x13942ed84d509ae 0x3b602f80b10fd2 0x3b438b841b01c9 0x17c3888475014e) (w 0x27a428c403f807e 0x3b624a80e5803e 0xfe02f803f0e26 0x3f60358a810209)))) (q (q (q (w 0x42e45f82a70885 0x10da088c54106b5 0x150427c412984fa 0xe5a095c35b0f92) (w 0x150c083416d8b9a 0x18da0d6c071080a 0x7c3c541bf8996 0x7ae2dd835a838f)) (q (w 0x41a101c33b097d 0x14da114c69112de 0x1482115ca810422 0x11842604231803a) (w 0x141c0fa850e84b7 0x9ee2fc835a83eb 0x8aa13ec5eb06b5 0x182c3e482430482))) (q (q (w 0x251c3f4422b8f22 0x19e4071822a8483 0x2b4140c667023a 0x55c37e86b10e3e) (w 0x1ac4b785290da6 0x1f22146c1350d22 0xe0c4c042af8a52 0x251c3b3832f07ba)) (q (w 0x1dbc169804d1066 0x8ac06f880e809b 0x1c7c026872310b2 0x199c21886fd0d62) (w 0x8441078157015a 0x47433c82af0fc6 0x1b4c0ab80ad0cce 0x1ac4b7852900c6))))) (q (q (q (q (w 0x1a44038870900de 0x136146871b026a 0x199c115c2130f91 0xa3600f896f0232) (w 0x46c34880ad14c5 0x13438e801f051a 0x2a02026c6d302ae 0x1a4446c810701c2)) (q (w 0x45c36986fd0d62 0x47433c82430a6e 0x83c2ba86670a86 0x6ec3fb82130422) (w 0x1ac438f801f0f4e 0x13436981570862 0x5d41528034815b 0x153419389f90aee))) (q (q (w 0xd629481bb0aea 0x90c0a0820f0f4d 0x1c7c00f87f71562 0x6ec2b785910d62) (w 0x1bf435880e10a72 0x15d42a18229011a 0x236405d81570376 0x1b4c21880ad009a)) (q (w 0xc9c53a408d8d22 0x7c3d387f70082 0x23640f4808d0cf2 0x1bf4358871f0d22) (w 0x15d42a1854d0862 0x55c056864f0376 0x199a020c04d0da6 0x1692046c1190ba6)))) (q (q (q (w 0x3441bc80350a92 0x15dc2088013054a 0xc9c4de89f90f2e 0x1c7c046871d0a52) (w 0x15d43d8854d0dfa 0x193c0dd856f0b22 0xde40d0401382ae 0x10440408175054a)) (q (w 0x27e43cb8577095e 0x15342948327137a 0x15bc30185750f62 0x23438e40358376) (w 0x81410381e3006a 0x14fc2c880410026 0x193c0dd85710ade 0x1c7c0ab804d015a))) (q (q (w 0x4e36986fd0d62 0x27b201ac7cd0e51 0xcbc185830d0592 0x1f2410982808083) (w 0x1b4c37e86b10e3e 0x13600f81350d22 0x13bc47d89730a15 0x10401a827504e6)) (q (w 0x1ac384804d0e36 0x129c369806300e2 0x4d434880130e42 0x7a410987708027) (w 0xd634886d30cce 0x1ac438f80130461 0x7c09a86910dfa 0x4c4b782308027)))))))))) (w 0x1c7c09a8691003e 0x9c6fd0d62 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,1121528812863619150),(7,657604719695413264),(9,101167284494422),(10,479173073410974460017327469132291082690574),(14,130870942790162726709878798),(15,129),(18,1058472916629209118),(21,127008760782983),(26,6715326495142875676686),(27,70730646931633742852776140),(31,136905372663886),(36,8929309629489828135026),(37,1427404240209083502869363181046295735891935266),(39,9187577559522083479736),(41,114363102224523),(42,56),(43,74961887142613322904313953),(44,185),(46,157232243359761),(47,1121528812863610958),(48,1121528814138761424),(57,1085487920612253835),(60,10552519497145680912406),(61,70730204160229230425260167),(65,132505111339181),(75,116560246309013),(76,8560262128886417915934),(77,8120893496),(79,134152902312092),(80,9150404802562128052254),(82,8707921672962785812686),(83,15705358563),(85,1121528812326690992),(88,1121528812863414350),(97,6752197464743073595478),(100,100066162573463),(101,12618090910408166268998),(107,1094503367010066638),(114,236),(118,1974507),(120,8671010166567827783815),(126,963203791195346234260454588431),(127,72846488553444473883279498),(130,157232243359766),(131,157232243359758),(132,157232243326990),(133,1044962122311278798),(136,3022976),(148,13208337187768711700553),(149,576527280340934736),(150,80273610948643),(155,91819019944070),(156,94018043199622),(157,98416089710726),(158,124804368777350),(159,911232676960712175905661231149),(160,14905419600110310195234),(161,92918531571846),(162,95117554827398),(163,99515601338502),(167,194621209362531),(170,255045873673483131460744527882),(172,75264561540079722029277330),(173,10847144912192706764806),(178,1040455772025569414),(179,126456253825191),(180,126455112851590),(182,1932092074401251350),(183,59822521210098784730603259450071048264),(184,1121528813870252205),(197,1342130966025822218),(199,6510010393),(200,1058470170803527819),(201,102266125508746),(202,128654404575370),(206,73148904228073844054827122),(209,128654740119690),(214,70374046031898),(217,1819518574713471015),(223,576524531696025650),(226,16107577488),(227,60),(231,132506923581613),(232,34456821063449881121734662),(233,4722884455657577693222),(234,136351925338201),(237,837769598330101906),(238,1089971177462849682),(239,1089973376486105234),(242,123709555376335),(244,100066162573335),(245,2744448),(247,1117024664621293736),(250,9187523502580377649304),(251,136355684163789),(254,168229104672791),(257,1085497266461343889),(267,136354475475033),(275,1121529912375025817),(276,1288116364510937114),(277,8590385177),(281,1499166),(288,1121529911569744025),(290,30225396227354094496661532),(295,16174653597),(301,1085494517749383337),(306,262473514573395310948597170186),(308,29922832695026112912244742),(309,1058470170803519626),(311,14942313105852063088706),(317,2973824),(318,2941056),(321,75264524637605818181296335),(322,12027664488512367419398),(323,12027736552154121953286),(329,126458401448070),(334,132506923581626),(337,16175161525),(341,8855364996965891448886),(342,927841589400092687),(346,123616354679158742280585245),(353,12765628834200420605963),(354,12175256455500821782538),(355,9150666050926625685601),(364,9150675064174335721653),(369,576514084724908058),(377,74962367014719950362837190),(379,13651113095330339184727),(383,1504246261309063182),(384,1504246261309030414),(385,1504245711217672206),(394,111230030769542853118722102),(396,1067468024075223221),(407,116562259992721),(419,1121528814205804689),(425,2028466291749516060052333485178886),(429,3473536),(432,12470512451469814947858),(441,4722803382067117940761),(443,112443752355270242096021554),(453,129207314407563),(456,1540279456911474758),(457,1540279456911474710),(458,1540279456911376406),(459,1540278906820018198),(465,102264782725209),(468,102262702350425),(469,123314123386405014953541657),(471,599232802560817564702544609394),(472,1116994972370608217),(473,2434136769463561096469025445658648),(481,1117020815726682324),(483,136354476007576),(485,62476312249936261170533370821792563266),(487,1116992772810154000),(489,1558296054712647754),(491,1558296054712582170),(492,1558295504352788506),(497,98968060395688),(498,120410617364555),(505,247616118703174372530829410332),(507,1094506666551582924),(508,871584749912737490003192111121),(509,1585329197751697487),(510,28723388447),(512,103367400792108542938767439),(513,12322888959833657655327),(514,3506304),(516,70374046031894),(519,1585337444088905816),(520,1585337444088905808),(521,1585337444088873040),(526,503637843795665278203456558679590902759458),(527,75264487762128769931346074),(529,16242262243),(530,16242229475),(531,1121529913650462902),(541,13208337187767973437495),(555,7627077366491404415415201427030088),(556,13282196222757367775272),(557,891425031574052344718489354278),(565,1085481323140030609),(566,75264598406567162405003416),(568,9150670557827942711496),(574,109415461452963107158966287),(584,269902968788123804504984715298),(594,8892389113699881304268),(597,12617969311018801094687),(609,1121528809910419486),(616,1288077325875011610),(617,9187573052623585460403),(621,1094498968963555515),(624,931043344366741608341088960596),(625,1482931),(634,74962330121231250302075052),(637,1693423836756484184),(638,2891904),(639,576522881220673615),(646,9187577554574280941721),(655,70375254491224),(656,3539072),(663,14351864145614343323654),(664,1035941727305842822),(665,14499438098204019736582),(666,14647012050793696149510),(667,14315123789751604543522),(668,14942159955973048975366),(669,15089733908562725388294),(670,15089887040847405711394),(671,3449143),(672,3481969),(673,3514655),(674,3547439),(675,3383424),(676,3350793),(680,3383583),(684,1117015865104793657),(685,3547423),(686,14794739135668052885538),(687,614054529363309102598229131288),(688,166033168457770),(689,3187043),(690,3187015),(691,120410416038027),(693,11031603344631304355874),(697,576517380843585550),(700,163424407602926079720237907974),(702,16711647413),(703,3383607),(707,3547447),(708,98967590600790),(710,1121528813870096557),(711,80273610948675),(714,9187573055923462799541),(715,2892097),(716,3547457),(717,114363102478471),(719,122407096840658888262115343),(721,3514715),(722,15052993570294320398402),(723,3318087),(725,80273610948709),(727,112443752355270242096283730),(729,262466865186225991416331493382),(730,316946806048848149575692312590),(734,3514703),(738,12618090910408166268950),(740,3449175),(741,1288072926217846801),(742,3514711),(744,2066283055127776673814),(745,175929444196377),(746,3416411),(747,8707921672962785788108),(752,4722875446808653004880),(755,1035926881885814886),(756,16309387477),(757,3481959),(762,3416427),(764,3481963),(767,114363101986887),(768,1089951383434608754),(771,15772237997),(772,1933493),(773,70370824765462),(775,3416435),(776,3449203),(783,1121529913650503862),(784,1080944184179867760),(786,3449209),(787,3449191),(789,70375254491216),(790,1116991675178483832),(792,134706416476306),(793,576527280341049424),(794,38689795628726339617996814),(795,3408000),(796,3440768),(797,123709622419609),(798,4722762847470307696671),(800,9150269686874108518416),(803,1099011914909565140),(806,113260302041103),(830,175934545535104),(850,819735405792378934),(852,102264380407942),(853,12618090908207934595091),(855,927840490828922958),(857,14315123807345938333762),(860,1085487371528036553),(862,9150670554527931408584),(863,1085494517682217105),(867,1035948324778795213),(869,136905506963666),(934,38689205305889981880049678),(936,9150670554528199868616),(943,62871780463817276441878662),(944,1121528813467672784),(945,119311240405195),(946,113813010628689),(947,113813011112078),(948,2629919),(950,19261292604),(951,1058459725644046478),(952,576491540709556238),(953,544997684231733304),(954,576527280542384184),(955,1094503917638443206),(956,1585320401054597151),(958,2892063),(961,70370824732686),(962,129207314825423),(963,8855364983771751915550),(964,70375254458448),(965,1048636),(966,8590426168),(967,1657391190910009447),(968,925756),(971,1585329197751664657),(972,10551947485560401289245),(973,1855549574514221136),(974,1094477525801844870),(975,1042418960044743255793500348454),(976,103915862712458),(977,8892393607397393498168),(978,132506923630800),(980,20892801482766),(981,136905506832562),(983,1035927979517337616),(984,3514721),(987,1585329197751664719),(988,1657386792527863887),(989,1085469776858718353),(992,120410416455834),(994,3481903),(996,1048632),(997,3579060194257251123231),(998,991287),(1001,133605831123122),(1002,132506252378321),(1004,1080990366620844071),(1005,70375656841230),(1009,136351656362041),(1010,1117015865104736310),(1011,1544788004408262687),(1012,136905506881720),(1013,136354475016247),(1014,16175161532),(1015,1121528813870399654),(1016,1089955232194904092),(1017,136905506963634),(1018,1094504467595583658),(1023,136905507012824),(1026,1121524407836917846),(1027,136355549806721),(1028,132504909906065),(1030,21475827737),(1031,264949393987766173110248816646),(1032,1121529909959033000),(1033,8633787858466026315806),(1035,9150670557827942449320),(1036,132505715417264),(1037,1040445877024571527),(1038,846849518089030855946956030024),(1039,101716705247376),(1040,113812742193233),(1041,20268277798),(1042,9187564043775399035049),(1043,38689205292383034577305622),(1044,936862532081139847),(1045,136349642858551),(1047,132505379938511),(1048,1612345298024710199),(1049,1058466322848465038),(1051,175930451370039),(1053,132506923581610),(1054,576524531696156754),(1055,16376537323),(1056,133056813555917),(1057,767614100285683726121861111835),(1058,66526963761232),(1059,1540213),(1060,120410617634963),(1061,1085481323139809415),(1062,1540205),(1063,892989),(1065,1044962122311188519),(1066,1630433364417462346),(1067,132506252411087),(1068,8590278694),(1069,16711852220),(1070,1040445877025054862),(1071,120410483581067),(1072,136904298930380),(1073,119311240364231),(1074,2596448045215476163395107301294146),(1075,14698496147),(1076,12322861933837510909966),(1077,9187577558973267247304),(1078,123709286916303),(1079,28521611278),(1081,1288131757673275414),(1082,10552465453950286684182),(1084,129207314784443),(1085,1094495119666118810),(1086,1058466323519627465),(1087,136905573990569),(1088,576491542320398358),(1089,819734300642762767),(1092,127007620407462),(1093,1099011915513651410),(1094,1999021),(1095,1053962723422486732),(1096,8855450584058294812829),(1097,22951780374),(1098,1121528813870252208),(1100,13208386729564038815782),(1101,7674777888648898789520),(1102,129207784661197),(1103,129207784562893),(1104,1085494518957400233),(1105,129207314800794),(1107,1062978719843827884),(1108,297137347494716231541116469282),(1111,1035942277397692616),(1112,21475827767),(1113,1040455772562309254),(1115,13208413754460270772294),(1116,1121523315976634537),(1117,1121523315976364201),(1118,1121529913046130869),(1120,1040455772629557383),(1122,936862535235461255),(1123,16712098028),(1124,133056679338189),(1125,9187564045975697391823),(1126,9187573055373639614631),(1127,1121529911972389045),(1128,1121528814205984976),(1129,13355924648408021327914),(1130,124806650757288),(1131,134156526633164),(1133,9187573055923462873301),(1135,98967590600871),(1137,13758980284),(1139,14698102867),(1140,1932092624492609558),(1142,9187564036078280761520),(1143,120410818969754),(1146,120410080764063),(1147,114363101405199),(1148,2068998919981883390543564107759622),(1149,1121528264315732168),(1150,14698496027),(1151,14697455643),(1154,1121528814205984944),(1155,901329760518984575619112189995),(1156,136355684122841),(1157,132506990485680),(1158,1094504467595583690),(1159,1044962120432017577),(1160,133605830860978),(1162,130305953980587),(1163,1085496717980950733),(1165,931005871798895159291025457208),(1166,103916332474506),(1167,1085496716772851885),(1168,127008761258150),(1169,15839223963),(1170,120410080764061),(1171,133605830910133),(1172,133055605539018),(1173,113263121064075),(1174,136903225057464),(1175,1292580927314640918),(1176,8929278094398979686604),(1177,596758131924656327539518218446),(1178,1035941724151701638),(1179,136904768422005),(1180,1044962122311057576),(1181,1121530462130610327),(1182,136905572950073),(1183,1121521114201645228),(1184,1085496717980852429),(1185,1121523315976560841),(1187,136903761952921),(1188,9150670557277851328681),(1189,9187564043226314383566),(1190,136904768413877),(1191,15772115117),(1192,16711639221),(1195,15772000413),(1199,8892389113149722820777),(1201,1094498968963309715),(1205,1121529914053001416),(1206,9187573055922657452232),(1207,86871082975247),(1209,1058466323519676623),(1210,133055605498061),(1211,1058462474557808840),(1213,136905641001160),(1214,1103511116020621519),(1216,69521204522110359302250644),(1219,1058470171206344843),(1220,1117025214511448281),(1221,75264487762135368276238540),(1222,1053941280395296874),(1223,1121529913046376658),(1224,1094495119531794579),(1225,1058460275534569670),(1227,132506923507916),(1229,136354476007629),(1230,851282596369686674),(1231,1044962121035997319),(1232,1044962120431968425),(1234,1121523315305160857),(1235,6863017555619065610390),(1236,100067437764751),(1237,130306356682952),(1238,1121530463137489065),(1239,1035941176207327271),(1240,936862535436583047),(1241,9187564043226314096808),(1242,136905507012792),(1244,136905036890293),(1246,1855553422804918349),(1247,1121528812930728141),(1248,1121520016837714127),(1250,116009685147786),(1251,262473513392650549699564290058),(1252,57128644878783260614418486),(1253,136351656902713),(1254,1094503917571096746),(1255,122407096840658888262115334),(1256,819754099772031030),(1257,133605831155925),(1258,1094503917571219669),(1259,119861331779730),(1260,1058460825156141226),(1261,16376045725),(1262,8634058125027579117706),(1264,7637771781922016583734),(1265,129207784546474),(1266,601707171482019217629267410998),(1267,1121529913046163637),(1271,8265082710607321956496),(1272,936862535235281031),(1273,8966135548799832473746),(1274,16241844338),(1275,12987084341976249262157),(1277,1035951071812124711),(1278,86871620378763),(1279,13758857389),(1280,9187559539076864024783),(1281,136903694917816),(1282,100065758928919),(1283,1121528814205796553),(1284,1292603468309790800),(1286,4169401059855831392281),(1287,9187564043226247192749),(1288,15827824379233628250182),(1290,102266662387880),(1291,102265185828887),(1292,1117019163639873575),(1293,1094503917571063974),(1294,12765664862997775466522),(1295,1008926175781945437),(1296,132506923630768),(1297,136905507045564),(1298,8486321992267675230262),(1300,1094498969366208720),(1301,1085462078800461854),(1302,1085494518957547689),(1303,134156593750204),(1304,16174776493),(1305,132502762274846),(1306,8080619762471717273746),(1308,16711876789),(1310,132506252411092),(1311,123709555286215),(1312,16712040629),(1313,132505379938449),(1314,9150638968851158327395),(1315,1094503917571219657),(1316,15839109291),(1317,8043735295270669844679),(1318,43433259687958),(1319,11437373169657520111647),(1320,50180385245267462592221979176201240582),(1322,1008919572671356943),(1323,21475762232),(1330,1360250921812328486),(1331,103916399558742),(1332,133605361148051),(1333,1040445877024596103),(1334,1914089222441812010),(1335,129207314800787),(1336,113813010571345),(1337,1058466322915647623),(1339,1121530463808970936),(1340,1085496716705767594),(1342,1094498968896159890),(1343,1035951624051876045),(1345,1085496718316142761),(1346,16712097980),(1347,1121531013564604623),(1348,136905305702613),(1349,14942159955973921456143),(1350,950361788171845811),(1351,16309199036),(1353,132506923434160),(1355,1058470171944501387),(1357,1085466478122246230),(1361,936862535235256395),(1364,166031557738513),(1365,1116992773615460380),(1368,175930450829353),(1369,130304208887976),(1370,1121528812259319953),(1371,12684951709),(1372,136903694655641),(1373,1121529913046417620),(1374,1058470171474780360),(1375,8560329705972183736487),(1377,1085496718316085393),(1378,8855419025868774957083),(1380,123314123386407213708361757),(1382,1121528813870317752),(1383,981884780364947479),(1384,1117005969499996217),(1385,9150404814659709632569),(1386,1121530463137374361),(1388,1080962878159519856),(1390,128105185681579),(1391,13208386729564038815799),(1392,113262181203983),(1393,8670987648569691291786),(1397,123157785550937),(1401,977397681265098767),(1402,981886983817388059),(1403,126457193234599),(1404,8670987639219748421766),(1406,9150593965844059193433),(1407,1117024664016519257),(1408,136354475753561)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x834020c52b0f91 0x7ec22d40138026 0xa4401780da809b 0xc144cb80350712) (w 0x1124177896f04ee 0x5f43d28a9b1112 0x1184541817702fe 0x4c392883f0296)) (q (w 0x2064a78422806b 0x2042c482470a31 0x1dd2040c423092a 0xd4040408d889a) (w 0x10942438255003e 0x1c9421184950dd2 0x23425d40358026 0x4c3f687248103))) (q (q (w 0x2b6374822f011b 0x232068c7ed0845 0x2363748589048e 0xd621180ad0069) (w 0x13a056c0dd0451 0x1ca427785170cfa 0x151c2c886d30f9a 0x1c743c483991486)) (q (w 0xc4400987250692 0xf8447a80ac809f 0x6f44298720815b 0x122449981850ae6) (w 0x2b438d82bf0e46 0xae4384864f00d2 0x2ac40c78014815b 0xb9414c85a50a92)))) (q (q (q (w 0x1c74315878906f2 0xbfc1808279015a 0x16f4027864f00d2 0x152c2ee85450ab6) (w 0x151c29084050b22 0x1bf438f86e90e12 0xd400987250da6 0x1f8c3e440158622)) (q (w 0x4c392805f009f 0xc443c4839905f6 0x1c9400a83370e3a 0x60404640158026) (w 0x20ec54987a5031a 0xd400987250dd2 0x2014222408d802a 0x6ec3ed81510e42))) (q (q (w 0x254454d864f00d2 0x151439287cd0e52 0x13cc28b40ad8a42 0x162413b8117848e) (w 0x2b7c390825b08be 0x12fc226849f0942 0x1b4c37480ad0982 0xd439380130e4a)) (q (w 0xd6c2f58723002a 0xc32046c709011a 0x199a056c4471352 0x1ca4109800d128e) (w 0x1b4c24f87cd0f92 0x1c9425d808d05f6 0x1452006c0150026 0x20604084df14ce))))) (q (q (q (q (w 0x20425081170b11 0x118400a86e90fc6 0x1c94006845d0e52 0x127c040408d8026) (w 0x1ca404682770fc6 0x1ba4230845f08ba 0x3400a80130e4a 0x1c8c13e8ade802b)) (q (w 0x208c41d40818e4e 0x1de03b830c811b 0x20429085450119 0x1b4c0ab800d089a) (w 0x1c9401a80150e42 0x26d2006c01f0026 0x1c9410687e308d2 0x28c200ac00d0026))) (q (q (w 0x4c39280358492 0x139402740138dd2 0x3628b801f001a 0x91c2c480150f19) (w 0x8fc00f80130dd2 0x9540f4400d801a 0xe6c1cf85a48027 0x13e2c8880c802b)) (q (w 0xe42040c5290c69 0x36401e408d86a6 0xc340bc80850042 0xa2428782b70892) (w 0x18da010c3bb08c6 0x9ec23f403d803e 0xe545678692810b 0x85437c40d98196)))) (q (q (q (w 0x46e4cb803e822f 0x232a09ac05f0eb9 0x6942424175892e 0x95437b417d8a32) (w 0x63606e88a282ff 0x20fa0c7c23f0fd9 0x2a5a0d0c82f12fa 0xe406d422985a6)) (q (w 0x30e06280c28463 0x142427788630a1d 0x9f6197885c84f7 0x6be0d78a070389) (w 0x18e42e488e70725 0xa0629d8014838b 0x22604481a70329 0x12c20cac2ef13b1))) (q (q (w 0x7c20241118222 0x280a146c8e9034f 0x1c434c4291876a 0x8842748a76854b) (w 0x8941df850e8443 0xace0cb8a14855f 0xe1440c87d50789 0xade53b8acd112a)) (q (w 0xc3215dc0031269 0x231215ec30f05de 0x25ba0b4c16915ee 0x103a160c0650c82) (w 0x1d442542d18742 0x13ac1b184d885df 0x86198802085f3 0x97a17ec27507ed)))))) (q (q (q (q (q (w 0x149402b43018a56 0xcae29489bc80af 0x1782199c10110e9 0x9cc13e433d8a52) (w 0xb0608082c084fb 0x1f2219fc5230c65 0x149c3cf43418a5a 0x97e00f825e8687)) (q (w 0x13fa02bc4f700ad 0xcdc49943458a52 0x1943b681068693 0x3f607e810686a7) (w 0x23521abc7b10f6d 0x1a221c1c249048e 0xe0c28b4387842a 0x1d9c4d5830a871b))) (q (q (w 0xe962a181a6873b 0x29425f8add0975 0x1be2052c9e3092e 0x41a1dac663043a) (w 0x6c41f143b795ea 0xee63f98a85118e 0x1b321ddc3870d41 0x8543ad4117822e)) (q (w 0x29425243bd8dbe 0x290c153834a8793 0xd2e25e84c1093e 0xf5636f87cd0eb5) (w 0x231a1f6c3450eb5 0x41a0d8ca850362 0x295434a43f59412 0x1a74038871487ef)))) (q (q (q (w 0x101e00f84fc87ff 0xe4220ac4ed13b5 0x15942f7443784fe 0x2acc2444447903a) (w 0x2fc34c44498906 0x247424344738db6 0x1b6c059866a8907 0x1ba2059c4370726)) (q (w 0x21842874485817e 0x124e18d86f48913 0x1d5a251c44f0b69 0x21fa252c6dd106e) (w 0x17a44af44b589ca 0x12d440844b7892a 0x12ee00f801c8973 0x12fe36087470e06))) (q (q (w 0x7c12e83010779 0x132e18f84ae8983 0xfb638c83ed0e81 0x5d20bec49d02f9) (w 0x20bc055417584ea 0x7cc40840ab84ee 0x136654287e9096a 0x1bc2052c9170149)) (q (w 0x1b72274c6f30836 0x21f413b44f3944a 0x7c29044f992e6 0x7ae00f81ea89fb) (w 0x26ca26cc1b109b1 0x5de3f7890502ee 0x9da27fc2b910a9 0x2112281c9d5148e))))) (q (q (q (q (w 0xe0446b45058742 0x19400e45078676 0x1c1434f865b0a2b 0x2260d180888a47) (w 0x1cb43a482f70e3d 0x1a720d1c42f0852 0x166a17bc65900ca 0x139428982f505e2)) (q (w 0x1427181df0482 0x149e165826a8483 0x82a294c5150a41 0x89406282530482) (w 0x142c1c482768483 0xaf44a380db125a 0xa411280c502d2 0x8c018815d02c6))) (q (q (w 0x2bc11940238482 0x1d41868279072a 0x1e243cb83110c96 0x1bd433186ed0746) (w 0x173401186e9003e 0xa612981a70f62 0x1bd2018c45d133d 0x1d600f844d0222)) (q (w 0x8fc301884d0959 0x267c22687910a8e 0xc412986f5003e 0xcdc3b0805e8063) (w 0x238c43040db85f6 0x280411f859b082e 0xc400f80db0f16 0x82c236815881b7)))) (q (q (q (w 0x226c01381c3103e 0x119c42582ef035e 0x1413b80ab0516 0x1b1c06d802304a6) (w 0xc42cd82d3014e 0x93423480068157 0xdfc02c8a350a12 0x216c02f84ef0106)) (q (w 0x2ac17d8253000a 0x56601388288157 0xda055c2570155 0x1ae41e282750236) (w 0x8c05582fb00be 0x1422011c0db0062 0x8fc543851d0966 0x8c02a820d0f16))) (q (q (w 0x36c0144023803e 0x14c24340238046 0x4ac422402985ae 0x14e1d087728063) (w 0x1fba055c33b02b1 0x64a06dc8df11aa 0xcb453c82cb123e 0x5a6234882482bb)) (q (w 0x11f20d7c22915c5 0x8961ad87830bf2 0x80a0bfc17f0d3d 0x1b82024cab50092) (w 0x27d4370422984a6 0x19bc00f822a8483 0x2ad40ce80488457 0x67611582408093))))))) (q (q (q (q (q (q (w 0x1e241f383170b49 0x1ec44fb83ab0a3e 0x1c400e422b880a 0x48c08c85228483) (w 0x67400f87490d8a 0x14ba165c01f0a42 0x84429b80fd01be 0x47434082430452)) (q (w 0x79c2028543033a 0x1bc03587c90f22 0x1b143828521003a 0x3f637b801f0e92) (w 0x39c305809107b1 0x1d72114c4050b46 0x26041d083890a16 0x180417782770e4e))) (q (q (w 0x1cd403982c9075e 0xc3439f808b0452 0x1d6419d830b0572 0x1f24106819d01fa) (w 0xe261cc801f0596 0x1d243828ac90fe1 0x676165873f033a 0x14ec0ce83ad0269)) (q (w 0x10443c483990712 0xbec20287b10e7e 0x1bc03580fd0eb2 0xb2c2908705003a) (w 0x67600f87490d8a 0x103439382d10269 0x1d64165873f0732 0xbec00f84050f62)))) (q (q (q (w 0x1244a886f6826b 0x3f43ac84e10eba 0xa7c00f86390c4a 0x103c174832904da) (w 0x14bc30e85c1026a 0x1ec403f873f1516 0x1ac07e82fb080a 0x1484382801d00de)) (q (w 0x7c3a486c50596 0x2dc1ca4049833a 0x173402483890e4e 0xc3413c801f080a) (w 0x12607e87590676 0x1b1402480630039 0x7c29087490e0a 0x741208716803b))) (q (q (w 0x1d2438286c50a42 0x1b14294401d803e 0x196c00f87490e0a 0x124200ec17f003a) (w 0x245428c404985d6 0x3f60c089a080ff 0x4d610e83a70135 0x26a0bfc2710d79)) (q (w 0x18742d741819396 0x87650d801c833b 0x9061f383e90d65 0x72136ca850039) (w 0x19c36842cb884e 0xfe43a042eb8c92 0x104a194c8070cba 0x38c2e843898a4a))))) (q (q (q (q (w 0xe8e19b830a872b 0x721d3c4dd0039 0x2afc22240d781ae 0xeb605f800c8757) (w 0x13f21d7c7ab0039 0x7c3c143f98b0e 0x152206c0bf080b 0x165406d440f8776)) (q (w 0x7c0d6441182e2 0x44600f8110835b 0x77a213c7f50039 0x13b400e41df898a) (w 0x11b626b801c88d3 0x7223ec4d50039 0x1e7400e44218842 0x108e2628422890f))) (q (q (w 0x982248c4cf0039 0x13140ee4261803e 0x104e00f841283bb 0x72259c4e50039) (w 0x7c28044cf89d6 0xd8e1b1801c89ab 0xdb21b3c3670039 0x13141b7436d898a)) (q (w 0xda61b4801c86df 0x12b2257c01f095d 0x139c00e44ad803e 0x7660ec801c89af) (w 0x9720ebc1d70039 0x7c258425d803e 0x137600f87708963 0x1092272c4c50c61)))) (q (q (q (w 0x7c4134425898a 0x13ae00f851e89cf 0x72276c01f1101 0x233c00e4501918e) (w 0x14762f4801c8a13 0x7228fc01f0c79 0x236c00e42fd85fa 0x148e3bb801c8a43)) (q (w 0x115a292c01f0a8d 0x7c31c4457803e 0xd6e00f835a8a57 0x72270c01f09c1) (w 0x7c305452d8fa6 0x151e486801c8a6f 0x24a22a4c4c51261 0x25b400e454b898a))) (q (q (w 0x154e323801c8a9b 0x23222aac9910039 0x1314484456f898a 0x7de26281f68ae7) (w 0x72179c2f30039 0x136c00e457793a6 0x12e00f804a89b7 0x722c0c01f0f11)) (q (w 0x21ec00e458393ce 0xf2e00f83ca8b0b 0x74a2c4c9e50039 0x7c41e41d3803e) (w 0x166e514801c8b2b 0x18aa2cec7f30039 0x288c00e45a1803e 0x16d6488801c8b5f)))))) (q (q (q (q (q (w 0x7227ac4c509e9 0x27cc00e45b7936a 0x16ee493801c8b73 0x722dfc8bd0039) (w 0x187c00e45c194fa 0x173e26289748b8f 0x7209fc01f027d 0x29a400e45d9939a)) (q (w 0x178600f88588bb7 0x13ea050c01f0141 0x7c3ed44fb803e 0x102600f84088bc7) (w 0xdca171c01f05c5 0x7c48d4373803e 0x17b600f874c8bd3 0x722f7c01f10c9))) (q (q (w 0x131416c45f79116 0x17ee466801c85b3 0x72163c01f058d 0x1314420460192c6) (w 0xd0e1a1801c8c0b 0x27da269c4d30039 0x2aec00e460b803e 0x1856365801c8c27)) (q (w 0x7230bc7ff0039 0x7c042461992d6 0x34626280d0810b 0x712168c01f05a1) (w 0x88400e41c5803e 0x6fe00f81be8443 0xd4a17cc2f90039 0x263c00e4353803e)))) (q (q (q (w 0xfd600f83f48c3f 0x720d8c1b10039 0x12dc00e44b98972 0x105620a801c896f) (w 0x1e321dcc3b90039 0x7c095462b803e 0x128e00f84a28257 0x72265c01f0995)) (q (w 0x7c25244b5896a 0x18be547801c894b 0x72294c01f0a51 0x7c01845038a06) (w 0x68e26281a28063 0x72115c01f0455 0x7c28a44c589b2 0x89600f822489b3))) (q (q (w 0x7200fc01f0451 0x89c00e42298822 0x11640cd8560803b 0xa8413785f10282) (w 0x1f1425784b105da 0x1d2c38386c90a82 0x89e4e580548337 0x10461ad841b14d9)) (q (w 0x208222cc44f1131 0x2b7c366451580c6 0x13aa318c6f30de2 0xdda319c6ed143e) (w 0xfac27546358c36 0x18e61cc84ea8c6f 0x18f6447837f0a91 0x145c31fc23f04bd))))) (q (q (q (q (w 0x2b42794385870a 0xae4154881908f2 0xe142a582770786 0xd6c2cc85f90c7a) (w 0x122c36e842309fa 0x102c4cd85731312 0xc4433983eb0daa 0x2152056c3990826)) (q (w 0xae44a18a0709e6 0x1b742e7854b04ee 0x18fc42d42a98846 0xd6c2c885f90552) (w 0xaa62e784f90a4a 0x234436d84f302dd 0x18f429586050c4e 0x13dc36f800d0db2))) (q (q (w 0xc5c13785f10da2 0x1b3c36c82a90da2 0x2b403083ef07e2 0xe6420983110dbe) (w 0x18633983eb0daa 0x392056c23f038d 0xae423c816f8916 0x9cc4a1854b09e6)) (q (w 0x1b742e784a711f6 0xaa61ad85f90846 0x86429e8243038d 0xaa437183410436) (w 0x1b4456485cf09f2 0x104c03087b70646 0xe6436786a30db2 0x18633983eb0daa)))) (q (q (q (w 0x182121c84f095d 0x1b42030c639080e 0xbd417884cb060e 0x7dc2b986df0916) (w 0xefc31d81230c92 0x32c13c85250c06 0x341cc81a70b9a 0x4c03086d70daa)) (q (w 0x1b540d385cd0b8a 0x4e366800d0732 0x4d4302863b0cc1 0x1b5c00686e30ae6) (w 0x1462154c01300c2 0xaa443086050c7e 0x164403086d70026 0xb344ee40138a4a))) (q (q (w 0x173c4e089930612 0x101413c806305d6 0x21843448399051a 0x281400680130242) (w 0xe640c040618d12 0x4c08f80610dc6 0x6062e4852a80c3 0x454030428d8b8a)) (q (w 0x126c36e40618026 0x272429785190586 0x1de427582970482 0x1b3c35186d9128e) (w 0x177403086d70732 0xaa60d385a30a4a 0x3a408380471439 0x13ac14b82410a5e)))))))) (q (q (q (q (q (q (q (w 0xa3405b80bd108a 0x11e0d385a30a86 0x173406c82a90dc6 0xa340d380bd016e) (w 0x1a8c36c800d06b2 0x18436b83990d9e 0x1012154c6d50d12 0x180c12142c383d2)) (q (w 0x105c1888525038e 0xb0a121c0610dbe 0x47c344885705d6 0x90c0908061022a) (w 0x454056826c822b 0x45408f8226822b 0x90e3f686de822b 0x28ca161c5250b21))) (q (q (w 0xf8406e84d1021a 0x20bc52189ef001a 0x242c0fc80830faa 0x128428e85190356) (w 0x1322041c4fd0ab6 0x13a444c862b03f6 0x184431386f10de6 0x20ec22684df0a56)) (q (w 0x8fc2c681a5084a 0x20c01a84a10a32 0x14640d584bd111a 0x45c31540358942) (w 0x43610a825c8107 0x92411f81f90105 0x18ca01ac0351462 0x1a2a041c6f915d6)))) (q (q (q (w 0x1341bb41a5949e 0x157429e861b0be6 0x392026c20f0422 0x125428040e58942) (w 0xe6418885808357 0xfca124c0610dae 0x1b6c059840106aa 0x108c4a586cf0db2)) (q (w 0xc6c18b86df132e 0x4c07c839905f6 0x251c17480610dae 0x108c1d540b3801a) (w 0x9244cb889508ba 0xb36211898a84bb 0x32c344827900ed 0x1de27c86d506e6))) (q (q (w 0x1b7c1938649059a 0x1984006824904ba 0x172405986d1128e 0x1b5c27585810a56) (w 0x1da12ec39900c2 0x251c330800d0492 0x14ac2e480b30da2 0x18436b84eb0b02)) (q (w 0xf3401b40778732 0xd541be8594859b 0x9bc1ac819c85d7 0x1dc27982eb07e6) (w 0x1b6419183270c92 0xba400980f90d9e 0x1b5c1cc858109d6 0x13dc295861100c2))))) (q (q (q (q (w 0x4a203bc25d001a 0x13cc17583f3053e 0x1b7c4cb82cd0253 0x1b4412e86db00ee) (w 0x1b3c36c800d0166 0xba4124801301f2 0x1b5c1cc858109d6 0x14ac31385c900c2)) (q (w 0x1b6409486da80ef 0xba400980f90d9e 0x1b5c1cc858109d6 0x2ce295862700c2) (w 0x34094c3591039 0x111c22b419d8862 0x672124c37d06ea 0x9241f986b30aca))) (q (q (w 0x18942e482e9001a 0xe64275852b0b02 0x3e436786d90862 0x129c03086d70026) (w 0x4741e340f98dc6 0x4c2c083270c92 0xe6403086d70dbe 0x93416c419d80ee)) (q (w 0x93c32486bf13a2 0x67407c8295064a 0xe64368858100ee 0x3e603086d70026) (w 0x3620cec2550d99 0x674344800d008e 0x14ac03b85c90dc6 0x1a8c36c83990daa)))) (q (q (q (w 0x67603086d70d9e 0x1b4407c84f90165 0xf1c08e8649063a 0x6741e68013001a) (w 0x18436b83990b02 0x79c122407780ee 0xc0419e819f02e6 0x166418d87b914ae)) (q (w 0x1edc2ef85410bca 0x181408982a88167 0xf14009824b0a32 0x18403b827504e2) (w 0x5b40d340138d9a 0x1de437835a80c3 0xe4a07cc2530d15 0x1a841d081138302))) (q (q (w 0xc44257416d8d22 0x3e405484048303 0x1bd20cec30f00c6 0x141c19742458082) (w 0x97657a85368493 0xe4c1608339042d 0x1ba4202852b0b92 0x31c011825302b2)) (q (w 0x3e404e83510152 0xe04237850c818f 0xcbc19d833515fa 0x3c18683930672) (w 0x14ac29480630b92 0x16ac0a18351080a 0x51c0a2858f025a 0x10141bf8af2801f)))))) (q (q (q (q (q (w 0x31c06280c3001e 0x3e07c809d0152 0x21cc10b8339082d 0x69c2e485430726) (w 0xd444eb86e90a56 0x112c09e82530046 0x22241b182768187 0x20cc0ac82bd0846)) (q (w 0x31406180270896 0x2a4007844b027a 0x3e4e280f9013a 0x97408e83a510e5) (w 0x3c4fe80a904a6 0xb540ce40c381f2 0x182007c00f0186 0x94c374827906a2))) (q (q (w 0x235a007c00f0152 0xaf44368381066e 0x9c017883302b2 0x30e007809d019a) (w 0x3244a3893b0191 0xbc01382bd09ca 0x316007809d019a 0x31e06480d51259)) (q (w 0x9da06ac0fb07e5 0xaf40628363018e 0x334013802f02b2 0x71a062c00f013a) (w 0xca41cd832b01aa 0x2bfc095874b0e82 0x1ec429b83931126 0x69c292840f0b9a)))) (q (q (q (w 0x9dc4178295001a 0xf341a880a906c6 0xbc0ac8311057a 0x3c04e80cd004e) (w 0x23ba061c0c3018a 0xf6c061836d015a 0x334013802f061e 0x20cc124800f013a)) (q (w 0x9c0178159057a 0x30e007809d019a 0xbb422784510765 0x12bc258839307a6) (w 0x69c30185cd0b46 0x1a6434e86930a4a 0x102c1a886970d1a 0x220c4588682818b))) (q (q (w 0x47c082810901c6 0xb410e80a910d6 0x31e2ad8599005e 0x31c39b812b0e65) (w 0xbc016821d10d6 0x69c2e6839309fa 0x56418880c506a2 0x9d416f802d043a)) (q (w 0x9c001830f0572 0xdc41c080cd005e 0x275c1b7836b04e6 0x32406780c3013a) (w 0x316054800f001a 0x334062834f02b1 0xdac13a8273001e 0x1ea062c09d0186))))) (q (q (q (q (w 0x31441f8027005e 0xe0413a800f019a 0x1ee04e80c306d6 0x2a434a84c502d9) (w 0xe843f38392818b 0x1b243a58280818f 0xe841f480e901ce 0xe4c44983d307b2)) (q (w 0x2a40d385cd0b46 0xc3c15c80c50022 0x1ec0918027005e 0x3c066800d0192) (w 0x275c1b784c506a2 0x1caa067c09d0186 0x1cf2063c737018e 0x33c3a08739067e))) (q (q (w 0x31405484c5018e 0x9d416f802d043a 0xbc187800306d6 0x2ac0ac8311004e) (w 0xdbc064807b0246 0x33400680c313ae 0x3e1a8800f013a 0x9e34e83bb0081)) (q (w 0xc62007c10f001d 0x261c0c881db133a 0x10842a381390a5a 0x292016c2730bb2) (w 0xe64262402f9282 0x2760ff805480f7 0x432052c0bf00c1 0x98c05240a9831e)))) (q (q (q (w 0x1a32052c6fd04ce 0xc0a052c0a504aa 0x6644e340ab83d6 0x3160b0821c8187) (w 0x6ba052c0a50dc9 0x94c37240c78842 0x9b2052c0a50d9e 0x7ba064c791047e)) (q (w 0xb6c40d886d09ae 0x112421389e30932 0x16e40f8823907c6 0x148c0bd847d074e) (w 0x108401580050006 0xbca015c21d02c6 0x14b42cd84d30692 0xdac291842104e6))) (q (q (w 0x8740b180050056 0xae1b3861e800b 0x336002842102c9 0x8742108209074d) (w 0x1084104852c819f 0x33c1b580cd043a 0x2922067c009019a 0x94c13581930902)) (q (w 0x35606780cd0842 0x3e629681d7026d 0x278c16d850303c9 0x33c07c80d50bb2) (w 0x108410e8005019a 0x33651f8276800b 0x1421089e30a06 0xc144488250819f))))))) (q (q (q (q (q (q (w 0x145c2718417045a 0x14b441d849d099e 0x17644f18503019e 0x33e0028421084e) (w 0x9dc09084cf013d 0x105c27182a7069a 0x82403a844481ab 0x17dc1888367005a)) (q (w 0xa2413b84cf0b36 0x108411c80d5051e 0x140c24a80cf0902 0x332016c0050936) (w 0x126c281802d0a5a 0x292a016c0050842 0xb428e85d704e2 0x25da03ac421000a))) (q (q (w 0x1e841d340cd8512 0x16c06680750a32 0x1084016851d0a8e 0x41a002c0cf000a) (w 0x24f2016c06d01d2 0x6fc276828d09be 0x41c3b4826080b7 0xf8443380f680db)) (q (w 0x33615289ae80eb 0x32067c5770c25 0x130206ac2790a3e 0x10207bc5250b22) (w 0x12ea07cc71515a2 0x6ec097809d0db2 0x1f1427e840900e2 0x27ea07dc0a506b6)))) (q (q (q (w 0x113c18d83150246 0x28643e686db067e 0xd6c3e285410376 0x43602089cb01f2) (w 0xcfc18d81230dad 0x43e4e586e30db6 0x66a096c1231395 0xfb418d83fb06f2)) (q (w 0x1f34108812d0ab2 0x43403483cf021e 0x1ec41ad804103ce 0xf5407c80f7034e) (w 0x43e12a86f4821b 0x294084859f0209 0x39c00d88f8825b 0x14dc030839f0086))) (q (q (w 0x2941ac828d080a 0x4e61d08388826f 0x1bd20a1c2a30791 0x1032079c3df01e6) (w 0x13f20a2c69d07fe 0x95434e82f7097e 0x101447b8060828f 0x95434e8351017e)) (q (w 0x1b7c3928365065e 0x3cc37a814704a6 0x95412986df028a 0x106c3aa40f38e4a) (w 0x3ce07986f4828b 0x234a0a3c0a50a51 0x16da0acc2bf120e 0x82c2fd859d087e))))) (q (q (q (q (w 0x294407416d927e 0x64e0528534831f 0x14e2000c0a50001 0x29429d419b814a) (w 0x76e05283f2833b 0x1aca0f5c0a504dd 0x2942d241f1814a 0x85e052852e8413)) (q (w 0x273a10ec0a50a65 0x2940254239814a 0x92605283ca8097 0x29420aac0a502a9) (w 0x2945454251814a 0x98e0528ac884bb 0x17ba0e8c0a503a1 0x29425d4267814a))) (q (q (w 0x56052801484d7 0x1362115c0a50455 0x2942bc426f814a 0x906052824084e3) (w 0x82a023c0a5008d 0x7bc0a5818303be 0x67c2d7855e814b 0x79c0698173047e)) (q (w 0x12bc02087910256 0xc441cb83910222 0xc3c185839d04f2 0x1ba41a881f905aa) (w 0x1724292860300a2 0x94c1b186f50a56 0x34c417830a81a7 0xf741b182d500a2)))) (q (q (q (w 0x49a069c2d50ace 0x6bc46b80730746 0x7b40f9820b0882 0x3ac12b8517013e) (w 0xc3c2a583810b9e 0x94c1ee800f0576 0x159c02882d501a6 0x2fc49784d080e7)) (q (w 0x34e0e68206813f 0x159c07780f50d15 0xd4404f86cc81d7 0xc3c13c80dd07ba) (w 0x14416a800d01d6 0x1462b380f500e6 0x4f40288a6f15f1 0x7c2039c86700a2))) (q (q (w 0xa40ae409f842e 0x13f2014c32d092e 0x10cc25640eb84d6 0x3be29285e10c06) (w 0x29cc07ac2d300e5 0x30611580c08257 0x182055c27f0155 0x113404c406187a2)) (q (w 0x4443cd820d0732 0x2662928055068a 0x1edc0f382a11151 0x16442ee825f04c2) (w 0x2663c380988223 0xc4c17f82e50b41 0x96a0a5c1a70b7a 0x67c088415d8382)))))) (q (q (q (q (q (w 0x24e20c1c4b1095e 0x8742d441c18842 0x7760ee823c83bf 0x7120f7c49b0a01) (w 0x39c29b41c581ba 0x6400d81d283e7 0x6e18887a28033 0x11e1fe80471421)) (q (w 0x902105c3630c3d 0x32c14b81290aca 0x69c27585810b9a 0x131c1ac86ea8197) (w 0x28742d981068253 0x69c2d1854305c6 0x3ce07986208457 0x5405b80bd0339))) (q (q (w 0x96e065813705c6 0x1aec3978473026d 0x7ac0d942758d32 0x9fe08e864a8367) (w 0x6f6098812f0379 0x99a003c0071165 0x93451742818742 0x1e64341424d88d2)) (q (w 0x7be0f78946851b 0x15214ac4fb0e95 0x1bbc1354297822e 0x13f42a28071037a) (w 0xa8600f8216853f 0x1ba2152c1230c95 0xa7c37342a784b6 0x1ba45808046853f)))) (q (q (q (w 0x1bbc35386f90dda 0xaee15286628553 0x1be4292804f028e 0xaa4160c6ef0d4e) (w 0x1c6405486d08553 0xb56230890e859b 0xb6612784151429 0x13c33181230106)) (q (w 0x14940a3864b0d7e 0xaa437c86a70dde 0x40412c404f853e 0x13e02786ea8107) (w 0x1bb437a831b0061 0x1b32154c6e70df2 0x1fac36b42e38f9a 0xba608180ea85cb))) (q (q (w 0x1ba2175c3270f35 0x1a9c17d8431026e 0xba635386ef05d2 0xba4083806b054d) (w 0xbec21881a70a86 0xa9e37686a70dde 0x1bbc174c1470c95 0x48c1da42ed8d4e)) (q (w 0xbd637a82ed0082 0xa7c02786eb054e 0x45c1a086ec854f 0xc6c08884b08607) (w 0xc1e3e686f88223 0xf9c12082650541 0x1bc03583210646 0x2c04075803109d6))))) (q (q (q (q (w 0x1bbc35386f90dda 0x11ea132c47505f6 0x14f4254814f0332 0x82412483010ac6) (w 0x166431185f503e2 0x86c190832307ce 0x13f4292803d0432 0x1bcc1a0858109d6)) (q (w 0x1a9c37c86ed1602 0x1bd413284310dde 0xbd414f82a7009e 0x10b4256404f809e) (w 0x13c375414f8856 0x7c608e83ce809f 0x21a2104c3410dad 0x192c0d6806711fe))) (q (q (w 0x69c2de86e70dda 0x99607682a88493 0x1602150c6030221 0xa9e37a831b1602) (w 0xb4c24a81a101fd 0x99402780ff80a2 0xc4031876485eb 0x1bbc35386f501d6)) (q (w 0x99417a86f905a6 0x4aa132c6ed009e 0x23f40d641a18342 0x51c1528a1685eb) (w 0x1a9c37781010812 0x42a152c2650dce 0x140c13b84170562 0x292158c421113a)))) (q (q (q (w 0x29bc2e784f910ae 0x267c3c2800f0256 0x296169807302c6 0x18c052811700d9) (w 0x37419b830f05e6 0x1cc1f08331051e 0x99415282d30256 0x2b428b4073809e)) (q (w 0x7dc44785490702 0x2961548073009e 0x974128856902b5 0x8640e3826b00de) (w 0x1514218809b0436 0x1aa4056c08b03f2 0x14437786a71602 0x13c21188c109fa))) (q (q (w 0xb8c03980a50df2 0xd541c840a58df2 0xa5418681db04f2 0xe8419583110646) (w 0x188c2ee850505a2 0x56e0d385cd0a4a 0x2f418b83ef013d 0x13ac0a580df01c2)) (q (w 0x1c40d684090a0a 0x1be433a86e91602 0x1bb437386a70dde 0xd2c3dd8248813f) (w 0x35c16c846105aa 0x13c052809f082a 0x1b9c37682a700e6 0x29ac32540738106))))))))) (q (q (q (q (q (q (q (q (w 0x14405686a9028e 0xc4427e86a70dde 0x27e37483a10a0a 0x13a052c1c50a6d) (w 0x1be403986ed013e 0x1ce09781b6809f 0x27e58081170135 0x145c250846915a5)) (q (w 0x13c04140ad8a32 0x20e1d080a4809f 0x18ea027c2c1009d 0x14403a81250592) (w 0x4410b85fc80eb 0xb402b8159003e 0x1b34274860b057e 0x1b9c37c86ed0de6))) (q (q (w 0x14942ee86eb0d4e 0xf42fa81a70a86 0x129c02784250286 0x2f6212829c805b) (w 0xb7417a40d7809e 0x1bb436680570006 0x7dc06b86e70df2 0x2a2016c04f005a)) (q (w 0xc1c01640e18586 0x2bd450f83d6805b 0x5fc16f41258dd6 0x192c19d82ef115e) (w 0x1bbc02b8003028e 0x11c20a1c6f90d4e 0xcec17788af09fe 0x1bbc02b81470c96)))) (q (q (q (w 0x27c37986f90d4e 0x1bb4274803d0bea 0x35c016804f0df2 0x35e05b822a805b) (w 0x52e3c8884f0f1d 0xb1a095c3110255 0x1bb4181804f005a 0x23bc31d8a3c805b)) (q (w 0x172c1db80dd03ee 0x215a033c11f00ce 0x1b9c19b817f0c76 0x150c091864b00ce) (w 0xed402a4067834e 0xba2033c23f00ce 0x58e1da81598246 0x1bbc35380670c56))) (q (q (w 0x122033c04f005a 0x86c3c784b1033e 0x17a2024c44f0432 0x8fc024817f908e) (w 0x1a9c3778162838b 0xb40e3823f02fe 0x13c292862300ce 0x80c16d8482805b)) (q (w 0x192c3dd88090fda 0x1b3402b8003028e 0x1bbc24a80a9049a 0xe29285910d4e) (w 0x99c175827f0761 0x1bbc57a80030dea 0xe29286f10df2 0x71a033c949096d))))) (q (q (q (q (w 0x285403386f5038a 0xc376841512ae 0x1a9c3778af508ea 0x188c30186f10df2) (w 0x153c06040038a4a 0x8740ce83330806 0x150c0fc80570022 0xafc14b81a70b7a)) (q (w 0x1be435386ef0dce 0x1bac07380e90de2 0x50c04f4011809e 0x1bcc02786f90022) (w 0x2c0413340118816 0x1bbc20580110dea 0xb400186f10df2 0x75404d4003809e))) (q (q (w 0x4637c811f076a 0xe57a80030dda 0xe44373827913e1 0xd4415c86e90806) (w 0xc4432583df07c2 0x15c1d48581028e 0x16f437886a70dde 0x102c04f81a70b9a)) (q (w 0x1b9a02bc04f0df2 0x198c21b812300ea 0x1ba451e81350732 0x441ef835106c6) (w 0xb408080570dda 0x69c2e686f10df2 0x52c37a4011809e 0x1494301801100af)))) (q (q (q (w 0x4602786f90de2 0x4203ac82f0619 0x139a001c00301ba 0xe8418d80810206) (w 0x27e15581388103 0x48c22a82410dd9 0xd841c78a1709c2 0x85c1ba85c30c36)) (q (w 0x7c1eb83d90002 0x192c19d830b0572 0x40402e8ae100d6 0x149431186a70dde) (w 0x41c00b80630b46 0x1bc429b81a70a86 0xa040ac86ec8003 0x1bbc08086e9142e))) (q (q (w 0x1bd429b86f10d4e 0xb437c86eb0002 0x1952000c04f0006 0x7e39c866b0246) (w 0x1aa426789b10ea1 0x29c1ed860108fa 0x14419d80ff0616 0x40402e8ae10c96)) (q (w 0x150c02b810700c6 0x4429281a70c06 0xc02786f90de2 0x1b32000c02d0002) (w 0xc0008537090a 0xe09581388003 0x2aa008c8fd0209 0xd1c3d2402d857e)))))) (q (q (q (q (q (w 0x25344d9404f892a 0x11740b8815d01b6 0x8a202bc45d0216 0x12444d3405d82d2) (w 0x15140de826a8183 0x3a624986e681cf 0x131207fc21104c1 0x1ec1a240cf819e)) (q (w 0x6c44d680da80f7 0x6b2085c2210966 0x15a055c0ab11fe 0x15e22e804f0846) (w 0x14943018183038d 0x4d60b088de8257 0x35420285150b01 0xc3be801081ab))) (q (q (w 0x28b40e0400385a6 0xa12008c42108be 0x2fc05d80b503be 0x7340e5818e8177) (w 0x14fc202820700de 0x78c0e841438a56 0x55c0378207040a 0x40c2f140438086)) (q (w 0x41402181088297 0x13e2082c55b0b0e 0x2a3430a415994fe 0xf9404241618b3a) (w 0x14ac30884cd06a2 0x16e1ac805a82c7 0x118c0b4c97b0a15 0x1e46a800682ff)))) (q (q (q (w 0x18a20c1c36303c9 0x6f622784d506ae 0x6e1d0801b0271 0x94209cc1830f09) (w 0x9d439c418380de 0x7160fc82588383 0x178c2b080450185 0x1040f386a70de2)) (q (w 0x14942c8879101fe 0x43c061c4fd0a8a 0x11d421281af0346 0x43a0e8c52b0c22) (w 0xc1c0e281d10192 0x10bc21484c8821f 0x1d0c21d870e83a3 0x7e400680c30856))) (q (q (w 0x43c37a852b0c4e 0x63426840c388ea 0xbec44f811a821f 0xbec014811a831b) (w 0x6ac05e80c28053 0x6a05ec0c3060e 0x143a00dc0a90b2e 0x120a061c94702fe)) (q (w 0x126c16785190716 0x834061866282ff 0xc1c37a80410ba6 0x14942c881ab817a) (w 0x5fe0e2817f03ab 0x1114221817904f5 0x126c0ea41db88ca 0x16520efc17d114e))))) (q (q (q (q (w 0x1041ac820d126e 0x235423286f50dd6 0x10640ea849b0c12 0x77c18380bd001a) (w 0x32a0eac1f902fe 0x444107853d002a 0x6ac02080ff05c2 0x68c35386f50dd6)) (q (w 0x14ac2c886030c22 0x13dc05e84310a4a 0x65c0fc800d060e 0x446376817f03aa) (w 0x1d8c3f6892b0905 0x2a1c566892d01fa 0x144c40f81c309de 0x125451087a5009e))) (q (q (w 0xc1c088845d01ca 0x1844094404f817a 0xb4c00340fd8a56 0x76c51c88df0892) (w 0x1e44e817d10c2 0x112c16d8305082d 0x28e400588df0892 0x229a005c86103b6)) (q (w 0x5f4003800b0936 0x182424d8860800f 0x222413b400b9472 0x21fc20b817909de) (w 0x15bc23288610912 0x13c005800711aa 0x692088c307017a 0x464106815107f2)))) (q (q (q (w 0x7d4287800d1112 0x9dc4308463082e 0x223430384ef059e 0xc1c02781110292) (w 0x2352088c1f9017a 0x137c07e400b8016 0x21fc094c00d01fb 0x13c003841910c2)) (q (w 0x2f4183811103f2 0x126c09485128293 0x1c20c81110292 0xc1c0fc80bd009e) (w 0x2f418380070016 0x3f4446400b809e 0x444005800d0832 0x2f4183804f000e))) (q (q (w 0x3a4095400783f2 0x2e35386f50dce 0x7e405e85c7060d 0x149c13b4007800e) (w 0x1d3a004c0090056 0x73431a402b828a 0x64027c18f0aba 0x83c0dd81b70332)) (q (w 0x55c22784530602 0x18c437986f5048a 0x1a9c37786f109d2 0x1514292859103f2) (w 0x14ac308862709fa 0x173c47d40bd800e 0x1ce098807281d3 0x2ae44d282b30a79))))))) (q (q (q (q (q (q (w 0x1bac0658399002a 0x2c17d800d0b9e 0xb8437786a70862 0x295c08b820d0186) (w 0x2e29285910dea 0x198c00581190dd9 0x295c3e685d3041e 0x2f40fc86f501fe)) (q (w 0x2e0e285250b22 0x16740b081ed0af9 0x2c0648306802b 0x11dc17f400b8dea) (w 0x2aa42658069063e 0xebc1a8811280d3 0x26e1d0809a817b 0x32e35f84150c59))) (q (q (w 0x15207ec1870ac1 0x129c2748111809a 0x1bbc35384f70016 0x3f429586110c4e) (w 0x1bc418384fd0a8a 0x29c00a80070de6 0x56183800703f2 0x127c0bc80c3056d)) (q (w 0x11140bb89b30756 0x1642db411388ba 0x5422e81130846 0xc1c005800703f2) (w 0x46a005c6cd000f 0x180c024401582ea 0x16607b80410a4a 0x2c12b80010d15)))) (q (q (q (w 0x198c08e81248003 0x1ba42988a0d0572 0x3ac2ea864b00c6 0x1bb4375803d028e) (w 0x1a9c37786f50d16 0x6bc00082590046 0x3240004117884a 0x45e08b81198dea)) (q (w 0x4dc037810301ad 0x1a2c37686eb01d6 0x1ba417d86a70dde 0x412c802301ea) (w 0x35e08b843108ea 0x112416b813b0b81 0x22ec4a185bf0012 0x45c06b8421018e))) (q (q (w 0x2600082590046 0x150c09080af00f1 0x51c0d382ed0576 0x1ba435386ef0d16) (w 0x412c802301ea 0x18741bb40098012 0x1bc035825d04e2 0x3ac30781e700f3)) (q (w 0x1aa4045803d0f22 0x1a9c37784e9048a 0x3cc00484f7000e 0x14412c80010046) (w 0x23c26640c78d16 0x79c03c81f306be 0xf43c880eb0c1e 0x1a2c27482450dd6))))) (q (q (q (q (w 0x1c35386ef0dea 0x31c004800109ee 0x4da06bc119018f 0x3a4375825b0206) (w 0x1bb4075806b0dd2 0x1cc21882fb0dde 0x108c4a184fd0a8a 0x2406b81190002)) (q (w 0x3ce4eb84c481af 0x45e0eb8369075d 0x45c09e813b08d9 0x45e259802300a2) (w 0xebc28481b107c5 0x1a2a08cc4b3135a 0x238c18540d781ae 0x3ac031886d04ee))) (q (q (w 0x8340a780730522 0x1043018545047e 0x8429284fd0f22 0x1bd406b8001018e) (w 0xbf405385528043 0x6c40b640c78966 0x184c00780f30146 0xbf408b80c70232)) (q (w 0x2412c80010042 0x10940c680098d16 0x285c05240218002 0xe644df89470dd2) (w 0x127c4dc8a148147 0x18cc01b824f156e 0xc443258ab50146 0x1bbc3768581028e)))) (q (q (q (w 0x17c1cc80210d4e 0x8617d80010012 0x146a00ac2fb0029 0x12840b8858d150e) (w 0x108c3f788bb11be 0xde22e894d002a 0x2412c80010042 0x401480088043)) (q (w 0x29c2bb86188053 0x17c08b86b90052 0x24000825905f6 0x962051c0210053) (w 0x400480a30216 0x2c2010c68b0042 0x28e01b82fb0506 0x2184149875f0579))) (q (q (w 0xcdc17d805f11da 0x8c00480210146 0x96401b800104b2 0xa401bc0090002) (w 0x1f44fe80c08053 0x2284111815f135a 0xbc41ce80db010e 0x148411082af10c2)) (q (w 0x283c02e88d1112a 0x8c01b802908ba 0x8419b800104b2 0x40411940018012) (w 0x600386cd0002 0x1a2a003c3bf0989 0x2c12b8001053e 0x2651984c28003)))))) (q (q (q (q (q (w 0x2005c2470001 0x8d40004021890e 0xa611e80008047 0x201bc24b0001) (w 0x954000405d84a6 0x21e11d800080fb 0x2051c22d0001 0x76400040a5845e)) (q (w 0x30611b80008163 0x2063c8790001 0x253c00040d78aaa 0x3ce4a8800081b7) (w 0x2080c9230001 0x2724000410b89b6 0x4664248000822f 0x208ec5830001))) (q (q (w 0x16ec00041258b12 0x4ae2ed80008253 0x209dc1910001 0xe34000413d8706) (w 0x5264928000828b 0x522000c1dd0001 0x133203fc03700fe 0x2d4047809109e6)) (q (w 0xeec1d081bc811f 0x1a7434786990d42 0x8e011826c8293 0x18da0a8ca450ea5) (w 0x57e33986d50fca 0x26a023c3a1008d 0x16720b0c71915a2 0x5c29b40238046)))) (q (q (q (w 0x5b60d38543020e 0x1b6a0b8c23f01ed 0x53c50c821500b2 0x180c0db80730082) (w 0x5d61ad87c50a4a 0x5de1ea8475030a 0x5c428c81a909e9 0x1584066417182ee)) (q (w 0x41a066c1b70372 0x5d41ea414b8296 0x52c202417588ea 0x79c0da81828297) (w 0xf540e8804101d6 0x7241f1808b02d6 0x8fc014800102fa 0x1f140ba813101ee))) (q (q (w 0xf41ad80270c1e 0x12b20bac171084a 0x65c245814102e6 0x22c0cd84f50a32) (w 0x3ac000806f00d6 0x1cc11f81e7029e 0x149430180f70082 0x9c1ea835b0f8a)) (q (w 0xa20b8c17102ea 0x9d400640298392 0x1584066801f1146 0x4045825082eb) (w 0x5e60c281b502ef 0x16442e980ff02ea 0x1e4402081e7047e 0x9ac037814701f6))))) (q (q (q (q (w 0xd6c3e2807309fa 0x5d62928603029e 0x3bc21a86ab00f1 0x6dc2928603095a) (w 0x4b2077c35b0f8a 0x67c0a08155016e 0xd6c3e281b701de 0x1ac3c8804103ce)) (q (w 0x180c0a784fd04d6 0x340b581790a4a 0x228c0be86d513a2 0x1bc0ba86db0da2) (w 0x13dc21280fb04d6 0x17342a184fd02e2 0x1cc01e860f034e 0x79c11f835b0f8a))) (q (q (w 0x180c0a787910082 0x15ac53240ef8a4a 0x158407f81758332 0x3bc34c868902ae) (w 0x1f14039859108ea 0x1e4402081e706b6 0x3be2928603029e 0x107c197803b0111)) (q (w 0x340e08a8900a2 0x19ac00f86550816 0x3ec0c28561019a 0x13f41358063028e) (w 0x53c1ad87c500e6 0x14942c885d30c06 0x5040ab813e803f 0x22c0cd82510be2)))) (q (q (q (w 0x13dc07f801f0002 0x79c11f859102e2 0x1bc07787910082 0x1cc27e826b00d6) (w 0x180c0a7835b0f8a 0x24c0b1401f8a4a 0x429b86d5030a 0x1e4045808f03e6)) (q (w 0x9ac00f84f30dba 0x183c27e817109ee 0xd6c3e28073007a 0x1e4402081e7047e) (w 0x3bc2928603029e 0x61400c8176803f 0x55c2b085e301fe 0x7c34c86890d36))) (q (q (w 0x8fc0f3814f01de 0x1f143c8804100e6 0x14941ad85910c06 0x83c12881c6803f) (w 0x5ac05f8a4f03e6 0x5f43998ad9001a 0x52c1ff806f1146 0x14ac2a187c50a7e)) (q (w 0x1b0421281a706b6 0x1d3c36f869d0e8e 0x44201dc01f0fb2 0x183c3e285eb01fa) (w 0xac3aa803d06b6 0x1d1c36f874f0076 0x5c427b801f0d82 0x72c1078200803f)))))))) (q (q (q (q (q (q (w 0x125405285188057 0xee00f84251076 0x1e61ad87c50ac1 0x6643a581510099) (w 0x4c402a81c70f9a 0xd6c2f584a700f2 0x1d4a044c52b0c22 0x3be04480cd8f9a)) (q (w 0x39a088c16f0821 0xcec1864151836a 0x3ec13586d100c6 0x4440a8843d04f2) (w 0x13cc36e826f0c92 0x3bc35186d90db6 0x3be1ad85eb09fa 0x80411f81850051))) (q (q (w 0xe1c05081570222 0x1a6434486a10d36 0xec295853f01de 0x3ec08d4029803e) (w 0xbe0e7802f0986 0x195c4c68ab50e25 0x3f4215804c8077 0xec02a841b15be)) (q (w 0x4c42f1807100ca 0x1f1427b84a70ac2 0x14ac308835b0bd6 0x1c441d684088077) (w 0x179c1378655156a 0x39401d86bb0e86 0x3ec01f403b89fa 0x28aa01dc03b0026)))) (q (q (q (w 0x13dc017803b01ca 0x7e00f84250052 0xa60d385430295 0xa6c1428173149d) (w 0x55c418843908b6 0x1cc3a58250805f 0x3fc103809301ee 0x3405f84d10f9a)) (q (w 0x784014815700de 0x16440d38543003e 0x14fc1ad87c50a4a 0x7c07980cd0a56) (w 0x8440ba81b68053 0x55c01dc79114ae 0x1a1434b86990d3a 0x164400f81e10052))) (q (q (w 0x11d41ad87c50a4a 0x144422684ac8053 0x1b8c52084f10916 0x83436c86a30092) (w 0x1b7c3c88a57007f 0x11d401486db0026 0x14943018591003e 0x62414d80ba8053)) (q (w 0x53c0a18adf03a6 0x84425281b705f6 0x4341ea8a5700e6 0x180c2c8800b0afa) (w 0xd6c2f587c50a4a 0x15f43a9404d82ae 0x1e4452b8215047e 0x14942c8804d0e9e))))) (q (q (q (q (w 0x81c04884cc809b 0x178c00c818f039a 0x55c56f8453036e 0x1a6434e869b1026) (w 0x1f140f0804d0d2e 0x184429f835b0bd6 0x2a8c042404d8a56 0xcfc0da82790622)) (q (w 0xd6c2f58459116e 0x15f4371409180c6 0x3ac11f82ad0122 0x1b7c27986dd0f22) (w 0x1a8c36c86db0d12 0xa600f8029009a 0x13601482a3003d 0x332050c0b501a5))) (q (q (w 0x97a05ac01f01e6 0xbc20d818b0332 0x6742b685ad0be6 0x28403780710326) (w 0x4c427b8157094e 0x2240a684c3008a 0x14942c880790bc6 0x14ac29f835b0bd6)) (q (w 0x134014801f016a 0x61c0478154805f 0x1dc0dd84050312 0x14ac308835b0f8a) (w 0x11fc0a881d2808b 0xc2c18682b904f2 0x18c15688830676 0x17e427e81e1008a)))) (q (q (q (w 0x1a2436d86d906b6 0x13401786dd09e6 0x146200fc01f0052 0x109441d84950182) (w 0xbe1d685368053 0x13600f804581ba 0x1a740e780a91455 0x1f1429f802b0076)) (q (w 0x14941ad852b0b22 0x55c34b868508ea 0x136212804d0d32 0x2bc0cd858b043d) (w 0x27440b5800d016e 0x1e440f38049007e 0x41c0be806b0082 0x14dc0b685430c06))) (q (q (w 0x37421281a70a4a 0x1a2436c86a308ea 0xa436f86db0026 0x13a014c04d003e) (w 0x643e6805502e6 0x14ac3138adf0c22 0x55c01585e1030e 0x15140dd84fd0b0e)) (q (w 0x1a6c409815709fa 0x11434c86850d2e 0xdda00cc029003e 0x1e440fe81e70122) (w 0x1844292859114ae 0x17c077403f8a56 0x4c279803f0dbe 0x6b436886dd0db6)))))) (q (q (q (q (q (w 0x23c12e861d0af6 0x41c29586110a6e 0x13f42ad801f01ba 0x6434486a30052) (w 0x3fc0a782508033 0x149430185910f22 0x78c00fc4fd0a8a 0x1bc0508207040a)) (q (w 0x13f42a280730b0e 0xb1413c80608053 0x11ec15c82e7061e 0xf601e85f5010a) (w 0x149430181810449 0x72c10784ec807f 0x64c2d8803d04d2 0x1c4037806b00c6))) (q (q (w 0xf60a981b50206 0x6fc1bd82990365 0x25435584ed0726 0x123c246803d0126) (w 0xa40da814f007e 0x69c2e685250c06 0x40c27e854500e6 0x4dc090873c8053)) (q (w 0x3a4399803f958a 0xa417b83d51286 0x1c42118431001a 0x40c27e854500e6) (w 0x502014c019005e 0x19da022c5f1027e 0x37c385800100fe 0x11412e812d0116)))) (q (q (q (w 0x3fc107823f0afa 0x3e452b87cd0f22 0x1644038870f0e2a 0x1cc2ad85250c06) (w 0x40c06e84fd0a8a 0x13611c80448003 0x250c074820f0e62 0x295c3e6879101fe)) (q (w 0xa43aa8745094a 0x10c4039802f0002 0x164403784230032 0x13f42a285250c06) (w 0x1d2c0c781b68003 0x81401582150422 0xcec0cf82248053 0x71c006865d007a))) (q (q (w 0x1bc01481b50f9a 0x13f42c3854500ca 0xa608184230226 0x13b455581f11055) (w 0x40c014809301be 0xa6211811300ca 0x4c4099812f1085 0x161c2a2802f0052)) (q (w 0x1f3438c402989fa 0x129201ec0710057 0x4089803d0052 0x108c00c85250b22) (w 0xa61d684048003 0xa2027c09d0375 0xa8434a40018002 0x6e432281870246))))) (q (q (q (q (w 0x174c3e680690cbe 0x10c430185910d0a 0x13f42a285250032 0x1a7434d81a70b7a) (w 0x7ec02d405f8002 0x6ec027869300b7 0x9c52b894301d2 0x1a7402f868f0d22)) (q (w 0x14942c884230032 0x13e00084fd0a8a 0x42118113081d 0x13e027805f8032) (w 0x197c091809907ed 0x1a7429285910ba6 0x13c030c68f0c9a 0x7a034c00100be))) (q (q (w 0xe5c00b81ff0172 0x30c1ac82bd04f2 0x197c106820f0d26 0x174c52b894301d2) (w 0x1a740348691004e 0x1734027806300be 0x1a1429281a70b22 0x621180190002)) (q (w 0x1b6434480e709f9 0x3aa00fc001002f 0x1a92027c6d90d46 0xe4442f83510232) (w 0xc343f2827901b2 0x44c19d8a6b082e 0x1a2444180630846 0xab400681a70b9a)))) (q (w 0x40098019003e 0x56c15a826280bf 0xc41688323008e 0x272c10d81230dae) (w 0x79c36c86a30dc6 0x23c0410f22 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1053942378966966327),(1,581898014790249665552722419734),(2,1058472921126355058),(3,136904298406002),(4,136905372188702),(5,1548469),(6,1491030),(7,14161666199),(8,8892389116447519326322),(9,119309226369078),(10,136905372819663),(11,100066161770510),(12,126456052301939),(13,596758434229425259153239506999),(14,1121515066619011186),(15,1053942378966966286),(16,98415552807026),(17,136904365531250),(18,1058472916629209118),(19,1117024661198323742),(20,100059249369102),(21,136353266909239),(22,3948067152569081389070),(23,100059249369114),(24,66528037576784),(26,132505849405495),(27,1548445),(29,6491118823108328469596262889734178),(30,1117005960976785423),(31,21924955538573066349443859741740014562435697696790),(32,925752),(33,767557282543071781576851505167),(34,67133478011012160742839832920686133282),(35,479158782891460130907487475783269119082527),(36,7464226349789387355821755966365730),(37,19109802627395240610011181250073182242),(38,33615875857147258489749970348750086727150963220486),(39,100059182260238),(40,14698537099),(41,4464621029226963460152),(42,56),(43,9187564043224971616371),(44,5030631847935060661167373981351970),(45,616528899539132563411028992022),(46,183),(47,1085496165271847027),(48,8855364983768932925455),(51,9150670557277851033714),(54,30788406165518),(57,2474019),(58,1085484072321990798),(59,344078),(61,1121458986962133071),(62,159),(64,299615645240526346702414929947),(65,8080218893171848110102),(67,1466523),(70,465522895143708307142464802077541291606022),(75,116560246309013),(77,66526963753016),(78,3691307031),(79,871582330806962871306946273334),(81,1548467),(82,1548459),(83,15705358563),(85,8080137822880460431374),(86,74962292993527333614665785),(88,12013690994),(89,34155844189825563764211740),(94,9187280252119097729046),(97,1121523314499977369),(98,8671010155020405497970),(99,15772377293),(100,16711041137),(101,5030634338627653627928227592732786),(103,136904366047346),(104,132506386399347),(106,62568626216797436125634582),(107,120410080436338),(109,1925293),(112,132506922721335),(114,1974445),(115,238050978553870),(117,54977863344142),(118,1974507),(120,8671010166567827783815),(121,2039989),(122,129207314800774),(123,136355549462588),(124,1117024662809133134),(127,21475287081),(128,1933467),(130,15975393834818532007958),(132,157232243326990),(133,124259512524914),(135,86446867058562753167286303),(137,1121528813870399670),(138,123707273224246),(139,6973688968326947758134),(142,136904365744242),(146,68312389301861840631775286),(148,15168086130),(149,14698045554),(150,14943150779228225789974),(154,1040430481513177223),(156,8670983144970668073074),(157,129207784521867),(158,15235260584),(162,16376422568),(163,54977863344145),(164,5030631862445306753812415889727518),(167,24696987749),(172,8671005666267541217487),(174,1085494517749325969),(175,74961665939336815505580086),(176,9150512902145244323918),(178,1040455772025569414),(179,126456253825191),(180,1121515068162900152),(190,15772434605),(202,129206643695786),(208,132506923524303),(211,428),(244,100066162573335),(245,1824012830304206920),(247,1121525514395394162),(260,123157516582966),(261,1121520566727778418),(275,16644489368),(280,65289410679054060817121415),(289,1058449278739808310),(302,1823976542863245327),(307,36574212409954727766007896),(310,16711647346),(311,1950113616514768913),(318,1040445326866129038),(320,36574212409954727766007895),(323,12027736552154121953286),(326,708176661627978257237413388319),(341,8855364996965891448886),(342,927841589400092687),(344,71032915311551844737204338),(357,1121525514999611506),(358,96723216239727610552565838),(370,136354475720800),(375,1085481323139833991),(379,1080950781652107279),(380,120410818887794),(405,226506979418189),(414,508963939007791184),(417,127243907139973097386860582),(425,32987429421073),(429,424),(458,27505128679287941501263894),(470,100059249369111),(476,1121520564110164082),(477,1116992773749678110),(478,1117024661197946937),(487,1116992772810154000),(490,136355549462640),(497,98968060395688),(506,3579064711049407315982),(507,1008919576832638991),(511,1080977170870697999),(514,2080555022),(516,5301854230),(519,136351656951838),(522,12147990642),(526,503637843795665278203456558679590902759458),(527,75264487762128769931346074),(528,129208120270962),(529,15705333875),(565,1085481323140030609),(593,36574175471421786637852686),(597,12617969311018801094687),(598,202317723697256),(601,16712114290),(602,136903694557298),(604,1121515066552057970),(610,16711876722),(616,1288077325875011610),(622,30788406132750),(638,432),(642,66526963753040),(657,1058473471284658290),(658,413),(661,420),(662,124259109585010),(671,3449143),(673,3514655),(674,3547439),(678,9187564036628237844594),(680,3383583),(685,3547423),(702,16711647413),(703,3383607),(706,986400482003206258),(718,136904365719666),(723,3318087),(727,136905036890226),(730,124256962101362),(739,1121525515335155826),(740,3449175),(742,3514711),(744,2066283055127776673814),(758,3579078221848289452046),(767,114363101986887),(776,3449203),(778,136904365981810),(779,136904768684146),(791,14295728242),(806,113260302041103),(850,819735405792378934),(853,12618090908207934595091),(855,927840490828922958),(936,9150670554528199868616),(951,1058459725644046478),(968,925756),(980,20892801482766),(983,1035927979517337616),(984,3514721),(992,120410416455834),(994,3481903),(997,3579060194257251123231),(998,991287),(1004,1080990366620844071),(1010,1117015865104736310),(1013,136354475016247),(1014,16175161532),(1035,9150670557827942449320),(1039,101716705247376),(1089,819734300642762767),(1102,129207784661197),(1105,129207314800794),(1116,1121523315976634537),(1128,1121528814205984976),(1131,134156526633164),(1135,98967590600871),(1154,1121528814205984944),(1163,1085496717980950733),(1168,127008761258150),(1174,136903225057464),(1185,1121523315976560841),(1239,1035941176207327271),(1256,819754099772031030),(1264,7637771781922016583734),(1277,1035951071812124711),(1279,13758857389),(1292,1117019163639873575),(1301,1085462078800461854),(1318,43433259687958),(1323,21475762232),(1333,1040445877024596103),(1336,113813010571345),(1374,1058470171474780360),(1377,1085496718316085393),(1384,1117005969499996217),(1386,1121530463137374361)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x13bc4e889ff04ed 0x250c45c850b0afa 0x1e44106823f008e 0x177402f86df0082) (w 0xab4441800d0a4a 0x4c344801f00c6 0x600c84230002 0x407280e11455)) (q (w 0xec0fd841c803f 0x16442a286110332 0x14ac03b8211041e 0x15429284fd0f22) (w 0x1a1423a84310f9a 0x1a7400c80010d2e 0x7c030405f803e 0x3c407a406180be))) (q (q (w 0x1a4404e805a80d3 0x83c2c885450076 0x15429284fd004e 0x18c03080690d26) (w 0x1a5c00f869d00be 0x6400084750d0a 0x15442c882cc803f 0x7c1d681090812)) (q (w 0x2b0c35740278002 0x1c432687ed0016 0x39400f8019004e 0x2940ca40278002) (w 0x13bc068892d04ee 0x234402b8513103e 0x12540138113120a 0x9e00c800101ca)))) (q (q (q (w 0xf402bc029003d 0x31c385403d803e 0x114332812d0186 0x8341088213041e) (w 0x1e44301855b0206 0x149427e802f0082 0x1ab438784f70862 0xf402b83ff00e2)) (q (w 0x7c00c8001004e 0x1aac14384aa804f 0x1142d3825d06ba 0x15143018073029e) (w 0x1494108820f0b9a 0x1043c881a709fa 0xfc017403d80de 0x1b0405f82fb0862))) (q (q (w 0x1a401e82f70e66 0x3400a802900c6 0x64000843109ee 0x5601382fb003e) (w 0x15c1ea87cd0079 0xbec00f80190862 0x3b40068015004e 0xab402740158002)) (q (w 0x9e00a801f8d12 0x8343b7827d02d1 0x3ac02a80631106 0x1a8c3448013004e) (w 0x6400080150db2 0x5e00a80168053 0x1f9402581170a31 0xf600686a30dae))))) (q (q (q (q (w 0xfe0d387b1008d 0x125419d84170079 0x1a436a803f0dbe 0x3400b80631106) (w 0x1a24014802705f6 0x423a80150026 0x1922000c0190862 0x39c2f24013828e)) (q (w 0x10b42568746802b 0xb5c09d40178856 0x1f402e80008033 0x1408582b08003) (w 0x3e2013c0010842 0xa600080250812 0xee201ec10509f9 0x28c136403f828a))) (q (q (w 0x248409a8164808f 0x14b40be8abd0512 0x402e84210b6a 0xf8c14780c48097) (w 0x4a400c817d0042 0x6600084210096 0x1a2434a801b0d41 0x11c05e401b892a)) (q (w 0x7a400684c50732 0x174113800100ba 0x11e3e088d68043 0x9dc2c2808705f1) (w 0x4043e0404b8002 0x82027c04b093e 0x414388402180fa 0x15e00084fd0812)))) (q (q (q (w 0x16e50c800313f5 0x171a01ec0010079 0xfd202fc00100ba 0xab436882ab0102) (w 0x1b5c37187e50dbe 0x148c13c8029017e 0x12c49088df02f6 0x640be889d0252)) (q (w 0x340008421004a 0x245c00882768097 0x12c00084210216 0x16ba008c05d00be) (w 0x12d425c813d093a 0x760108001003a 0x8400082cb03de 0x27ec1fb87a88097))) (q (q (w 0x1c44d7405f8d2a 0x2932030c7cb09ba 0x1a7438a87d9017e 0x1de02e804a80d3) (w 0x2b4410a8a191499 0x3405f805f00c2 0x17c0a4869480bf 0x17e03b8011001a)) (q (w 0xab415584a30019 0x1b8c36f86d10db6 0x1dc008805f0dae 0x1644107803a80bf) (w 0x15442e887c50077 0x1b243ad80dd0aae 0xc451810f0e96 0x16c17280bf08ea)))))) (q (q (q (q (q (w 0x1a82001c00d017e 0x1a5434c869d00a6 0x29c419e40538776 0x1b7c36d86a5089e) (w 0xc36b86e30fca 0x14406b800d00a6 0x44000805f05a6 0x2fc02b400380ee)) (q (w 0x6a008c011001a 0xc00680110776 0xc0d0801f00ee 0x10c268400380ba) (w 0x42a8857f0023 0xf439c401b817e 0x1cc0f58044803f 0x1f141cf839b002e))) (q (q (w 0x84410786030656 0x1e44292835b01aa 0x10e05f84310082 0x15d429f85430021) (w 0x4605f80010ae2 0x94014c0bf0051 0x11600680190002 0x1f9415585ed0165)) (q (w 0x1b5c36886d5055a 0xc02286a30db2 0x12c00c8001004a 0xc01486de8007) (w 0x940258019001a 0x293438c40038002 0x26bc10240259432 0x13742c880710afe)))) (q (q (q (w 0x96012821514ae 0x1f2c00d80110075 0x1b2450c87410f52 0x1f3405f874b0ea6) (w 0x12c0018475001a 0x1b6c02c86e28023 0x11d400886a30db2 0x164a008c04b0006)) (q (w 0x295c0ab844f0686 0x1a241dd86990d42 0xc02580010022 0x3b402e804b07aa) (w 0x400e82ca8007 0xc008c021077e 0x6600c80268037 0x125403381c3102d))) (q (q (w 0x6401081230002 0x2fc0128068803b 0x40ac8138804b 0xc7c25140278032) (w 0x1b6c32486df0da2 0x9c32680250dc6 0x3406d8019003a 0x6c00180210246)) (q (w 0x1ea410a8a188033 0xe54321401d89ba 0x9632887af079e 0x2fc01280650039) (w 0x84091811f001a 0x6c00c8001000a 0x124121401d8006 0xd4c036860d047e))))) (q (q (q (q (w 0x48c324888304de 0x1b6435184750042 0x19cc07186db0dc6 0x1400e86d5022a) (w 0xc000801b0032 0xc008840e800b 0xfa001c05d000a 0x407984b315aa)) (q (w 0xf042a640058042 0x8401a86150972 0x11a008c001023a 0xeb402b80010966) (w 0x1405380010046 0xc00280a70022 0xcc4f081268023 0x8c4145803902ce))) (q (q (w 0x107c00781250782 0x2c404b86d100a2 0x167430a802300f6 0x29c10586d70042) (w 0x3e36f80010006 0x4007803704d9 0xf042338616801f 0x8400086150a9a)) (q (w 0x4400280a7001e 0x4067400f8006 0xc0078005014e 0xab401686d0800b) (w 0x1a7400080c8801f 0x3e2002c0050012 0x20c20483bd0086 0x1fac00680bf00aa)))) (q (q (q (w 0x1bc026802e8013 0x3ac07f8737041e 0x3dc21887cd0082 0x149430180170b22) (w 0xf541ad87c500e6 0x27a004c0050012 0x4636c82ad002a 0xf3c535812b0d49)) (q (w 0xc410481470622 0x4006801100a2 0x1b8c36b86d90d46 0x4600486df000a) (w 0x1bc03585ff0119 0x14ac07585c900c6 0xc8c190800d0fca 0x1b5401883110556))) (q (q (w 0x1b5c37186df0022 0x1400486a30db2 0x460b0870c8013 0x13c139828900e9) (w 0x102420280630022 0x24002800d017e 0x56204802a8023 0xf3c39b80cb0519)) (q (w 0x69c02a8543042a 0x5403280e50002 0x4400680bf080a 0x2b2008c009000a) (w 0x3940ae89d10016 0x26c0a38311079e 0x24000800d0a0a 0x1b8c36b86d90d46))))))) (q (q (q (q (w 0x1d4a004c011000a 0x7c05f8083007a 0x14004800d017e 0xab405586d08017) (w 0x2c00680090db6 0x1d4417786a48023 0xc4436f812b0216 0x51c28282670c92)) (q (w 0x343f2801100a2 0x1b6436b86e30db6 0x29c000800b0d46 0x2e00280090006) (w 0x15408282150ea5 0x427e800d017e 0x2742008c0050012 0x1054317875108d6))) (q (q (w 0xdc36f831101ca 0x57c1408505001e 0x1b6c0a38649001a 0x1b5c36e86e30daa) (w 0x400886a30db2 0x2c00280090006 0xe02e8005081e 0x60108001000d)) (q (w 0x1635186d90025 0x101403283cf00a9 0x84091800d017e 0x48c00280030002) (w 0x103a002c0030042 0x17400180050002 0xfa 0x0)))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h23 h24 h29 h32 h55 h59 h61 h80 h95 h96 h97 h107 h110 h114 h125 h126
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1363 u31 31) u59 59),(R u63 Z2396 63),Z3823⟩,⟨(R (R Z377 u16 16) u24 24),Z1764,Z2736,Z3958⟩,⟨Z724,(R Z1983 u55 55),(R Z3096 u59 59),Z4091⟩,⟨(R u82 Z1009 82),(R u98 Z2151 98),Z3575,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z115 65),Z1424,Z2525,Z3854⟩,⟨(R u65 Z450 65),(R u34 Z1813 34),(R u126 Z2794 126),Z3979⟩,⟨(R u80 Z818 80),Z2025,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R Z4118 u107 107)⟩,⟨(R u18 Z1095 18),Z2229,Z3635,(R u18 Z1095 18)⟩⟩,⟨⟨(R u1 Z199 1),(R u32 Z1512 32),Z2636,Z3895⟩,⟨Z536,Z1867,(R (R Z2910 u119 119) u128 128),Z4009⟩,⟨(R u18 (R Z900 u2 2) 18),Z2053,Z3335,Z4139⟩,⟨Z1227,Z2269,Z3689,Z1227⟩⟩,⟨⟨(R Z298 u66 66),(R u32 (R (R (R Z1631 u16 16) u24 24) u31 31) 32),Z2680,Z3923⟩,⟨Z620,Z1905,(R Z2990 u62 62),Z4047⟩,⟨Z953,Z2088,Z3491,Z953⟩,⟨Z1288,(R (R (R Z2326 u110 110) u111 111) u125 125),Z3762,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u95 Z1378 95),(R u63 Z2402 63),Z3830⟩,⟨Z402,Z1778,(R (R Z2752 u119 119) u125 125),Z3964⟩,⟨(R (R Z749 u16 16) u31 31),(R Z2006 u111 111),(R (R Z3119 u123 123) u128 128),(R Z4103 u107 107)⟩,⟨(R u23 Z1039 23),(R u98 Z2163 98),Z3582,(R u23 Z1039 23)⟩⟩,⟨⟨(R u65 Z126 65),Z1440,(R u34 (R u18 Z2551 18) 34),Z3863⟩,⟨Z512,(R u98 Z1827 98),Z2871,(R Z3986 u29 29)⟩,⟨(R (R u80 Z828 80) u96 96),Z2034,(R u63 Z3272 63),(R Z4122 u107 107)⟩,⟨(R u82 Z1109 82),Z2235,Z3644,(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z211 1),(R u126 Z1535 126),(R (R Z2645 u119 119) u123 123),Z3901⟩,⟨(R Z561 u107 107),Z1880,(R (R Z2934 u59 59) u61 61),Z4013⟩,⟨(R u82 Z906 82),Z2057,Z3359,Z4147⟩,⟨Z1235,(R Z2273 u107 107),Z3719,Z1235⟩⟩,⟨⟨(R u23 Z310 23),(R u34 (R u1 Z1669 1) 34),Z2691,Z3931⟩,⟨Z633,(R u34 Z1916 34),Z2995,(R (R Z4054 u29 29) u107 107)⟩,⟨(R Z966 u87 87),Z2109,Z3505,(R Z966 u87 87)⟩,⟨(R u18 Z1303 18),Z2331,Z3787,(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨Z88,(R u32 Z1399 32),(R Z2459 u16 16),Z3837⟩,⟨(R u1 Z421 1),(R (R Z1794 u97 97) u107 107),(R Z2778 u62 62),(R Z3970 u107 107)⟩,⟨(R u95 (R u80 Z758 80) 95),Z2011,(R Z3123 u128 128),Z4108⟩,⟨Z1069,(R Z2191 u59 59),Z3614,Z1069⟩⟩,⟨⟨(R u65 Z130 65),(R u95 Z1476 95),Z2594,Z3875⟩,⟨Z521,(R u98 Z1837 98),(R (R Z2884 u24 24) u55 55),(R Z3995 u107 107)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2042,Z3318,Z4128⟩,⟨(R u82 Z1120 82),Z2242,Z3665,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1547 u96 96),Z2653,Z3908⟩,⟨Z574,Z1887,Z2948,Z4038⟩,⟨Z917,Z2064,Z3460,Z4155⟩,⟨(R Z1260 u29 29),Z2294,Z3726,(R Z1260 u29 29)⟩⟩,⟨⟨(R u23 Z320 23),(R u98 Z1735 98),(R Z2697 u114 114),Z3938⟩,⟨Z660,(R u98 Z1937 98),(R u126 Z3004 126),(R Z4059 u29 29)⟩,⟨(R u18 Z984 18),Z2117,Z3539,(R u18 Z984 18)⟩,⟨(R u82 Z1323 82),Z2344,Z3799,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u32 Z1407 32),Z2488,Z3842⟩,⟨(R u65 Z441 65),(R u34 Z1801 34),Z2783,Z3975⟩,⟨(R u80 Z810 80),Z2017,(R (R u126 (R (R Z3227 u110 110) u125 125) 126) u128 128),Z4112⟩,⟨(R u18 Z1081 18),Z2223,Z3619,(R u18 Z1081 18)⟩⟩,⟨⟨Z176,(R u95 Z1484 95),(R (R Z2616 u55 55) u59 59),Z3883⟩,⟨Z528,Z1852,Z2904,Z4003⟩,⟨(R u82 (R u65 Z862 65) 82),Z2046,Z3325,Z4135⟩,⟨(R (R (R (R u23 Z1153 23) u24 24) u31 31) u55 55),Z2265,Z3683,(R (R (R (R u23 Z1153 23) u24 24) u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z238 65),(R (R u95 (R Z1600 u87 87) 95) u96 96),Z2671,Z3914⟩,⟨(R u80 Z608 80),Z1898,(R (R Z2961 u123 123) u125 125),Z4042⟩,⟨(R u23 Z936 23),Z2076,Z3465,Z4162⟩,⟨Z1280,(R Z2302 u61 61),Z3745,Z1280⟩⟩,⟨⟨Z341,Z1746,(R (R Z2721 u55 55) u61 61),(R Z3950 u107 107)⟩,⟨Z671,(R Z1955 u110 110),Z3091,(R Z4063 u29 29)⟩,⟨(R u82 Z998 82),(R u34 Z2128 34),Z3559,(R u82 Z998 82)⟩,⟨Z1341,(R u63 Z2388 63),Z3806,Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1364 u31 31) u59 59),(R u63 Z2398 63),Z3826⟩,⟨(R (R Z378 u16 16) u24 24),Z1766,(R (R Z2747 u119 119) u125 125),Z3959⟩,⟨Z735,(R Z1984 u55 55),Z3111,Z4095⟩,⟨(R u82 Z1011 82),(R u98 Z2152 98),Z3577,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z117 65),Z1429,(R (R Z2537 u97 97) u114 114),Z3858⟩,⟨(R u65 Z452 65),(R u34 Z1814 34),(R u126 Z2799 126),Z3983⟩,⟨(R u80 Z821 80),Z2028,(R u63 Z3269 63),(R Z4119 u107 107)⟩,⟨(R u82 Z1103 82),Z2230,Z3639,(R u82 Z1103 82)⟩⟩,⟨⟨(R u1 Z205 1),(R u32 Z1514 32),(R (R Z2641 u119 119) u123 123),Z3896⟩,⟨Z541,Z1872,(R Z2911 u128 128),Z4010⟩,⟨(R u82 Z901 82),Z2054,Z3337,Z4141⟩,⟨(R (R Z1229 u87 87) u96 96),(R Z2270 u107 107),Z3703,(R (R Z1229 u87 87) u96 96)⟩⟩,⟨⟨Z300,(R u34 (R u1 Z1663 1) 34),Z2681,(R Z3924 u29 29)⟩,⟨Z622,(R u34 Z1906 34),(R Z2991 u62 62),Z4048⟩,⟨Z963,Z2096,Z3493,Z963⟩,⟨(R u18 Z1290 18),(R (R Z2327 u110 110) u125 125),Z3763,(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1391 u123 123),Z2435,Z3831⟩,⟨Z406,Z1779,Z2753,(R Z3965 u29 29)⟩,⟨(R u80 Z752 80),(R (R Z2008 u111 111) u119 119),(R (R Z3120 u123 123) u128 128),Z4104⟩,⟨(R Z1048 u29 29),(R Z2166 u110 110),Z3586,(R Z1048 u29 29)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1441 u96 96),(R u34 (R u18 Z2557 18) 34),Z3864⟩,⟨Z516,(R u98 Z1828 98),(R Z2880 u55 55),Z3991⟩,⟨(R (R u80 Z829 80) u96 96),Z2039,(R u63 (R u32 Z3273 32) 63),Z4124⟩,⟨(R u82 Z1113 82),Z2236,Z3649,(R u82 Z1113 82)⟩⟩,⟨⟨(R u1 Z212 1),(R u126 Z1536 126),(R (R Z2646 u119 119) u123 123),(R Z3902 u29 29)⟩,⟨(R Z563 u107 107),Z1881,(R (R Z2935 u59 59) u61 61),Z4014⟩,⟨(R u82 Z907 82),Z2059,Z3392,Z4149⟩,⟨Z1239,(R Z2274 u107 107),Z3721,Z1239⟩⟩,⟨⟨(R u23 Z314 23),(R u34 Z1719 34),Z2692,Z3934⟩,⟨Z653,(R u34 Z1917 34),(R u126 Z2997 126),(R Z4055 u29 29)⟩,⟨Z970,(R (R Z2112 u97 97) u107 107),Z3517,Z970⟩,⟨(R u82 Z1316 82),Z2333,Z3789,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u32 Z1400 32),(R Z2460 u16 16),Z3839⟩,⟨(R u1 Z423 1),(R (R Z1796 u97 97) u107 107),(R Z2779 u62 62),Z3971⟩,⟨(R u80 Z804 80),Z2013,(R (R u126 (R (R Z3224 u110 110) u125 125) 126) u128 128),Z4109⟩,⟨(R Z1070 u87 87),(R Z2193 u59 59),Z3616,(R Z1070 u87 87)⟩⟩,⟨⟨Z139,Z1478,Z2598,Z3880⟩,⟨Z522,(R u98 Z1839 98),Z2897,(R Z3996 u107 107)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2043,Z3319,Z4129⟩,⟨(R u82 Z1121 82),Z2249,Z3670,(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u127 (R u95 Z1592 95) 127),Z2654,Z3909⟩,⟨Z575,Z1892,Z2958,(R Z4039 u107 107)⟩,⟨(R u23 Z922 23),Z2065,Z3462,Z4156⟩,⟨Z1265,(R Z2297 u61 61),Z3733,Z1265⟩⟩,⟨⟨Z330,(R u98 Z1736 98),(R Z2699 u114 114),Z3944⟩,⟨Z663,(R u98 Z1938 98),(R u126 Z3010 126),(R Z4060 u29 29)⟩,⟨(R u18 Z985 18),(R u34 Z2119 34),Z3540,(R u18 Z985 18)⟩,⟨(R u82 Z1325 82),(R Z2354 u62 62),Z3800,(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u32 Z1412 32),Z2499,Z3847⟩,⟨(R u65 Z443 65),(R u34 Z1802 34),(R u126 Z2787 126),Z3976⟩,⟨(R u80 Z812 80),Z2019,(R u126 (R (R Z3228 u110 110) u125 125) 126),(R Z4114 u107 107)⟩,⟨(R u18 Z1083 18),Z2224,Z3620,(R u18 Z1083 18)⟩⟩,⟨⟨Z185,(R u95 Z1485 95),(R (R Z2619 u55 55) u59 59),Z3884⟩,⟨Z529,Z1854,(R (R Z2906 u119 119) u128 128),Z4005⟩,⟨(R u82 (R u65 Z864 65) 82),Z2047,Z3327,Z4136⟩,⟨(R (R (R (R u23 Z1154 23) u24 24) u31 31) u55 55),Z2266,Z3684,(R (R (R (R u23 Z1154 23) u24 24) u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z239 65),(R u32 (R (R (R Z1627 u16 16) u24 24) u31 31) 32),Z2673,Z3915⟩,⟨Z615,(R Z1900 u97 97),(R Z2963 u125 125),Z4044⟩,⟨Z941,Z2077,Z3467,Z4163⟩,⟨Z1282,Z2320,Z3756,Z1282⟩⟩,⟨⟨Z344,Z1751,(R (R Z2722 u55 55) u61 61),Z3952⟩,⟨Z681,Z1958,(R Z3092 u59 59),Z4079⟩,⟨(R u82 Z1000 82),(R u34 Z2131 34),Z3560,(R u82 Z1000 82)⟩,⟨Z1343,(R u63 Z2390 63),Z3809,Z1343⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1366 u31 31) u59 59),(R u63 Z2399 63),Z3828⟩,⟨(R u80 Z384 80),Z1768,(R (R Z2748 u119 119) u125 125),Z3961⟩,⟨(R (R Z747 u16 16) u31 31),Z1985,Z3112,Z4097⟩,⟨Z1023,(R u98 Z2157 98),Z3578,Z1023⟩⟩,⟨⟨(R u65 Z118 65),Z1430,(R (R Z2538 u97 97) u114 114),Z3860⟩,⟨(R Z509 u66 66),(R u34 Z1815 34),(R Z2802 u114 114),Z3984⟩,⟨(R (R u80 Z824 80) u96 96),Z2029,(R u63 Z3270 63),(R Z4120 u107 107)⟩,⟨(R u82 Z1107 82),Z2232,Z3641,(R u82 Z1107 82)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1525 u29 29) u62 62),(R (R Z2642 u119 119) u123 123),Z3897⟩,⟨Z546,Z1874,Z2912,Z4011⟩,⟨(R u82 Z902 82),Z2055,Z3339,Z4143⟩,⟨(R (R Z1232 u87 87) u96 96),(R Z2271 u107 107),Z3716,(R (R Z1232 u87 87) u96 96)⟩⟩,⟨⟨(R u23 Z308 23),(R u34 (R u1 Z1666 1) 34),Z2682,Z3928⟩,⟨Z627,(R u34 Z1910 34),(R u126 Z2992 126),(R Z4051 u29 29)⟩,⟨(R Z964 u87 87),Z2097,Z3495,(R Z964 u87 87)⟩,⟨(R u18 Z1297 18),(R (R Z2328 u111 111) u125 125),Z3764,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1394,Z2446,Z3832⟩,⟨(R u1 Z417 1),Z1782,Z2756,Z3967⟩,⟨(R u95 (R u80 Z753 80) 95),(R (R Z2009 u111 111) u119 119),(R Z3121 u123 123),Z4105⟩,⟨Z1058,Z2172,Z3602,Z1058⟩⟩,⟨⟨(R u65 Z128 65),(R u95 Z1474 95),(R u34 (R u18 Z2560 18) 34),Z3866⟩,⟨Z518,(R u98 Z1829 98),(R (R Z2881 u24 24) u55 55),Z3993⟩,⟨Z830,Z2040,(R u63 (R u32 Z3274 32) 63),Z4125⟩,⟨(R u82 Z1114 82),Z2240,Z3651,(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z226 65),(R u126 Z1545 126),Z2647,Z3906⟩,⟨(R Z564 u107 107),Z1882,(R (R Z2938 u59 59) u61 61),(R Z4034 u29 29)⟩,⟨(R u82 Z910 82),Z2060,Z3397,Z4153⟩,⟨Z1251,Z2276,Z3722,Z1251⟩⟩,⟨⟨Z315,(R u34 Z1720 34),Z2693,Z3936⟩,⟨Z654,(R u34 Z1922 34),(R u126 Z2998 126),(R Z4056 u29 29)⟩,⟨(R u18 Z972 18),(R (R Z2114 u97 97) u107 107),Z3521,(R u18 Z972 18)⟩,⟨(R u82 Z1319 82),Z2338,Z3792,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u32 Z1401 32),(R u80 Z2479 80),Z3840⟩,⟨(R u1 Z424 1),Z1799,(R u126 Z2781 126),Z3972⟩,⟨(R u80 Z807 80),Z2014,(R (R u126 (R Z3225 u125 125) 126) u128 128),Z4110⟩,⟨(R Z1072 u87 87),(R Z2195 u59 59),Z3617,(R Z1072 u87 87)⟩⟩,⟨⟨(R Z165 u2 2),Z1479,Z2604,Z3881⟩,⟨Z524,(R u98 Z1841 98),Z2898,Z3999⟩,⟨(R u18 (R u1 Z840 1) 18),Z2044,Z3321,Z4130⟩,⟨(R u23 Z1141 23),Z2261,Z3680,(R u23 Z1141 23)⟩⟩,⟨⟨(R u65 Z233 65),(R u127 (R u95 Z1595 95) 127),Z2655,Z3912⟩,⟨(R u80 Z597 80),Z1893,(R (R Z2959 u123 123) u125 125),Z4040⟩,⟨(R u23 Z924 23),Z2067,Z3463,Z4158⟩,⟨Z1268,(R Z2299 u61 61),Z3735,Z1268⟩⟩,⟨⟨Z333,(R u98 Z1739 98),Z2700,(R Z3945 u29 29)⟩,⟨Z664,(R u98 Z1943 98),(R Z3015 u114 114),(R Z4061 u29 29)⟩,⟨(R u18 Z986 18),(R u34 Z2122 34),Z3542,(R u18 Z986 18)⟩,⟨(R u82 Z1329 82),(R Z2355 u62 62),Z3803,(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u32 Z1413 32),Z2511,Z3848⟩,⟨(R u65 Z447 65),(R u34 Z1810 34),(R u126 Z2788 126),Z3977⟩,⟨(R u80 Z814 80),Z2020,(R (R u126 (R Z3229 u110 110) 126) u128 128),(R Z4115 u107 107)⟩,⟨(R u18 Z1093 18),Z2227,Z3632,(R u18 Z1093 18)⟩⟩,⟨⟨(R Z188 u66 66),(R Z1498 u125 125),(R (R Z2620 u55 55) u59 59),Z3885⟩,⟨Z530,Z1860,(R (R Z2907 u119 119) u128 128),Z4006⟩,⟨(R u82 (R u65 Z866 65) 82),Z2051,Z3328,Z4137⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),Z2267,Z3686,(R (R (R u23 Z1155 23) u31 31) u55 55)⟩⟩,⟨⟨(R Z294 u66 66),(R u32 (R (R Z1629 u16 16) u31 31) 32),Z2678,Z3916⟩,⟨Z618,(R Z1901 u97 97),(R (R Z2964 u123 123) u125 125),Z4045⟩,⟨Z951,Z2080,Z3488,Z4165⟩,⟨Z1285,(R (R (R Z2323 u110 110) u111 111) u125 125),Z3758,Z1285⟩⟩,⟨⟨(R Z347 u87 87),Z1754,(R (R Z2724 u55 55) u61 61),Z3955⟩,⟨(R u80 Z700 80),(R Z1979 u55 55),(R Z3093 u59 59),(R Z4081 u107 107)⟩,⟨(R u82 Z1007 82),(R u34 Z2134 34),Z3561,(R u82 Z1007 82)⟩,⟨Z1344,(R u63 Z2392 63),Z3810,Z1344⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z1367 u31 31) u59 59),(R u63 Z2401 63),Z3829⟩,⟨(R u80 Z387 80),Z1769,(R (R Z2750 u119 119) u125 125),Z3962⟩,⟨(R (R Z748 u16 16) u31 31),(R (R Z2005 u111 111) u119 119),(R (R Z3118 u123 123) u128 128),Z4099⟩,⟨(R u23 Z1027 23),(R u98 Z2158 98),Z3579,(R u23 Z1027 23)⟩⟩,⟨⟨(R u65 Z125 65),Z1436,(R (R Z2539 u97 97) u114 114),Z3861⟩,⟨(R Z510 u66 66),(R u98 Z1826 98),Z2859,(R Z3985 u29 29)⟩,⟨(R (R u80 Z827 80) u96 96),Z2031,(R u63 (R u32 Z3271 32) 63),(R Z4121 u107 107)⟩,⟨(R u82 Z1108 82),Z2233,Z3642,(R u82 Z1108 82)⟩⟩,⟨⟨(R u1 Z207 1),(R u126 Z1533 126),(R Z2643 u119 119),Z3899⟩,⟨(R Z560 u107 107),Z1875,(R (R Z2933 u59 59) u61 61),Z4012⟩,⟨(R u82 Z903 82),Z2056,Z3341,Z4145⟩,⟨(R (R Z1233 u87 87) u96 96),(R Z2272 u107 107),Z3718,(R (R Z1233 u87 87) u96 96)⟩⟩,⟨⟨Z309,(R u34 (R u1 Z1668 1) 34),Z2690,(R Z3929 u107 107)⟩,⟨Z631,(R u34 Z1911 34),Z2994,(R Z4053 u29 29)⟩,⟨(R Z965 u87 87),Z2100,Z3496,(R Z965 u87 87)⟩,⟨(R u18 Z1299 18),Z2330,Z3765,(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u32 Z1395 32),(R Z2458 u16 16),Z3835⟩,⟨(R u1 Z420 1),Z1791,Z2757,Z3969⟩,⟨(R u95 (R u80 Z756 80) 95),(R (R Z2010 u111 111) u119 119),(R (R Z3122 u123 123) u128 128),Z4106⟩,⟨Z1059,Z2174,Z3613,Z1059⟩⟩,⟨⟨(R u65 Z129 65),(R u95 Z1475 95),(R u34 (R u18 Z2561 18) 34),Z3868⟩,⟨Z519,(R u98 Z1836 98),(R (R Z2883 u24 24) u55 55),Z3994⟩,⟨(R u18 (R u1 Z833 1) 18),Z2041,Z3317,Z4127⟩,⟨(R u82 Z1115 82),Z2241,Z3661,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z227 65),(R u126 Z1546 126),Z2652,(R Z3907 u107 107)⟩,⟨Z565,Z1886,Z2947,Z4036⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2063,Z3424,Z4154⟩,⟨(R Z1256 u29 29),Z2283,Z3724,(R Z1256 u29 29)⟩⟩,⟨⟨(R u23 Z317 23),(R u34 (R Z1729 u2 2) 34),(R Z2696 u114 114),Z3937⟩,⟨Z659,(R u98 Z1932 98),(R u126 Z3003 126),(R Z4057 u29 29)⟩,⟨(R u18 Z974 18),(R (R Z2116 u97 97) u107 107),Z3536,(R u18 Z974 18)⟩,⟨(R u82 Z1322 82),Z2342,Z3793,(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1404,(R (R (R Z2482 u110 110) u111 111) u128 128),Z3841⟩,⟨(R u65 Z440 65),(R u34 Z1800 34),Z2782,Z3973⟩,⟨(R u80 Z808 80),Z2016,(R (R u126 (R (R Z3226 u110 110) u125 125) 126) u128 128),Z4111⟩,⟨Z1076,(R Z2196 u59 59),Z3618,Z1076⟩⟩,⟨⟨Z173,Z1481,(R (R Z2615 u55 55) u59 59),Z3882⟩,⟨Z525,Z1850,Z2901,Z4000⟩,⟨(R u82 (R u65 Z859 65) 82),Z2045,Z3323,Z4131⟩,⟨(R (R (R (R u23 Z1151 23) u24 24) u31 31) u55 55),Z2262,Z3682,(R (R (R (R u23 Z1151 23) u24 24) u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z237 65),(R u127 (R u95 Z1598 95) 127),Z2670,Z3913⟩,⟨(R u80 Z603 80),Z1894,(R (R Z2960 u123 123) u125 125),Z4041⟩,⟨(R u23 Z935 23),Z2070,Z3464,Z4160⟩,⟨Z1277,(R Z2300 u61 61),Z3739,Z1277⟩⟩,⟨⟨Z335,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2710,Z3949⟩,⟨Z665,(R u98 Z1950 98),Z3071,(R Z4062 u29 29)⟩,⟨(R u82 Z997 82),(R u34 Z2125 34),Z3543,(R u82 Z997 82)⟩,⟨(R u82 Z1332 82),(R u63 Z2385 63),Z3805,(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1418,Z2512,Z3849⟩,⟨(R u65 Z449 65),(R u34 Z1811 34),(R u126 Z2793 126),Z3978⟩,⟨(R u80 Z816 80),Z2021,(R u63 Z3235 63),(R Z4116 u107 107)⟩,⟨(R u18 Z1094 18),Z2228,Z3633,(R u18 Z1094 18)⟩⟩,⟨⟨Z194,Z1500,Z2624,Z3886⟩,⟨Z531,Z1866,(R (R Z2909 u119 119) u128 128),Z4008⟩,⟨(R u18 Z890 18),Z2052,Z3333,Z4138⟩,⟨Z1224,Z2268,Z3688,Z1224⟩⟩,⟨⟨(R Z296 u66 66),(R u32 (R (R (R Z1630 u16 16) u24 24) u31 31) 32),Z2679,Z3919⟩,⟨Z619,(R Z1903 u97 97),Z2965,Z4046⟩,⟨Z952,Z2083,Z3489,Z952⟩,⟨Z1286,(R (R (R Z2325 u110 110) u111 111) u125 125),Z3761,Z1286⟩⟩,⟨⟨Z353,Z1763,(R (R Z2726 u55 55) u61 61),Z3957⟩,⟨(R Z722 u110 110),(R Z1982 u55 55),(R Z3094 u59 59),Z4085⟩,⟨(R u82 Z1008 82),(R u98 Z2145 98),Z3572,(R u82 Z1008 82)⟩,⟨Z1349,(R u63 Z2394 63),Z3813,Z1349⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
