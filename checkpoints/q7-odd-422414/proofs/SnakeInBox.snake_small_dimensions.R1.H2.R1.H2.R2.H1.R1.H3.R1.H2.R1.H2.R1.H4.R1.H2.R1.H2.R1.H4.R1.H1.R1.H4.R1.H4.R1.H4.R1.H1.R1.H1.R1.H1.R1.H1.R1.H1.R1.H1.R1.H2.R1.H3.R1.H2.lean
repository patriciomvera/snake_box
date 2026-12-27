import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2573788 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 11289668611578937106450) (lf 14832803997) (lf 3359083)) (node (lf 3422773267) (lf 106115288719513) (lf 15772442795) (lf 138548666662936)) (node (lf 35736342732825) (lf 126457260597382) (lf 139104664576213) (lf 128658296356966)) (node (lf 129204227498123) (lf 63228026183699) (lf 3326247) (lf 129204227498123))) (node (node (lf 11208351879) (lf 11363716797751741530132) (lf 194620672491619) (lf 3473779)) (node (lf 1237015) (lf 172627285327898) (lf 1080994218401956012) (lf 1572928)) (node (lf 1482925) (lf 6107521035) (lf 16712106168) (lf 1482925)) (node (lf 26941189316623) (lf 6241820755) (lf 3506487) (lf 26941189316623))) (node (node (lf 2885902347) (lf 1396146674501730326) (lf 15638257831) (lf 3539325)) (node (lf 48932092846089) (lf 12953493661) (lf 16175177937) (lf 128655075131446)) (node (lf 127005875364007) (lf 14832738507) (lf 25636634718) (lf 127005875364007)) (node (lf 35737416622097) (lf 118211594469526) (lf 3178821) (lf 35737416622097))) (node (node (lf 1140973575) (lf 35737953558553) (lf 136904835915945) (lf 126453501706256)) (node (lf 120407060603019) (lf 12953526433) (lf 134156727894194) (lf 131954281152576)) (node (lf 12416524425) (lf 7583965257) (lf 3514795) (lf 12416524425)) (node (lf 132503030833297) (lf 120960977617098) (lf 3391835) (lf 132503030833297)))) (node (node (node (lf 9799024774) (lf 133603213615283) (lf 9298154428528259072156) (lf 3244397)) (node (lf 10403094675) (lf 136901614297241) (lf 62129722712141) (lf 105563585773596)) (node (lf 88521223381137) (lf 7047028807) (lf 1117027414004367540) (lf 138553901154406)) (node (lf 837765199746654346) (lf 133605361361107) (lf 3408175) (lf 837765199746654346))) (node (node (lf 13356032135) (lf 16443154611) (lf 16242229475) (lf 3252619)) (node (lf 47832446984211) (lf 12550758555) (lf 1974503) (lf 1917034)) (node (lf 56628003282983) (lf 120410282221707) (lf 2072701) (lf 56628003282983)) (node (lf 1360113478899384334) (lf 16443416787) (lf 3391803) (lf 1360113478899384334))) (node (node (lf 11476787339) (lf 101717107859607) (lf 1044962122311188646) (lf 3441023)) (node (lf 828746454143238280) (lf 16980123805) (lf 1990771) (lf 105565599039546)) (node (lf 1384489) (lf 15906513101) (lf 8658034801) (lf 1384489)) (node (lf 62125695672337) (lf 66526426882121) (lf 3162443) (lf 62125695672337))) (node (node (lf 96216999387275) (lf 66524279136281) (lf 136904835670185) (lf 136349106503696)) (node (lf 837755303000948874) (lf 178126521466952) (lf 68727597867123) (lf 119861129461846)) (node (lf 32438747504683) (lf 16174948557) (lf 3522833) (lf 32438747504683)) (node (lf 132504104607889) (lf 120410617757850) (lf 3539291) (lf 132504104607889)))) (node (node (node (lf 4764852231) (lf 133603213598867) (lf 1802448) (lf 3408241)) (node (lf 14161207443) (lf 136902151184553) (lf 68727060930637) (lf 128653330300956)) (node (lf 106113677861009) (lf 15638077641) (lf 66528306077753) (lf 138554169589866)) (node (lf 7315267629) (lf 133605092909203) (lf 3522863) (lf 7315267629))) (node (node (lf 110512261243017) (lf 2007221) (lf 57731273482279) (lf 3473785)) (node (lf 100615582834823) (lf 12953542829) (lf 1892527) (lf 2064508)) (node (lf 56628003266567) (lf 128656552321162) (lf 1711438235534524508) (lf 56628003266567)) (node (lf 792729753094504590) (lf 1761367) (lf 3522875) (lf 792729753094504590))) (node (node (lf 13624500363) (lf 101167352135830) (lf 62129454243881) (lf 83572547584016)) (node (lf 32437539397651) (lf 1135012671294636188) (lf 1666395641519816786) (lf 128655343566906)) (node (lf 7046897705) (lf 6375956551) (lf 3187075) (lf 7046897705)) (node (lf 106114751783085) (lf 51133398278171) (lf 3457359) (lf 106114751783085))) (node (node (lf 82209907429036952849072140) (lf 66524816023593) (lf 1925227) (lf 102264782405656)) (node (lf 10478164982626875818004) (lf 14228750536) (lf 68727329415221) (lf 133055269191766)) (node (lf 58827831894059) (lf 132505178546321) (lf 3244321) (lf 58827831894059)) (node (lf 63225610018867) (lf 68725718491165) (lf 3342691) (lf 63225610018867)))) (node (node (node (lf 9597689991) (lf 1089973376486105234) (lf 1704096) (lf 3539313)) (node (lf 15944596496403) (lf 9150449853405299277976) (lf 139104127639725) (lf 138548935098396)) (node (lf 864779649611399312) (lf 1663051) (lf 13872528070709319761976) (lf 136355683172466)) (node (lf 1941677) (lf 1089988771796639890) (lf 3359031) (lf 1941677))) (node (node (lf 1138699) (lf 31339772796951) (lf 1612345848116068390) (lf 3375485)) (node (lf 118209782145159) (lf 16980074677) (lf 13577380161132188991568) (lf 102266795671606)) (node (lf 96218610196615) (lf 6241787981) (lf 16980549853) (lf 96218610196615)) (node (lf 62125695688749) (lf 12617996332616565440534) (lf 3440961) (lf 62125695688749))) (node (node (lf 42333143965709) (lf 35737953558581) (lf 66528037642281) (lf 102264245534736)) (node (lf 50031738707979) (lf 1441222253865271328) (lf 134706483716275) (lf 117660629778496)) (node (lf 15637749927) (lf 1504253957957533710) (lf 3350935) (lf 15637749927)) (node (lf 97318524493969) (lf 12765570287955624935450) (lf 3424599) (lf 97318524493969))) (node (node (lf 7674638256168252850316) (lf 106115288719541) (lf 1630362445917470762) (lf 128653061865496)) (node (lf 14832378013) (lf 56630687883271) (lf 13724936103172250435636) (lf 128657491050586)) (node (lf 10994736874783114616842) (lf 63227757764691) (lf 3227941) (lf 10994736874783114616842)) (node (lf 32439284424723) (lf 14832853149) (lf 3539303) (lf 32439284424723))))) (node (node (node (node (lf 1138823) (lf 11289920813158069854226) (lf 16980353229) (lf 3391851)) (node (lf 5570256915) (lf 136902151184567) (lf 1062978719843958954) (lf 1277980)) (node (lf 35736342732817) (lf 1646665) (lf 139104664576181) (lf 131956831289446)) (node (lf 102816082649227) (lf 12470512453668838203410) (lf 3162411) (lf 102816082649227))) (node (node (lf 13355835527) (lf 12416622771) (lf 194621209362531) (lf 3539315)) (node (lf 47830433718291) (lf 1414162721943142426) (lf 1135037413930401964) (lf 1753174)) (node (lf 12081004712) (lf 7181262859) (lf 136905574121656) (lf 12081004712)) (node (lf 25841409253391) (lf 7852433491) (lf 3522871) (lf 25841409253391))) (node (node (lf 5033517067) (lf 1396146124410372118) (lf 128108608413863) (lf 3359103)) (node (lf 101715631349911) (lf 16980123829) (lf 16175145169) (lf 131953610063926)) (node (lf 819750800968704134) (lf 15906480331) (lf 8658067577) (lf 819750800968704134)) (node (lf 62126769446959) (lf 14430027926) (lf 3227973) (lf 62126769446959))) (node (node (lf 3154255887) (lf 66524816023607) (lf 136905372803273) (lf 128652524994576)) (node (lf 120409073885339) (lf 12953460897) (lf 134156727763122) (lf 133053792796736)) (node (lf 15637881001) (lf 7583965201) (lf 3547567) (lf 15637881001)) (node (lf 106114751733905) (lf 990912328639266970) (lf 3440987) (lf 106114751733905)))) (node (node (node (lf 1105927) (lf 102816619585683) (lf 778331) (lf 3342701)) (node (lf 12013707411) (lf 136902151184565) (lf 62129722712109) (lf 117658213859356)) (node (lf 10805813401) (lf 14027399367) (lf 1135041812513849524) (lf 131957099724906)) (node (lf 1053937981860438154) (lf 120410819158163) (lf 3440943) (lf 1053937981860438154))) (node (node (lf 13745036271623) (lf 1515701) (lf 16242262243) (lf 3375481)) (node (lf 47832446984199) (lf 102816351084699) (lf 1974447) (lf 1966192)) (node (lf 56628540153895) (lf 129206375243915) (lf 68727329366109) (lf 56628540153895)) (node (lf 1360112928808026126) (lf 16443482325) (lf 3440955) (lf 1360112928808026126))) (node (node (lf 13624270987) (lf 100617327796375) (lf 1908841) (lf 3473791)) (node (lf 828750302635278472) (lf 16979959965) (lf 64329148555347) (lf 117660227125306)) (node (lf 3825541159) (lf 15906611405) (lf 8658034753) (lf 3825541159)) (node (lf 62126769446953) (lf 66526426882073) (lf 3359055) (lf 62126769446953))) (node (node (lf 96216999387271) (lf 35737953542169) (lf 1117024664621465768) (lf 138548129792016)) (node (lf 981870491076804746) (lf 1679561) (lf 66528306159701) (lf 126458199326806)) (node (lf 58827026571307) (lf 14027432081) (lf 3244315) (lf 58827026571307)) (node (lf 8855301943827497320616) (lf 1810525) (lf 3318163) (lf 8855301943827497320616)))) (node (node (node (lf 2617434119) (lf 837769598330101906) (lf 14765654176) (lf 3441009)) (node (lf 12013756563) (lf 136902151184537) (lf 68727060930605) (lf 131951865233436)) (node (lf 10805780625) (lf 14027399305) (lf 13872528070710125199448) (lf 133057014022256)) (node (lf 1417387) (lf 133605361344659) (lf 3162419) (lf 1417387))) (node (node (lf 756688309946753158) (lf 16443154581) (lf 56631493189671) (lf 3539321)) (node (lf 118207768879239) (lf 12953542813) (lf 131957100691630) (lf 105564793733166)) (node (lf 56628540137479) (lf 5436448843) (lf 1711438235534458972) (lf 56628540137479)) (node (lf 1450033) (lf 12617996333166656897094) (lf 3350935) (lf 1450033))) (node (node (lf 7453250302387237781643) (lf 101167352037526) (lf 66527500755017) (lf 1179664)) (node (lf 50029725442067) (lf 1581121) (lf 1666395641519816754) (lf 131953878499386)) (node (lf 11879653543) (lf 5033746447) (lf 3227907) (lf 11879653543)) (node (lf 97318524526737) (lf 12765570287955625001034) (lf 3490127) (lf 97318524526737))) (node (node (lf 82209907429036952849072136) (lf 66524816023577) (lf 59930564976683) (lf 105563317338136)) (node (lf 10478164982626875817996) (lf 1630279) (lf 68727597867093) (lf 136353804124246)) (node (lf 58827026554891) (lf 16174948497) (lf 3326241) (lf 58827026554891)) (node (lf 32439150206995) (lf 14832853205) (lf 3359079) (lf 32439150206995)))) (node (node (node (lf 10134560903) (lf 3825639475) (lf 14765654176) (lf 3359091)) (node (lf 29139004497941) (lf 1531963) (lf 130307900154029) (lf 1425454)) (node (lf 160532187676712) (lf 6107537483) (lf 136905641238713) (lf 138554706460786)) (node (lf 1433647) (lf 1089990970819895442) (lf 3408183) (lf 1433647))) (node (node (lf 1812062219) (lf 30239992635415) (lf 1612345298024710182) (lf 3391869)) (node (lf 819738705199775878) (lf 12550774941) (lf 13577380161132188991536) (lf 105565330604086)) (node (lf 100616656707719) (lf 7315529805) (lf 16980484317) (lf 100616656707719)) (node (lf 35737416622121) (lf 118211661586583) (lf 3473729) (lf 35737416622121))) (node (node (lf 95117487743115) (lf 31339772813337) (lf 13282196226605859799080) (lf 105562780467216)) (node (lf 10404224881745549475850) (lf 1441222253865205792) (lf 134706483585203) (lf 119859653066816)) (node (lf 12416589993) (lf 1504253957554880526) (lf 3416479) (lf 12416589993)) (node (lf 106114751783057) (lf 12765570287405265141786) (lf 3490135) (lf 106114751783057))) (node (node (lf 7674638256168252850312) (lf 101717107974297) (lf 1630362445917274154) (lf 131951596797976)) (node (lf 14832345237) (lf 127008023060679) (lf 139104933028083) (lf 131956025983066)) (node (lf 102816082665643) (lf 63228026200147) (lf 3260709) (lf 102816082665643)) (node (lf 63225878470707) (lf 139103053766869) (lf 3211625) (lf 63225878470707))))) (node (node (node (node (lf 1204359) (lf 102816619602099) (lf 14832738461) (lf 3457387)) (node (lf 5570453523) (lf 101717107875993) (lf 1941613) (lf 100066027552796)) (node (lf 35736342700049) (lf 5436416071) (lf 139104933028053) (lf 133056342933606)) (node (lf 129205167055019) (lf 120410953392339) (lf 3244331) (lf 129205167055019))) (node (node (lf 11208417415) (lf 1482931) (lf 194621209395299) (lf 3277173)) (node (lf 47830433718279) (lf 12550824107) (lf 1135039063399170220) (lf 1785946)) (node (lf 1368103) (lf 12175328519691929477130) (lf 16712007864) (lf 1368103)) (node (lf 1360113478899417126) (lf 7852499029) (lf 3211577) (lf 1360113478899417126))) (node (node (lf 11476770955) (lf 101717107957927) (lf 15504007367) (lf 3383707)) (node (lf 720660063086346376) (lf 12953428125) (lf 132507057856721) (lf 136351656640566)) (node (lf 1035923583082487942) (lf 13758980237) (lf 8658067569) (lf 1035923583082487942)) (node (lf 62125695688721) (lf 118211594469526) (lf 3293509) (lf 62125695688721))) (node (node (lf 3154239499) (lf 31339772715033) (lf 136905372803241) (lf 131951059927056)) (node (lf 120409073868947) (lf 106115288670369) (lf 133605831098546) (lf 136352327729216)) (node (lf 15637749897) (lf 62127843418129) (lf 3383707) (lf 15637749897)) (node (lf 132504104607913) (lf 120960977617050) (lf 3473755) (lf 132504104607913)))) (node (node (node (lf 1543626759) (lf 133603213631667) (lf 778327) (lf 3285391)) (node (lf 10403111059) (lf 136901614280857) (lf 68726792478797) (lf 119857237147676)) (node (lf 10805813393) (lf 15638012103) (lf 1135043461982617780) (lf 133056611369066)) (node (lf 1417261) (lf 133605361377491) (lf 3457327) (lf 1417261))) (node (node (lf 22541666230281) (lf 16443187381) (lf 1892455) (lf 3424633)) (node (lf 100615582834835) (lf 102816283967642) (lf 1925351) (lf 1982578)) (node (lf 30239724199943) (lf 129207314768011) (lf 14020102025498824900700) (lf 30239724199943)) (node (lf 11879702695) (lf 14832803989) (lf 3473723) (lf 11879702695))) (node (node (lf 11476885643) (lf 828762948696850582) (lf 66528037642343) (lf 3506559)) (node (lf 828750302635262088) (lf 864793395117523100) (lf 64329148424243) (lf 119859250413626)) (node (lf 3825606697) (lf 14832738445) (lf 8657969217) (lf 3825606697)) (node (lf 62125695639569) (lf 66526426865689) (lf 3408207) (lf 62125695639569))) (node (node (lf 95667176464522) (lf 66524816023605) (lf 1080992019110232232) (lf 1245208)) (node (lf 981886983751221386) (lf 1745097) (lf 66528306159669) (lf 128657222615126)) (node (lf 58827831877675) (lf 16174948553) (lf 3522845) (lf 58827831877675)) (node (lf 8855234388183685070992) (lf 68725718605853) (lf 3514795) (lf 8855234388183685070992)))) (node (node (node (lf 4764917767) (lf 1089973376620331187) (lf 1802400) (lf 3457393)) (node (lf 14161240211) (lf 136901614182553) (lf 13429788193594314162220) (lf 133051376877596)) (node (lf 12953329817) (lf 15638012041) (lf 13872528070710125199416) (lf 136355548954736)) (node (lf 1450157) (lf 1089990970954121427) (lf 3391797) (lf 1450157))) (node (node (lf 900812294115631238) (lf 1499191) (lf 1612345848116297798) (lf 3187075)) (node (lf 118209782161559) (lf 16980123835) (lf 1974385) (lf 131953073193006)) (node (lf 10847144912192706764806) (lf 6241755211) (lf 139104664527069) (lf 10847144912192706764806)) (node (lf 35737416622125) (lf 12617996333166656897046) (lf 3375425) (lf 35737416622125))) (node (node (lf 15944059559947) (lf 100617260679318) (lf 66527500754985) (lf 95667175669776)) (node (lf 50031738724379) (lf 35737953509409) (lf 1666395641519685682) (lf 136351925076026)) (node (lf 12416524455) (lf 1504253957957566534) (lf 3293443) (lf 12416524455)) (node (lf 132503030849709) (lf 104575551798932480008470554) (lf 3539279) (lf 132503030849709))) (node (node (lf 6493974569610265067656) (lf 66524279021593) (lf 58830516477995) (lf 117657945423896)) (node (lf 10805813403) (lf 6912925767) (lf 68727597867061) (lf 138552827412566)) (node (lf 58827831861259) (lf 1080978823225868432) (lf 3178789) (lf 58827831861259)) (node (lf 63225878454323) (lf 14832853197) (lf 3424615) (lf 63225878454323)))) (node (node (node (lf 13355786375) (lf 7852171315) (lf 1859683) (lf 3391859)) (node (lf 46731190542357) (lf 172627285393450) (lf 139104396091597) (lf 1490998)) (node (lf 1417385) (lf 7181279307) (lf 16712106216) (lf 138555109113976)) (node (lf 26941189349415) (lf 1744981) (lf 3424567) (lf 26941189349415))) (node (node (lf 2885804043) (lf 1396146674501828646) (lf 15638257891) (lf 3416479)) (node (lf 963853893275631750) (lf 16980074669) (lf 13577380161132188794928) (lf 119858981978166)) (node (lf 127005875314855) (lf 7315628109) (lf 139104597410012) (lf 127005875314855)) (node (lf 26941189333009) (lf 14430126278) (lf 3522881) (lf 26941189333009))) (node (node (lf 1171471) (lf 66524279136309) (lf 136905372803303) (lf 117657408552976)) (node (lf 102814874558611) (lf 11806492703664302850080) (lf 133605898215603) (lf 126456722931776)) (node (lf 11879653513) (lf 1712209) (lf 3449251) (lf 11879653513)) (node (lf 132504104607919) (lf 121510733439179) (lf 3539287) (lf 132504104607919))) (node (node (lf 7674638256168252833928) (lf 136901614297269) (lf 1630361895557480490) (lf 133051108442136)) (node (lf 1318945) (lf 118210990497927) (lf 136905641320661) (lf 136354072559706)) (node (lf 96218878664843) (lf 63227623530515) (lf 3309861) (lf 96218878664843)) (node (lf 63225610002451) (lf 139103053766861) (lf 3309929) (lf 63225610002451))))) (node (node (node (node (lf 1204363) (lf 133602945179827) (lf 16980353181) (lf 3178861)) (node (lf 10134659219) (lf 136901614297257) (lf 68727060930667) (lf 102265050841116)) (node (lf 1297054836503805968) (lf 5973286983) (lf 139104933028021) (lf 136354877866086)) (node (lf 129205167022219) (lf 133605092925651) (lf 3359023) (lf 129205167022219))) (node (node (lf 13355901063) (lf 12148170901) (lf 15705358563) (lf 3342709)) (node (lf 47832447000599) (lf 12550824091) (lf 1974507) (lf 1884262)) (node (lf 30239724216359) (lf 129207314784459) (lf 136905574121656) (lf 30239724216359)) (node (lf 1360113478899417102) (lf 14832804051) (lf 3359035) (lf 1360113478899417102))) (node (node (lf 10403045515) (lf 101717107957911) (lf 15504007335) (lf 3408255)) (node (lf 828750302635278484) (lf 16980123821) (lf 1085497268139327664) (lf 138550679928886)) (node (lf 1035927981128999046) (lf 14832771277) (lf 8658067521) (lf 1035927981128999046)) (node (lf 62126769446957) (lf 66526426882133) (lf 3342661) (lf 62126769446957))) (node (node (lf 3154239495) (lf 66524279136297) (lf 132506789159081) (lf 133050571571216)) (node (lf 120409073868939) (lf 106115221553312) (lf 2007157) (lf 138551351017536)) (node (lf 1400875) (lf 62127843385361) (lf 3522823) (lf 1400875)) (node (lf 132503030800529) (lf 120960977551514) (lf 3490139) (lf 132503030800529)))) (node (node (node (lf 2617368583) (lf 133602945163411) (lf 14832771233) (lf 3375473)) (node (lf 12013723795) (lf 106115288604825) (lf 68726792478765) (lf 126454307012636)) (node (lf 12953329821) (lf 13490512009) (lf 2039929) (lf 136355146301546)) (node (lf 3288703019) (lf 120410953375891) (lf 3506479) (lf 3288703019))) (node (node (lf 92919001325703) (lf 1482901) (lf 57731273482311) (lf 3449251)) (node (lf 118207768879251) (lf 12953542837) (lf 1925295) (lf 2031736)) (node (lf 56628540203047) (lf 119860459298954) (lf 1711438235534524524) (lf 56628540203047)) (node (lf 11745419407) (lf 16443416725) (lf 3506491) (lf 11745419407))) (node (node (lf 13624369291) (lf 101167352135846) (lf 62129454243913) (lf 3539327)) (node (lf 1269787) (lf 1135009372759752860) (lf 63228563054643) (lf 126456320278586)) (node (lf 7046832169) (lf 5436432455) (lf 3162371) (lf 7046832169)) (node (lf 62126769446929) (lf 66526426767385) (lf 3440975) (lf 62126769446929))) (node (node (lf 95667176464518) (lf 66524279119897) (lf 1117020816129196200) (lf 100065759117336)) (node (lf 1286173) (lf 1745101) (lf 68727329415253) (lf 131955757547606)) (node (lf 32438747488267) (lf 14027399313) (lf 3178785) (lf 32438747488267)) (node (lf 1466419) (lf 68725718556701) (lf 3162467) (lf 1466419)))) (node (node (node (lf 79187223900077411688054791) (lf 1089971177462849682) (lf 14765654176) (lf 3482023)) (node (lf 14161436819) (lf 7084382990303170461848) (lf 139104127639757) (lf 136349911810076)) (node (lf 12953329809) (lf 1044949476249747592) (lf 13872528070710125068344) (lf 138554572243056)) (node (lf 1417357) (lf 981902380739747986) (lf 3522869) (lf 1417357))) (node (node (lf 900812294652502150) (lf 31339772796967) (lf 1612345848116297766) (lf 3219847)) (node (lf 118209782145171) (lf 12550840477) (lf 62129722695729) (lf 136351119769646)) (node (lf 100617059377319) (lf 7315497035) (lf 16980549869) (lf 100617059377319)) (node (lf 26941189365777) (lf 12617996333166656798742) (lf 3408193) (lf 26941189365777))) (node (node (lf 24740957921293) (lf 1515577) (lf 66528037642313) (lf 100065222246416)) (node (lf 50031738707987) (lf 1441222253865271344) (lf 1666395090623021106) (lf 138550948364346)) (node (lf 11342766217) (lf 1504253957957566478) (lf 3326211) (lf 11342766217)) (node (lf 106114751783081) (lf 12765570287955625000986) (lf 3293523) (lf 106114751783081))) (node (node (lf 7674638247921714299016) (lf 94300641405253634983526424) (lf 1630362445917470794) (lf 126454038577176)) (node (lf 10537361549) (lf 6912794631) (lf 13724918087124272185396) (lf 126458467762266)) (node (lf 10994520702001000833034) (lf 1728595) (lf 3195173) (lf 10994520702001000833034)) (node (lf 63225475784723) (lf 16980353243) (lf 3457383) (lf 63225475784723)))) (node (node (node (lf 10134610055) (lf 7852204085) (lf 63229100089443) (lf 3424627)) (node (lf 954862087519248530) (lf 172627285393434) (lf 139104396091565) (lf 1523770)) (node (lf 1482921) (lf 7181393995) (lf 136905574121656) (lf 1482921)) (node (lf 26941189349391) (lf 5973385299) (lf 3473719) (lf 26941189349391))) (node (node (lf 5033287691) (lf 1396146674501828630) (lf 128108608643271) (lf 3441021)) (node (lf 1253401) (lf 16980074653) (lf 13577380161131920359472) (lf 126456051843126)) (node (lf 100617059360903) (lf 14027432139) (lf 1056863) (lf 100617059360903)) (node (lf 62125695688745) (lf 14430126230) (lf 3547567) (lf 62125695688745))) (node (node (lf 25839664226311) (lf 35737953558569) (lf 136904835915977) (lf 119856431841296)) (node (lf 102814874558603) (lf 12953526449) (lf 134156727894226) (lf 128655746220096)) (node (lf 15637815465) (lf 7583965261) (lf 3482023) (lf 15637815465)) (node (lf 132504104607917) (lf 121510733439131) (lf 3359067) (lf 132504104607917))) (node (node (lf 3422740499) (lf 106115288719529) (lf 130307900137643) (lf 136349643374616)) (node (lf 18143888220177) (lf 127008023044231) (lf 136905641320629) (lf 138553095848026)) (node (lf 129205167038635) (lf 63228026216531) (lf 3326245) (lf 129205167038635)) (node (lf 63225878437907) (lf 16980353237) (lf 3342697) (lf 63225878437907))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1aca38fc38d0779 0x196a359c1c5039e 0x195635986550386 0x162a2f9c6450be5) (w 0x1c862fa86b38c5e 0x16f2391c6450b69 0x18bc31645bd8ac6 0x18b431786128e4b)) (q (w 0x73c16e462d897e 0x1ca632285868e4f 0x1502395c44d0a25 0x190a396c5650c86) (w 0x19142d3472f8c8a 0x1cc62af85f68b4f 0x1cbc31547338876 0x161a39ac5410e5f))) (q (q (w 0x191430745878e46 0x150425f86430e6f 0x1cee09781a48e73 0xb72394c7290c1d) (w 0x19342a0473d8386 0x15042b1864e8e7f 0x1d0e0b881a68e83 0x223a2c69b0d3e)) (q (w 0x18d42c947478422 0x46c10185750b27 0x1d26131823c8407 0x14ba3a5c22d0a19) (w 0x12ea3a6c54309ea 0xf0a3a7c1bf08b2 0x88c10947518616 0x1d562c581a88ea7)))) (q (q (q (w 0x18e23abc4630a39 0x185c2e845658aca 0x15041ac864b0eb3 0x1d760f282e68eb7) (w 0x174a3afc36d0831 0x163e2c785d38bda 0x16da3b0c55d0b39 0x223b1c63b0c7a)) (q (w 0x177a06ec0dd01be 0x15842d740df8c8a 0x177e31e85a88b5f 0x18e22d7c5af0bcd) (w 0x15642e3476581be 0x1da62bf82e90ecf 0x168a324c6490a81 0xffc17847418e82))) (q (q (w 0x1034374476b8806 0x157c2c6476d8816 0x1dc620686a28edf 0x16d42ccc6450b31) (w 0x7bc14f47738482 0x15862b085a08eeb 0x18622d0c62f0bb1 0x192a2ecc4bf0ac6)) (q (w 0x16362a0858d0c2e 0x158c2c847778352 0x1dee1fe82f08ef3 0x15da3bec63d0c75) (w 0x169608d85a50c6e 0x48a3bfc1d70245 0x1704174478183a2 0x46c2ac857e8f07))))) (q (q (q (q (w 0x15fe27d85208ab3 0x223c0c1d70f01 0xe3c1df47858306 0x1e2627d84e08f0f) (w 0x17823c5c36d0ed5 0x1e2c35545e18c7a 0x150c372478b8d62 0x152c357478d8a8e)) (q (w 0xda4208478f8d42 0x1414231876b05e2 0x14723c8c5210a4a 0x1534372479389f6) (w 0xb1c09147958a92 0x1676359859c8f2f 0x1494118815f0245 0x45417381950a42))) (q (q (w 0x3ec04f46b38502 0x93a07dc22f075a 0x1e040d683ad844a 0x3ee04380fa8f33) (w 0x5060a083ad0f01 0x150416d87230c85 0x190e2268438875b 0x1aa213bc5a504ed)) (q (w 0x1c8e35685a5883e 0x1932113c227013d 0x157c30a464d8bda 0x1e761a484a48f37) (w 0xa82300c6450c01 0x18bc30f479f82e2 0x186a3d0c5ab0c3f 0x1d8c16c46458c8a)))) (q (q (q (w 0x1af409786f68f47 0x1e9e3b185308f4b 0x1ea630e863d0b35 0x14c42b2c5650c35) (w 0x1eae11582ce8c37 0x153a2cec59d0355 0x42ba87ad8c6a 0x5ac0b987af8236)) (q (w 0x1ece27486ae8f63 0x6aa30ec63d0c39 0x98c36f47b582e2 0x1ecc35847b78e1e) (w 0x69c2c382da8f67 0x15442a780008b0f 0x15463be86108a9f 0x16223dcc4e909a9))) (q (q (w 0x19fa3ddc5a90c7a 0xb3a33fc26104c6 0x1efe08e87bd823e 0x1ade36a81710d6d) (w 0x16c23e0c12f0481 0x4bc21d45638ac6 0x169e2d386388b63 0x13523e1c55f0b3d)) (q (w 0x1cdc2e547a98f52 0x157e2af85ba8b97 0x185239bc4e70a79 0x98c350455f8abe) (w 0x1dee1fd877a8f8b 0x18123e3c0e507c9 0x1f0c2fb47c98c2e 0x14f411885088bef)))))) (q (q (q (q (q (w 0x1f2e0fd829e8f87 0x180a3e6c17108f5 0x1f462cd87cf8c7a 0x69a3e9c5630539) (w 0x4bc11e47298e52 0x1f5e22584348fab 0x1c9a2e4c6350b91 0x70433247278a7e)) (q (w 0x1ad60cd81c30d6a 0xab23ecc4870a65 0xd4421d47db82ce 0x157430185f508fa) (w 0x6ac2c4858b0ab6 0xfa21a8c41f02e2 0x121c25e455b871a 0x17d631785f48abb))) (q (q (w 0x1042301c3f505e1 0xc2c178462f87e6 0x1f7620883c3067e 0x142a14cc11d0531) (w 0x8b628e8525045a 0x145a301c3f30c05 0x107c36f47df8796 0x139c28e47e18dba)) (q (w 0x18e425d852d0896 0xa5a3f1c53f0c1e 0x58c23647e58446 0x14923f3c51d0a42) (w 0x2cc08c47e982be 0x1f2423d47eb81c6 0x1fbe21884ba8fdb 0x16423f8c76f034d)))) (q (q (q (w 0x5540a245918bb2 0x1fce12a85d984a2 0x7b43fac22b05cd 0x17023fbc11f0242) (w 0x170617480010f5a 0x109a3d6c2250425 0x14323fcc4b1095e 0x1ff629c87fb8462)) (q (w 0x10523ffc7f909c1 0xbc2400c3bf074e 0x1074270480386da 0x201e1068254900b) (w 0x202620c83470829 0x46a405c20d0559 0x65417347698ed2 0x203e2b1829e901b))) (q (q (w 0x1a2e37480d50d15 0xefa374c4690a39 0xc9c1f34811871a 0xeac26f481387fa) (w 0x205e1c483e5102b 0x206628e81630a41 0xd361a3834d00ed 0x206e05b80b90011)) (q (w 0x20761f4834107c9 0x207e04982a701d1 0x145a410c20d09c9 0x13a4397c5410e5e) (w 0x20962f086469047 0x1702413c54107a6 0xcc218dc31b0642 0x20a61f283e1009e))))) (q (q (q (q (w 0x1422415c54705b1 0xdd2416c22909b6 0xbb42088415021a 0xd2c251482f85de) (w 0x20c624384768947 0x185c325c64b0a81 0x200e1b488029067 0xf4c30286170bc9)) (q (w 0xda302c31f08fa 0x6603e80790032 0x138a30bc20d09c1 0x1d0411f483583de) (w 0x15862b085da8e83 0x17461ad88330ba1 0x48a41ac4e71069 0x95c11f48378522))) (q (q (w 0x20ee0c3880a9073 0x18f441ec6470a81 0x14bc420c63b107f 0x150432685da9087) (w 0x18ec31e86468c9b 0x191e420852c8c77 0x14ba2e3c5c705d1 0x131428e48458c72)) (q (w 0x176e2f685da898b 0x18ee2a0863b0a65 0xef2423c1130831 0x16fc2d148498602) (w 0xef401383be8b47 0x213614485209097 0xb9a427c25705cd 0x212c424485182c6)))) (q (q (q (w 0x214e14385249093 0x12e430ac8330c29 0x215639a872a9067 0x94442bc0250289) (w 0x47c42b4859849e 0xeca42bc24f04a2 0xd24208485b85ea 0x1cd428c485d8696)) (q (w 0x217e22684348e6b 0x93a430c15b04a5 0x81c270486384fe 0x170c174486589fe) (w 0x16a641f85a88b87 0x117428e483f8542 0x21a61d4851c90cf 0xf02435c4fb0a79))) (q (q (w 0xfd41f043c185e6 0x564236486d864e 0x14c2438c52510df 0x1714174487389ce) (w 0x21d620e84de8b8b 0x137c27282290a19 0xba43b3858090ef 0x1606232812285d3)) (q (w 0xfa22f3c5ed0bcd 0xfec29e45ed81ce 0x1d9e092824e87f7 0x14f22d4c5a9053d) (w 0x21ee280887987fe 0x20962a0882507ad 0x2243ec2f506a9 0x49421b487f811e))))))) (q (q (q (q (q (q (w 0x220e14185209103 0x1ff2045c08b044d 0x152439542278756 0x1d3e2a4874e8e57) (w 0x20ba0a0c2df0281 0x151c1d647fd8802 0x15562aa8000905f 0x22abc5570001)) (q (w 0x159c00b40018aa6 0x154e2ba811a802f 0x46a2b3c5770235 0x15ec08d45758af2) (w 0x46e2be811a8aef 0x8822bcc5950441 0x193c2a042218b2e 0x15e631e85788a83))) (q (q (w 0x15b22b4c5bf0ad1 0x16fc00b456d8b7e 0x8862df8220802f 0x160a2bdc6350bdd) (w 0x18dc2b3457d8c6a 0x631480008acf 0x170a2bac6290ae9 0x18342bb45838c52)) (q (w 0x16562f585d68aef 0x17122aac5eb0aa9 0x16cc2b945978bd6 0x155e2d985568ae7) (w 0xb5a2d9c3a91059 0xb7c3cc45bf8a8e 0x17160c981228b87 0x14722ebc31f10f9)))) (q (q (q (w 0x17842e645eb8986 0x183606a829e8bdf 0xf6a314c77d0a5d 0x178441e4635863e) (w 0x18f618f88268c6f 0x193e1cb809709c1 0x1e6622984550ed1 0x1fce00280910fe5)) (q (w 0xab4413c1930315 0x21f60038095105b 0x14c2442c72d0b69 0x12f2443c72d0c72) (w 0x157c25e48898c2a 0x77c0f281229117 0x20561d38814911b 0x223e27083a909c9))) (q (q (w 0x21e4250c1990941 0x35431b83d890f3 0x224627e88668c6f 0x17c243ac37710e9) (w 0x43420b48938aae 0x222e44582da912b 0xb6a44bc88505b9 0xddc27148998366)) (q (w 0x22761b184bc9137 0x18ea402c1ef1009 0x121c444463b890e 0x227e0a9824e9113) (w 0xf82413c8271015 0x10441c688a1867e 0xe2441448a387ea 0x229e3be8530914b))))) (q (q (q (q (w 0x18603082f706b1 0xf5a454c5bd05b1 0xa2c41b47658eca 0x221644282d8906f) (w 0x14c2427c1b3109d 0x1d641ad47658eca 0x183426683d69157 0x2841e148ad8a62)) (q (w 0x22c627384d0915f 0x1e9a2fec5970bf9 0xdd420847a787da 0x22d61c288489167) (w 0x212c45bc08d0011 0xb0409148b9877e 0x124c24887689177 0xb9c0d984be917b))) (q (q (w 0x7b245fc2570a22 0x14620f6c2e7032a 0x144c307862b117e 0xbd43ad48bf8c56) (w 0x20a426188688eb7 0x2306115812290d3 0x1414461c4a10a79 0x231e06783e4918b)) (q (w 0x1482464c5050a79 0x233612b88cb89ce 0x35445648cf8a62 0x157c25f48ad87da) (w 0x25c3f948d185ba 0x182e2ac860a8fe7 0x79e0f381e10245 0xef2469c4870a59)))) (q (q (q (w 0xe6a46ac2f306ee 0x235e1e183bd0122 0x10d246cc25d0a29 0x140c27048db869e) (w 0xce419a83548a07 0x237e1a1833091bb 0x48a11cc2390401 0x7a417348e183c6)) (q (w 0xd5401f832491c7 0xbcc1e1432586b2 0xcf419a847691cb 0xcf62ac85fe866b) (w 0x21da473c2fb0779 0x13a446948e9902a 0x39c19683e691a7 0x23b604580c891d7))) (q (q (w 0x215e286874b10ad 0x85a17fc2ff0785 0xbc2477c2ad044a 0x7bc11f48f185fa) (w 0x23d62da82dc91e7 0x16fa47bc0af0011 0xeca47cc1cb04e2 0x25c43e48fb86ee)) (q (w 0x9c40e582d690fb 0x14c427a84f3117a 0x3ec06648fd8a66 0xc2c46b40fb8196) (w 0xddc26a48ff85da 0xd2417787c29203 0x127624e87c29207 0x254482c33107cd)))))) (q (q (q (q (q (w 0x241e4148399000e 0x27a484c20d049d 0x21e06580cd010e 0x32e2ba858502f1) (w 0x5e619285c90f05 0x3ea192c2fd0785 0x88c10c45758526 0x6222c2c25504a6)) (q (w 0x2e417f4189809a 0x1e0e14982e68b93 0x219c485c3ab0459 0x118c116490d88ba) (w 0xa4c292490f85da 0xf0c22182529223 0x50a221c0b50a4a 0x112401281550492))) (q (q (w 0x9f428f41438786 0xaa424149138a0e 0x204e1938813092e 0x204c48ac4ad0851) (w 0xbb4188822c922f 0x154c2be81769233 0x192430f84d082ef 0x246e13e85208afb)) (q (w 0x48a48ec2310a15 0x1184429491f850e 0xcfc1a084109243 0x11b408f850a9247) (w 0x249e1658122924b 0x1936326837f10b5 0x14c242dc4ff1235 0xe4c27247a38f46)))) (q (q (q (w 0x24a60f084c69237 0x24ae1a5834307c1 0x137a496c34705e1 0x193c26f48fb91f6) (w 0x24be10688588c9f 0x24c6212857b0aa5 0x1f9a499c0030175 0x51249ac2ed0a0a)) (q (w 0xbc249bc46508ba 0x232417848c5918a 0x139c29348c98ef6 0x13c40f884d28a4f) (w 0xbc424b87c29273 0x24f627485309277 0xb1c49fc2c30245 0x71c0e585589283))) (q (q (w 0x115409584369287 0x251e10d8202928b 0x25261c880b7077d 0x12724a5c2110559) (w 0x16bc150449d85de 0x24ee3b5893a929b 0x14724a7c1ef049d 0x168c12049518a6a)) (q (w 0x203e0fd880e92a7 0x23224aac2910a49 0xda41b68505098a 0x14841d5891c898b) (w 0x255e118851e9193 0x256627a84f31179 0x1b124adc0d507ad 0x614156495d84e6))))) (q (q (q (q (w 0x258618f83d892bf 0x258e22b84591179 0x15724b2c4910979 0x204101455f8abe) (w 0x25a613682d892cf 0x25ae0da81bb0aa5 0x1016202840105e1 0x46a135c26b05b1)) (q (w 0xab24b6c1b50376 0xc7c23e496f844a 0x25ce16288ba92e3 0x1f40b283150031) (w 0x82427f84e080fb 0x21d643a883082cb 0xac44bac2af0245 0x25e606a879e92ef))) (q (q (w 0x25ee3cf85a70fb1 0x1f9a485c90b0a39 0x10ea492c22d124a 0x6a22fbc2410bee) (w 0x5c439445918b22 0x92c15647298aba 0x1dce3b982dc92fb 0xfa41f383a71259)) (q (w 0x137c1148212925b 0xe34272497f89ca 0x137c11484e49303 0x84c2724983871a) (w 0x23ba4c2c38d1306 0x157c16d49878306 0xcc41f1455f839e 0x1dce13087729313)))) (q (q (q (w 0x69c3ddc7bb0539 0x263617d82f09317 0x47c0aa821904a1 0x1eba4c7c585028a) (w 0x13424c8c1310252 0x1e8426a4993883e 0x265e0e28658932b 0x13524ccc1fb09a9)) (q (w 0x1de40d2499b8c3a 0x267e0fd823c933b 0xa724d0c30d0785 0xb8414b49a3833a) (w 0xa5e29088190456 0x13524d2c5391239 0x1d8430f823f119a 0xf9c1a58482919b))) (q (q (w 0x66425249a7864e 0x1eee3dd81aa9353 0x253a4d5c1c105b5 0x158c0d2829d024a) (w 0xe9c1cc494f8ef2 0x26be20f86f8935b 0x1eba4d8c4870a5d 0x3c202bc05500ae)) (q (w 0x134a069c0d30132 0x13ec30b47af883e 0x26d615e81229367 0x148440c87530446) (w 0x13ec27084df012e 0x26e60318652936f 0xd624ddc1c30d41 0xd8c25f49bd85ea)))))))) (q (q (q (q (q (q (q (w 0x27062c681aa937f 0xf9a3bbc12f0eed 0x271619389c387ea 0x1c5a3eac7d50d35) (w 0x151425c49c78a9a 0xaec20484109393 0xc4417682eb136e 0x129c25687e7071a)) (q (w 0x148411181230ea6 0x138426f80971032 0xf7420849cb8a3a 0x273e0cc8482939b) (w 0xc444e5864f139a 0x129c25687e705da 0x1d4c111812302fe 0x25c29088190a3a))) (q (q (w 0x1502111c4e109be 0x12c40a347d38fa6 0x17bc1ab41478362 0x273617a86a69397) (w 0x27461ef83a70735 0x1d2a4e9c3630ca5 0x1b624eac4e1111e 0xe5a4ebc6dd05ea)) (q (w 0x207419849d9874e 0x66429e49db87d2 0x56c0aa81b093bb 0x10443c9840893bf) (w 0xb6016805693c3 0x108e2ac85f10845 0x17922f8c31f06a9 0x22ae1e982f31156)))) (q (q (q (w 0x199a4f1c13f04a9 0x109a4f2c66b09d2 0x10224f3c4a70952 0x1afa4f4c4151012) (w 0x139c44d49eb883e 0xbac17684089137 0xb9a4f7c41513db 0x121c35449f18522)) (q (w 0x27d61f5841493e7 0x2ea4fbc35d0831 0x6c24fcc3bf1096 0x76409c806b80d6) (w 0xdac1b782f08273 0x142c176887086d7 0x151429748718a42 0x27f622684ba93f7))) (q (q (w 0x1fe10d807f0471 0x5c411cc4a70d51 0x14f4282878f0b0e 0x26e40e0876b1006) (w 0x194c08182bd0d3e 0xb1c35082cb0d06 0x1a6a4ffc49f06da 0x27fe4ff8a018956)) (q (w 0x27fa501c04f01d1 0x12a423749ff86e6 0x56c263446f898e 0x1e2c37485250a6a) (w 0x119425a85290ed6 0x281e4018410940b 0x2062504c2b50d41 0x28165028a070a0a))))) (q (q (q (q (w 0x48c283822b0a41 0xc7c3524a0b940a 0x283e39186a6941b 0xe6c46b80050601) (w 0x151424388329423 0x284e0b884789067 0x1a8250ac58f0351 0x183c4df4a17822a)) (q (w 0x286e22f82f09433 0x192a50ec283049d 0x19c2399c41f0e66 0x149250fc6d50796) (w 0x9fc1734a218506 0x10e2512c1d71447 0x12ac2364a2785ea 0xbbc1ba4a298622))) (q (q (w 0x28b62088a2b85da 0x1392517c90b045a 0x8a41274a3186ee 0xef418682f09467) (w 0x104431783df07ea 0x28d605b80088c5f 0x212251bc5650a5d 0x86251cc3bd061a)) (q (w 0x28ee129824f011e 0xf0a51ec35d0821 0x23541ed4a3f8602 0xd2521c3551483) (w 0x2d435140358626 0x291e1b989b8948b 0x29261de830d0a49 0x2692525c3f90829)))) (q (q (q (w 0x2544e849a58756 0xfee28083fa93a3 0x1572526c54705b5 0x150c49e455d8a8a) (w 0x1f662a287d8927b 0x175a4f1c0b913c5 0x150c4b445d78816 0x1936205864c92d3)) (q (w 0x157a4bdc54512f5 0x152442a455f8a9a 0x208e2a1882290ab 0x1e8a302c40b0c09) (w 0x15144b247a38a8e 0x22fe2a488be92cb 0x1b6036800300dd 0x26aa037c54911a5))) (q (q (w 0x1c4c348d38a8e 0x18f6205863c930f 0x1382394c5450e51 0x16124d5c88f0a1a) (w 0x140744a4f827e 0xfb449e40e98006 0x255e145895694a3 0x48a529c41f086d)) (q (w 0x295e13f8a5584f2 0x296610c80050289 0x94a52dc2f50e11 0x2542724a5d803e) (w 0x298608b865294bf 0x113438e4a6386c6 0x20543274a658e12 0x29a618f86a894cf)))))) (q (q (q (q (q (w 0xbb417783a71165 0x29ae22384e09167 0x1c62536c1531475 0x14ca537c705089a) (w 0x1bd2538c53112b2 0x942378c6f109d2 0x29143364a73816a 0x29d610689d4948b)) (q (w 0x29de4d5813d084d 0x1f6a53cc20d1212 0x26c11047db819e 0x29ee22689be8443) (w 0xcb44e284a50905 0x29f61b388bc894b 0x29fe49781531211 0x142a540c2050245))) (q (q (w 0xd8c3334a838752 0x1c5c27487128ccf 0x1a5c1f686fc950b 0xcc619f8330950f) (w 0x2492544c7b30d59 0x113428a4a8b8756 0x26404d8056951b 0x137a02bc0f301e2)) (q (w 0xe344254099871a 0xac415788e0951f 0xcb42f648e185ce 0x15462a8855c8bdb) (w 0x94248ac9150905 0x2a461068909004a 0x9409d8a8104a1 0x2340238008804b)))) (q (q (q (w 0xfb43414a93803e 0x2a5e22589be952b 0x134a51ac9e31469 0x8452e4a0f941e) (w 0x2a66188852494bb 0x142e10682050a15 0x194a54dc0b50cd9 0x274c25f4a9d838a)) (q (w 0x2a7e05b825093a7 0x944129813d1501 0x150c420893c9543 0xf5c44d85309547) (w 0x1cfc39685e70c72 0x1c8c22684369137 0x2a9e2328a20954b 0x1492554c4ad0d51))) (q (q (w 0x3ea555c29108c2 0x454173841502ba 0xa3c08a82e682bb 0x2abe0fd823e955b) (w 0x247a51bca3709a5 0x8c430b491f84fa 0xddc4ca82a29563 0x26561f383e1019e)) (q (w 0x48a559c1550245 0x18c3a14ab584fe 0x2ae61638a0a956f 0x8f228fc4fb0a3d) (w 0x107c0978a130fa2 0xe8c2fe47d183f6 0xc240a7845b066e 0x10ec23e84d709a6))))) (q (q (q (q (w 0x5c43e881a5086e 0x1f24398876f083e 0x8f42cd861d0b3e 0x1b022fec12f03f6) (w 0x1a0a3e8c6b902e2 0x102c2f84abb81aa 0x18d620586348be3 0x163e0d3858f06ad)) (q (w 0x1c7a4cec99d0a81 0xc2c38f4abd861a 0x1c7c21f8a38957f 0x207455e82f1102a) (w 0x192a40ec38d07ca 0x139c4024ac18a8a 0x17d428a8749086e 0xb6a402c7250ec2))) (q (q (w 0x7e41214ac38386 0xa3413e80ba958b 0x2662146c0070006 0x1954370499986fe) (w 0x152c38a46b58d6a 0x121c5094ac78a9a 0x225e13188969593 0x120c40984af0311)) (q (w 0x204e10684e28313 0x62a565c08f077d 0xa620c5c7f90902 0xd8c44442998242) (w 0x25341ec4acd8a8a 0x2b3e4a18626929b 0x48a568c7f3072d 0x13da0ecc1d303b2)))) (q (q (q (w 0x4d227bc21f159e 0x4d60d281a7001e 0x14ba567c1370245 0x10da288c4bb0a22) (w 0x11343754ad3825e 0x2b5e4ac84b895ab 0x10da56cc7c908f1 0x10041b54adb8f32)) (q (w 0x26fa56ec419082a 0x223c1cb4adf839e 0x11cc1ec439789ca 0x139c3b244738a66) (w 0xb14091476586ee 0x2b8e160878095c3 0x2b9627f828b0a41 0x31a573c36b0831))) (q (q (w 0x13e2063c22b045e 0x139c48043a38746 0x24060fd85a889f3 0x116a574c1c3105d) (w 0x2bae21b843b0612 0x12ea03ec07d098d 0x5c43e94aed890e 0x20e605088388fa7)) (q (w 0x1082577c1bf12b1 0x135a578c5530af6 0x10841d1c4d30746 0x154c2ac857b0c4e) (w 0x15ee0b481a48843 0x2252313c0970425 0xfdc20a489586e6 0x2bd63b5841495e7))))))) (q (q (q (q (q (q (w 0x112257bc2930a41 0x253257cc4ad0856 0x5c414e4afb863e 0x2bfe103885895fb) (w 0xa8414e8081128d 0x14841148870928f 0x2c0e20f84d69603 0x140a056c0ad0011)) (q (w 0x182c24a4503840e 0x2c160e183ac8c17 0x2baa39cc44d0e71 0x93a583c5590bfe) (w 0x1f32584c2250456 0x4dc51d47cd863e 0x2c361b7876a9617 0x1062587c1130829))) (q (q (w 0x13a434c4b119006 0x18c0d346958d2a 0x2c561bf87b89627 0x2c5e156819305a1) (w 0x16c244cc89900ed 0x139c45345b185ea 0xbc42348524914f 0x2c6e11881229633)) (q (w 0x148258ec3ab0a15 0x257433749a5934a 0x29c336466f8cfe 0x257627d864e8cff) (w 0x2c7e27d88190245 0x2c8615e82b90245 0x161a591c2f50e65 0x22122c3c1c100c6)))) (q (q (q (w 0x11fc46f4b2584c6 0x2c8c354447f80a2 0x27a46fc6ad0d4e 0x1aba044c089075e) (w 0x26f204fc69d164a 0x26621d7c12f142a 0x16a23d0c7cb0f42 0x4f451d4a1583de)) (q (w 0x2c9622e85249647 0x2162593c13d1211 0x140754b299502 0x140764b2b8006) (w 0x141429040ed8006 0x2cbe2328524965b 0x225a35bc6b70e1d 0x12fa598c54b0386))) (q (q (w 0x16741214b3392c6 0x2c162a68b048b3b 0x36a59ac50b0a41 0x217a000c0010ad6) (w 0x2c405640db85ea 0x8f409786a6815b 0x2cde27f85208ad7 0x1492513c12f144d)) (q (w 0xadc09147d78fae 0x223c3564b398576 0x7ec4d1899e911f 0x138404b87529347) (w 0x24d458c475389be 0x2cee0978a529633 0x2cf6097899f0d3d 0x2cfe0fd87b309a5))))) (q (q (q (q (w 0x2aba5a0c2b10245 0x26e43a24b4384ae 0x2a7654e86aa968b 0x2d263bc8b478352) (w 0x1aa25a5c23109c1 0x15043bc8b4d8e8a 0x1a6c54e869b1372 0x1b4c0b8870a969f)) (q (w 0x5c44a7854096a3 0x2d44768a7296a7 0x44608888e291db 0x1a7c35887290d55) (w 0x1eee0b887ba96ab 0x20fa4cbc9970da5 0xbd43814b579576 0x9fc13c879696b3))) (q (q (w 0x2d760af8a2096b7 0x28ea3aec27f0eb9 0x1bc42984b5f9612 0x1a425b0c6f50de6) (w 0x21940914ae195c2 0x242449782b1088e 0x12044134b638506 0x1fcc046894b1042)) (q (w 0x94409e80bd000e 0x209e10689091522 0x2f25b2c01f100d 0x944272813b0726) (w 0x1c7a5b3c27f10c6 0x20a25b4c9d5088a 0x2dae3a582ef0756 0x218a4e7c181139d)))) (q (q (q (w 0x109a53bc11f14ee 0x201c1418a75088e 0xf8a5b6c20d04a2 0x208c3894b6f8632) (w 0x1cac3474b718e2e 0x5c438846958d2a 0xa44c74b738dae 0x2c8a5bac7f30b0a)) (q (w 0xac45944b23823e 0x2dc438a4b298506 0x2dde226873496e3 0x216444182290431) (w 0x2de613f89728453 0x2dee42c82070245 0x2d160cd8a9d1689 0x2d9a5becabb053d))) (q (q (w 0x2aec0f786a51302 0x5c4164883f0fa6 0x129c4f38b7b0d52 0x2d9e34f819b058e) (w 0x2ca25bfc27f0f2d 0x5c44ce4b29954e 0x2cce59984bc9703 0x26fa5c1c45d1441)) (q (w 0xb3a30ac1c50c2a 0x21c451d4b85823a 0x78c57f82ce90e3 0x28ea57fc2e7101a) (w 0x1eba52cc85914b2 0x2e1e389870b150a 0x1c1438084e91361 0x2bea5c4c7030e12)))))) (q (q (q (q (q (w 0x18ec3554afb9576 0x242409e89769717 0x2e362438646827b 0x242415784471355) (w 0x18c3344b8f841a 0x22611980889723 0x26f2119c19b0d69 0x153456f46b5881a)) (q (w 0x576147815c937b 0x27f239ec54d0e79 0x42456e49fd8a92 0x110e14484428213) (w 0x174253cc11f14f1 0x103446f45d18816 0x237e2a18b32881b 0x23f202bc0ff00ad))) (q (q (w 0x102c4b048fd8a9a 0x1406280887892c3 0x222243cc54b112d 0x125c0c448898a8a) (w 0x1c545c387028313 0xe9c1778904912f 0xf0a1ccc9db0732 0x66c25949058046)) (q (w 0x288e0f18a2295bf 0x1f4c2d480d50d21 0x144c4b1852e9667 0x9bc392877d07de) (w 0x208c324883d1546 0x9d453e4b8789d2 0x12ec25f84f509e6 0x131a53ec5130a32)))) (q (q (q (w 0x10d40d9835d0896 0x18c17a87430d6a 0x172e2e586b49727 0x1aac35489b10d61) (w 0x26c639686390f66 0x1aac42a84ad0d4d 0x1abc35689b10f66 0x2e561e5866c9363)) (q (w 0x1abc4d88b978d46 0x93c092840c9363 0x1a9c39184d303de 0x95c25486490c3e) (w 0x26c43d984a70e5e 0x1abc3518b950d5a 0x2a74566440d822a 0x27324d8c6530d56))) (q (q (w 0x27324d8c9b10952 0x26c64d886a9095a 0x94427183f30e95 0x33c35281ef07ca) (w 0x5c43cf8979053a 0x1d2e3548b6d0d3e 0x1aac54e844d14f9 0x1d2c25684a70d4e)) (q (w 0xedc1d980a106ee 0x158c307862b1362 0x1cfc2a0872d0bb6 0x19b41e586530d62) (w 0x1d2e35186830d5e 0x10324d8c3cb0d01 0x45408b810f0e96 0x194c5c98a9c8e97))))) (q (q (q (q (w 0x284c2428b1316db 0x174c35186530e46 0x1cc42a087790e7e 0x1aa40b8864b0f92) (w 0x2d162548b449627 0xad434f8b130d4e 0x1aa42a08779022e 0x29ec3534b138e96)) (q (w 0x48c307827f1646 0xb0c54e86ab0e5a 0x2c4c16382b5094e 0x1abc08b86530e96) (w 0x14f41fb864e9627 0x215424284e710f6 0x2e4e54e86ab13fa 0x2e4c5b3c2e116cd))) (q (q (w 0x183c1e584270d4e 0x19b458982b50e5a 0x1a8c3578117022a 0x15043bc8b450e96) (w 0x1d2c08b86a9056a 0x172e2e589be8e97 0x1aac4dc844d14c6 0x12b425386a7153a)) (q (w 0x1abc08b86530e96 0x83c501474b8d46 0x280e27283e507c2 0x2c4e3298a9d137d) (w 0x1aaa5a2c3eb1479 0x112c325879b1626 0x45c0cd8b291442 0x12145b64b298e96)))) (q (q (q (w 0x1c8c0b88a13129e 0x8c44384b6d8d52 0x1f245b684a71106 0x1a9c3b787590e62) (w 0x2ca432585410d3e 0x21c63a581170506 0x2a74355844b15d9 0x1aa425486b11442)) (q (w 0x45c256864b0f36 0x21c635188710e96 0x1aac4dc8a630eb5 0x2ae435186a7022e) (w 0x21c23adc8710e96 0x2e0434f4aed856a 0x28ec0928a9d0d52 0xa0c3ad84ad15da))) (q (q (w 0x45c3a58ab90586 0x209c5b1475b90e2 0x2e1442c48278506 0x5c414e886503de) (w 0x15042b186a90d3e 0x2196141819b084e 0x2b0453187590d69 0x1a8c35886a70d56)) (q (w 0x43c43284a71372 0x1acc3ad8827022e 0x2a72432c19b0e96 0x1a7c0b8894f0952) (w 0x219425685410d52 0x1d6c41381170506 0x1ace0cd874b0d66 0x1aa434f8a9d16a5))))))))) (q (q (q (q (q (q (q (q (w 0x1d6c2bf86b2904f 0x25da359c74b0506 0xd74316474b8eba 0xdd420c462d8a32) (w 0x1544037475b9012 0x21964fa8aa28aa3 0x237a34cc0d50d31 0x2992438cac10f36)) (q (w 0x2a8a576c7351046 0x2a5635286ad152a 0x1abc432c8650d61 0x48a594c6ad0d66) (w 0x2d4e0ca82af16ba 0x220a5b1c973059d 0x6545b18b6d8462 0xa0c1738b5d16a6))) (q (q (w 0x48a594cb290d66 0xb1c536c2e714da 0x1acc59482c3056a 0x1e5a594cb2916b6) (w 0x2d761618b5b8eba 0x11ec09a833305d1 0x4d624381710aba 0x116422b83650ed1)) (q (w 0x29f444484f509e6 0x287c32c86d10fbe 0x19c436a86d70da6 0x1cb4315860f0d96) (w 0x115c279813485d3 0x1cbc5328459089a 0x1f3c396860f0e6a 0x4d6325876f107a)))) (q (q (q (w 0x1064340835d1111 0x2b2209ac1350796 0x1c7438384870fde 0x183c0b8899d026a) (w 0x4d641e87cf0e5a 0x19e438083cb16ed 0x27f209ac1350e1e 0x1bcc37586ed090e)) (q (w 0x1cb430781350dea 0x1d3c3a68422826b 0x19aa211c4871592 0x18e4307842300c6) (w 0x10b441e87cf0e5a 0x2e44325876f0e86 0x11ee325876f0e86 0x46c46f83650b2d))) (q (q (w 0x13d4279845908ae 0x19e41e587df0e6a 0x1c3c38886ed0cc6 0x183c11a813508f6) (w 0x1c2a1b2c72d0c56 0xba41b28665156e 0x237a174c64b0ede 0x13d4279866106c6)) (q (w 0x183c39a872f089a 0x29ec33b43658e5a 0xd94532447b8ca2 0x29ec37543658e6a) (w 0x11ec1b283cb0cba 0x1ad21b2c72d0c1e 0x19a43838b9106c6 0x1d641b2847b8de6))))) (q (q (q (q (w 0xd8c39443658c96 0x1d3e5c78a7e8ca3 0x1fbe36987d30e15 0x1d3c3598a23104d) (w 0x1d3e0cd8b2905be 0x8c45848a6b10b1 0xb7c0ca8123040e 0x2c22413c19b1652)) (q (w 0x27f6103823114d6 0x172a3a7c74f104d 0x11342e5c06306c6 0x1b5436986590d9e) (w 0xfac53848278d96 0x11ec535c303082a 0x1cb43ac86390eb6 0x288c0a484ad1582))) (q (q (w 0x172c384447b8d66 0x11ec37a866b14ca 0x1d3c25686b31446 0x27dc35a447b8366) (w 0x18c32587590b97 0x11ec37786650e06 0x1d3c25686b31446 0x6543a784ad16f6)) (q (w 0x11ee594819b05be 0x1a7c3a7c2b114ad 0x295e359847b05ce 0x11641ae8a6b0031) (w 0x13d4279873510e2 0x1bb433c87df0796 0x18e4315860f0846 0x10b441e87cf0e5a)))) (q (q (q (w 0x8d417486af026a 0x65c0c682570992 0x295c13f8a550d62 0xb9c1408b290e9e) (w 0x6635586b308f6 0x5c4150874d12cd 0x14ca09ac4870fa6 0x258c2cb82e987e2)) (q (w 0x13cc39a811b08ae 0x19e43ef83cb09ea 0x18ac09a86ed15c2 0x20f42ef872d0c72) (w 0xa8410e8966826b 0x2dcc34087df0fa6 0x1abc09a86f50e22 0x132411a81bf0372))) (q (q (w 0xa0413f82570fea 0x20f42ef872d0c56 0x2ca435982e70e9e 0x1cd40a78202826b) (w 0x6341e584f50102 0x48c33d87df0542 0x1c5c3778b510fde 0x177c00c81350e2a)) (q (w 0x295c396883d0c56 0x95c3fa84c9046a 0xb9c3a7828104fe 0x6659486b308f6) (w 0x12fa09ac0d512f5 0x18c4101c79b13ee 0x287c367844d0a32 0x1f7a10ec6cb0daa)))))) (q (q (q (q (q (w 0x113422b867712b2 0x2b5425e84bf08b2 0x18ac20c835d097e 0x108e560872d0f36) (w 0x299420c83cb0c59 0x108e21186f50d02 0x22f430681f30635 0x1144227806702f2)) (q (w 0x12fc35a83550922 0x1d6425e839d0bbe 0xd741b5883d0f36 0x1c1c20c8ac105ea) (w 0x108c379871d0d2e 0x2954162821d06ca 0x1d3c140827f04ae 0x11c4359847b05ce))) (q (q (w 0x1d6a0bcc019095a 0xfc42cb41f394d6 0xd96299821d8236 0x115c25b868f0e9a) (w 0x13d445e4423889a 0x146428a84b90792 0xd741b5839d0846 0x1fd455a82c50832)) (q (w 0x2b043cd82e704ae 0xe7639686390c56 0x14541ae83cf15ad 0x1bac22684190a32) (w 0x18e40f9839d0cea 0x2b04396879b0c56 0x7ce173828104ae 0x1a0453283cb0e69)))) (q (q (q (w 0xa0412b81f30dea 0x6fc0dc86af05ce 0x12b4359847b02f2 0xc8431b41798032) (w 0x16541f8854f0706 0x154c3b480a3014a 0x13cc1db83b30236 0x168422a845309ea)) (q (w 0x192434987350e5e 0x63416283cb05ea 0x1b4c091867b0e06 0x5e438a87170dde) (w 0xa043a78019095a 0x1fd4173825704fe 0x2ca426486b308f6 0x109c40a84148033))) (q (q (w 0x129c20c88030952 0x6659480190d66 0x28e37683cb0cf1 0x64052c2b50d3d) (w 0x1f4c59986f882f3 0x7bc164817915e6 0x9fc173815310c6 0xb0c3cb86b30032)) (q (w 0x35437b41798032 0x68c2e541b98d1e 0x1a2c0dc82f50876 0x16a42fa8759129e) (w 0x1074324864b0a82 0x10541fb82270c9e 0x7bc413875b05da 0xb240d9815310c6))))) (q (q (q (q (w 0x1acc13f8a2305ce 0x2ca40bc84ad056a 0x6416187970032 0x1acc00c82c316b6) (w 0x5e6258869a8033 0x19ea0d1c20b0011 0x29ba0f9c6ef0796 0x19da1c1c73515da)) (q (w 0x1bd21cec6eb0796 0x28644f244239362 0x1a9c22688550e5a 0x24f434044538d56) (w 0xf2c5b044558cfa 0x10441f5845588aa 0x183c31c84bf06ba 0xe740f9844d0e5a))) (q (q (w 0x2a2442a41f388a6 0x1c145c3867688a7 0x18ac34a84530e12 0xf3c45e44538e5a) (w 0x14540e6826f079a 0x1bd432e86750a5e 0xe742268b950de2 0x1cb4315863908a6)) (q (w 0x7ce35781f30d56 0x25da229c0191401 0xac455a447b83ae 0x1a6c23d87f505ce) (w 0x7ca23dc019081a 0x6434d814103b6 0x6434d81d712e6 0x106401a80cc8283)))) (q (q (q (w 0xb3c11780c70162 0xa040e881db03ae 0x11ec34d81d712e6 0xd620681410032) (w 0x1152063c38316e1 0x31c20a83eb1082 0xb9c14082570d5e 0x1a6c258840d006a)) (q (w 0x1fd409140358032 0x3363ae869b03ba 0xd600c8a010069 0x1a6a0a0c2af1355) (w 0x6b412741d18f02 0xd434d81d1040e 0x2d143ec40358032 0x28c21181ad9066))) (q (q (w 0x165a0f9cb77089a 0x72408d833906ce 0x194c3ec883314fa 0x18ac30782750d52) (w 0x13cc336872d0c72 0x2ddc42a821f089a 0x87c0d680a2843f 0x1aac35886af089a)) (q (w 0x1cb431c81170d4e 0x45400c869b095e 0x28e00c869b0962 0xd6051803505cd) (w 0x2de410fcae305cd 0x9d65118972845f 0x48c299818d0439 0x13d4279868f12b2))))))) (q (q (q (q (q (q (w 0x145c5bb845908ae 0x95c13c827f0a32 0x1cb431c862b006a 0x121c4fa8532843b) (w 0x7cc1ce43678e1e 0xd9c01a821d04ae 0x1cb431c80a3095e 0x7ca10ec0190d36)) (q (w 0x1c74384803504ae 0x1cb431c84af043a 0x1a6c11780190d36 0xba20f9c0a30032) (w 0x13cc0c68799091a 0x1f7c091851909ea 0xd412b827904fe 0x1cb431c862b0d26))) (q (q (w 0x12bc38587030e2e 0x19ec1e580190d36 0x8bc0f986ef0e2a 0xd605180190d36) (w 0xd414085c305cd 0x6434d80a30962 0x12ac53b8858806b 0x129c213820d14ea)) (q (w 0xd622980348147 0x93a0f9c60f1625 0x23fc178421d9102 0x106420a840107f2) (w 0x1134353422f9012 0x1cb422681f285d3 0x7ce35586a70d5e 0x23840f94367822e)))) (q (q (q (w 0x1134589438386ce 0xe7635586af0d4e 0x144a1c1c74f0705 0x1c9403985150182) (w 0x26fc30c86130ad2 0xe0c34d40c186c6 0x30622680c08707 0x1036274841f146d)) (q (w 0x121c22684b90cce 0x1aac55286a68847 0x814229c24f024a 0x115632485f50f02) (w 0x7bc44b84230d51 0x20f430e860f049e 0x2b3c39686391712 0x115417382af022e))) (q (q (w 0xe0c35886af0562 0xbcc45744238e9e 0x108c106814088ab 0x5061c184af084e) (w 0x5141c1c0290785 0x108e20f8710828b 0x92c04b83c10871 0x89451d8219024a)) (q (w 0x17d4226845308f7 0x49456d44538c92 0x7d42be824f0742 0x1234247841f03de) (w 0x225c3698aa30a5e 0x114c3898a850e16 0x18e430e85f51712 0x114e396883d0c92))))) (q (q (q (q (w 0x19242fa847b0439 0x1c443848a65083e 0x1da210ec71b0e2e 0x49421b8451089e) (w 0x13bc19a816d16be 0x14bc299847909e2 0x107c31c87310f92 0x1c3c3968ac1090e)) (q (w 0x1c6438a87070daa 0xd40a0821d08a6 0x876087822e82db 0x18e427481ad0e19) (w 0x8be396862b0a2a 0x145411787b30e35 0x95c396862b089a 0x18e45c4422f82da))) (q (q (w 0xfc432344538e5a 0x8743cc8693091a 0x1b4c28a83cd03ea 0x2a14385867b112e) (w 0x114c11787130e2e 0x18ac30e8123031a 0xd4396883d018e 0xa0413c82570282)) (q (w 0x1da2063c16d04fe 0x14bc19a83a509e2 0x114410ec44f0a66 0x18e40c6841f090e) (w 0x8be56087c90e5a 0x11dc11788db1065 0x121c20f87310f92 0x1c1c38781231582)))) (q (q (q (w 0x31c38c871d0e2a 0x31e0b6827904fe 0x1ac4354844d0359 0x5b6353872d0c72) (w 0x253a0d6c4e70131 0x1aaa117c69b02e2 0x6b4543416d82da 0x8ba0d6c5330a5e)) (q (w 0x43c173821f0366 0x6b45bc86d50a82 0x121c01a872d0c72 0x5b438e87150e1e) (w 0x31e0a08427018e 0x5b623d87bf10b1 0x2b04398844d095e 0x50406380350d4e))) (q (q (w 0x1fdc16741ad8d56 0x87e2578aff101a 0x2b043cd81170739 0x1a6c10f86ab045f) (w 0x31c0a081ad095e 0x13a435641418d62 0x6b41748514835b 0x50412b872d0c56)) (q (w 0x2bbc25c41ad8d56 0x87e2268515097e 0x1ac2174c3eb1545 0xe1c17841ad835a) (w 0xd7410f83031092 0x1cb431584191012 0x13d44ac8364843f 0x1cbc22c845709e6)))))) (q (q (q (q (q (w 0xcd639686390e6a 0x13d44ac81bf11bd 0xd741f585310a66 0xf3c1e68419082a) (w 0x48c33b818d066a 0x1e6c31c821f0d1e 0x21220dfcac10e5a 0x2afc20c421f870e)) (q (w 0x8bc0df433593de 0x9fc140827904ae 0x12bc34d80350282 0x1ac435580c7035a) (w 0x50608f8b0a818f 0x6cc22682031581 0x43c35586a705ce 0x1abc35880c716f2))) (q (q (w 0x2a745668652818f 0x31c25681170d52 0x6b635586b10d36 0x19420dfcb490a81) (w 0x9fc5914203838a 0x83453b8976845f 0xe341f04279895a 0x194c1b18b5486cb)) (q (w 0xe764dc86a9153a 0x1a0c35283ed0269 0xf1209ac69f0d52 0x2dac12384df088a) (w 0x6b21e6c38d16d2 0x1ac21e7c0c70962 0x1ecc42143f1952a 0x1ac435486ad090e)))) (q (q (q (w 0x20041b544518d56 0x31c256845088a7 0x4d609a86aa88a3 0xb9c0ca89fd059d) (w 0x4d609a86b088b3 0x116409a84ad0799 0x114425682790d36 0x12c41e780c7006a)) (q (w 0x9e61598135818e 0x12b41cec39d0d55 0x239c17843cd8d36 0x9d41e680c6879f) (w 0x12c409a8279035a 0x39c1f240c7818e 0x2455183f107d6 0x1ab41288a9f0172))) (q (q (w 0x13440f7837705c2 0x1ab43d9872309a6 0x129c41e861d0d4e 0x43c35880c7006a) (w 0x2dba09ac0c70e96 0x11f40d6c0cf06ee 0x107c0b8879f0afa 0x20f43e785410ac6)) (q (w 0x1a9c35483f105d2 0x1ab434d84e90d3e 0x31c25386b1021e 0x21943564135826a) (w 0x31c25486af026a 0x1a940b88b56826b 0x280a13ac69f0d52 0x9d413cc38d11d2))))) (q (q (q (q (w 0x1a6c01a84a7084e 0xd609a80c70146 0x25cc01a40a3821e 0x12a406380a30eba) (w 0x179c4b04035818e 0x31c25580348147 0x6fa063c2b5006b 0x2d7c09281171372)) (q (w 0x4d6063869b05c2 0x4d4091827f14d9 0x31c01a82c70586 0x6fe1fb8a02826b) (w 0x6fa13ac89f10b1 0x30432941bf871a 0x1aac35786a70cda 0x1a6a060c9b9153a))) (q (q (w 0x78c5bd42e986ce 0x4d4173880d03e6 0x194a09ac69b05d2 0x3fe336868301fe) (w 0xd41618b7f0269 0x36e20f80da826b 0xd41638141127d 0x1a9a0a0c0c7026a)) (q (w 0x2e5c35586af16ee 0x50412b82810d5e 0x7ce5cb86ae8283 0x215417a84e711f5) (w 0x1cfc2ed86af0d4e 0x12bc21386ab0d46 0x1aba0a0c1350282 0x7cc0a04281972a)))) (q (q (q (w 0x75c1734141822a 0xba6512812283e7 0xb0c09a83cd858e 0xba20a0c0350282) (w 0x1a92174c2c70586 0x31c34f43f19576 0xc7c520885e88a3 0x1aa435287231576)) (q (w 0x12e424287c288b3 0xfdc208835d1456 0x179c2fa879b08b2 0x114439f86490c96) (w 0x12bc08b810f089a 0x1abc01a81350282 0xd8c52144518d4e 0x194c3528abb063e))) (q (q (w 0x1cfc2e985e70d52 0x11440df84af0d3e 0x109c063810f022e 0xd409a8141095e) (w 0x1aac01a813505d2 0x9bc04d8578826b 0xcdc30584ed03ea 0x6f40b88a1308fa)) (q (w 0x19b43298723036e 0x2d3434186ad0d52 0x1a6c25a85291372 0x129c08b8115021e) (w 0x1a7c35386af0f9e 0x26e2a0883d0ef2 0xd404d811516cd 0x2d74063869b026a)))))))) (q (q (q (q (q (q (q (w 0x4d42558135006a 0x26c2568b4e8137 0xf12063c0c7022e 0xf84222804f1036) (w 0xe341fb81bf07ca 0xb0c1178796826b 0x50601a809b056a 0x163a0dbca231281)) (q (w 0x2a743528363063e 0x6f64dc86ab0ca6 0x1a7c09a86a902e2 0x12b415a869b0032) (w 0x6dc01a81410136 0x12c401a80c70592 0x6604d84a90136 0x1e1a01ac2f310bd))) (q (q (w 0x26ec0d2409b816e 0x109c55889aa818f 0x201a09ac20d1076 0x12ca0a0c20d0bb2) (w 0x269c4d4422f865a 0x39c1178187122a 0x25c2c2422f8852 0x1ce4353426f84aa)) (q (w 0xf162de873c85d3 0x246a222c7510601 0xbb451f420f841e 0xdfc58144518736) (w 0x114622883be88b3 0xcba23cc63d0d51 0x129c36f432f8682 0x12363f9898e88f7)))) (q (q (q (w 0x263a09ac1350011 0x24c52f448f8956 0x12464b086a88127 0x1c3a268c41f12e1) (w 0x7d44c844ef894e 0x144e0f78a3083eb 0x161228bc5c90ee1 0xa9c12a4519800a)) (q (w 0x2a3c1e180290a32 0x1db428cc7710172 0xea42f587e68af3 0x201c4e8839b0822) (w 0xf0c01482fd01da 0x14642bc80b9077e 0x270a076c0050a2e 0xe1417e82f11246))) (q (q (w 0x1dc405c83bf0786 0x102c35240ed81da 0x2a42076c0ed0817 0x3d4074451794ea) (w 0x1466547877081d3 0xbf42bcc36b06e9 0x20a41e18411070a 0x105c07483e685fb)) (q (w 0xbbc3e183490686 0x2e407683f705fa 0x23c2074c5190ee2 0xbf642583c3070a) (w 0xbbc208836b0739 0xbf41fa8a4f0d36 0x1dc405c800501d2 0x22c06240e98a32))))) (q (q (q (q (w 0xdac49680e301fe 0xbac07e8413067e 0x1a82045c3f505de 0x6c40d982e511a2) (w 0x10441f3835d0556 0x22c25988090fba 0x94c12b86ab089a 0xa4011801d04aa)) (q (w 0xbf417783f50786 0x14fc07486af0d4e 0x763b880b901da 0xbf417783f5140d) (w 0x172400e87710172 0x21b417e401d8ee2 0x2dd41e14023871a 0x7401182fd10da))) (q (q (w 0x2452014c7710172 0x94155808b8936 0x22a012c0b904a2 0x217448a408b82fe) (w 0x92062c2550556 0x22c062813b1182 0xa417e89c5064e 0x1dc405c801d0046)) (q (w 0x1dc42e4801d095e 0x60c156401d8816 0x9652482f08047 0x205c1fb852510ed) (w 0xa61c6881d07ca 0xfd41f9802504f1 0x13c07083e1037e 0xefc12380090052)))) (q (q (q (w 0x7410784e51042 0x3f43d14025871a 0x288419a82570d42 0x12bc42b40299492) (w 0x38427184e70052 0x1ac455e83eb0ab6 0xf841fb83f305e2 0x744a48009065a)) (q (w 0xe34012842710da 0xa7c34f40298ee2 0x17e42b1855b019e 0x91c29186af10be) (w 0x107401481ef09b2 0x1a9c55e85ed05e6 0xf841f982f10d56 0x744a48009065a))) (q (q (w 0x109c43683bf0e3e 0xa63b8838d004a 0x102a045c4fd0fcd 0x7400440298052) (w 0x31620587710136 0x191442f88d51325 0x3a620f86390be6 0x20a41c284a10f85)) (q (w 0x104448180ed87ee 0x249c08c41bf87ee 0x83e510891310a6 0x38410c8a1d0231) (w 0xca428383e701ce 0xc4446287e710de 0x104420a836b041e 0x1c05a81bf126a)))))) (q (q (q (q (q (w 0xa43b880c507ee 0x3b442e87c2837f 0x104422283c28433 0x1dc400e83f7037e) (w 0x11ac0198316837f 0x3a6074806e8067 0x20c213cc32907c1 0x12e430786010e46)) (q (w 0x264a172c53f090e 0x183c1f0864506ee 0x13a417284b90632 0x1aa4243853f089a) (w 0x22d449242e58d5a 0xd7417286af1232 0x1ac435586a70822 0xa40df877105cb))) (q (q (w 0x3a627480e88693 0x14fc29685651325 0x16c0be80528827 0x46414680690246) (w 0x104c27388830a42 0x27441ee80b50966 0x2684234841906ee 0x121c48589191472)) (q (w 0x3141fa82f107f2 0xfac07486af07e6 0x1aa401486ad0692 0x1a9c35581bf0d62) (w 0x4945a340538ee2 0x9fc30c8b5f0ef2 0xb0c22681230972 0x83c08c89b90d5e)))) (q (q (q (w 0x10541ae836b0622 0x123417880b50822 0x121424c84970d36 0x3840268915095e) (w 0x23ac1f083e7070a 0xa400e853f07ee 0x14c35586a7065a 0x1e7202dc771018a)) (q (w 0x13448a8411139e 0xa4196842907ce 0x386062805300b6 0x1c9428a825702d9) (w 0x14b431c863f0be6 0x5b622680290a7e 0x1e8a019c7bd0065 0xeec019417d84e6))) (q (q (w 0x13435083e9022e 0x121448a818102fa 0x1a9c20c80fd02da 0xbc41fc83eb0d56) (w 0x2d433683f307ea 0x12bc003822f131e 0x13a400e832d01c2 0x1ac401486ad0d5e)) (q (w 0x1dc4062805300b6 0xdac07f80c08067 0x14fc35784e90066 0xfe41f986b10d5a) (w 0x8bc4c780b50d36 0x31407084af000e 0x74029802900b6 0xa0c11440338ee2))))) (q (q (q (q (w 0x6040f5807682db 0xf12022c0450092 0x12ec52c861904ae 0x245425284850242) (w 0x1a8408c81c3008a 0x18bc20c80fd02da 0x24642258469062a 0x263c05a80331216)) (q (w 0xbc4257869b045e 0x3841fa83f307f2 0x14c19686ab00b6 0xa4214801d0a7e) (w 0x102c06280070ee2 0xce48c83748053 0xf9a022c2490a49 0x7d2024c32901ce))) (q (q (w 0x2bf4509819101a2 0x158c300874500ae 0x190431c87790ada 0xd4429881310252) (w 0x26e4341869f0ca6 0x19b40be86a1022e 0xe429f848f016a 0x1a6c00e809b0012)) (q (w 0x1aa4353841f0956 0x1ac427480fd094e 0xa44f380250d5a 0x1eba029c7710816) (w 0x14fc15681ef0c36 0x191431c893c80af 0x1441f483771326 0x13a402980e700ae)))) (q (q (q (w 0xbc420c890f0d5e 0xfd41f983f90d62 0x1ab420883eb07ee 0x129c4f386a9004a) (w 0x26c00486a70052 0x9600e87710816 0x1dc420588b51005 0x96014802506da)) (q (w 0x124004838f0f8d 0xb843b381aa8053 0x26e41ce82ad02ce 0x9cc39e4053822e) (w 0x1ee40f780530d42 0x18e42de87790c8a 0x2744336806f0c82 0xef405a86ad06ee))) (q (q (w 0xbc417d83c30e3e 0x1aac3b8802501fa 0xfcc1fa83eb0d52 0x20a2029c3f70d62) (w 0x14c34d405784f2 0x9425884ad0832 0x242a029c6af0822 0xbc417d845f0e3e)) (q (w 0x10441fb83f507e6 0x102c3b8802500a6 0x16e254802480a7 0xcb41f0405380a6) (w 0xc4422440779052 0x6a41ba812505f6 0x186434f87790092 0x26e40e284bd0e52))))))) (q (q (q (q (q (q (w 0x121c1c2836b0ca6 0x1a6c354842b00ae 0x26c2588009095a 0x14c1ae80250a7e) (w 0x1aac00e840b0ee2 0x83a062c6b100b6 0x112c24287c30886 0xd7429f84bf097a)) (q (w 0xe141b58653038a 0x12b404d800900ae 0x16c355801d00a6 0x102c06284b10d36) (w 0x2c82068c0250ee2 0x1a7c02480ed1242 0x34430c87790e86 0xdac32989b9038a))) (q (q (w 0x26c0048057070a 0x16c355801d00a6 0x12c434d84ad0d52 0x943b8840b018a) (w 0x26c0044049882a 0xe341f283e1009e 0x7420587710092 0x7142a88aa8803b)) (q (w 0x12c435686af0d36 0xbc43298abf1232 0xfd41f986b106d6 0x1aac00e83eb07ee) (w 0xd7401287710816 0x1a7400ec05b00a6 0x1c0468988804b 0x12419f83e28093)))) (q (q (q (w 0x741df89f9011a 0x72410e40498ee2 0x18e42ae84b9029e 0x1884322879b0f92) (w 0x194c024837709ae 0x7ec29f8117022a 0x121c1ae869f004a 0x1f9a024c6a9083e)) (q (w 0x194c35784e706de 0x1a842af840d146e 0x7ec29f80fd0092 0x121c1ae869f004a) (w 0x1aa4353841f0d56 0x112c09284488093 0x16e450882880a7 0x14a4024839d02f1))) (q (q (w 0x16c1c2836b1006 0x262a024c29b0ee2 0x194c0b889b9038a 0x1f2a062c02503f6) (w 0x34619f83e7019e 0x1d4454c80a11685 0x168c2b180d105e2 0x1a9c20f84d70c46)) (q (w 0x864062869b0962 0x7ec20a80490d62 0xddc35480250d5a 0xe1440186ab06d6) (w 0x126208877100b6 0x7142ae86290c21 0x1abc27484b10d36 0xdac329835d0a7e))))) (q (q (q (q (w 0x31640186ab090e 0x1cc038802d0d05 0x7f434d89b9038a 0x2334258856903e2) (w 0x28433686190c26 0xbfc05984b901c6 0xa422583e70016 0x3140198a2f067e)) (q (w 0x121c20a82e501fa 0x94356853f0a52 0x1aac1bb86a906ba 0xe141b586531006) (w 0x1a7c208877100b6 0x1fac17f400b8092 0xcfc01483e7056a 0x2a62016c4150ee2))) (q (q (w 0xbc417d83110286 0xdac3b884b1005a 0xa5401780c8805b 0x22408c81230166) (w 0xf9c15a82bf057a 0xbac19f80290fce 0x104420a836b1006 0x2822014c2b90ee2)) (q (w 0x264c31185bd0e4e 0x2a6428e825709ce 0x1a9c01482f10622 0x105410c80fd005a) (w 0x12434f800b0d62 0xddc21586a90d5a 0xdac32988030d56 0x10443b8805b070a)))) (q (q (q (w 0xf9403b88b68017 0xe1442583bf0053 0xb63b883691006 0x212c1df886d0051) (w 0x59c48a40298ee2 0xbe19f885d132a 0x9a41318a170cd9 0x1c943aa4049804a)) (q (w 0x714226812f0a2a 0x12b434d86a71372 0x1abc2748049095e 0x105401286ad0a7e) (w 0xdac329802d0d56 0x1dc40058029070a 0x12b4492405b8822 0xa41c2805b1232))) (q (q (w 0x2c2088771005a 0x13b4578405b8a52 0x135c0a781c9089a 0x187425e84b909aa) (w 0x2abc2cf859b0f36 0x12424287510142 0x14fc35787c31276 0x1dc420a847106ba)) (q (w 0x940fd836b0ca6 0x1cdc01740718d5a 0x139c3d4402f90ba 0x28428e8257155e) (w 0xbc43a883111532 0x1ab40fd8071005e 0xddc01686ab004a 0x16c3588029070a)))))) (q (q (q (q (q (w 0xbe3b8800b0822 0x71409787731411 0x12b4336869b0d4e 0xbf405080b3095e) (w 0x1a7c47589170012 0xe141b58653005e 0xa407e86ab071e 0x16c3588415005a)) (q (w 0x1dc429f84110016 0x2344fc400b804a 0xa600e83e5077e 0xefa005c00b0815) (w 0x13c547802911ee 0x2c1c683e507c2 0x19fc351400b8ee2 0x2e005840a8053))) (q (q (w 0x117c24384130d4d 0x1494355837709ce 0x1abc4878a490a42 0x2c1f584190092) (w 0xb612b86b10d5a 0x1c9412080530a29 0x284320863f0b46 0xbec35583c300de)) (q (w 0x2c1f5853f0952 0x1ac427486a9004a 0x12ac097869a805f 0xef405082f30bee) (w 0x13e3538025077e 0x1a84029c1171371 0x1a6c16e812f0352 0x112c26384ab0366)))) (q (q (q (w 0x16f43bc862b0a2a 0x104c3118645090a 0x1aac02783771326 0x941f5853f01d2) (w 0x1ac4274841901fa 0x1a9c20f800b07ee 0xbc41fb802f0d52 0x13e00583f507e6)) (q (w 0x139c29080c3052d 0x121c35383770826 0x1aac22f8a391342 0x13c357890f045a) (w 0x1ab41f5801d0832 0x1aa4016842b0d62 0xfdc1fa83f305e2 0x2474290402d8016))) (q (q (w 0xfdc20c80490d5e 0x13e12b800b07e6 0x4bc12084550c85 0x168c2f984af0d36) (w 0x113428a86330c56 0x12b435384a70d56 0x13c01680250a7e 0x2c1fb86b109d2)) (q (w 0x14c063405b8d5a 0x14e012812f0356 0x121432981c50fc5 0x59c3508483022e) (w 0x1dbc2da80530e7a 0x4bc120859f0b32 0xf7405084af0d36 0x28e44d086a70852))))) (q (q (w 0x243c11686ab08be 0x106407e805b0d5e 0xfdc358802507d6 0x2c1f983f505e2) (w 0x27e2016c04f005a 0x21dc0478a490186 0xcd41df801d1302 0xfcc1fa82f107ee)) (w 0x7600583f9071a 0x27c02d13ce 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2139948428184489377798),(5,1802335),(11,130868802688602808906743815),(12,1116998822741934174),(14,1094498968963571807),(17,842270998598467723),(18,778294),(20,117657945169943),(22,1089991520777011295),(23,41875428523068714879008281355778515000),(25,76171514204273410609610896),(26,13208765039629923311714),(34,1121523862846365847),(36,88518806986809),(39,1085487921149640799),(43,1053963273782313099),(48,12322888963682014994439),(53,6494042137350181625991),(54,11678122127),(62,596758433233548811791408177292),(63,1378133375638200343),(67,64079857652130375701569672),(69,9187573055373639852232),(73,133605830647955),(76,1099011914909573335),(77,120410953146515),(79,9150404786067171975200),(81,1932103070188789786),(82,16980123706),(86,100615582834826),(96,5030631862443314334299178018398240),(101,32038452888361113923944458),(102,8892199938872944361518),(105,85837127803393394184757267),(109,108203325485551235583762519),(110,102814874558598),(111,3383643),(116,532352000289206517292780544092),(125,995396683457306760),(127,85772108693537),(132,10537345169),(136,1085473625417654417),(141,222104838832168),(154,5111781311830436381587432015020166),(156,788223404620783751),(158,8966158057452187615415),(160,73450729886136376067539078),(162,8486470643495065673878),(163,55012618834602977764950150),(174,12953395353),(178,1121529913046163637),(187,17531343052985563827470346),(188,1892398),(196,626468692609219500911581560987),(197,124806113878154),(209,842273747645841542),(214,990912320115400731),(219,1139516820879048849),(220,8486484144393913065499),(222,72543592605871064368930858),(232,106114953125934),(236,98967926202513),(243,132503232192657),(246,72542670448848202592682128),(249,869295894897696928),(257,37783101309035418944151566),(271,1094501167718375624),(272,130870499870139428324483097),(273,9187577560622870315190),(275,16645005533),(278,1135044011537268948),(281,1080969473349263407),(284,1974378),(309,11806492703664101392409),(311,8929174493463661822102),(314,8486331036855090684078),(315,36269877760486248263516184),(320,136349643120727),(331,1121530459848974488),(332,1116998273120706712),(372,69517957539321730818506800),(397,3357685765020355543046),(402,118210990096519),(407,121510666264714),(408,128656887865482),(410,9298253506070055223452),(414,198465338834984),(422,8154384215269987958920),(434,1094495670428688586),(435,614090803521097051254200975407),(437,14228791441),(449,118208708395143),(459,8966135553199758000274),(460,73148646149317537614151818),(465,921139219441970303187357696050),(470,576512433712398368),(471,255044061059643067450268180494),(480,118211594076231),(486,9334921796642510594208),(487,1040449725651370188),(504,119857236893723),(509,1139544312226996437),(514,14832697501),(517,1785951),(528,61479310120983581885907971940762877992),(529,9298212923639857995875),(552,73148498570861897797746822),(553,968388829588406417),(556,111829881547431942942285874),(567,74962293209714411527602344),(569,63145347830456800377844449370605707290),(572,1053912687723634770),(573,132504036917312),(575,15906463915),(584,1558374120105402394),(590,9335169527061703000269),(593,1135037413930541228),(610,9335174030110098104529),(616,13355960682153648021546),(631,136355616063594),(635,297140974715081595626671513649),(636,1666466566462398514),(640,9335147007963584700620),(641,1139544311555612853),(645,9298262511619103187123),(648,7708226811946787259666526789640240),(649,133605830058035),(651,76171477315281164759916679),(655,1139547611231748280),(659,136904768422005),(672,28992077918),(679,213856219643910),(681,213308745809960),(682,222652312666118),(683,224851335921670),(684,224853617901608),(687,37783101309046965024325649),(688,2810167),(689,3547451),(691,216057524879400),(693,11438017184404234190895),(694,3547421),(697,3350817),(698,9187473950338616336520),(699,220455571390504),(700,1080980472828887240),(701,11142099159290017587238),(702,4722888963654916227154),(703,139104933011640),(704,1121528814004240556),(705,218258695880776),(706,8929061901822569136274),(707,4722659242686766383121),(710,20335034462),(712,316946806048744545341571121166),(713,3186995),(718,16624574905800796888285198),(720,3449175),(721,3547447),(722,128650578813027),(723,3121467),(727,2842939),(728,13208332681419566800943),(729,136355885244595),(734,3547457),(735,1441220604597829680),(736,3099395317538511470598),(738,12080996520),(739,224306009833544),(740,127008022913159),(744,576510785049116686),(745,3514703),(747,12322906983029065572432),(749,3514711),(751,3416379),(752,3416411),(755,3514715),(757,136905574195409),(758,1058466323049701515),(759,2842959),(760,1504261105521393734),(761,3383655),(762,3449191),(763,31133455732197912253612054),(766,2434173912501107104681488659439663),(769,14832853192),(770,3948044635120968810538),(773,37480832969660159670714408),(774,1414180314733232157),(778,4722875446808451342353),(779,1099011914909311159),(782,3416435),(783,3449203),(787,950361788171845811),(794,1558304301049856026),(797,4722929494952654913628),(798,576519582350270546),(801,13208413754460270542886),(804,28186771550),(805,28455207006),(806,4722884453457749278807),(807,9003105606939157643476),(810,864786795631353905),(823,1116992773347090489),(844,9297861642867312123931),(858,1504258906229702670),(859,9150639005139001606187),(884,136905573867689),(911,133605361377478),(912,2941231),(913,133056611278947),(917,13872496542763753201752),(918,27717009502),(919,4722911482202540408888),(920,3481959),(921,38689869460746878073749542),(922,4722911475605470642232),(925,11142297321521979711530),(926,11806425149669892284448),(927,28723642462),(928,4722789852024635015190),(931,1094477525801844870),(932,11437526296992653131814),(936,118211527385238),(937,9003105606937009922230),(939,136905574195401),(940,3481935),(942,1085473625350676640),(943,16174882976),(944,3449143),(945,3121473),(946,606654394809750490895824412698),(948,3099395317540793450536),(949,16980353224),(951,3481903),(952,1753183),(954,172635338530842),(955,38689426680315922522431502),(956,3547439),(957,139103053766856),(958,3416445),(959,869293696008708268),(960,106114953126063),(961,1121502421899804825),(962,842269349062525062),(964,1139547611231699122),(965,121510061637744),(966,136352327803005),(967,16644571265),(968,139104932995256),(969,139104933011688),(970,136352327802993),(971,139101174399144),(973,3481969),(975,1414189110826229786),(976,35063091929836598069747738),(977,4612208486566060294176),(978,8486484158686758821927),(979,11843386224801097670685),(981,1135009373095297180),(982,102266796662930),(984,32340684347767820887670790),(985,138555109056627),(986,11142315338119445266446),(987,9150639008432972570679),(988,13651153631026661179442),(989,3947868971642804027406),(992,11437445227251558113302),(993,9335169527061367455956),(994,105561236906039),(996,3481963),(997,1414193508872806426),(998,13355929156955450859567),(999,3416427),(1000,8633913996085943459883),(1001,4722848419710780194863),(1002,11437765008663691845682),(1003,13208990254245236981830),(1004,1711436585461702748),(1005,102816282927131),(1007,113643749955257344492765209),(1008,8634112159971199967296),(1010,7084382990303103352984),(1011,1121530463741853896),(1012,136901547139241),(1014,1914089222441615402),(1016,1914056233065988110),(1018,106115020226720),(1019,8855306449626147848336),(1020,1859759),(1021,138555110105300),(1022,16107872413),(1023,134156727500975),(1025,16174973137),(1026,69955552220664109067963232467118645286),(1027,1094477526070509718),(1028,1679520),(1029,1094477526070542490),(1030,106115221528736),(1031,1950121864529895450),(1032,133605361377430),(1033,1099011913835569335),(1034,133605831188693),(1036,16712106153),(1039,98416760938634),(1040,1094498968359362743),(1041,4612231017210527285304),(1042,4722789871818260496410),(1044,1053963273782313164),(1045,1441220604597829664),(1046,8633918497494601515146),(1047,563001634830286880),(1048,13356005721448725102666),(1049,4612194984016132948048),(1050,133604756594739),(1051,136902151184556),(1052,1396217599444312114),(1054,27918336094),(1055,576512433309696026),(1058,1855553423610380396),(1059,13959897233),(1060,126458267320520),(1061,14430126215),(1062,136905573720217),(1063,106113609965617),(1064,1049444827861950624),(1065,136904768413865),(1067,623996742240588306150480822446),(1068,8486331036855090659496),(1069,136905506611381),(1071,13208413754460270772294),(1072,824256049930616982),(1075,136905574195431),(1076,616566985978818297132450717900),(1077,1139547611231781084),(1078,129207314825421),(1079,1080992019110232231),(1081,1711502557166149724),(1082,896342341883292443312474710090),(1083,9298276039463033012434),(1084,4464535439940503601184),(1085,139104530301141),(1086,1053958323832209555),(1087,98416425255046),(1089,136905573802167),(1090,576512433712463904),(1091,576529479565557852),(1092,4612194984015461744688),(1093,38689795678261536532856864),(1094,132504104632497),(1095,124259109585010),(1096,1121529914053157077),(1097,195164521971718),(1098,132505916383377),(1100,6490886100053677720783442755985440),(1101,601692661014597149105536589850),(1102,13577380161132188532753),(1105,133605361377485),(1106,8966171583096624423116),(1107,1878135743378858076),(1108,1950129011758137376),(1109,60147527928094857838018574),(1110,63145348290971402350547985950191345693),(1112,1666466560019808338),(1113,131955691249808),(1115,85222285721734),(1116,118211594117258),(1117,106114416181405),(1118,37783101318056363772248104),(1119,1020120928945452853645913292880),(1120,12416549032),(1121,9335151511563212128460),(1123,120960977616923),(1124,1135044011537178808),(1125,16711614581),(1127,14020646962703608021049),(1129,11806479192864816627729),(1131,1089990971021230278),(1132,113643749955257345633607733),(1134,1504253958830006342),(1136,869297544769044625),(1137,1085473625417711761),(1138,14429634631),(1142,64987585052536518210691208),(1143,8929066404872709161106),(1145,1396214294534086678),(1146,15200693613226860347424),(1148,11806479223655571660841),(1150,940931148534689195368192213057),(1151,1089990971021205705),(1152,4722884448507799199770),(1154,118207567487111),(1155,73148646153823890047664332),(1156,1094477526137757862),(1157,1135044011537268957),(1158,9298280542513911357661),(1159,1135044011537342665),(1160,136904768495769),(1162,1090000867967975594),(1164,1135044011537080521),(1167,136901614297260),(1168,136904701305001),(1169,1679563),(1170,76171514204273412018962632),(1172,8892393620597372199057),(1173,130306826453197),(1175,73450729886136926427529384),(1176,4206335084795594637352),(1177,819738705199775883),(1178,1139547611030405333),(1179,9187564044322335940742),(1180,13651153627726985224245),(1183,139101174333608),(1184,16980123816),(1185,1842034374364004401),(1186,13208413748962376736809),(1187,777460801234050365134383431720),(1188,133605092679827),(1189,1094477525197996179),(1190,28413151371721600143802394),(1192,1139547610829095133),(1193,1950089428668301334),(1194,136904768495785),(1195,136904768495797),(1196,37783396502006285545832488),(1197,104575551798932480008347677),(1198,76473745663672971553325268),(1199,1058448728716075162),(1200,1558304301117038618),(1202,13577366650331427610672),(1204,11806479223652350337056),(1205,1747432393037717551),(1206,1819489987075645487),(1207,102816485294234),(1208,1630361895557619754),(1209,12953387165),(1210,106115422847144),(1211,12953542824),(1212,11585037213481465929757),(1214,6899906535768877908119),(1215,8966135548799832473746),(1216,1094498968963571890),(1217,1094498968963571893),(1218,73450582456316567458594962),(1219,8929066404873044705419),(1222,1040449725651321031),(1224,31131758528153741401669642),(1227,8855274904080005603375),(1228,111829918476942290041921591),(1229,1878064824006098994),(1230,4722789847626051567654),(1231,11437499272096421175334),(1232,128107534688406),(1233,777520040665255826518918438959),(1234,136905439813816),(1237,9298276039463032750258),(1238,1089992620221554834),(1239,8634058074443668545626),(1241,9335174031210079281335),(1242,139100771745960),(1243,1139547611231699126),(1244,9664061455),(1245,105560699969583),(1246,1657386792259166225),(1248,4722789847075960176654),(1250,129207314784410),(1251,1135039056150757441),(1252,13577366650333306880080),(1253,1562800753113382926),(1254,15435751495),(1257,13577452226972899672112),(1258,9298276039463032791218),(1259,1035945574924869696),(1260,995415378779332754),(1261,1053962723422060682),(1262,139104597278893),(1263,833262149740863630),(1264,616567590367932117104318840988),(1265,968374537145409671),(1267,1974499),(1268,1135026967093182620),(1269,8486321992267675230262),(1270,1135028616763613340),(1271,1135026966354985116),(1272,1121502421899878560),(1273,128651249983597),(1274,1310813),(1275,1310801),(1276,968389380820631698),(1277,1711436585663078508),(1279,139104395862189),(1280,1974318),(1282,139104932995241),(1283,16175038676),(1285,139104932995244),(1286,14630608971),(1287,111834567592453638510764082),(1288,73148498570861901959028936),(1289,13355929156955920621615),(1290,806214708352213018),(1293,1121524415823773900),(1296,136904768495799),(1297,869295344739156113),(1299,13208337187767973240879),(1300,1049465171041706152),(1301,131955691233424),(1302,131956161028240),(1305,1103483076057931942),(1306,7932924208295196156042),(1308,128108541436114),(1309,8929061902373466046630),(1310,1802321),(1314,100615448084504),(1315,132505177284623),(1316,1121514518809747640),(1317,14698152093),(1318,1441220604597764128),(1320,14020088512500852285469),(1321,13208386729564038815782),(1325,1135033558256771143),(1326,101167351849095),(1328,12953329680),(1329,106113677533265),(1331,9003105606939359002838),(1332,15704219723),(1337,968375087236792473),(1340,623996742166819330510323900585),(1344,842273747646120104),(1345,1135041812513841332),(1349,623997044472097268399620202696),(1350,113643749955257346237980728),(1351,133605361377415),(1352,1094477526137757831),(1353,10403111055),(1355,13577853047339735187473),(1356,136903225057464),(1357,118209782145048),(1358,131951059410991),(1360,8523238036351483216022),(1361,563016481593081948),(1363,1121528811319910569),(1364,1892458),(1365,136904701386921),(1366,106114684625049),(1367,11437499272096421175318),(1369,101716906573991),(1372,139104932995265),(1373,85768014356507),(1374,1094502817254269129),(1375,1094495120404390089),(1376,233104854622302),(1377,11806492730053185888288),(1378,11437247068317056942099),(1379,136355549028417),(1381,118211594313875),(1382,4612194984015461482513),(1384,69521278372144197561409710),(1385,13208337187768711438383),(1388,1914089222441812010),(1390,10738704529),(1391,131957100691503),(1394,136905506693301),(1395,14228390033),(1396,4612194976866689736736),(1397,891425031574052344718489354278),(1401,16980336800),(1402,16980181152),(1403,136905573802137),(1404,1089998668676251814),(1405,47152054991591260272681002),(1408,623997044361407791257462661287),(1410,508958439301832736),(1411,7261399777570449922909246547361830),(1412,12282405030),(1414,139103053684881),(1415,14765203601),(1416,16174973088),(1418,111830250545370408986271794),(1419,76169411027718040785748122),(1420,76473745650164370754699433),(1421,16443080872),(1422,9298262516566905512115),(1423,1139547611231322284),(1424,16980074664),(1426,136905372786872),(1427,8966158054153451397289),(1429,119857237680263),(1430,139104932765880),(1431,136905372401833),(1432,36574175430877293685628960),(1434,76171514069136283052466355),(1435,136905506619573),(1436,12550733981),(1437,108203104088588605979025455),(1438,93698613726899766747914287),(1439,111834936590322284357967927),(1440,106115422912680),(1444,15975961310911032246286),(1445,133605830860978),(1446,11142887365099632590862),(1449,1121502422638190769),(1452,1080990361923018823),(1456,940910601334199779887437021270),(1458,8965959893569615552647),(1462,136902151168181),(1465,9298212957725321977899),(1467,38690090848697360352739384),(1470,1414216051008692274),(1473,1121528813870129335),(1474,1135009372759728284),(1477,8855013684859546353756),(1478,38690238436166247341867100)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573788,get4 s2573788 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573788 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18ac11f88350a29 0x217c2fc85f30b46 0x9429f8049089a 0x14e3fc869a8093) (w 0x292412b85f7025e 0x13c35580490d5e 0xfe419a801d083a 0xfdc01283bf0142)) (q (w 0x1c7c17d86a705e6 0x2c1f983f505e2 0x19b200ec02d071a 0x103c12b826901f6) (w 0xfcc1fa82f10626 0x1ab4215802e805b 0x1f0434d402f895a 0x145431984af0b46))) (q (q (w 0x1a9c074844d0d52 0x1abc274802d005e 0x14fc3a889190142 0x1ac401286ad07d6) (w 0xbc440186ab07ee 0x7400583f307ea 0x9455f82f0804b 0x2c1f983f5003a)) (q (w 0x2a2c3f3400b8ee2 0x30c2bf89ec803b 0x2c20540258216 0xb603182028017) (w 0x2292017c12f0e91 0x73c44e404985de 0x16e4c6871e809f 0x148440c87e509c1)))) (q (q (q (w 0x195c4de86c280df 0x1ce448821e80e3 0x1a1a03bc30b0779 0x1cb2044c6710202) (w 0x150c38b40b38016 0x1a6437f40c58a92 0x326005809e818f 0x1c52068c9b90d35)) (q (w 0x1a92070c5430a8a 0x3b61bb80e988f2 0x20ba07dc00b0e7d 0x2c57d41218016) (w 0x2c06a894c8253 0x151431d4131863e 0x285444d41438016 0x5c4094416d8016))) (q (q (w 0x158c3cf86a88253 0x21241bb83d70bd2 0xfac4f68abb0952 0x1a9400584ab0d36) (w 0x161c329417d894e 0x1aa435081710a8e 0x3f4087810d0d62 0x200c25584190d36)) (q (w 0x5f60be84a70802 0x21220c0c1e513e1 0x4bc4e040ed81da 0x20dc59b41bf8016) (w 0x20da0e4c1df111a 0x119442941eb858a 0x1aac0a186a883eb 0x5b2101c17d07d6))))) (q (q (q (q (w 0x5f4355420f81aa 0xfac55d816c8433 0x22f20b6c17d01c2 0x1a8447c84050606) (w 0x14cc29884f509e6 0x1df42a085bd07d6 0x8640b6800b107a 0x106210ec17d01c2)) (q (w 0x874357422986de 0x13cc46c811a843b 0x155418d8493039a 0x113403084b9097e) (w 0x1a7432980d901ae 0xddc1eb83d30d4e 0xc0c1b7830b077a 0x183c31586ab080a))) (q (q (w 0x1cfc39685e10ba6 0x10641ae84ad107a 0x80c1f5816d021e 0x5f4070821d0032) (w 0x18635286af0016 0x1f9a06bc4ad0405 0xfac4f680d990e6 0xb6407e841882db)) (q (w 0x147435082570622 0x16f429884e70a42 0x2c41e877d0a82 0x1df41f5816d080a) (w 0x5f406b800b107a 0x1d943f3416d80c2 0xfac4f68abb1092 0xa2453941cd8016)))) (q (q (q (w 0x15142a386e08407 0x5b60be816d043b 0x8be28e843f09bd 0x1aaa124ca6907a5) (w 0x7ac54c427993e6 0x73408784050832 0x5f406b806102da 0xa443f489f080c3)) (q (w 0x1842a2821881af 0x5b611783bc80c3 0x1a920bec3a70756 0x12bc34d406180c2) (w 0x18603086b0839b 0x1a6a062c0c50e39 0x75c4f841eb960a 0x86624387cc83af))) (q (q (w 0x20c20f9c28f03e5 0x256c348427f863e 0x20f42f0800b0c7a 0x2aec248428d8016) (w 0x20f42f082958d4a 0x18420383eb0016 0xbf61b7884685cb 0xbfe3ca8ac70dc1)) (q (w 0x1392172c78f05c9 0xc561df897f011e 0x2912124c00b0491 0x1abc04f82d904e6) (w 0xf5c1bb83bf0d42 0x20f42a085e10b7a 0xfac0058abb0762 0x27e03084070f1e)))))) (q (q (q (q (q (w 0x129c25781eb0df5 0xb9404f86db0016 0x7ae05c8324813f 0x2092172c75f0ed5) (w 0xef41bb83259576 0xfac3b584190616 0x2c04f80fd00c2 0xbfa194c061080e)) (q (w 0x40c32f42e585ca 0x101c20c868d06d6 0xb9419486db07fe 0x27e030809f01fa) (w 0x1ba172c1c305ad 0x106401284e1048e 0x117c18889a1084e 0x13ec28e857f0ed6))) (q (q (w 0x22a2037c061013e 0x1a8435585e90a9a 0x1a940058abb07ae 0x118c188841901fa) (w 0x13ec28e83eb0ed6 0x101c1bb857f04ae 0x147403784ad1472 0x1be030809f09f6)) (q (w 0x158c35481710545 0x2c55d83d70bd2 0x137c0f783770d4a 0x1a6c254842709c2) (w 0x84a04fc3eb0956 0x2be1df84e3015e 0x1812194c76b00c1 0x1524385433582e2)))) (q (q (q (w 0x152437d43498e1e 0x23c05d43518dfa 0xefc42584e3015e 0x2ee14686a4815f) (w 0xddc05d85490d5d 0xb0c14d86ab015e 0x137c1e78426815f 0x1a6a05dc2ed05d6)) (q (w 0x13843ff841d066a 0x9242f485630eea 0x2ec1bb83511576 0xca405780190692) (w 0x1bc03083eb013e 0x101c030409f8016 0xc9204fc227013e 0x1aaa057c6a50016))) (q (q (w 0x138a05dc6af0a92 0x3044fc84e7011e 0x106407e8117022a 0xefc1de83cf0616) (w 0xa3608b82288183 0x2ec0608377015d 0xfac20183ff0ed6 0x27c25384af0d36)) (q (w 0x1a9a057c06100de 0x1abc35580c190be 0x1bc16480ae864b 0x129c05d40af80c2) (w 0x1bc04f80af0032 0x20644a0409f8016 0x1bc04f80af89f6 0x19bc16e406180c2))))) (q (q (q (q (w 0x27e0f189f080df 0x1b9a0f1c00b0759 0xca63c6871d0a96 0xd2630b820d10ad) (w 0x3b61f584a901d9 0x9fa1a8c9ed0652 0x404341439d883a 0x1aa21d6c6a10cda)) (q (w 0xec600586b11716 0x18f43e784e710e9 0xeee18f883d171a 0xd441f583290761) (w 0xec6030869e86a3 0x5021e2c3a71091 0xb621c1c8070706 0xf7619486a10cde))) (q (q (w 0x59c24184dd0559 0x44c4dc8233034e 0x1de41eb80cf07ba 0x20f42a085e10b7a) (w 0xddc07e832907d6 0xd06005834b0682 0x120440580cf1049 0xca41f583410692)) (q (w 0xddc20484af0d36 0xec425388490016 0x27b41a884ad078a 0x27b425683c513d2) (w 0x137a194c6a506a2 0xeea1a0c377073a 0x150c35743498016 0xe7635880e906a3)))) (q (q (q (w 0xeee2378851098d 0xe721a8c3510d61 0x279c1e2887706ee 0xe764f683eb0952) (w 0x1aaa062c0e10189 0x38635886a90692 0x1a941ce83eb018a 0x2c0628366873b)) (q (w 0xf14257869b13d2 0x12b419489ed094e 0x27b40764329873a 0x1ac42a386a081db) (w 0x1bfc2a386da86cf 0x3b61b380ec873b 0x72426384651681 0x3b434f842702ca))) (q (q (w 0x200c20484a90696 0xca44f6806100e6 0x1c2c54b851c80e7 0x14c418f84e70cc6) (w 0x37c3be879b07a6 0xb6c2da85b70b76 0x229c2db40ed8016 0x3b41bb82db02da)) (q (w 0x1ac410e82330d42 0x19ec13086c281db 0x5b20e4cac31056 0x924298837709ce) (w 0x16d42db80df0efa 0x1ac410e86a10392 0x11c0ca834c82db 0x2c5c01b80eb0246))))))) (q (q (q (q (q (q (w 0x216c10689490b92 0x3b4089816d1242 0xfac258869b0d3e 0x3f403989ed00c2) (w 0xde194817d0812 0x1f6434d87631585 0x1be437d839d0962 0xfac01b86ff0db6)) (q (w 0x51a01bc0fd00e6 0x4740d8846d008a 0x1341e182d1032a 0x2cac0758301008e) (w 0x13fc259869f162e 0x21241c887e709b6 0xca44f68061006e 0x5f4045403780e6))) (q (q (w 0x27e40b3894a808b 0x25841bb80cf037a 0xd5a026c00b0492 0x1342f2875914c6) (w 0x2c4dc86ab063e 0xa0c09e404d8d52 0x1a6c352869f009a 0x13608a81170962)) (q (w 0x3a4075c5450d55 0x13442483770d62 0x1cc02289e9006e 0xca44f6806107d6) (w 0x221a022c4a7006f 0x1ac42a2804d8016 0x1143f384e70d56 0x27b41948037095a)))) (q (q (q (w 0x2b2c4fc403787d6 0x1ce005858c808b 0x22aa076c3770781 0x2c1df83c306ee) (w 0x101407c875e827b 0x43c5884147806e 0x5f6113861682db 0x1ac4354827f0d55)) (q (w 0x1b441f58348837b 0x72636b86d30a8a 0x87610e89c70dcd 0xacc1f5814701c2) (w 0x51c01b80610392 0x72625780e18d4a 0x1afc084844d00e1 0x183c2da8b3100de))) (q (q (w 0x1be00581c30e5a 0x3f420c835d05d1 0x31435581c300de 0x2012037c6af0016) (w 0x204000407184c6 0xf4c1eb82430642 0xef41e183770142 0x4bc32182f305ee)) (q (w 0x1b8436e86e50d76 0x17843b085f500de 0x3bc1f5883d0c92 0x18434d800b018a) (w 0x3840e48147095a 0xdc1d882b3006e 0x7ac06e81348003 0x425684051292))))) (q (q (q (q (w 0x61d880e1006e 0x2c32487610ad5 0xe9c1d5881280c3 0x69c3ed83d680df) (w 0x150441e87790bc2 0xef41bb84db0016 0xc2c11989b90a3a 0x3e420c836b0622)) (q (w 0x1a6c202840107d6 0xec40e484a7043a 0xacc01b80e10002 0x1b0a000c0370762) (w 0x48a01bc703025e 0x4352408181ae 0x38600586488003 0x109c074851300c1))) (q (q (w 0x98c255869b07d6 0x1e3c25486a10d5e 0xbfc07440618d3a 0x100c1f583cf06ee) (w 0x3e6000806107fe 0x13942d180a111e5 0x18f41bb8541077e 0x98c354800b07d6)) (q (w 0xbfc35786a1084e 0x51e0058878826b 0x1a92022c04509c9 0x1a7407c8061026a) (w 0x4bc226807080c3 0x98c39e85b90d4e 0x1a6c17f86ab0d5e 0x18425684a7095e)))) (q (q (q (w 0xd8c031859080e3 0x3e6370865b0466 0x1c634e80710d41 0x40e34181030ca5) (w 0x41ff841906d6 0x4bc07c413581fa 0x113420c836b0d76 0x4d436e86e50dc2)) (q (w 0xffc34d807101fa 0x12bc25684a705fe 0xec2030c00100c2 0xad40008061057e) (w 0x1aa2030c0010762 0x9414b4071941a 0x147418889a10832 0x403084fb0ed6))) (q (q (w 0xc7c4e583d2804b 0x1aa435280618016 0xc5c1ae836b1372 0xa6415c812302c2) (w 0xddc484869b016a 0xf3c223843d0786 0x109c3fc876b05f6 0x41f5840302fa)) (q (w 0x3e61d8802500de 0x11341ea834f097d 0x1abc35386a5064a 0x16ec06f85f30f36) (w 0x1aac0e18ac30b6a 0xeb41bb86a10016 0x33c05a88130d36 0x120440583830a72)))))) (q (q (q (q (q (w 0x5f425684af083a 0x425382ff07d6 0xafc01283b101f2 0xec206fc0010762) (w 0x37e00080df056a 0xec415e891f0afd 0x6000802501be 0x442483c51421)) (q (w 0x29442d3860c804b 0x3e651a825481bf 0xf6209ac00b0765 0x2c1e9417d8016) (w 0x7ae00583b68393 0xed210ec00b0771 0x2c1ed42278016 0x92600583568467))) (q (q (w 0xd5214cc00b06b1 0x2c1ad42e98016 0xbfe005882285f7 0x1cba185c00b0e81) (w 0x2c2a043178016 0xc96005883c8643 0x22b2194c00b0c95 0x2c46e43498016)) (q (w 0xd3e005895a869b 0x1cca1aac00b1065 0x2c2be43578016 0xd6e0058aa286b3) (w 0x2b021c1c00b1599 0x2c239439d8016 0xece00587d28763 0x2ba21dac00b1111)))) (q (q (q (w 0x2c4ce43b78016 0xf0600587768773 0x20fa1d7c00b075d 0x2c58243cf8016) (w 0xf56005890087a7 0x2e321ebc00b16ed 0x2c30a43d98016 0xf76005873487b7)) (q (w 0x221200cc00b0031 0x180c012400b8016 0xfd6232895487c7 0x1a720f5c5db03d5) (w 0x11d42d840298052 0x10263ac873105f6 0x102e32784ff0245 0x2c7a068c1e101a1))) (q (q (w 0x21ac24f840d8456 0x104c17083668827 0x281c27e85210836 0x1ab450384fd0bd6) (w 0x56c25184c68827 0x118c3b5442b823a 0x11221ec4fb0a3a 0x5b44f0838d13ce)) (q (w 0x24441b682ed05d6 0x167a022c4631442 0x4bc11f859d0812 0x1a8c4e686a90d3a) (w 0x13940f786a71372 0x254c2ee416d8052 0x273434e821d025e 0x5b41bb86a30d4e))))) (q (q (q (q (w 0x129c4f384a90052 0x244414684ab0d36 0x118c29282571442 0x104c21e8367008a) (w 0x4a434f40458d5a 0xb1415886a50d52 0x1a6c30180010816 0x129c4f384ab102a)) (q (w 0xd9c1f583f5008a 0x1163568413087a 0x132455c890f0c05 0xbbc4344129808a) (w 0x4a42538a070822 0xddc46387ca8253 0x168410e869d0d3e 0x1ad42ea85cf0ac6))) (q (q (w 0x8c4290416d85ea 0x8fe4d284108463 0x171c35382f90aad 0x89c10e83071706) (w 0x1a7414182510142 0x15402c809d03de 0x34c078829f0f96 0x15b42b185a101e6)) (q (w 0xfb41a785e90bc6 0x19b434f837f1576 0x1a9432986830d62 0x45408780fd1572) (w 0x1560948045022e 0x9450340598d46 0x148422e83a9004b 0x27655c890f0a4a)))) (q (q (q (w 0x941d384c30821 0xa2c54188670a3a 0x1641df890f013a 0x11426481291572) (w 0xea42f58410804b 0x2441cd83a700b3 0x9402284c90252 0x243c2548300804b)) (q (w 0x132455c884b077a 0x9402a86a3008a 0xac45538974804b 0x941fa897680ab) (w 0x27607586b0804b 0x23fa069c01f1209 0x7140bc40eb87ee 0x9f4519852081e3))) (q (q (w 0x39c4be81b081e7 0xfac3ec41298306 0xe9e4d0846c8517 0xfd600180070179) (w 0x20e1d080830b81 0xb5a1d0c50510cd 0x5bc2aa811b04b2 0x69c093812d02d2)) (q (w 0x46e2de87790352 0x23f2093c0b30c71 0xc8405985bd0c72 0x152c00541a78a8e) (w 0x102e089841a8813 0x104e105808d0559 0x276a21fc5ef0491 0x1b9a221c0e50122)))))))) (q (q (q (q (q (q (q (w 0x13a43ef444589d2 0x9ee13d82508893 0x1156350854d0d55 0x1c3a22eca0b0d5d) (w 0x6a434d445f883e 0xf8c02c8a0688d7 0x171202cc4a91092 0x11be290822b1032)) (q (w 0x11ce33980a70d75 0x219c23aca390a39 0x12063af8af488f3 0xe52241c5050a39) (w 0x12ac06843959422 0x1dac24f8463098e 0x11541b3840f08ba 0x120a068c78f0a1e))) (q (q (w 0xbc408e83a11452 0xdb41b4850f08ba 0x3442088a470d36 0x34622a878f06ce) (w 0x34420c878b0829 0x115425a83670a52 0xda64a884c681a3 0x281a1d0c3f706cd)) (q (w 0xd9c1d08411098a 0x11521d0c78f08aa 0x120e1b3878f140a 0x1a7c20f837f0669) (w 0x4f415e86a70d46 0x46434d85250186 0xfac20381e103aa 0x1d7c50383690952)))) (q (q (q (w 0x344176846306da 0x11541b3878f008a 0x27fc20840c3863e 0x30c22a83670ed6) (w 0x3462828a068187 0x30c11c413d8a7a 0x8ac3c840c388aa 0xd9c0618a0a8457)) (q (w 0x1e3a061c4550f1e 0x8ae1b384550456 0x1af415e85fd0d99 0x1a6c08c82570512) (w 0x1be425581e70f22 0x103c253846306d2 0x143c25a84070ed6 0x12a437b8481008a))) (q (q (w 0x1e3c241822b0246 0xe84061836708aa 0x8ac091849f027a 0xd9c22a878f0906) (w 0x4f605988f48187 0x3820f3c37f0439 0x1a82115c4d30c3e 0x1e6c1944335827a)) (q (w 0x83e1f6820e86cf 0x4f21b4c5db0439 0x266c19243a18386 0x120e3ac832888ab) (w 0x1f62246c2570015 0x1fb41944127824e 0x1d7c2028414891f 0x12663e483288927))))) (q (q (q (q (w 0x121c2a280b31089 0x128604b82168937 0x1daa1d0c54d0741 0x131658784a585fa) (w 0x13664b884cf0465 0x124a26dc1170829 0x8dc575410b8216 0x138e134831689bb)) (q (w 0x123a279c18112ed 0x454014448f863e 0x8244f38b4a8a0b 0x1ab41bf86348413) (w 0x1052283c6a50d52 0x217c36e45138c06 0x120e24185d68a33 0xd7e1b0835f0b8d))) (q (q (w 0x7ae17a81eb01f5 0x180a291c9710d79 0x2034061452d86da 0x15061f184108a7f) (w 0x60c4ef80470559 0x3842fa87d6808f 0xc922a3c2f5083e 0xfb4348454b8186)) (q (w 0x126423e45518e22 0x1b5413186c88933 0xcd606183348aaf 0x1ce09280730351) (w 0x128e0cc853b0945 0x6922adc7310b61 0x2d4c173455d8386 0x151407d45658506)))) (q (q (q (w 0x39443e89da8ad3 0x1a4516456b800e 0x15b408b806c8adb 0xad400e892510fe) (w 0x2a9c49080d708d2 0x2d04510801f041a 0x28ac11f401f840a 0xbb459a406d924a)) (q (w 0x142a11fc52508da 0x12ac2908b1d145a 0x8aa2b6c069048e 0x1874507422b883e) (w 0x1aa22bec6ad0a96 0x1ab435186a70a8e 0x274c35545478186 0x163625885468b0f))) (q (q (w 0x163e3c082a50361 0x1184234811700d9 0xad417381231442 0x81412380550562) (w 0x12ea02acb53041a 0x1b635586b104f2 0x1a6a2c8c2f503cd 0x1e6c25d81c30b1a)) (q (w 0x1a84358832904f2 0x15406180b90d56 0x834292844b0346 0x11844da44bb848e) (w 0x83425d854715f2 0x9c05c824b040a 0x9e0d18055048e 0x14d4197817f1229)))))) (q (q (q (q (q (w 0x11a4208812307ee 0x149449a82f11532 0x226408c432f8a42 0xcfc20a83450d42) (w 0xafc2de8915075a 0x100c24b8321054a 0x1aaa197c0c3065e 0x9c257869b1376)) (q (w 0xd9c25f434580aa 0xd741a283678d56 0x112c234801d0822 0x12b41978525047e) (w 0x2974102820d004e 0x30c123801b0162 0x151a00dc1a300aa 0x91c05c820d164a))) (q (q (w 0x6c25381a300aa 0x1c8c46584d28037 0x152c30e86ad094e 0x119435381230562) (w 0x8140f78525164a 0x1ba2013c20d048e 0xf9c590877b0a72 0x6c073804b0ada)) (q (w 0x6543f4812280ab 0x6c10280550252 0xea41cd4055848e 0x2e42588a388173) (w 0x83402a85210a4a 0x6c00180bd048e 0x1a6a001c69b0416 0x92c102801f0b1e)))) (q (q (q (w 0x6c40af823e803f 0x91c292856d0962 0x6c0c180270496 0x2484257854680ab) (w 0x2d4123820d1642 0x7c34d80550006 0x7e01984108007 0x1aaa02ac32b1229)) (q (w 0x2f635080b987a6 0x8344d280fd0829 0x1e9c5614129848e 0x1a8434186b10d4a) (w 0x30c29084e70d56 0xf9428581290ffa 0x269410285211506 0x83412380270006))) (q (q (w 0x45c00f4129854e 0x142c17781290aca 0x91c01389a50a42 0x154259401f841a) (w 0x1494490846905e2 0x2c8459685210a6e 0xc0cd82a5003e 0x9c00d8247041a)) (q (w 0x30c00586a08007 0x94c5508b008037 0x834091828703ea 0x9ea00fc003040a) (w 0xa1c5934027840e 0x4a60aa88c080ab 0xb9a0aac2890a49 0x6da0afc11703b6))))) (q (q (q (q (w 0x94a0dbc0c5022e 0x845b241db8006 0x8160c984128043 0x4a640581930251) (w 0x244102818b1041 0x9520c5c0070826 0x4a610682510252 0x24c3fc84470281)) (q (w 0x140c582550252 0x116436d4141841a 0x1b7c36e86d90dc6 0x1b7411586e28317) (w 0x241a0c9c0c30dbe 0x81624e88290752 0x93a103c3f7140d 0x4ec14381db83b6))) (q (q (w 0x8ae1fb84108277 0x137a081c1030d41 0x94061423f89f6 0x6de0db80c2804b) (w 0x1272123c2ef0a01 0x1534561427b87fa 0x4c61f6813085df 0x110a195c5430891)) (q (w 0xc9c0c44007800e 0x22e176808a8313 0x10aa193c2ed0789 0x15141ec416382c6) (w 0xb4c06182da865f 0xd164bb80c285b7 0x109a1e2c54907ad 0x39c01143d788c2)))) (q (q (q (w 0xf663e2869c8047 0x81429e84c10821 0x81a102c50f07ee 0xfdc4148205070a) (w 0x62102c50f04f6 0xfdc1a8420786a2 0x119c263427b8032 0x19a42a4866487fb)) (q (w 0x8140248a068827 0x81c35780bb094e 0x14f2024c01904f6 0x281c20883a90982) (w 0xa8a102c01906a2 0x158c2f087cf09b2 0x5c412485d50b9a 0x1ab451e831f00c6))) (q (q (w 0xbec2198970840f 0x1dbc3ac87c90356 0x13940f782a30b5a 0x1a6c0318171040e) (w 0xc7c35380d50956 0x11c421380490d4a 0x641a880a50952 0x1a0c53082050472)) (q (w 0x119c3cb40a5821e 0x103c161876b098e 0x29400c835105c6 0x29400c83510a76) (w 0x29405d8018814b 0x1bf42a186fe814b 0x19ac2a18668840b 0x1fd40cb8122840f))))))) (q (q (q (q (q (q (w 0x288c1b981e900f2 0x81a03cc0a5036e 0x1e40668063127e 0x6de052875d00ba) (w 0xb1c10380631401 0x6de02e8079036e 0x18c16183cd0d35 0x1e40db8413018a)) (q (w 0x190a02ec05d014a 0x1abc35586a7139a 0x17400c40798d46 0x65c0cc807c80bb) (w 0xb144f783ba80fb 0x3160ef8199058e 0x65e36a85430dad 0x1a5a0bec43f02f9))) (q (q (w 0x81406a80c70a86 0x5c42538550818f 0x5f42ea85630542 0x3141ae805d0492) (w 0x31c255869b040a 0xb1c00c82b1032e 0x31e02480a5058a 0x31c18f854309dd)) (q (w 0x1241638019040a 0x5f4253871082fb 0x6410280c7063e 0x1ca024c049058e) (w 0xb3c1738b090366 0x124066805d0f56 0x2943ae8977014a 0x1243ae893f06a2)))) (q (q (q (w 0x2943ae88bb014a 0x2c5435740498092 0x12405d405d8d4a 0x15fc51d40198032) (w 0x4dc34d40498506 0x151415a86b0814b 0x641618048818f 0x3360ac88528093)) (q (w 0x12616381230092 0x1ac400c80c70586 0x48a063c6ab0a8a 0xa0c173819516da) (w 0x56600c80d70032 0x24942368ae51709 0xa0c2928a2b0622 0x134358417d8032))) (q (q (w 0x6444184e7018e 0x43c0be841107d6 0x28820bec159022e 0x6406383670896) (w 0x1aac1b1817d01e2 0x25da063c15914c2 0xa0c06381db019a 0xad402440c78032)) (q (w 0x12600c80c70586 0x9d2063c4410a49 0x12400c82831706 0x3c62558048819b) (w 0x3320bec11711c5 0x3ca066c04903ba 0x77c09180190496 0x336066804903ca))))) (q (q (q (q (w 0x26e4066807304a5 0x5f40d981dd0d36 0x56400c80250506 0xac400f40738092) (w 0x7e00c80491572 0x1a7c34189790d51 0x9419086a50ac6 0x7c07884a70d36)) (q (w 0x640248159021e 0x3343018410819b 0xb3c0cc84c708c6 0x2ae4112810f003e) (w 0x64024815900e6 0x7c2618524803f 0x7e02480190506 0x48a039ca210031))) (q (q (w 0x12403984650462 0x2162039c0190506 0x2c94039811d01e2 0x641418049003e) (w 0x7e000864e8033 0x1392024c4fd045d 0x2182039c3910422 0xf6435740cd82a6)) (q (w 0x3ce2ab86b881e3 0x4763538a8d0d5d 0x194a0a9c19910d5 0x1a840acc6ab039e) (w 0x1a8406180c88333 0x4d617a81348193 0x6de1f389ad07d1 0x77612185610439)))) (q (q (q (w 0xf92018c031010d 0x212c19683bf116e 0x32a043c365071a 0xa7c14e8041031e) (w 0x19b413986ae8197 0x84612b8a7303d3 0xeb2117c11515e5 0x3a211cc2b5057e)) (q (w 0x92e35286a306fe 0x49a13ac4c50471 0x2c3c35586a907d6 0x1ac4093c4ab095e) (w 0x7cc061827504f7 0xfac26d427581fa 0x1aa4192877d0fb2 0x12bc35583510d62))) (q (q (w 0x57c09182910956 0x1ea0afc2af0562 0x28401481af08a6 0x98407087610482) (w 0x49409b81570d3a 0x1a8459c82b703b2 0x1ee336815f0186 0x1c8c034874709c1)) (q (w 0x59c13f81390362 0x126c24787cf09ce 0x1a9c35286a9064a 0x12c452586ab04f2) (w 0x7aa034c7f90956 0x4de35180290796 0x764257807b00d1 0x30c1d682b71672)))))) (q (q (q (q (q (w 0x3f411c86b102be 0x1ee0f9897680d3 0x30c09182bd04f5 0x55e07e806900f6) (w 0x1ab41f5835b0d5d 0x1ec061812682bf 0x1a40ab82b90d62 0xdbc289407b81fa)) (q (w 0x1a613a8068824f 0x49c17e8603082d 0x55e1f58b0e824f 0x19b2034c06900f5) (w 0x5640f1407b826e 0x6be0228350826f 0x1aac3ec877d0a95 0x12a43b586b107d6))) (q (q (w 0x1ac20ecc0191552 0x3a20f5c6af06b6 0xc9427387cf0682 0x12a43558545065e) (w 0x1a941f58aa9095a 0x8e63b586b10c06 0x1a9407484cb04fd 0xc943e786a90a8a)) (q (w 0x180c1f586a9065e 0x1aac2a282390d5a 0x1f2a074c76b0d62 0x9d655d834f0b5e) (w 0x1ac206fc1fb01bd 0x8e413dc76b02be 0xc6423789148507 0x1a9419285e10392)))) (q (q (q (w 0x121429884e70c06 0x2cc31c82830a66 0x1aac2a2823901d2 0x3a61f5876b0d62) (w 0x1a8c2908839077d 0x3a41bb837f099a 0x168c141853109ce 0xfac05983210c72)) (q (w 0x1ab434e86030d4a 0x1aac2a281d90472 0x57a074c76b0d62 0x1ac40748239121a) (w 0x139c02640e98ed6 0x30c0afc3eb009b 0x14820ecc76b0d62 0x76442683ad091a))) (q (q (w 0x6435080c304f6 0x18e406c41d9880a 0xfac35585450166 0x9ec074876b0d62) (w 0xfac1f1824a81b3 0x129c07486ad0c06 0x1a7a125c0d90473 0x1a8c1bf827509e6)) (q (w 0xfac125802507c6 0x101434186030d4a 0x1a7413d86ad01d2 0x8e20ecc0d903b2) (w 0x3660ec80d90186 0x1a7c513892f0d39 0x1a6c194820f0e62 0x119402c84ab0d46))))) (q (q (q (q (w 0x180c35285250896 0x1a9c20286830d62 0x3a4264876b035e 0x77c350405981b2) (w 0x13fc3d184c70246 0x7c12b84e70a36 0xbc41a5805902c6 0x103c2538427102a)) (q (w 0x1ac430183eb01fa 0x106406c80e90ed6 0x1ac41f5804d0bd6 0x364264876b035e) (w 0x44f38a66809b 0x1a7a02cc0d90c06 0x143410481d9841e 0x6bc02680590756))) (q (q (w 0x1dac35886030d4a 0x36426484050d06 0x1aac2a2815e809b 0x166026876b0d62) (w 0x10ec357841d0445 0x57e11a812f0c86 0x764409806f15a1 0x1a940cd815f0d3a)) (q (w 0x1a9c20286830c06 0x1514194873101d2 0x1343b586b10d56 0x7a026c0d900b2) (w 0x1640748427102a 0x13200fc0d90c06 0x434d86a3139a 0x3a4301801f095e)))) (q (q (q (w 0x30c005401f81b2 0x7cc49f400b85a6 0x24fc081404d858e 0xa3c018876a80b3) (w 0xc61ff8407023e 0x40c01882c700b1 0xeba018c40701fe 0x286a02cc063038a)) (q (w 0x922037c40307fe 0x121c4e440e9863e 0x57e1b5840a823f 0x79a0d7c171079d) (w 0x71635286ad139a 0x1a820ecc2ef0d41 0x30209bc0c3026e 0x30635586af139a))) (q (q (w 0x10ea0f3c1150ebd 0x243a0f9c2f90266 0x15ec2a942238992 0x8e612c825f12d6) (w 0x5be0b78065037d 0x11da125c0a91589 0x10da13ac3330676 0x15fa0a5c1510296)) (q (w 0x1d4c290427b881a 0x54c4d982cc8507 0x107c367428f8a06 0x27ac36042a38da2) (w 0xb3e3a3895e859b 0x9ea169c2fd0c05 0xbdc2e0427b82a6 0xe041bd89710082))))))))) (q (q (q (q (q (q (q (q (w 0x258417d8275060a 0xc7c074863d083e 0x179c19487c90eb2 0x17435842e381f6) (w 0xbbe3d9811c80bb 0x1a9c35284590d51 0xc162ed822685f7 0xe5c04a80910251)) (q (w 0xb5a196c20d1042 0x14ba199c0b30b6a 0x20a219dc2d7096e 0x1aaa1a0c3e11246) (w 0x87a1a5c6b106aa 0x212210fc80306da 0x1241de407780ee 0x43456e404985e2))) (q (q (w 0xd3e3af8512821b 0x10621aac28904a1 0x9cc2044365822a 0xdb600c86a086cf) (w 0x20c418c828b07cd 0x7dc1be84d68517 0x181c304854f0b06 0x53c25b84950c16)) (q (w 0xc2401f80110322 0x1de452981ab0772 0x187419487310642 0x107c24c8337064a) (w 0x646274849a807f 0x1da0fbca79125d 0xcde2088a07070e 0x1be13d806f0f25)))) (q (q (q (w 0xdee0008abf0c05 0x20aa1bec4070829 0x107c13f4381919e 0xcc075837484ff) (w 0x26dc3564033868e 0xd1e4c086ac81d7 0xad435481710d3d 0x156c2cf43878186)) (q (w 0xdfc0318060872f 0x81c10288150d5a 0xdcc296880307d6 0x109c20c841506ba) (w 0xd1406181810952 0x2432030c3870d52 0xf8a102c3e306f6 0x1a8c20a875f0952))) (q (q (w 0x1861c3809d00c2 0x7cc17c80170bf1 0x1ec432c805f0056 0x96c13281fd02fa) (w 0xe5c120824304ae 0x4bc0b880c3014e 0x18c1ae83ae802f 0x6cc46486590836)) (q (w 0x19c43c182930222 0x11426480c3002e 0x5e0b886cf032e 0x105420c875f0409) (w 0x12a415180170d46 0x65c2a286d3008a 0xe1c03087d116e6 0x1aa40b880c30032))))) (q (q (q (q (w 0xae15a80c2802f 0x1aa40b8869f013a 0x1a7c15a835080bf 0x5c02f80c3004a) (w 0x2cea00bc6a902e2 0x1b1202fc73b0e42 0xd42030c6c70a86 0xf5c11f4111804a)) (q (w 0xb840bec0bb0a3e 0x1eb404b8225042a 0x65e0618019056a 0x48c0cb89f10175) (w 0x894061809d058e 0x25c0be8122832f 0x6415a87ad042a 0x65406182df044a))) (q (q (w 0x8520bec09d032e 0x9402284c909e6 0x5f411280c30032 0x64030419786a2) (w 0xfdc1f240618186 0x81e25486a683e7 0xa742d6876f0e76 0x5f40f7869d0d3e)) (q (w 0x30c00c82b5002e 0x13144dc4215832e 0x68411e82690cda 0x68606180190d3a) (w 0x1eec103c12f040d 0xa742d587610342 0x1a74354845d0d3e 0x5c0be82c703de)))) (q (q (q (w 0x65c0618019056a 0x213c4cf417d842a 0x16ac3b787610e76 0x30c0fd829d0b5a) (w 0x27543564197825e 0x5c03081970343 0x186216842702fa 0xd3c34281310d79)) (q (w 0x1aa40cb86c712e6 0x6403080450522 0x1a7c06182e1002e 0x18608880c305ce) (w 0x184173829112ed 0x1861a880c30222 0x12a438485430e0d 0x940c0812282fb))) (q (q (w 0x30c15882af02fa 0x943fa80c282fb 0xb142c084c6832f 0x3a4347848506ba) (w 0x65c03181310f9a 0xa742d687590f92 0x1c041a781fb0dee 0x1c2433086cf0d7e)) (q (w 0x6401280450952 0x1840be80170186 0x58c20d406186a2 0x48c1a780c481d3) (w 0x48a062c0c301d2 0x3143c1818100fa 0x30c08b87f505ce 0x1a3a030c06106e6)))))) (q (q (q (q (q (w 0x1c0436782c10262 0x77c0f281230e12 0x30c254801700c2 0xd3c3d282af00fb) (w 0x4440ef81e50246 0x30c03080190952 0x1ae40988684818b 0xd3c3d282af0582)) (q (w 0x4bc360888d0d8e 0x5c0308111018a 0x31606180190952 0x1b04166834f0a45) (w 0x3a602280c30032 0x112c09189570185 0x1f2022c04500be 0x1141a786f702fa))) (q (q (w 0x16243e780e90d52 0x79425480c5034a 0x1840d9811103be 0x1ab2022c0170186) (w 0x1141a8405f89ca 0x1860618941008b 0x128c3b5880307f9 0x11403081e507fe)) (q (w 0x298420b40618186 0x1f60618063148e 0x30c00c812f0d39 0x1a7c1f882a0818b) (w 0x1a9a074c5890bbe 0x5c07481ab018a 0xad4164807d0952 0x31602280610186)))) (q (q (q (w 0x90405088110051 0x162c0fd87610d5a 0x9a410381ab0f76 0x1aa434f86af0cda) (w 0x2ae400b80190d3a 0x120403e8115056a 0x11403080c3018a 0x17a022c09d002f)) (q (w 0x1861bb841d099e 0xb1c0918aab0185 0x12cc06180450586 0x2ea022c0170336) (w 0x105200bc045002e 0x11608b8419161a 0x29c17a837f03b9 0x1143fb808080fb))) (q (q (w 0xb1c061819b013a 0x5c25380c3013a 0x31625680168103 0x30c00c8539052d) (w 0x4bc03e86a481d3 0x5b453186aa80fb 0x30c00c86a700fa 0x21ac35681fb1372)) (q (w 0xa4351869f013a 0xa5a03ec0c30032 0xac00c807d0a6e 0x19b4062809d01d2) (w 0x2040618117004a 0x10a40c489c48057 0x2bc03b839506ea 0x3a401584111532))))) (q (q (q (q (w 0x5c16382e1165a 0x45c01280c5013a 0x6434e80810186 0x2af430140258186) (w 0x9405d402b8002 0x1052012c017094e 0x794556407d822a 0x2ec25380168103)) (q (w 0x2bdc06b8b1a802f 0x45400b82930a7e 0x73400bc0c3004a 0x5c3bf869a804b) (w 0x31606182c3058e 0x1a9206bc9410185 0x30c16483f10f42 0x188c067880e8223))) (q (q (w 0xddc19f84d507ce 0x941a084111632 0x3a425882911572 0x31406b89f102ba) (w 0x139c06180170d36 0x9627d86ad03f6 0x104403b8a990729 0x1ab401281110d46)) (q (w 0x3a425884e709f6 0x1a6c06289f102ba 0x35c1488b2d002e 0x9606b88190186) (w 0x1a6c01284ab0175 0xc8c23e4025802e 0x9434e40bb82ea 0xad434f80c30032)))) (q (q (q (w 0x26ac35640258186 0x31627086ac8187 0x1a6c25580250139 0xa0c3564017802e) (w 0x1661b18058804b 0x11dc31e852b06b1 0x5c18f83290f92 0x35e4a586ac813b)) (q (w 0x1b9c36f81910dc1 0x1a840ac833481d3 0x49c0008b0e8223 0x40c07e81268263) (w 0x27b40af4159875a 0x2aa427387e705da 0x2cc31c87d90a62 0x131409386b102ae))) (q (q (w 0x3f408183ad0d56 0xb541ee415f802e 0xf240b1c361097e 0x183c31c88fd08ae) (w 0x1ac40ab80b30b6a 0x1a8435586af098a 0x40c07e81310d46 0x4c600b815f075a)) (q (w 0x2cc307845702c5 0x22f42884157802e 0x5c16b826d04e2 0x58e2e3894302bf) (w 0x1d7c0b6c01f161d 0xeb408180fd02eb 0x16fc35841318262 0x5c172417d8d42))))))) (q (q (q (q (q (q (w 0x3ee00b80fa8303 0x41632981050cd9 0x32a0c4c5190dc1 0x65e0a681fb04b2) (w 0x1ab20d2c38d0d59 0x132428441ab89be 0x77e3a386ac83bb 0xb5a0f2c01705b9)) (q (w 0x132410b4207802e 0x85e264839a842b 0x1452132c4fb0d59 0xe243564283802e) (w 0xa5e1c986ac8523 0x12f2160c3910d59 0x5c25c42c5802e 0xb5e00b8532859b))) (q (q (w 0x14c216ec0170a5d 0x83435642df802e 0xb8627e86ac841b 0x8b216cc01705b1) (w 0x2084356422d8992 0xb9e43b86ac85cb 0x1ab217cc0170615 0x21ec356430b900e)) (q (w 0x91e12386ac863f 0x1f0a191c8a30d59 0x132446b43358992 0x2ce00b80b2867f) (w 0xc8218bc017062d 0x5c0704321802e 0xc9600b832481c3 0x1ab2194c0170651)))) (q (q (q (w 0xfec3564341902a 0xd2600b8348868b 0x24621a8c4c9120d 0x132447f43618992) (w 0xe2632786ac870f 0x1ab21c6c85b0d59 0x5c3264391925e 0x9ae00b826a8727)) (q (w 0x1ab21cbc9850d59 0x13242c2439b9306 0xee64d986ac875f 0x261a0b2c1650d59) (w 0x132448543bb8992 0xd5e00b8356879b 0x1ab21acc01706b1 0x2a3c35643cf8f12))) (q (q (w 0x26604c86ac87af 0x1ab21eeca910d59 0x204435643e394f2 0xff600b85d087f7) (w 0xec21ffc4c91229 0x5c1d943b1802e 0x78e00b81e28767 0x2c02201c57f0d59)) (q (w 0x5c1e0440b8992 0x132400b8b608783 0xf5600b83d4881b 0x1ab21edc01707b5) (w 0x1324137408b8116 0x103e264845084df 0x1ab2209c5170d59 0x435640938126))))) (q (q (q (q (w 0x6fe00b81be8003 0x1ab218ac3150d59 0x5c107405b80b6 0x132400e420f8d5a) (w 0x105e2648af8803b 0xe6220dc80b0d59 0x5c09e43998992 0x46e00b811a827b)) (q (w 0x1ab21cac4c90729 0x8fc356442992ba 0x10ae3c986ac847f 0x123a216c43d0d59) (w 0x8243564433802e 0x10de26485068413 0x1ab221ec0170905 0x13240c5405580aa))) (q (q (w 0x64e26481928317 0x161a094c1290d59 0x5c036443f802e 0x110626488ee80db) (w 0x1ab2221c4c90af9 0x5c22a41418282 0x8601086ac888f 0x1ab20dbc4c9036d)) (q (w 0x21c356415382a6 0x1ee00b807a810f 0x13a224c0171115 0x5c08e404f802e) (w 0x114600b84e2823b 0x1ab206cc4c901b1 0x13240e2407380e6 0x5be00b816e838b)))) (q (q (q (w 0xb8a0d7c017035d 0x12435642e3802e 0x87e10f86ac8093 0xcea177c01705dd) (w 0x9ec356433b802e 0xb3e16786ac84f7 0x1282199c0170665 0xa3c35644538992)) (q (w 0xcb619686ac851f 0x1ab201fc017007d 0xcdc35641f783ee 0x115600b8510866f) (w 0xe02037c06f0d59 0xdec3564017802e 0xce264803286f7 0x1ab2057c0af0d59))) (q (q (w 0x9c356402b8056 0x4c609886ac804f 0x2c3a1c0c65508d5 0x22cc10b42d385a6) (w 0xfb405180fa88af 0x11760d289da8147 0xa82230c2610015 0xa8606a83ed0762)) (q (w 0xec6194841f15b1 0x119636883570d9d 0x1a9c35485a51425 0x11ae2268a5288cf) (w 0xe8a236c5db01f5 0xddc0d5446f8c4a 0x16dc3be82dc8357 0x11de1fc800085bb)))))) (q (q (q (q (q (w 0x281a241c7310651 0xd1624f83f7068a 0xf02246c7570ef5 0x75434d806380c6) (w 0x14e424641d58366 0xdc61b88928891b 0x34624680d113b9 0x2c246c0fd0901)) (q (w 0x125636480f3091f 0x1adc36f802f0e01 0x12540fd829d0766 0x1a6c19085a30ac6) (w 0xb1c11a84ab094e 0x12a41a280d1057a 0x3462318370805f 0xe8a1a2cad30db9))) (q (q (w 0x156431285ff09ba 0xdc612c825f0aee 0x63429484b50016 0x38430f85f5091a) (w 0xe8c15e82a28747 0x1b221d1c4a70a1e 0xe8e16383a3057a 0xaf4079800b0d91)) (q (w 0x3cc1d186a681e7 0xe8e163848d046a 0xdc224ac1b907a9 0x98c06a84a7135e) (w 0x14a425a82d90f96 0x158c2de848d031a 0x38430f85f50642 0xbc16583a3092a)))) (q (q (q (w 0x1b6c06a83d4892f 0xe8c01782c7092e 0xdc420f869081ab 0x1a2400584a704c6) (w 0x17d430f849501aa 0x14a425a83a301c2 0xb1c165848d031a 0x2a06ac4a9005e)) (q (w 0x129c0d7847b0f6e 0xb1c24684ab0d36 0x6be0d7869a86e3 0x6e20a9c42d02a5) (w 0xdc42fa86a3144e 0x1a6c070844b0056 0x12a440184ab098e 0x127c18f82cb005e))) (q (q (w 0x196a017c0d502a6 0x12340f186dd03aa 0xb1c01781e10366 0x127c18f8a070952) (w 0x54c24680f301aa 0xbe163823501aa 0x3f406c822901fd 0x3f401840d5880e)) (q (w 0xc425280d48063 0x35624283fe8063 0xe5c1a3808f07f5 0x3a607486e481e7) (w 0x3ea0dcc4870761 0x9943f341d586d2 0x1a8407883a083c3 0x95c12742298d56))))) (q (q (q (q (w 0xb2e10b8000858f 0x13da18fc1fb0765 0x50c00581e3074a 0x66416d43698936) (w 0x65c52643718d42 0x413d41979056 0xe8e0008336872f 0x2a1d2c36b0821)) (q (w 0x58403a836d020a 0x48c12b828502b6 0xaec06e802107ba 0x1d607a80f7056e) (w 0x135a035c1d300d5 0xf9206ec43501da 0x412076c385064e 0x1a8207ac3ad021a))) (q (q (w 0x66421f40f7820a 0x40608082d882b7 0x19603380650a9d 0x17020b0c47f0669) (w 0x724119803b069a 0xf241e3831b07fa 0x2c370403b86fe 0xb640a689468393)) (q (w 0x5362de856305b6 0x10520e9c2570015 0xb842bc42b786f6 0x2bdc20c88091532) (w 0x106a15dc1150526 0xadc20c407580ea 0xb2e16589d8856f 0xa3a18dc0190a09)))) (q (q (q (w 0x704090428f8032 0x1c3a193c6530d62 0x1cc079433586b6 0xd36472864280e7) (w 0xc121adc48314a5 0x114417c80fb099a 0xf12053c269014e 0x71435142f98502)) (q (w 0xc1617d86a2838b 0x1cac09a84e70355 0xa74020829e826b 0xfe01f83b08083) (w 0x6ae35781e90811 0x134a14fc5b505b5 0x279c06142db8862 0xfe41c384048187))) (q (q (w 0xca1b6c41908ee 0x1a0a019c361040a 0xa3400f40df81be 0xe1c23b4205882a) (w 0xdb420a4385880a 0x106401981ea86db 0x3f420a803107d6 0x3f410280fd056e)) (q (w 0x7ae1bb805e8067 0x1052177c2ef0d55 0xfc41ea4385870a 0x25604a82168763) (w 0x1a820d8c1b10d35 0xcec14143dd8066 0xe1652583848677 0xdec08182fd01b1)))))))) (q (q (q (q (q (q (q (w 0xf7407a8419082a 0x10641c280fd0066 0x8dc14e403381fa 0x1942a9823902d2) (w 0xb5412f82590236 0xbb402d40f58ef2 0x441ab40498092 0x5ec34d400f801e)) (q (w 0x16e02786528023 0x16c412181ef00c1 0xe4c3524061825e 0x20c208dc6a30d4e) (w 0x25ac0f1417b86a6 0x1aa41bf809c85ab 0x1a8c2d286a50d62 0x764355409d8d4e))) (q (q (w 0x2cc2da819683b3 0x1a820cbc3250bbe 0x7bc0f5437b86d2 0x5360da814c83d7) (w 0x4021bfc8930849 0x534090410184e6 0x4941a6414d8642 0x26421a6c3bf04de)) (q (w 0x1224166438583fe 0xb7416c427584ea 0xd0c46142dd890a 0x21e1fb80868687) (w 0x55a19cc3390599 0x55e01986a30792 0xcee13684f50675 0x6221c9c0fd06f9)))) (q (q (q (w 0x72c0f241898fc2 0x99423c41e584be 0xddc45843dd834a 0x14f21fec8490fce) (w 0x139c1bb88c31256 0x180a1ffc4d309ae 0xa3608b8415051a 0x1260d283230091)) (q (w 0xd3a170c2e10a41 0x43c20a4323822a 0x112c1798416880b 0x16443664409824a) (w 0x1a6a20bc46d0d9e 0x1840ea442587b6 0x5bc125837f0156 0x11c409782f50b62))) (q (q (w 0x3842fa83210b46 0xf3c313823e82df 0x114618f8a00885b 0x13a44cf82db0505) (w 0xdf45be428383f6 0x32a117c22f0d4a 0x10fc276812f0256 0x9a4102811d133e)) (q (w 0x168c2b1822f0cda 0x2cc190860f0c56 0x1134238869f03f6 0x32e35786ab0d4e) (w 0xadc35180590399 0x8be35384c50ca6 0x1ec04380010829 0x1a9c065822f0032))))) (q (q (q (q (w 0x1092043c6af0d56 0x11340438a61095e 0x21e35786ab0d4e 0x22fc24583070ed1) (w 0x13b420c835d059a 0x217c13a84d309d6 0x11ac2d281fb0256 0x183c354844d0d3e)) (q (w 0x38430f85f50166 0x32e35383250f9e 0x194c1ed804d0d35 0xadc03d404d898a) (w 0x1a9c22680cb009a 0x28406e404d8032 0x168c2d281fb155e 0x38430f85f50642))) (q (q (w 0xb0410980c48197 0x1a8c06582c3062a 0xf1408e828109ce 0x13408a866d04d2) (w 0x21c21380b30c56 0x1aac35386af089a 0x29a026c0190d3e 0x26e41e040878796)) (q (w 0x32e0e680a7953a 0xffa06ec6a7008a 0xb0c21685a503f6 0x4ae34f801907ee) (w 0xef4057809108ad 0x17c435182f30786 0x4ac3528363087a 0x1a9c35480450ca6)))) (q (q (q (w 0x3ec2e984270d56 0x13406e80e10c3e 0x22f41818374808b 0x21b44fd828d06ca) (w 0x9741bb839f0cda 0x1ee4395826704d2 0x1abc3d981fb05de 0x18e4315869f0d62)) (q (w 0x1a9c070861f0166 0x289c0e6404d8d56 0x1a9c357844d0d46 0xd41de40918d56) (w 0x24407981a5083a 0x1cc43578019009a 0x1aac35386b1073a 0x26641b686a2806b))) (q (q (w 0x1a7c06f87b3021e 0x38430f86af0d62 0x1a0c08680a6809b 0x246257820f0d36) (w 0x1ac401a86a5009a 0xd6022869f0d4e 0x1a7c35385a5167d 0xd745318418809b)) (q (w 0x1abc354844d0696 0xd4057c6ab0d4e 0xec41074035808a 0xa3406540dd8d4a) (w 0x2b7406540df8d4e 0x1ac435383490d06 0x1a9404880df0d4a 0x15a42f3869f01be)))))) (q (q (q (q (q (w 0x18e419085630d62 0x24635586a70166 0x32a06ec0dd0d05 0x2463538091022e) (w 0x18e32c899700c5 0x32e35589f50fb1 0x135a06fc6b10d52 0x7ec1ea8831035a)) (q (w 0x1f3c070861f0b4a 0x139c01286a9064a 0xb5c352849b07d6 0x37c08786830542) (w 0x1a9c35886a904f2 0x109c00c869f0d56 0xc842b180fb0bce 0xd404880b30c72))) (q (q (w 0x114434f4025808a 0x7ac3ea40358d52 0x1c41f884ab0466 0x9a401a80f30d4a) (w 0x454087866d00f6 0xc842f385a30902 0x1a7c35386af01f6 0x9425384270032)) (q (w 0x2462538024808b 0x6419180f300f5 0x1ec00084048257 0x1a9415086830216) (w 0x18e430f804d0256 0x2cc07085e70ac6 0x1abc35480fb0642 0x6434f86a70d62)))) (q (q (q (w 0x1140128091084e 0xd3c4f7801e808b 0x1a6a048c493082a 0x12ac4e681d500c2) (w 0xd407986a30052 0x17d434182a10d4a 0x179c2d185630c72 0x2cc0708115021e)) (q (w 0x1aa404880fb0642 0x6434f86a70d62 0x11425384271572 0xd62568025804a) (w 0x1a6c54e89b91699 0xfdc25884db008b 0xb6016817881e7 0x1ac4016828d0ca5))) (q (q (w 0x1aa4355869f01e6 0x6ba016c3210ef2 0xb416484b107e2 0x5e2079c69f0d52) (w 0x1a9407986b10432 0x1aa4355869f005a 0x9401a83250f9e 0xd60c2869a805b)) (q (w 0x1a6a079c13f0d35 0x66c0f6410f8306 0x4fe0cd83908257 0x1a6a0c1c3bb0d35) (w 0x278c34d41398272 0x6b60cd8936830b 0x20b20d7c19b10b1 0x3e434d41eb8336))))) (q (q (q (q (w 0x7b60cd856a81f3 0x1a6a023c0470d35 0x1a434d40238046 0x5160cd814480d3) (w 0x7da107c2cf0d35 0x66c1c041f78336 0x8663c2869a8427 0x1a6a035c06b0d35)) (q (w 0x66c02241d783ae 0x66e01986a2808b 0xb2117c31f0d51 0x6434e80250952) (w 0xb612580f4804b 0x97611a80250191 0xdf420a80310261 0xce40b1403181fa))) (q (q (w 0x69c08e833b12b2 0x1df42da862b0396 0xccc1e383c90f36 0xf141ce854b0166) (w 0x47635086a7089a 0x4c41b9810b0209 0x18ac2d182830832 0x152c05983210c3a)) (q (w 0x1ac408e86ab01fa 0x3c435086a70062 0x1a7c12e819b046a 0x28e2082c6af004a) (w 0x476292852109f2 0x1a820b1cb3d0d4d 0xb44cf41a7804a 0x9405e402d806e)))) (q (q (q (w 0x196a05ec1cd006f 0x1a8c02c8473098a 0x267c1218257023a 0x8d436e86e1025e) (w 0x38430f83210b46 0x95c596405983f6 0x10640c0806306d6 0x9436786c90da6)) (q (w 0x4140e680b30b6a 0x153a031c0bd01fa 0xf041258243001a 0x5a42108553025e) (w 0x97c12c8041053a 0x7ec0cd81c30302 0x66c0318059005a 0x11c411a8025017a))) (q (q (w 0x2cc2da85290a1e 0x187c19085630b46 0x3608281cd01c2 0x3f40e483a10689) (w 0x95c22583110832 0x107420181e10856 0x3842fa800d01d6 0x41411a8025039a)) (q (w 0x111c2258526801b 0xefc17983770872 0x168c12180a10786 0xb607085f50642) (w 0x11c40d381970d61 0x1ac202cc69f001a 0x69c031c6ab076e 0x69a02cc059001a))))))) (q (q (q (q (q (w 0x58c097824b01ea 0x1640cd86a70d3e 0x73419085630b46 0x761b0801c80b3) (w 0x153a05ec36b0205 0x92c05580418082 0xdc4169866c81d7 0x16d401286a108c2)) (q (w 0x42433640f58166 0x1ac406e846106e2 0x16d434f80f50d42 0x3600680250166) (w 0x1a7a031c0630d41 0x66c02c86a702de 0x1b3a006c1cd001a 0x129c00640598b62))) (q (q (w 0x268c2df400d895a 0x3762de85a30ac6 0x2ae055812d0485 0x4160d484090531) (w 0xc12084c41f0d4d 0x11d4070861f03f6 0x134c1bb84e704ba 0x7ec354810909ae)) (q (w 0x3d434f80e10c3e 0x9fc36f40f5801a 0x1b7437386e10db6 0x116411d84648213) (w 0x1b44366841705ea 0x66a08ec00d0d9e 0x34070861f05f6 0x187c579811d03f6)))) (q (q (q (w 0x3d40cd80fd01c2 0x49c56e8088825b 0x121c08e804f0cb2 0x1b4436486d30dae) (w 0x187c059860f004a 0x66c07e800d01c2 0x132027c12d01ea 0x20a026c0e10c3e)) (q (w 0x1f6418e8133089e 0x20c41ab843507aa 0x135c35889cd0176 0x17d40598639083e) (w 0x7ec0cd83250f9e 0x1a9c35580e10c3e 0x3d4096804f0d52 0x7f4237404f801a))) (q (q (w 0x13a041c7b10aee 0x94114404f82f2 0x3d60e1829e8113 0x8ba08ec3d3034d) (w 0x13e027869f001a 0x8d41e782250859 0x5e42134127809e 0x4b6006825d024e)) (q (w 0x1ac435583690d51 0x9740b1c50f0267 0x3402781a7025a 0x4b411a8088825b) (w 0x1be03784268113 0x224006804f024e 0x13e096802500c6 0x37a031c0250062))))) (q (q (w 0x3f4012854b0efa 0x13e0068063009e 0x9411a80f1091d 0x1ed2031c1a7009e) (w 0x25ac0fc823700ca 0xc843bc81e30766 0xa8c02c406584b2 0x22619e845a80b3)) (q (w 0x49e0b581b50e75 0x282a096c3dd072d 0xbe031804f005e 0x1a8a020c24b0081) (w 0x90c11c802d01d6 0x158c2d18779025e 0xb612b81fb0642 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,121510666362994),(1,1121499123834839191),(3,1053962721878532243),(5,4362534944),(6,15772106807),(7,517972787932028935),(8,102815948431406),(11,114859759901061978576658464),(12,1581239),(13,12885360672),(14,76171514195260714602078323),(15,1810632),(16,842273745229897842),(17,986391134677852206),(18,1581242),(19,824258247879999602),(20,117659959230487),(21,128107937456242),(22,616528899981755343087902056495),(23,16980066359),(24,16980115489),(25,1761313),(26,129205167022126),(27,131953877966880),(29,57495885442121480643095490468843241478),(31,307043890308155370335036063782),(32,7890634855860132033073321842360326),(34,11142914413086481973295),(35,6899915547366313254958),(36,1121523315506864242),(38,76171477274750967069171767),(39,16107651127),(41,1859630),(42,9187518983037898793074),(43,1053963273782313099),(44,7261682063565780904340156045516847),(45,1657403835293728833),(46,111834936590378910347878450),(47,124258908258418),(48,886458763679773548573985464342),(50,32341164017164630452723744),(52,102814068359201),(53,6383339152709354840110),(54,13577938677313427013680),(55,1139547610627727474),(56,15705260107),(57,8338914727844826472562),(58,842273747042017394),(59,126458267320529),(60,13208985781440458965030),(61,963870386016952423),(62,14765531289),(63,1378133375638200343),(64,132504104542361),(65,33798608172834084827045338062267115496124772057094),(67,544998782669348889),(68,36271907132028932963270696),(69,1121528264047370354),(72,16913408160),(73,124255217016946),(74,981901281160552563),(76,1099002568590942322),(77,120410953146515),(78,9298212981920887390323),(79,1121502421430042769),(81,563008783400542234),(82,100616656707630),(83,1080943082318782511),(85,11437373169107428827143),(86,100615582834826),(87,9298276037814302589121),(89,413),(92,131945757794336),(93,1630361895557357579),(94,954878032853827617),(96,13208985781440458014807),(97,9298276038360434098290),(98,134155586650226),(99,136904701313191),(100,136352328237088),(101,1711499810534563947),(102,100617193595030),(104,9187564045973415370897),(105,14429577351),(106,1058456974515921005),(107,842266599142613106),(108,14832697459),(109,108203325485551235583762519),(110,1072093857196046178592678666287),(111,1711506412973932704),(112,420),(116,76171477301774764259303488),(118,1035948325248606362),(120,136352328237113),(121,100616522227758),(122,1855545173246074912),(123,105563317993505),(124,7932924208294592069678),(125,428),(127,85772108693537),(128,1441218405574352921),(129,105563586428961),(130,6775072593223095598088153597337614),(132,7342856270845887814179474625159232),(133,16174522521),(134,1286289),(135,102815813951534),(136,1080969473349320736),(141,1035947775424880728),(142,102262165069856),(143,13577366650333239771216),(144,68723839205408),(147,91277847448042775972798509),(148,842273745968218226),(149,72542670448844903520796719),(150,1139547611097391218),(152,105563586183201),(153,76171182126785309744570400),(154,7627032830268672713277070407041111),(155,131954281414688),(156,765704855117422638),(157,1121499123834757255),(158,35737886392352),(159,69520134538887692943245359),(160,102816619323506),(161,68727060914268),(162,8486470640196463542319),(163,544971292731113504),(165,1612345298024603689),(166,309519466605546557306485162016),(169,1139547611097047154),(170,136904768413849),(171,544997682218278945),(172,120409409421345),(173,1657456617153757288),(174,12953395353),(175,63145794518837056316774199828863787056),(176,76473708666594335116320883),(177,76171514195262906443505696),(178,1121520564580032626),(182,13423026321),(186,132501889818769),(187,17531343052985563827470346),(188,1892398),(189,109412398870107956041015311),(190,1441290432109019184),(193,6899902023371278147630),(194,968374537145081902),(196,7261696920056801808792437280784448),(197,7505070978810781986962331767668786),(200,563016481593237611),(201,70730646814484620961644594),(204,131954281414705),(205,704545),(208,9298276030114432434290),(209,842273747645841542),(210,120410953375858),(211,1523776),(213,136349642924064),(214,9187564044321865908271),(215,8486331036855090610223),(216,792727004046802990),(219,8080637785666051260531),(220,4612203994514123972650),(222,13356577748428912345179),(223,463901001343385614),(226,12618608894192758186006),(230,1925166),(232,106114953125934),(233,12415672352),(234,47834259308566),(235,1121502421430042670),(236,1441283835039178784),(237,1121499123901980838),(238,1117027411990839411),(239,842271545871089778),(241,4362469408),(242,11806425149669825126432),(243,132504641609881),(244,136349642924089),(245,8633918497493259206703),(246,1053962721878499375),(249,139102919475354),(250,136905372393641),(251,5111781309110353287455068073639983),(257,1121514516997619865),(258,12953321617),(259,175926222979120),(260,132503701987442),(262,102816619585650),(263,71031291678273249297186862),(264,9150553435097082110009),(265,91280983579209279060885518),(266,819754100241612915),(267,981901281160478835),(268,842267148361449518),(270,1540278906820018198),(271,1085493968463601778),(272,130870499870139428324483097),(273,1135044011469906035),(275,1540279456911474710),(277,16980336848),(278,1135044010866016371),(280,16711614645),(281,1558295504352788506),(284,960732746783178471124440047654),(287,1139547610090717298),(291,1139542662825287794),(292,183623811153934),(306,139104933027954),(309,1441187618443493401),(311,7785363769252576936051),(315,36269877760486248263516184),(316,131957099831405),(317,139104932823154),(320,136349643120727),(325,940943845723931660218104897634),(326,14698422417),(327,76473745587108477003858034),(328,120410819158130),(330,12766200861177051578427),(331,120410684416114),(337,8634112156672665083962),(349,1121528261563850866),(354,1657386792527724592),(355,100617260679225),(357,995415378645115026),(361,14698094737),(362,1747432393037701152),(363,208915598770268),(364,175926222979104),(366,8744319704667785723936),(367,208915598835804),(368,136903493353586),(369,4243233078744349106190),(370,1017928977057505394),(371,9298276030116244635762),(372,183623811153990),(380,74959009171303100767199288),(382,13490135185),(383,563016481593032760),(386,111834272426527470155358258),(389,842273746773524594),(395,66528238829624),(397,117660697501719),(399,517972784979566639),(400,432),(402,416),(403,1134986275297026080),(404,424),(405,113643639274792352479641625),(406,8338910223695779127410),(407,563013732679901276),(408,128656887865482),(410,9150638971599937421404),(411,1085493968799195250),(415,981902930495455347),(416,124259646742642),(417,76473561182727483963441355),(419,1017933926738837618),(420,940939013525403965817992208413),(421,1135039054674198608),(422,7261635008545993521309029181038695),(424,70730278001254219290083443),(426,1121496924475826326),(427,517972787932479526),(428,63779392733266),(429,517972787999858726),(431,224307956056145),(435,66524815818777),(440,1441283835039973408),(445,58033051568015262805221408),(447,4206335084793312657414),(449,563012083009323025),(450,2332732137901609417499431710023690),(451,981902930294153331),(452,9003029041347177382002),(454,136901480063090),(457,16979828769),(458,8486484175187554664563),(460,70730241085215083955568755),(461,1017933926738862194),(464,508942495779250208),(465,1085493968664977522),(466,14765686929),(467,8855486620552029077654),(470,105563586494497),(471,6863013045421294633075),(473,58827831918639),(474,563012083009585200),(476,9335174021861613166706),(480,463901001410535438),(486,1135044010866090099),(487,1139547610090455154),(489,62126769430560),(491,120410952753266),(492,105565331071033),(493,62129386676241),(497,623996741834566266351730892914),(506,117657945956491),(509,120410952876146),(510,916150893558925515597280075874),(517,623997044287575753677247668339),(518,114857251139413284261429334),(519,69521278376613707965841523),(521,76171477238698530349047922),(525,842273747041992818),(529,9298212923639857995875),(532,76473745587107379573063794),(537,59380809293866),(539,12766200861174300074010),(543,1657456613932204080),(544,6899902032168378056819),(545,8634112159971267207218),(546,9298023770806375309376),(547,63779392602162),(548,4169450593402942259232),(553,950359589014364275),(554,940945655644524570919362306096),(555,8855419056107627348083),(558,8634062633022300176498),(559,9150638968851158327395),(563,109416420787241579843117103),(571,121510464561266),(584,1558374120105402394),(585,16174547101),(589,68727262290027),(610,16979796113),(616,13355960682153648021546),(672,126458267304136),(677,3408064),(682,222652312666118),(686,11142342363015744405542),(687,37783101309046965024325649),(689,3547451),(691,216057524879400),(697,3350817),(698,9187473950338616336520),(705,218258695880776),(713,3186995),(720,3449175),(721,3547447),(722,128650578813027),(728,13208332681419566800943),(729,136355885244595),(734,3547457),(745,3514703),(749,3514711),(752,3416411),(755,3514715),(758,1058466323049701515),(760,1504261105521393734),(762,3449191),(769,14832853192),(773,37480832969660159670714408),(782,3416435),(783,3449203),(920,3481959),(932,11437526296992653131814),(940,3481935),(944,3449143),(951,3481903),(956,3547439),(958,3416445),(973,3481969),(984,32340684347767820887670790),(985,138555109056627),(996,3481963),(999,3416427),(1004,1711436585461702748),(1011,1121530463741853896),(1016,1914056233065988110),(1021,138555110105300),(1022,16107872413),(1025,16174973137),(1028,1679520),(1039,98416760938634),(1045,1441220604597829664),(1048,13356005721448725102666),(1061,14430126215),(1062,136905573720217),(1065,136904768413865),(1079,1080992019110232231),(1087,98416425255046),(1095,124259109585010),(1098,132505916383377),(1116,118211594117258),(1129,11806479192864816627729),(1136,869297544769044625),(1142,64987585052536518210691208),(1176,4206335084795594637352),(1177,819738705199775883),(1178,1139547611030405333),(1180,13651153627726985224245),(1186,13208413748962376736809),(1202,13577366650331427610672),(1204,11806479223652350337056),(1206,1819489987075645487),(1207,102816485294234),(1211,12953542824),(1244,9664061455),(1246,1657386792259166225),(1254,15435751495),(1259,1035945574924869696),(1261,1053962723422060682),(1267,1974499),(1268,1135026967093182620),(1271,1135026966354985116),(1272,1121502421899878560),(1275,1310801),(1280,1974318),(1283,16175038676),(1285,139104932995244),(1301,131955691233424),(1308,128108541436114),(1310,1802321),(1316,1121514518809747640),(1317,14698152093),(1325,1135033558256771143),(1326,101167351849095),(1329,106113677533265),(1337,968375087236792473),(1344,842273747646120104),(1353,10403111055),(1356,136903225057464),(1357,118209782145048),(1358,131951059410991),(1364,1892458),(1369,101716906573991),(1390,10738704529),(1391,131957100691503),(1395,14228390033),(1397,891425031574052344718489354278),(1411,7261399777570449922909246547361830),(1412,12282405030),(1415,14765203601),(1424,16980074664),(1431,136905372401833),(1436,12550733981),(1437,108203104088588605979025455),(1444,15975961310911032246286),(1452,1080990361923018823)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573788 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x18e37284450325 0x136006802f0099 0x2c1a075ca01009d 0x49c005825904be) (w 0x1b2415186cf025e 0x13c25a80250da2 0x3842fa83210ef2 0xecc36f4127801a)) (q (w 0xb406e416983f6 0x5a418f87110e02 0x13428780eb024e 0x3401780250642) (w 0x3842fa8058805b 0xb40cd80eb001a 0x4bc0208238809b 0xc7c388870101ba))) (q (q (w 0x1340fd81690156 0x158c075802d0336 0x9419087790b46 0x1ac2016c00d005e) (w 0x194354402f805e 0x16d4017882b01d6 0x69c34f800d0166 0x942498130801b)) (q (w 0x13c00680fd005a 0xb60858102801b 0x3602784a90019 0x40c0cc839300d9) (w 0x1a72017c6ab089a 0x26c1d74041801a 0x36c1ad86a3024a 0x1abc22681cd0d52)))) (q (q (q (w 0xca439886ab0d4e 0x7fc02e404d8082 0xbd4140803b098a 0x1a8c03c811b0026) (w 0x134352834d038a 0x1d642a5861d0bc2 0x3ec2ed83290e62 0x11344de86530082)) (q (w 0x1a9c059860f0d5e 0x9435086ab0d3e 0x1a8c1b38a9a8027 0x1abc0e686a901b6) (w 0x9435386ab0d42 0x4c02083290e62 0xfdc00b86b08027 0xff41b7841107d6))) (q (q (w 0xc842de86a9083e 0x38430f80b30c72 0xc842de81a706e2 0x1a9c00981cd004a) (w 0x7341ab86a8802f 0xf0c13782f3024a 0x1a9201dc041077e 0x1a7c34186b10692)) (q (w 0x115c51c822c809b 0x136026810d0ffa 0xfac20382950d3d 0x24d410b80770822) (w 0xec05b804d039a 0x3ec31c85630bce 0x4c02080b30642 0xb6200bc6a7002e))))) (q (q (q (q (w 0x10d4225852504ae 0x1cc4354841f05ea 0x73419085bd0652 0x4c00b86a3034e) (w 0x2d40d540138d4e 0xb4c140401787f6 0x1a8c060841d026a 0x176c4de8653002e)) (q (w 0x11343cd87310c56 0x1a8419480b301f6 0x4c02080250d5e 0x4cc1fb828e802f) (w 0x69c2878041021a 0x9419085bd06e2 0x4c00b81cd00a6 0xee079824e802f))) (q (q (w 0x5e35580170d4d 0x10604580010749 0x2c3c34181010cd9 0x9400086a1021a) (w 0xbe2026c3210b7a 0x5b2027c6af03d2 0x176027805985fa 0x26f4329804d0d46)) (q (w 0x1aac194844d0f36 0x4c01286af0d42 0x157c354404d802e 0x28f435881a70ca6) (w 0x734000804104f6 0x10a2032c0170026 0x58c0d3406d848e 0x734213806500da)))) (q (q (q (w 0x1aac0098017009a 0x4740bc80370d4e 0x1740cd40138d56 0x4c01286a70d42) (w 0x5c307815a802f 0x1abc353844d0166 0xde2568017804a 0x16d435081e9040d)) (q (w 0x1152026c0250166 0x1314358817d04f2 0x16d40bc81c3009a 0xc94059879b0efa) (w 0x1a8435780370652 0x5e2026c017004a 0xdc194876f008a 0x5e3558017009a))) (q (q (w 0xde05880f304a5 0x213458783ab15cd 0xbc2022cadd075a 0xa245158a991012) (w 0x3f401280f70832 0x34009869d002e 0x5c07e8025008a 0x4e00680130d3a)) (q (w 0x6ac35040178952 0x1365008012808b 0x194c02ec11302e9 0x1a8400981e30382) (w 0x1a8400581e9004a 0xb2032c025009a 0x194012801300ba 0x139c4f38388805b)))))) (q (q (q (q (q (w 0xfe4200811b062e 0xeb40f48281112a 0x1abc009802d01ee 0x194019819b0d42) (w 0xb600984a9004a 0xa24597814504a5 0x101c23183cc80cb 0x4c208854108ee)) (q (w 0xecc10d860a80f3 0x2c0a5847d063a 0x1aa42d2846702e2 0x14a450584a7031a) (w 0x1a8434f8013096a 0x942a587cf0d4e 0x192045c3290e62 0x194a032c66d1536))) (q (q (w 0x88c469854106e6 0x2cc04585b50d62 0x26e01286a10026 0x34412b84e705b9) (w 0x48c08c85250a3a 0x1ac42a080790056 0x87c19b838d0122 0x2fc0fa809b025a)) (q (w 0x1a84009804d00ca 0xb4006869d004a 0xd5c05d83848057 0x129c35485a50766) (w 0x194c02e866d04d6 0x1ac409088d3036a 0x1a8434f80130116 0x16d435189cd0d4e)))) (q (q (q (w 0xac2a587cf0166 0x196026802d004a 0x10ea03cc1531415 0x5c40ce826b1262) (w 0x53433681b50376 0xc9c358805d0242 0x1cc4026806500f2 0x273405983290b6a)) (q (w 0x1a84353802b0d46 0x4c00680250d3e 0x242006c017005a 0x4c01280178062) (w 0xd5a006c00d01fa 0x4e384871114b6 0x32012c29b0019 0xafc006402b856a))) (q (q (w 0x136159800c805b 0x276a02ec1b90d61 0x25bc156818308a6 0xabc0064065801a) (w 0x22e15c800c80f3 0x3204dc17f0019 0xd400640ab830e 0x2de0ef800c806b)) (q (w 0x3205dc0e70019 0x38c00640c181ca 0x36e155800c81a3 0x3206ec2a70019) (w 0x9410040e3855a 0x39e106800c81cb 0x32008c0110019 0xac400640eb821e))))) (q (q (q (q (w 0x43e105800c8203 0x32089c2a50019 0xaa4006411b857a 0x49e172800c823b) (w 0x32096c30b0019 0x35c0064133827e 0x4d61dc800c81af 0x3209fc1650019)) (q (w 0x9403f41458306 0x52e540800c80ff 0x5da0a6c5ed0019 0xf8c0064025804a) (w 0x56e4bb800c82a7 0x320b1cb390019 0x104c006416591c2 0x5b60f5800c82d3))) (q (q (w 0x320b7c41b0019 0x7b40064007800e 0x5d6104800c82e3 0x32023c0470019) (w 0x2c8400640238046 0x15602a800c82ef 0x3209dc13b0019 0xc006417d83b6)) (q (w 0x4a6094800c8007 0x320bfc4410019 0x1a400640218042 0x606107800c80d3) (w 0x320c1c32d0019 0x7dc006418792de 0x64e10c800c831b 0x320cbc1a30019)))) (q (q (q (w 0x504006407580ea 0x48c09c8136801b 0x17a09bc0090116 0x2de0c980b7052e) (w 0x36e1a380db08b9 0x1aa209cc113079d 0x50635586b106f6 0x694039884b0011)) (q (w 0x14341a0805680e7 0xe6c04c81a500e6 0xa1c052817c80af 0x48c13e823080e7) (w 0x5f204cc0730022 0x840d841998816 0x86004819501e6 0x1c220cec45f0e0d))) (q (q (w 0x6760ce84e90846 0x1aa435384d10d49 0xca43e481670347 0x1a740a386a0834f) (w 0xefc49a80948357 0x6e606e83ce812b 0xd40c9838f13b5 0xfdc0b083e6806b)) (q (w 0xfcc14883e482c3 0x109c0a68180838b 0x6940f9884b05ce 0x3ac05b414d838a) (w 0xf9c1988410816f 0x6963fd80c48303 0x280429e834307cd 0x17435441c587ee))))))) (q (q (q (q (q (q (w 0x68a02ec6ab0d4e 0x69a0e4c3290f92 0xac05741a7839a 0x6ae0d586ae8397) (w 0x10ca0edc1130349 0x1aa435886a504f2 0x78601580c883bf 0x7340f080af0191)) (q (w 0x207c1a340c99402 0x17a0f0c0bb01a2 0x1c4119837701ba 0x28040e540718d4a) (w 0x292c05e84188397 0x3f400b40bd81fa 0x6264eb818883d7 0xba0f6c0d102b1))) (q (q (w 0xbe35386af00d2 0x72c0f580b30c1e 0x48a034c1cd0192 0x326008807903ae) (w 0x59c0158a0100b9 0x72e0e68065039a 0x1a9c35285a50379 0x28040ebc3290f92)) (q (w 0x72e0e681cb0056 0x2d6452d849b0d51 0x36c351831b03aa 0x31427381df06ee) (w 0x3ac064811300be 0x14c0e68a0102ce 0x2841fd831a80bf 0x90c218828a818b)))) (q (q (q (w 0x1ac43558a630696 0x1f24353869d0d52 0x2cc19485a30c72 0x7bc0e68a010642) (w 0x1e4080812313e2 0x48c4f880c501c6 0x17c2062c0790202 0x6f4531834b085e)) (q (w 0x1a9c35486a50d56 0x3ec19485d30f92 0x74409189f1018a 0x734015805f0202) (w 0x1a40e58a0100f2 0x18e401580de80bf 0x882062c1cd0166 0x940f8825b09e2))) (q (q (w 0x20c40a7818f0086 0x1a0c2d2811f076a 0x1ac4355866d14c6 0x1a9c34e86a900ba) (w 0x183c3e480c5022a 0xac19080b30652 0x280402f81cd01a2 0x73401581d6818b)) (q (w 0xa2062ca01018a 0xb5a050c0a107f6 0xddc18c83e107d6 0x1a8c4e681d505d2) (w 0x240658a6307ae 0x1aa435886ab04f2 0x3ec05985d30c72 0x24c0e682bb0142))))) (q (q (q (q (w 0x17c02981b90176 0x28603480c51402 0x33c07d85e700e1 0x734050805f00a6) (w 0xfdc02e405f818a 0x73403281670302 0x474032ca01028a 0x30408d813680e3)) (q (w 0x1c402f80650176 0x71c021802480cb 0x20ac090883104b2 0x1aac35885a503ca) (w 0x1a74354805d0d42 0x1f3c2de80650d4e 0x17c0e6854b0642 0xe5403b40439402))) (q (q (w 0x10c0d34065870e 0x25c1df830480e3 0x5fc07181ef011e 0x7342a5861d00e2) (w 0x1f9a038c04300be 0xe1c03b80650752 0xf34186833e80cb 0x1942a0841105da)) (q (w 0x22e2047c09d00ef 0x8545248123008e 0x2342a0808b042e 0x46c04a8065126a) (w 0x19621b86a2808f 0x152c2f08069008e 0x33c021805f039a 0x1dc032404780e2)))) (q (q (q (w 0x178403880cf008e 0x17c03481cd0a96 0x712021ca010086 0x14c0e682650372) (w 0x17c2878140808f 0x10c02381cd1402 0xcbc358404780d2 0x19627386a90d56)) (q (w 0x91c13d80d70595 0x7345008139047e 0x17c287814100a6 0x10c0e680471402) (w 0xb2c13d407180d2 0x16a03bc23f048e 0x2cc341860f021a 0x1aac35884870146))) (q (q (w 0x1dc35486a50d42 0x11c03880cf0126 0x10c50081cd00a6 0x3fa021c06900be) (w 0xc4c1b780bd0aea 0x106420a860307e6 0x72023c0fd1496 0x50c358401d8056)) (q (w 0x7401886ab0d52 0x3f420a83eb0832 0x1a402181cd1402 0xa3415d80fe803b) (w 0xc607e8a4b0262 0xfac1a080650711 0xcc03680fd082a 0xc60e680530062)))))) (q (q (q (q (q (w 0xeb4029c10d01ed 0x280400e803080b7 0x19b200ec0690086 0x2c12b827314e6) (w 0x102a018c01901d2 0x6742234043848a 0x6141bb81ef09ae 0x3ac01a816113b6)) (q (w 0x534070861f01da 0x58c4764035803a 0x94c18080a5061e 0x19b401b80b50786) (w 0x18c005825704e6 0x38c0ee81ef038a 0x3b401a86af030e 0x7400c8033029a))) (q (q (w 0x3ac1fb8180806b 0x19ac0c8866280bf 0x18e05f82d304ee 0xcd2032c6030301) (w 0xfac20680130fb2 0x49403282eb06a2 0x1aac0058257049a 0x65c01a80b30c72)) (q (w 0x276c0c9838b000e 0x7400c80e901d6 0x4e21380b700be 0x19607e8a4b02b1) (w 0x73400e80190026 0x141cc81688027 0x74075805f0026 0x160e68035084e)))) (q (q (q (w 0x4e0f985b30389 0x18c34081910cf1 0x9cc13681c7039e 0x19400581e304e2) (w 0x1abc071801301d2 0x6411a800502de 0x1600e86ab039a 0x60a009c2c70015)) (q (w 0x48c05280f90392 0x7421381130116 0x440b38005039a 0x73402e401181d6) (w 0x76a01ac01102ce 0x7401a80e7111e 0x4600881cd084e 0x11201ac0f30011))) (q (q (w 0x1160198019016a 0x103c06680d30361 0x68a022c0a5008a 0x78c13681c7004a) (w 0x9619487c90016 0x740e68019005d 0x297401c887e80bb 0x6cc0d8802504a6)) (q (w 0x17400581e304ae 0x52405280450316 0x38c0f7810f0296 0x1435580190236) (w 0x187c059860f0d5e 0x74008816f01c2 0x2d42074025839a 0x95c139866d006e))))) (q (q (q (q (w 0xcc018810f0016 0xca43e481090d5e 0x9404e801902de 0x734002801102de) (w 0x26400e4005803a 0x3b41d3822c8023 0x12c02181b0804b 0x65401281b70732)) (q (w 0x43c001814b0236 0xe0b7807301c6 0x23c08d814b01c5 0x1cc008816f0006) (w 0x28040e6801d000a 0x160c486e48007 0x22012c1850011 0x1416c82570076))) (q (q (w 0xc842de8019004a 0x73400e83290e62 0x1600180bb0182 0x17400c80130d41) (w 0x3740458123014a 0x46c00180b30c1e 0x7b40024013803a 0x1600e80030032)) (q (w 0x16f416c82110139 0x4c00281090642 0x640e683290f92 0x183c00c802f003a) (w 0x160e6801d0166 0x7bc012c7b30885 0x73400e8019000a 0x223c0d240058026)))) (q (q (q (w 0x74009800501ce 0x1650081cd084e 0x1cc0bb40118022 0x2a4c0ca81b08027) (w 0xd4584825505a2 0x6406880c10176 0x440098003011e 0x4e0e6801d000a)) (q (w 0x80c020811913d1 0xb4401080230306 0xf3c44780750126 0x109c00c8013027e) (w 0x740028003039a 0x1ac08840138022 0x6405d8047032e 0x91412b80030022))) (q (q (w 0x1cc0a5811b0332 0x4c00e800501ce 0x39c0a5811b011e 0x1403981cd0026) (w 0xe0bc8a01003a 0x1a9434183ed0921 0x96411e40058d62 0x5ac044401183e2)) (q (w 0x4e1e081bf029e 0xca200ec2570655 0x95c29240218fe2 0x45c1024023827a) (w 0x1a9c34e80a7005f 0x872018c003094e 0xc40ec403580c2 0xc25380b30b6a)))))))) (q (q (q (q (q (q (w 0xe625386aa806f 0x1ec201dc6a107a6 0x13a44a284d303fa 0x187c49c81bf0026) (w 0x4bc1ab830901c2 0x10619487311676 0x4bc190802f1691 0x26e2021c0030d4e)) (q (w 0xbdc25a8041005e 0x116001812f06ae 0x114355817b0085 0x1ac42d283290f92) (w 0x4bc01b86a906ae 0x902021c0030d4e 0x4c02083d9002a 0x38430f89390ec2))) (q (q (w 0x2cec09783570612 0x6aa020c3290e62 0xd4c23e819f0046 0x16943e484b50082) (w 0x1cc459d844b0d62 0x4bc35483570652 0xf02011c6a10d4e 0x1aac0e1883106a6)) (q (w 0xd5c02186a10046 0x1aa42d286b1025e 0xdc19487c90d4e 0xfc1ab40238006) (w 0x4f40a88082807f 0x187c007819f028e 0x5ac07085f51676 0x168c0978011007e)))) (q (q (q (w 0x542aa400f8642 0x98c3a4824103fa 0x6a40e1896d0026 0x168c3bc8011001e) (w 0xc2401f81730642 0xd5c07085f51676 0xac350400f825e 0x1aa42d2800f0023)) (q (w 0xc01185290d4e 0xa007c69d006e 0x1aac059801101ea 0x44254800e8023) (w 0x4e256800e8023 0x1640b2801d0cd9 0x79c06c4015822e 0x404091401d80fa))) (q (q (w 0x194c54e83828047 0x1ac401780378d56 0x1a84001802f8d52 0x4c00186ab07a6) (w 0x3e00784a90022 0x214c0be846910dd 0xf4c0014011850e 0x3c00c86a10027)) (q (w 0x26e4109403f8d56 0xc0be810d024a 0x12a401f40418032 0x116253803e8087) (w 0x38a023c11b1415 0x12e4ed83e900a2 0x12c35283d105c5 0x1461bb86a9019e))))) (q (q (q (q (w 0x4ec4158257035d 0x5c402580bb0012 0x12004c0190d42 0xddc0288009021a) (w 0x179c221835903de 0x194c19085bd01f6 0x11c35881e30382 0x129c02186a70b4a)) (q (w 0x643508003007e 0x74c0be4005801e 0x159c2fd8aeb024a 0x3842fa850f09e2) (w 0x12e0f181bb036a 0xddc0cf80090345 0x110c1ac800503de 0x11c35881e30096))) (q (q (w 0xc8419285bd0f9e 0xfc25a84a70b4a 0xc00780190d42 0x19b2002c0430d4e) (w 0x70432984c506ce 0x1435780190d42 0x1a840f18003001e 0x26358800f0032)) (q (w 0x214072859305a9 0x13a44b4802506b2 0x16942de80090a52 0x1435780450642) (w 0xc35080430d4e 0x160078019046a 0x3fc0ae82930255 0x2607e8003051a)))) (q (q (q (w 0x3da007c28902f9 0x1aac08680410512 0x16408140258032 0xd74082403f875a) (w 0x43420c89b9087e 0x1a840e180fd007e 0xc843bc80fb0ba6 0xc35580b30c1e)) (q (w 0xfbc0af4041800a 0x131435887b305be 0x70c1d681030d06 0x183c19085bd0d42) (w 0x1400180b30c72 0xd7c4b240438d5e 0x1162b985710b06 0xbfc223807f044d))) (q (q (w 0x164c02283c706f2 0x183c07d85db0ade 0x29c34e40458166 0xc01f810d004a) (w 0x1ecc0228106804b 0x10c26280ef0d62 0x55c05f843f07b6 0x94357804f089a)) (q (w 0xc843bc86a10386 0xc35580b30c1e 0x10435380050336 0x5e00280fd002e) (w 0x244f780d90829 0x3f400b802b0122 0x2600b804d000a 0xb140b3831901a9)))))) (q (q (q (q (q (w 0xd8c01082490d52 0x3ec2e989b9006e 0x194c35580b30c1e 0x2cc3158015153a) (w 0x1401586b10336 0x2435780170006 0x5400e8016802b 0x54043866c802b)) (q (w 0x6434e80090d5e 0x16002819b002e 0x1a72004c2f50069 0x1a8400d866d04c2) (w 0x5e0298130802b 0xa00ac005002a 0x4ca00dc0390742 0x6c12b81e90022))) (q (q (w 0x129c25680030d42 0x1400b8005002a 0x117400389328023 0x1bc09a400787f6) (w 0xb2c19b4017800a 0x279c0938347111e 0x14073800d0952 0x6e10883a0801b)) (q (w 0x3435580e7002e 0x5e0018033000a 0x4208835d0891 0x121c0e18adf0092) (w 0x1aac35480170d62 0xc0198005001a 0x3435586a10036 0x1407380030066)))) (q (q (q (w 0x5b200bc011002a 0x39c001812907ea 0x2e4001401b800a 0x60c1ef8a06803b) (w 0x744f38127111e 0x6c00280e700b6 0x5c3508011002a 0x5600283a28023)) (q (w 0xc200bc02b0021 0x6e25680110032 0x56a004c0090005 0x1ac401b8117013e) (w 0x6c00b80030d52 0x1a00ec0110952 0x2b7c00a801903c2 0x109c00180050022))) (q (q (w 0x1a8c0148008800f 0x1d842d085f5000e 0x7434e86a701c2 0x1e00d80110032) (w 0x5c00884a9005d 0x2ba00ac0030036 0x1ec02b8001066e 0x5421386a70d5e)) (q (w 0x1400b801b000e 0x281a000c0110032 0x14943558463003e 0x95c07883d305c2) (w 0x1400186a10016 0x2e01d8002800f 0x16c403380a906fd 0xf400280030012))))) (q (q (q (q (w 0x66c0e1855d0782 0x1dbc01c8003025e 0xca43b085a10bea 0x2c34e847101c2) (w 0x2625686a70d42 0x2aca008c0ad0001 0x440968251004e 0x39c03a80ab0136)) (q (w 0x4c40048001000a 0x54a004c0050016 0x40028055050a 0x70c4fb83b48017) (w 0x1a8435486b10d56 0x3f4098810b005a 0x40028003000e 0x31c56f40078012))) (q (q (w 0x3c0aa80b1035a 0x400183550512 0x58a007c00501ce 0x4c098802d0016) (w 0x1c00284a90d56 0x30a005c6a10012 0x340c181750456 0x223c00986ab1006)) (q (w 0x632006c00501ce 0x34098802d0342 0x3c350800b084e 0xc004800701ce) (w 0x1640004005800a 0x1e40408022800f 0x2aa2000c001000a 0x1401586b10706)))) (q (w 0xc0008a9d0d56 0x1a9a004c0070ca6 0xc34e8009014e 0x400280070032) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h15 h31 h39 h55 h59 h61 h79 h94 h95 h108 h112 h119 h123 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2573788 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z1256 u17 17),(R u112 Z2368 112),Z3801⟩,⟨(R u1 Z423 1),Z1426,(R u119 Z2739 119),Z3939⟩,⟨Z789,(R (R Z1795 u97 97) u103 103),Z2997,Z4153⟩,⟨Z1059,Z2083,Z3506,Z1059⟩⟩,⟨⟨(R u65 Z126 65),(R Z1311 u30 30),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3839⟩,⟨Z512,(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z2802 u114 114),(R (R Z3966 u15 15) u79 79)⟩,⟨(R u82 Z910 82),(R u39 Z1867 39),(R (R (R Z3120 u108 108) u123 123) u128 128),(R u82 Z910 82)⟩,⟨Z1135,(R u34 Z2122 34),Z3578,Z1135⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1366 u31 31) u59 59),(R u119 Z2627 119),Z3879⟩,⟨Z585,(R u94 Z1538 94),(R u119 Z2888 119),Z4045⟩,⟨Z961,(R u98 Z1936 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z961⟩,⟨Z1190,(R (R Z2220 u108 108) u123 123),Z3632,Z1190⟩⟩,⟨⟨(R u39 Z307 39),Z1400,Z2682,Z3912⟩,⟨Z653,(R u94 Z1644 94),(R (R Z2960 u123 123) u125 125),Z4075⟩,⟨(R u82 Z1010 82),(R u39 Z2017 39),Z3337,(R u82 Z1010 82)⟩,⟨Z1224,(R (R Z2323 u111 111) u125 125),Z3735,Z1224⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1268,Z2380,Z3813⟩,⟨(R u65 Z437 65),Z1430,Z2756,Z3946⟩,⟨Z814,(R u34 Z1802 34),(R Z3015 u114 114),Z4157⟩,⟨(R Z1070 u81 81),Z2096,Z3538,(R Z1070 u81 81)⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1323 82),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3854⟩,⟨Z528,(R u94 Z1481 94),(R u127 (R u119 Z2837 119) 127),(R (R Z3976 u15 15) u79 79)⟩,⟨Z924,Z1887,Z3177,Z924⟩,⟨(R (R Z1154 u31 31) u55 55),(R u98 Z2151 98),Z3591,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z232 65),Z1375,(R Z2644 u123 123),Z3883⟩,⟨(R Z615 u108 108),(R u94 Z1542 94),Z2912,Z4050⟩,⟨Z970,(R u98 Z1943 98),(R u63 Z3269 63),Z970⟩,⟨Z1198,Z2231,Z3661,Z1198⟩⟩,⟨⟨Z329,Z1404,Z2693,Z3916⟩,⟨(R Z665 u79 79),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2966,Z4114⟩,⟨Z1025,(R u112 Z2051 112),Z3399,Z1025⟩,⟨Z1228,(R (R Z2328 u111 111) u125 125),Z3741,Z1228⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1280,(R (R u112 (R (R Z2482 u108 108) u111 111) 112) u128 128),Z3827⟩,⟨(R u65 Z447 65),Z1438,Z2767,Z3956⟩,⟨Z820,(R u98 Z1837 98),Z3086,Z4161⟩,⟨(R u18 Z1089 18),Z2106,Z3543,(R u18 Z1089 18)⟩⟩,⟨⟨Z187,(R u94 (R u82 Z1332 82) 94),Z2598,Z3862⟩,⟨Z546,(R u94 Z1528 94),(R u127 (R u119 Z2850 119) 127),(R (R Z3980 u15 15) u79 79)⟩,⟨Z936,(R (R Z1901 u97 97) u103 103),(R (R Z3200 u30 30) u61 61),Z936⟩,⟨(R Z1176 u95 95),Z2170,Z3596,(R Z1176 u95 95)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1390 u95 95) u123 123),Z2654,Z3895⟩,⟨Z624,(R u94 Z1552 94),(R (R Z2933 u59 59) u61 61),Z4060⟩,⟨(R u18 Z985 18),(R u39 Z1969 39),Z3318,(R u18 Z985 18)⟩,⟨Z1210,Z2283,Z3684,Z1210⟩⟩,⟨⟨Z377,Z1412,Z2700,Z3924⟩,⟨(R Z694 u30 30),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2972,Z4121⟩,⟨Z1038,Z2056,Z3471,Z1038⟩,⟨Z1239,Z2349,Z3774,Z1239⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1286 u81 81),(R (R u112 (R (R Z2486 u108 108) u111 111) 112) u128 128),Z3832⟩,⟨Z460,Z1446,Z2788,Z3960⟩,⟨(R Z824 u79 79),Z1852,(R Z3096 u59 59),Z4165⟩,⟨(R u94 (R u82 Z1120 82) 94),(R Z2114 u97 97),Z3572,(R u94 (R u82 Z1120 82) 94)⟩⟩,⟨⟨Z194,Z1344,(R (R Z2619 u55 55) u59 59),Z3873⟩,⟨Z558,(R u94 Z1533 94),(R Z2880 u55 55),Z4034⟩,⟨Z949,(R u34 Z1916 34),(R u94 Z3222 94),Z949⟩,⟨Z1186,(R Z2196 u59 59),Z3616,Z1186⟩⟩,⟨⟨Z262,Z1395,Z2665,Z3902⟩,⟨Z638,(R (R Z1629 u30 30) u31 31),Z2947,Z4068⟩,⟨(R u82 Z1000 82),(R (R u39 Z1983 39) u55 55),Z3328,(R u82 Z1000 82)⟩,⟨Z1214,(R Z2300 u61 61),Z3719,Z1214⟩⟩,⟨⟨Z403,Z1421,(R (R Z2722 u55 55) u61 61),Z3935⟩,⟨(R u94 Z713 94),Z1766,(R Z2991 u50 50),Z4128⟩,⟨(R Z1046 u17 17),Z2067,Z3491,(R Z1046 u17 17)⟩,⟨Z1247,(R u112 Z2359 112),Z3792,Z1247⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1259 u17 17),(R u112 Z2369 112),Z3803⟩,⟨(R u1 Z424 1),Z1427,(R Z2751 u125 125),(R (R Z3940 u15 15) u79 79)⟩,⟨Z791,Z1799,Z2998,Z4154⟩,⟨Z1063,(R Z2089 u33 33),Z3517,Z1063⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1316 82),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3841⟩,⟨Z516,(R (R Z1473 u31 31) u61 61),(R Z2804 u114 114),(R (R Z3970 u15 15) u79 79)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u39 Z1868 39),(R (R Z3121 u108 108) u123 123),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1141,(R u34 Z2125 34),Z3579,Z1141⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1367 u31 31) u59 59),Z2630,Z3880⟩,⟨Z597,(R u94 Z1539 94),(R u119 Z2891 119),Z4046⟩,⟨(R Z964 u81 81),(R u98 Z1937 98),(R u63 Z3265 63),(R Z964 u81 81)⟩,⟨Z1191,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3635,Z1191⟩⟩,⟨⟨(R u39 Z310 39),Z1401,Z2690,Z3913⟩,⟨Z654,(R u94 Z1646 94),(R (R Z2961 u123 123) u125 125),Z4076⟩,⟨(R u82 Z1011 82),(R u39 Z2021 39),Z3339,(R u82 Z1011 82)⟩,⟨Z1225,(R Z2324 u111 111),Z3737,Z1225⟩⟩⟩,⟨⟨⟨Z88,Z1273,(R u63 (R u39 Z2396 39) 63),Z3817⟩,⟨(R u65 Z440 65),Z1433,Z2757,Z3950⟩,⟨(R u112 Z816 112),(R u98 Z1826 98),(R Z3016 u114 114),Z4158⟩,⟨(R Z1072 u81 81),Z2097,Z3539,(R Z1072 u81 81)⟩⟩,⟨⟨Z146,(R u94 (R u82 Z1325 82) 94),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3858⟩,⟨Z532,Z1490,(R u127 (R u119 Z2841 119) 127),(R (R Z3977 u15 15) u79 79)⟩,⟨Z926,Z1888,Z3194,Z926⟩,⟨(R (R Z1155 u31 31) u55 55),(R u98 Z2160 98),Z3593,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z233 65),Z1381,Z2647,Z3884⟩,⟨(R Z616 u108 108),(R u94 Z1546 94),Z2920,Z4054⟩,⟨(R u18 Z972 18),(R u98 Z1948 98),(R u63 Z3271 63),(R u18 Z972 18)⟩,⟨Z1200,Z2233,Z3680,Z1200⟩⟩,⟨⟨Z332,Z1406,(R Z2695 u114 114),Z3917⟩,⟨(R Z666 u79 79),(R u98 Z1735 98),Z2968,Z4118⟩,⟨Z1027,(R u112 Z2052 112),Z3445,Z1027⟩,⟨Z1230,Z2329,Z3756,Z1230⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1282 u81 81),(R u112 (R (R Z2483 u108 108) u111 111) 112),Z3828⟩,⟨(R u65 Z449 65),Z1439,Z2768,Z3957⟩,⟨(R u112 Z821 112),(R u98 Z1838 98),(R Z3092 u59 59),Z4162⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2109,Z3553,(R u94 (R u82 Z1107 82) 94)⟩⟩,⟨⟨(R Z188 u66 66),(R u82 Z1334 82),Z2610,Z3864⟩,⟨Z547,(R u94 Z1529 94),(R u119 (R Z2855 u103 103) 119),Z4019⟩,⟨Z937,(R u34 Z1906 34),(R (R Z3201 u30 30) u61 61),Z937⟩,⟨Z1182,(R Z2191 u59 59),Z3613,Z1182⟩⟩,⟨⟨Z244,(R (R Z1392 u95 95) u123 123),Z2655,(R (R Z3897 u15 15) u79 79)⟩,⟨Z625,Z1606,(R (R Z2934 u59 59) u61 61),Z4061⟩,⟨(R u82 Z997 82),(R u39 Z1971 39),Z3321,(R u82 Z997 82)⟩,⟨Z1211,(R Z2297 u61 61),Z3686,Z1211⟩⟩,⟨⟨Z378,Z1413,Z2710,Z3925⟩,⟨(R Z695 u30 30),Z1746,Z2977,Z4122⟩,⟨Z1039,(R u112 Z2057 112),Z3475,Z1039⟩,⟨Z1241,(R u112 Z2356 112),Z3784,Z1241⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u18 Z1290 18),(R (R u112 (R Z2487 u108 108) 112) u128 128),Z3833⟩,⟨Z471,Z1447,Z2789,(R (R Z3963 u15 15) u79 79)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u39 Z1854 39),Z3112,Z4166⟩,⟨Z1129,(R Z2115 u97 97),Z3574,Z1129⟩⟩,⟨⟨(R u1 Z205 1),Z1355,(R (R Z2620 u55 55) u59 59),Z3874⟩,⟨(R Z559 u79 79),(R u94 Z1534 94),(R Z2881 u55 55),Z4035⟩,⟨Z951,(R u34 Z1917 34),(R u94 Z3223 94),Z951⟩,⟨Z1187,Z2211,Z3617,Z1187⟩⟩,⟨⟨Z276,Z1397,(R Z2673 u50 50),Z3903⟩,⟨(R Z639 u15 15),(R (R Z1630 u30 30) u31 31),Z2948,Z4069⟩,⟨(R u82 Z1007 82),(R (R u39 Z1984 39) u55 55),Z3331,(R u82 Z1007 82)⟩,⟨Z1216,(R Z2302 u61 61),Z3722,Z1216⟩⟩,⟨⟨Z404,Z1423,(R (R Z2724 u55 55) u61 61),Z3936⟩,⟨(R u94 Z716 94),Z1780,Z2992,Z4129⟩,⟨Z1051,Z2070,Z3493,Z1051⟩,⟨Z1248,Z2361,Z3794,Z1248⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1262,(R u112 Z2370 112),Z3806⟩,⟨(R u1 Z426 1),Z1428,Z2753,Z3944⟩,⟨Z794,(R u34 Z1800 34),Z3003,Z4155⟩,⟨Z1064,Z2091,Z3521,Z1064⟩⟩,⟨⟨(R u65 Z128 65),(R u94 (R u82 Z1319 82) 94),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3847⟩,⟨Z521,(R u94 Z1478 94),(R Z2805 u114 114),(R (R Z3971 u15 15) u79 79)⟩,⟨Z917,(R Z1877 u33 33),(R (R (R Z3122 u108 108) u123 123) u128 128),Z917⟩,⟨(R (R Z1151 u31 31) u55 55),(R u34 Z2134 34),Z3582,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z226 65),Z1369,(R u119 Z2632 119),Z3881⟩,⟨(R Z613 u108 108),(R u94 Z1540 94),Z2897,Z4048⟩,⟨(R Z966 u81 81),(R u98 Z1938 98),(R u63 Z3266 63),(R Z966 u81 81)⟩,⟨Z1192,(R (R Z2222 u111 111) u123 123),Z3639,Z1192⟩⟩,⟨⟨(R u39 Z316 39),Z1402,Z2691,Z3914⟩,⟨Z663,Z1649,(R (R Z2964 u123 123) u125 125),Z4077⟩,⟨(R u82 Z1012 82),Z2027,Z3341,(R u82 Z1012 82)⟩,⟨Z1226,(R (R Z2325 u111 111) u125 125),Z3738,Z1226⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1274,(R u63 (R u39 Z2399 39) 63),Z3823⟩,⟨(R u65 Z443 65),Z1436,Z2761,Z3951⟩,⟨(R u112 Z818 112),(R u98 Z1828 98),(R Z3017 u114 114),Z4159⟩,⟨Z1076,Z2102,Z3540,Z1076⟩⟩,⟨⟨Z158,(R u82 Z1329 82),Z2594,Z3860⟩,⟨Z541,(R (R Z1499 u95 95) u125 125),(R u127 (R u119 Z2843 119) 127),(R (R Z3978 u15 15) u79 79)⟩,⟨Z934,Z1898,(R Z3198 u61 61),Z934⟩,⟨(R u119 Z1162 119),(R u98 Z2161 98),Z3594,(R u119 Z1162 119)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1388 u95 95),Z2652,Z3885⟩,⟨(R Z617 u108 108),(R u94 Z1547 94),Z2922,Z4055⟩,⟨(R u18 Z981 18),(R u98 Z1949 98),(R u63 Z3273 63),(R u18 Z981 18)⟩,⟨Z1201,Z2239,Z3682,Z1201⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z1407,(R Z2696 u114 114),(R (R Z3919 u15 15) u79 79)⟩,⟨(R Z670 u79 79),(R u98 Z1736 98),Z2969,Z4119⟩,⟨Z1032,(R u112 Z2054 112),Z3458,Z1032⟩,⟨Z1231,Z2339,Z3763,Z1231⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1283 u81 81),(R (R u112 (R (R Z2484 u108 108) u111 111) 112) u128 128),Z3829⟩,⟨(R u65 Z450 65),Z1440,(R Z2779 u50 50),Z3958⟩,⟨(R u112 Z822 112),(R u98 Z1841 98),(R Z3093 u59 59),Z4163⟩,⟨(R u94 (R u82 Z1113 82) 94),(R Z2111 u97 97),Z3564,(R u94 (R u82 Z1113 82) 94)⟩⟩,⟨⟨(R Z190 u66 66),Z1341,(R (R Z2615 u55 55) u59 59),Z3866⟩,⟨Z548,(R u94 Z1530 94),Z2859,Z4030⟩,⟨(R Z941 u17 17),(R u34 Z1910 34),Z3220,(R Z941 u17 17)⟩,⟨Z1184,(R Z2193 u59 59),Z3614,Z1184⟩⟩,⟨⟨Z249,(R (R Z1393 u95 95) u123 123),Z2656,Z3900⟩,⟨Z628,Z1623,(R (R Z2935 u59 59) u61 61),Z4063⟩,⟨(R u82 Z998 82),(R (R u39 Z1979 39) u55 55),Z3325,(R u82 Z998 82)⟩,⟨Z1212,Z2298,Z3688,Z1212⟩⟩,⟨⟨Z400,Z1414,Z2719,Z3929⟩,⟨(R u94 Z700 94),(R u39 Z1763 39),Z2978,Z4123⟩,⟨Z1043,(R Z2060 u103 103),Z3488,Z1043⟩,⟨Z1242,(R u112 Z2357 112),Z3787,Z1242⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u18 Z1297 18),Z2488,Z3835⟩,⟨Z472,(R (R (R Z1469 u30 30) u31 31) u61 61),Z2793,(R (R Z3964 u15 15) u79 79)⟩,⟨(R u82 Z906 82),(R u39 Z1855 39),(R (R (R Z3118 u108 108) u123 123) u128 128),Z4167⟩,⟨Z1130,Z2117,Z3575,Z1130⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1363 u31 31) u59 59),(R u119 Z2621 119),Z3875⟩,⟨(R Z560 u79 79),(R u94 Z1535 94),(R Z2883 u55 55),Z4040⟩,⟨Z952,(R u34 Z1922 34),(R (R Z3224 u125 125) u128 128),Z952⟩,⟨Z1188,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3619,Z1188⟩⟩,⟨⟨Z300,Z1398,Z2678,Z3907⟩,⟨Z650,(R Z1631 u31 31),Z2958,Z4073⟩,⟨(R u82 Z1008 82),Z2011,Z3333,(R u82 Z1008 82)⟩,⟨Z1217,Z2307,Z3724,Z1217⟩⟩,⟨⟨Z405,Z1424,(R (R Z2726 u55 55) u61 61),Z3937⟩,⟨Z777,Z1781,Z2994,Z4131⟩,⟨Z1052,Z2074,Z3495,Z1052⟩,⟨Z1251,Z2363,Z3799,Z1251⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1265,(R u112 Z2371 112),Z3810⟩,⟨(R u65 Z434 65),Z1429,Z2755,Z3945⟩,⟨(R (R Z799 u15 15) u48 48),(R u34 Z1801 34),Z3004,Z4156⟩,⟨Z1069,Z2093,Z3536,Z1069⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1322 82),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3849⟩,⟨Z522,(R u94 Z1479 94),(R u127 (R u119 Z2834 119) 127),(R (R Z3975 u15 15) u79 79)⟩,⟨Z922,Z1886,(R (R Z3123 u108 108) u128 128),Z922⟩,⟨(R (R Z1153 u31 31) u55 55),(R u98 Z2148 98),Z3589,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z231 65),Z1370,(R u119 Z2633 119),Z3882⟩,⟨(R Z614 u108 108),(R u94 Z1541 94),(R Z2911 u128 128),Z4049⟩,⟨(R Z967 u81 81),(R u98 Z1942 98),(R u63 Z3268 63),(R Z967 u81 81)⟩,⟨Z1197,Z2226,Z3641,Z1197⟩⟩,⟨⟨(R u39 Z319 39),Z1403,Z2692,Z3915⟩,⟨Z664,(R (R Z1657 u95 95) u128 128),Z2965,Z4078⟩,⟨Z1023,Z2030,Z3349,Z1023⟩,⟨Z1227,(R (R Z2326 u111 111) u125 125),Z3739,Z1227⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1277,(R u112 Z2476 112),Z3826⟩,⟨(R u65 Z446 65),Z1437,Z2762,Z3955⟩,⟨(R u112 Z819 112),(R u98 Z1829 98),Z3071,Z4160⟩,⟨(R u18 Z1077 18),Z2103,Z3542,(R u18 Z1077 18)⟩⟩,⟨⟨Z175,(R u94 (R u82 Z1331 82) 94),Z2597,Z3861⟩,⟨Z542,(R u94 Z1527 94),(R u127 (R u119 Z2847 119) 127),(R (R Z3979 u15 15) u79 79)⟩,⟨Z935,(R (R Z1900 u97 97) u103 103),(R (R Z3199 u30 30) u61 61),Z935⟩,⟨(R u119 Z1174 119),(R u98 Z2163 98),Z3595,(R u119 Z1174 119)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1389 u95 95) u123 123),Z2653,Z3886⟩,⟨Z618,(R u94 Z1551 94),Z2932,Z4059⟩,⟨(R u18 Z983 18),(R u39 Z1959 39),Z3317,(R u18 Z983 18)⟩,⟨Z1202,Z2243,Z3683,Z1202⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z1410,(R Z2697 u114 114),Z3923⟩,⟨Z671,(R u98 Z1739 98),Z2971,Z4120⟩,⟨Z1037,(R u112 Z2055 112),Z3469,Z1037⟩,⟨Z1235,Z2348,Z3765,Z1235⟩⟩⟩,⟨⟨⟨Z113,(R Z1285 u81 81),(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3830⟩,⟨(R u65 Z452 65),Z1441,Z2787,Z3959⟩,⟨(R u112 Z823 112),(R Z1850 u108 108),(R Z3094 u59 59),Z4164⟩,⟨(R u94 (R u82 Z1119 82) 94),(R Z2112 u97 97),Z3570,(R u94 (R u82 Z1119 82) 94)⟩⟩,⟨⟨(R Z191 u66 66),Z1343,(R (R Z2616 u55 55) u59 59),Z3868⟩,⟨Z554,(R u94 Z1532 94),Z2872,Z4032⟩,⟨Z948,(R u34 Z1911 34),(R u94 Z3221 94),Z948⟩,⟨Z1185,(R Z2195 u59 59),Z3615,Z1185⟩⟩,⟨⟨Z261,Z1394,Z2664,Z3901⟩,⟨Z637,(R (R Z1628 u30 30) u31 31),(R (R Z2938 u59 59) u61 61),Z4064⟩,⟨(R u82 Z999 82),(R (R u39 Z1982 39) u55 55),Z3327,(R u82 Z999 82)⟩,⟨Z1213,(R Z2299 u61 61),Z3704,Z1213⟩⟩,⟨⟨Z402,Z1418,(R (R Z2721 u55 55) u61 61),Z3934⟩,⟨(R u94 Z705 94),(R u39 Z1765 39),(R Z2989 u50 50),Z4127⟩,⟨(R Z1044 u17 17),Z2064,Z3489,(R Z1044 u17 17)⟩,⟨Z1245,(R u112 Z2358 112),Z3789,Z1245⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u18 Z1303 18),Z2499,Z3837⟩,⟨(R Z510 u66 66),(R (R (R Z1470 u30 30) u31 31) u61 61),Z2794,(R (R Z3965 u15 15) u79 79)⟩,⟨(R u82 Z907 82),(R u39 Z1866 39),(R (R Z3119 u123 123) u128 128),(R u82 Z907 82)⟩,⟨Z1132,(R u34 Z2119 34),Z3577,Z1132⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1364 u31 31) u59 59),Z2623,Z3876⟩,⟨Z565,(R u94 Z1536 94),(R Z2884 u55 55),Z4044⟩,⟨Z960,(R u98 Z1932 98),(R u63 Z3235 63),Z960⟩,⟨Z1189,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3620,Z1189⟩⟩,⟨⟨Z306,Z1399,Z2681,Z3908⟩,⟨Z652,(R u94 Z1643 94),(R (R Z2959 u123 123) u125 125),Z4074⟩,⟨(R u82 Z1009 82),(R u39 Z2014 39),Z3335,(R u82 Z1009 82)⟩,⟨Z1223,Z2309,Z3733,Z1223⟩⟩,⟨⟨(R u1 Z420 1),Z1425,Z2736,Z3938⟩,⟨Z788,Z1792,Z2995,Z4132⟩,⟨Z1058,Z2076,Z3496,Z1058⟩,⟨Z1254,(R u112 Z2367 112),Z3800,Z1254⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
