import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s2400873 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 15033172003) (lf 155655) (lf 155655)) (lf 1384489) (lf 5436432399) (lf 66528306077753)) (node (node (lf 3154255887) (lf 868419) (lf 3154255887) (lf 3154255887)) (lf 35737416605713) (lf 48934106488855) (lf 3309867)) (node (lf 118207768879251) (lf 1515577) (lf 12839366271999003951132) (lf 3539291)) (node (lf 2214797329) (lf 11953940565911115726914) (lf 108807751488355205353373736) (lf 10939924496))) (node (node (node (lf 4764852231) (lf 13087653934) (lf 4764852231) (lf 4764852231)) (lf 15637749897) (lf 62128917192777) (lf 2007277)) (node (node (lf 114909770817677) (lf 136353804124246) (lf 114909770817677) (lf 114909770817677)) (lf 1080961229026295952) (lf 48934106603545) (lf 3277113)) (node (lf 101715631349911) (lf 101717107875993) (lf 123709890961617) (lf 3408231)) (node (lf 123705863938201) (lf 6912794631) (lf 1630362445917470794) (lf 85772107743256))) (node (node (node (lf 110511187435657) (lf 123157516910646) (lf 110511187435657) (lf 110511187435657)) (lf 7315234859) (lf 63228026200147) (lf 3195139)) (node (node (lf 5570256915) (lf 15435874405) (lf 5570256915) (lf 5570256915)) (lf 3557187605) (lf 123709622509769) (lf 3178821)) (node (lf 221195) (lf 1548349) (lf 1876069) (lf 3309933)) (node (lf 1384611) (lf 15638012103) (lf 62129722695729) (lf 10201481240))) (node (node (node (lf 11476787339) (lf 868416) (lf 11476787339) (lf 11476787339)) (lf 1360113478899417126) (lf 7852466261) (lf 3359007)) (node (node (lf 954862087519248530) (lf 16643981418) (lf 954862087519248530) (lf 954862087519248530)) (lf 1499191) (lf 9150593986187708924056) (lf 3162451)) (node (lf 8117414157133615939724) (lf 70922862534705) (lf 128108608413863) (lf 3375481)) (node (lf 56628003266567) (lf 13691871426) (lf 1666395641519816786) (lf 131951865233436)))) (node (node (node (node (lf 1204359) (lf 15436374118) (lf 1204359) (lf 1204359)) (lf 3825606697) (lf 183623811153934) (lf 13872528070710125068344)) (node (node (lf 3154239495) (lf 933955) (lf 3154239495) (lf 3154239495)) (lf 62126769446929) (lf 1540279456911376406) (lf 3457327)) (node (lf 118209782145171) (lf 35737953558553) (lf 123709890863261) (lf 3342685)) (node (lf 6509830161) (lf 1679561) (lf 136904835915977) (lf 9664225296))) (node (node (node (lf 13355786375) (lf 11677769774) (lf 13355786375) (lf 13355786375)) (lf 7181017131) (lf 123709085556881) (lf 1941693)) (node (node (lf 6493974569610265067656) (lf 15435874394) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3557187603) (lf 66526426882121) (lf 3473723)) (node (lf 7969714099905612644488) (lf 136901614182553) (lf 123709823844560) (lf 3539303)) (node (lf 123156108116120) (lf 118210990497927) (lf 1941613) (lf 100065759117336))) (node (node (node (lf 1138699) (lf 12214681654) (lf 1138699) (lf 1138699)) (lf 7315365933) (lf 63227757748243) (lf 3350935)) (node (node (lf 10403111059) (lf 16107044965) (lf 10403111059) (lf 10403111059)) (lf 4094074901) (lf 119311441666201) (lf 3293509)) (node (lf 6107127819) (lf 35738221977629) (lf 958565) (lf 3457393)) (node (lf 1482921) (lf 14027399305) (lf 13577380161132188794928) (lf 95667980976156))) (node (node (node (lf 7453250302387237781643) (lf 14362001475) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 97318524510375) (lf 16443416787) (lf 3490079)) (node (lf 3691192343) (lf 11437233557518980268054) (lf 1558296054712647754) (lf 3408215)) (node (lf 2214813711) (lf 11806492703664571351072) (lf 127558852591782) (lf 3219847)) (node (lf 88859811120682653817520134) (lf 6241755211) (lf 2007157) (lf 11678277678)))) (node (node (node (node (lf 1335435) (lf 16107462768) (lf 1335435) (lf 1335435)) (lf 11879653543) (lf 6510223437) (lf 136905641107641)) (node (node (lf 96216999387275) (lf 14362034262) (lf 96216999387275) (lf 96216999387275)) (lf 97318524493969) (lf 118761685926086) (lf 3162419)) (node (lf 963870385950048390) (lf 35737953542169) (lf 1843297) (lf 3490145)) (node (lf 35736342732817) (lf 1876181) (lf 132506789159081) (lf 123154966773776))) (node (node (node (lf 11208417415) (lf 131953073193006) (lf 11208417415) (lf 11208417415)) (lf 90068884478223274941366282) (lf 132505178546321) (lf 8658034801)) (node (node (lf 7674638256168252850312) (lf 16643981402) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7717969971) (lf 53332287332377) (lf 3244349)) (node (lf 7969822190145161560200) (lf 4094058539) (lf 1013430876934635680) (lf 3342697)) (node (lf 352291) (lf 1646665) (lf 13429734148748914294828) (lf 117657945423896))) (node (node (node (lf 5033287691) (lf 548928) (lf 5033287691) (lf 5033287691)) (lf 12685025453) (lf 118211795902611) (lf 3547567)) (node (node (lf 14161240211) (lf 16643981413) (lf 14161240211) (lf 14161240211)) (lf 12685058227) (lf 136903762026649) (lf 3293515)) (node (lf 1286173) (lf 103915929829532) (lf 2007269) (lf 3391859)) (node (lf 1876149) (lf 8560262142083443769480) (lf 132506789224625) (lf 13087506460))) (node (node (node (lf 112710479126669) (lf 15033172035) (lf 112710479126669) (lf 112710479126669)) (lf 96768768655502) (lf 14564368533) (lf 3227941)) (node (lf 5838659603) (lf 1396146124410372118) (lf 1810525) (lf 3539287)) (node (lf 157232310468622) (lf 581699) (lf 62129454243913) (lf 3408255)) (node (lf 127005875314855) (lf 7315628109) (lf 13724904574675183108148) (lf 1335360)))) (node (node (node (node (lf 873787397950750854) (lf 16644333688) (lf 873787397950750854) (lf 873787397950750854)) (lf 11879653513) (lf 7584096337) (lf 136905573990584)) (node (node (lf 44533509398543) (lf 126458199326806) (lf 44533509398543) (lf 44533509398543)) (lf 132503030800529) (lf 118211594469526) (lf 3424567)) (node (lf 84628054252200188107210772) (lf 66524816023577) (lf 12987084341976316444752) (lf 3260771)) (node (lf 53328528744465) (lf 6912811079) (lf 59930565173323) (lf 9664544784))) (node (node (node (lf 92918464454791) (lf 12214362166) (lf 92918464454791) (lf 92918464454791)) (lf 1417261) (lf 1080978823225868432) (lf 8657969217)) (node (node (lf 3422724115) (lf 15033253984) (lf 3422724115) (lf 3422724115)) (lf 98968060313746) (lf 103972048106303450790821912) (lf 3473729)) (node (lf 6107144219) (lf 172627352502314) (lf 106994141352965631956762658) (lf 3506539)) (node (lf 1400995) (lf 5973352521) (lf 15906480301) (lf 15369175064))) (node (node (node (lf 9597722763) (lf 15033172032) (lf 9597722763) (lf 9597722763)) (lf 1433647) (lf 5973385299) (lf 3375385)) (node (node (lf 99516339658901) (lf 15435972710) (lf 99516339658901) (lf 99516339658901)) (lf 12416622741) (lf 136903761928345) (lf 3440975)) (node (lf 121508719730837) (lf 35738221944865) (lf 1612345848116297798) (lf 3277173)) (node (lf 56628003282983) (lf 6107521035) (lf 132506722107568) (lf 10469810204))) (node (node (node (lf 1140973579) (lf 1597541) (lf 1140973579) (lf 1140973579)) (lf 35737416622121) (lf 9003002018649834406036) (lf 3162407)) (node (lf 5838921751) (lf 101167352135830) (lf 51133398294557) (lf 3391835)) (node (lf 2214830105) (lf 1630403) (lf 66528037642313) (lf 3539327)) (node (lf 127005875298439) (lf 15906611405) (lf 16443416757) (lf 14362001443))))) (node (node (node (node (node (lf 548871) (lf 15033720928) (lf 548871) (lf 548871)) (lf 3288670247) (lf 5436399631) (lf 66527500640313)) (node (node (lf 3154239499) (lf 1597546) (lf 3154239499) (lf 3154239499)) (lf 62126769446957) (lf 47834326425623) (lf 3359023)) (node (lf 100615582834823) (lf 35737953558581) (lf 15101305045) (lf 3178845)) (node (lf 4362346521) (lf 1646787) (lf 136905372803303) (lf 95667175669776))) (node (node (node (lf 2617434119) (lf 117659421818926) (lf 2617434119) (lf 2617434119)) (lf 8560118009301034123400) (lf 53331750363153) (lf 2007261)) (node (node (lf 114910844559501) (lf 15033172058) (lf 114910844559501) (lf 114910844559501)) (lf 1080961228892078224) (lf 53332287348809) (lf 3359035)) (node (lf 119307280507017) (lf 136901614297257) (lf 123709890961569) (lf 3424615)) (node (lf 123705863938193) (lf 56630687883271) (lf 1630362445917470762) (lf 10200834072))) (node (node (node (lf 110512261177481) (lf 12214640694) (lf 110512261177481) (lf 110512261177481)) (lf 4094042157) (lf 63227623530515) (lf 3260675)) (node (node (lf 10403094675) (lf 15436914790) (lf 10403094675) (lf 10403094675)) (lf 7852171315) (lf 136904298930391) (lf 3195205)) (node (lf 6107127819) (lf 4362575925) (lf 827491) (lf 3342701)) (node (lf 1417379) (lf 13490512009) (lf 62129454063665) (lf 136349643374616))) (node (node (node (lf 13624270987) (lf 16107044928) (lf 13624270987) (lf 13624270987)) (lf 1360113478899417102) (lf 7852499029) (lf 3408159)) (node (node (lf 1237015) (lf 16107061360) (lf 1237015) (lf 1237015)) (lf 31339772796967) (lf 51133398278219) (lf 3277139)) (node (lf 8117414155484147122316) (lf 70922862534689) (lf 127558852821190) (lf 3424633)) (node (lf 56628540137479) (lf 13624688778) (lf 1666395641519816754) (lf 10469916700)))) (node (node (node (node (lf 1335431) (lf 868387) (lf 1335431) (lf 1335431)) (lf 3288670217) (lf 183623811121166) (lf 13872528070709319761976)) (node (node (lf 122887) (lf 1597554) (lf 122887) (lf 122887)) (lf 91882494582086001678942224) (lf 1540278906820018198) (lf 3506479)) (node (lf 118209782145159) (lf 66524816023607) (lf 15101304989) (lf 3318163)) (node (lf 6510092321) (lf 1745097) (lf 136904835915945) (lf 13087408144))) (node (node (node (lf 10134610055) (lf 15369355310) (lf 10134610055) (lf 10134610055)) (lf 3154468875) (lf 132505178579089) (lf 16443613405)) (node (node (lf 7674566190327676371080) (lf 868442) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7717953587) (lf 48934106505241) (lf 3506491)) (node (lf 7969822190145161576596) (lf 833265998702641304) (lf 123709823844512) (lf 3211625)) (node (lf 123156108116112) (lf 127008023044231) (lf 62129722712141) (lf 10201071640))) (node (node (node (lf 1006739467) (lf 131953610063926) (lf 1006739467) (lf 1006739467)) (lf 11879686315) (lf 63228026183699) (lf 3449251)) (node (node (lf 12013723795) (lf 16108003440) (lf 12013723795) (lf 12013723795)) (lf 7852236853) (lf 136903762043033) (lf 3342661)) (node (lf 10470252690) (lf 11658630518499183001628) (lf 1876195) (lf 3482023)) (node (lf 1876137) (lf 15638143177) (lf 13577380161131920359472) (lf 100066027552796))) (node (node (node (lf 86321394720907) (lf 14362894422) (lf 86321394720907) (lf 86321394720907)) (lf 792729753094504590) (lf 14295916693) (lf 3522847)) (node (lf 5838675991) (lf 1396146674501828646) (lf 1558296054712647706) (lf 3424599)) (node (lf 2214780943) (lf 11806492703664571285536) (lf 127008761233574) (lf 3416479)) (node (lf 100617059377319) (lf 7315497035) (lf 66528306159701) (lf 12214255651)))) (node (node (node (node (lf 1597579) (lf 933923) (lf 1597579) (lf 1597579)) (lf 12416524455) (lf 7583965261) (lf 136904835801273)) (node (node (lf 96216999387271) (lf 123159664394326) (lf 96216999387271) (lf 96216999387271)) (lf 132503030849705) (lf 972895731106496662) (lf 3391797)) (node (lf 1253401) (lf 66524816023605) (lf 53332555800657) (lf 3514795)) (node (lf 53328528777233) (lf 1026937276964864194) (lf 8855486620552901755048) (lf 9664503824))) (node (node (node (lf 13355901063) (lf 11677876270) (lf 13355901063) (lf 13355901063)) (lf 96218878664843) (lf 132506252353681) (lf 8658034785)) (node (node (lf 7674638256168252833928) (lf 15033213024) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7717937171) (lf 66526963769417) (lf 3350935)) (node (lf 1269787) (lf 4094058523) (lf 1859683) (lf 3391851)) (node (lf 417827) (lf 5436416071) (lf 16175177933) (lf 10201284632))) (node (node (node (lf 2885902347) (lf 1597504) (lf 2885902347) (lf 2885902347)) (lf 15906250925) (lf 117661972979906) (lf 3383707)) (node (node (lf 14161436819) (lf 16644874360) (lf 14161436819) (lf 14161436819)) (lf 12148170901) (lf 136904298930377) (lf 3342667)) (node (lf 85837127663781805736280084) (lf 35738222010417) (lf 1892455) (lf 3424627)) (node (lf 1026919682631073954) (lf 1663051) (lf 132506990739664) (lf 117658213859356))) (node (node (node (lf 112711552966797) (lf 15033983072) (lf 112711552966797) (lf 112711552966797)) (lf 96218677297294) (lf 16443482325) (lf 3260709)) (node (lf 47832446984211) (lf 101717107859607) (lf 53332555817045) (lf 3211609)) (node (lf 157232310435854) (lf 614467) (lf 62129454243881) (lf 3441023)) (node (lf 100617059360903) (lf 14832771277) (lf 13724918087123332661300) (lf 548899)))) (node (node (node (node (lf 1006706695) (lf 100067235512366) (lf 1006706695) (lf 1006706695)) (lf 15637815465) (lf 6510223377) (lf 1121530463204868280)) (node (node (lf 82209907429036952849072136) (lf 14362165334) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 797232803100295312) (lf 1777753) (lf 3473719)) (node (lf 84628054252200188107210760) (lf 94300641405253634983526424) (lf 12987084341976316444704) (lf 3309923)) (node (lf 53330676293657) (lf 56630687899719) (lf 59930565173291) (lf 131951059927056))) (node (node (node (lf 92919001325703) (lf 13087719478) (lf 92919001325703) (lf 92919001325703)) (lf 3288703019) (lf 1728595) (lf 8657838145)) (node (node (lf 1812127763) (lf 131956428636256) (lf 1812127763) (lf 1812127763)) (lf 1482805) (lf 123709622509781) (lf 3506497)) (node (lf 6107144219) (lf 172627352502298) (lf 106994141370980030466244642) (lf 3539307)) (node (lf 1466531) (lf 7047094345) (lf 1080994217999302828) (lf 126454038577176))) (node (node (node (lf 10403029131) (lf 827456) (lf 10403029131) (lf 10403029131)) (lf 26941189349415) (lf 6241820755) (lf 3490073)) (node (node (lf 117108525703317) (lf 136354877866086) (lf 117108525703317) (lf 117108525703317)) (lf 16443187381) (lf 9150593986187843240136) (lf 3457359)) (node (lf 6936696433977169445004) (lf 70922862567473) (lf 1612345848116297766) (lf 3309941)) (node (lf 56628540153895) (lf 7181262859) (lf 1085497268139327664) (lf 15369207836))) (node (node (node (lf 1140973575) (lf 1876163) (lf 1140973575) (lf 1140973575)) (lf 35737416622097) (lf 1761367) (lf 3211559)) (node (lf 47832446984199) (lf 828762948696850582) (lf 53332555767837) (lf 3440987)) (node (lf 2214830097) (lf 1663171) (lf 66528037642281) (lf 83572547584016)) (node (lf 6715398561535624495238) (lf 15906480269) (lf 1117027413064843444) (lf 14362632278))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 1876003) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3825541159) (lf 5033746447) (lf 13872528070710125199448)) (node (node (lf 122891) (lf 16107044931) (lf 122891) (lf 122891)) (lf 35737416572945) (lf 1540279456911474758) (lf 3408175)) (node (lf 118207768879239) (lf 66524279136309) (lf 123709890928797) (lf 3244381)) (node (lf 6509830169) (lf 1679555) (lf 132506789404873) (lf 100065222246416))) (node (node (node (lf 4764917767) (lf 11677679662) (lf 4764917767) (lf 4764917767)) (lf 1400875) (lf 62128917192721) (lf 2007229)) (node (node (lf 114909770817673) (lf 827482) (lf 114909770817673) (lf 114909770817673)) (lf 1466419) (lf 66526963769431) (lf 3391803)) (node (lf 119307280490633) (lf 136901614297241) (lf 123709890896033) (lf 3457383)) (node (lf 123705863905425) (lf 98531217821732469624815622) (lf 1630362445917274154) (lf 10939990040))) (node (node (node (lf 900812294115631238) (lf 15369420854) (lf 900812294115631238) (lf 900812294115631238)) (lf 3288702989) (lf 63228026216531) (lf 3293443)) (node (node (lf 12013707411) (lf 868453) (lf 12013707411) (lf 12013707411)) (lf 4094107701) (lf 123709622509721) (lf 3227973)) (node (lf 745499) (lf 4362575917) (lf 860261) (lf 3285391)) (node (lf 1482915) (lf 14564335817) (lf 13577380161132188991568) (lf 10469269532))) (node (node (node (lf 11476885643) (lf 933952) (lf 11476885643) (lf 11476885643)) (lf 1360113478899384334) (lf 14564368595) (lf 3440927)) (node (node (lf 1677910035) (lf 136355548954736) (lf 1677910035) (lf 1677910035)) (lf 31339772796951) (lf 51133398278171) (lf 3293523)) (node (lf 8117414157133615890572) (lf 11806208974138999439392) (lf 127558852821158) (lf 3449251)) (node (lf 88858040197222780681601030) (lf 1679437) (lf 1666395641519685682) (lf 136349911810076)))) (node (node (node (node (lf 1597575) (lf 1335402) (lf 1597575) (lf 1597575)) (lf 7046832169) (lf 183623408467982) (lf 136905641238745)) (node (node (lf 3154239495) (lf 16643981379) (lf 3154239495) (lf 3154239495)) (lf 97318524526737) (lf 119311441649815) (lf 3522863)) (node (lf 819738705199775878) (lf 66524279136297) (lf 14832803997) (lf 3375457)) (node (lf 35736342732825) (lf 1876169) (lf 136905372803273) (lf 117657408552976))) (node (node (node (lf 11208351879) (lf 126455514972206) (lf 11208351879) (lf 11208351879)) (lf 7181033515) (lf 132506252353737) (lf 134156258083004)) (node (node (lf 7674638247921714299016) (lf 16107044954) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 63225475784723) (lf 66526426882073) (lf 3522875)) (node (lf 7969822186296669536392) (lf 1116994424628740264) (lf 123709823778976) (lf 3228009)) (node (lf 123156108083344) (lf 963880284776317062) (lf 62129722712109) (lf 10201096216))) (node (node (node (lf 1812062219) (lf 12214747190) (lf 1812062219) (lf 1812062219)) (lf 12684992683) (lf 102157552558725185994768402) (lf 3482023)) (node (node (lf 14161207443) (lf 933989) (lf 14161207443) (lf 14161207443)) (lf 93091568025198314593337364) (lf 136904298930389) (lf 3211591)) (node (lf 10470252682) (lf 12685058205) (lf 1908965) (lf 3506545)) (node (lf 1482925) (lf 14564270217) (lf 132507057856721) (lf 10469507100))) (node (node (node (lf 112711552835723) (lf 737347) (lf 112711552835723) (lf 112711552835723)) (lf 96768768688294) (lf 14832836821) (lf 3178789)) (node (lf 47832447000599) (lf 1396146674501828630) (lf 1558296054712582170) (lf 3473751)) (node (lf 1812127759) (lf 11806492703664302850080) (lf 1908841) (lf 3359103)) (node (lf 127005338443943) (lf 6241787981) (lf 66528306159669) (lf 12215148598)))) (node (node (node (node (lf 1335443) (lf 1335410) (lf 1335443) (lf 1335443)) (lf 15637749927) (lf 6510223433) (lf 136905574121688)) (node (node (lf 79174434898054) (lf 14362124374) (lf 79174434898054) (lf 79174434898054)) (lf 132503030849681) (lf 118761685926038) (lf 3359031)) (node (lf 48932092846103) (lf 35737953443865) (lf 70925010313297) (lf 3539297)) (node (lf 53330676293661) (lf 1630279) (lf 9150634525732254580904) (lf 15369109520))) (node (node (node (lf 13356032135) (lf 136351119769646) (lf 13356032135) (lf 13356032135)) (lf 95669055742114) (lf 1080987069898653896) (lf 8658034753)) (node (node (lf 1204243) (lf 15369764960) (lf 1204243) (lf 1204243)) (lf 92487031301390908245950482) (lf 53332287234073) (lf 3375425)) (node (lf 1946378251) (lf 4093992987) (lf 63229100089443) (lf 3441003)) (node (lf 811043) (lf 5973286983) (lf 16175177901) (lf 123155503644696))) (node (node (node (lf 5033385995) (lf 14362001472) (lf 5033385995) (lf 5033385995)) (lf 15906349229) (lf 116562394103954) (lf 3490065)) (node (node (lf 46732801122323) (lf 15435907174) (lf 46732801122323) (lf 46732801122323)) (lf 16443154611) (lf 123709622395033) (lf 3359055)) (node (lf 85837127663781805736280076) (lf 35738222010401) (lf 57731273482311) (lf 3178869)) (node (lf 1368103) (lf 6107537483) (lf 132506990739632) (lf 10469720092))) (node (node (node (lf 918828891648401546) (lf 827459) (lf 918828891648401546) (lf 918828891648401546)) (lf 1450033) (lf 14832803989) (lf 3309861)) (node (lf 3691175943) (lf 828762948696850582) (lf 53332555817037) (lf 3293529)) (node (lf 157231907782670) (lf 680003) (lf 66527500755017) (lf 3473791)) (node (lf 127005875364007) (lf 15906513101) (lf 16712114389) (lf 1597475)))) (node (node (node (node (lf 1543626759) (lf 11677466670) (lf 1543626759) (lf 1543626759)) (lf 12416524425) (lf 7583965201) (lf 136904768684216)) (node (node (lf 114909770817679) (lf 131955757547606) (lf 114909770817679) (lf 114909770817679)) (lf 1080961229026328744) (lf 53332287348821) (lf 3506487)) (node (lf 84122774184073) (lf 101717107974297) (lf 12987084341976316379168) (lf 3342691)) (node (lf 53330676293649) (lf 6912925767) (lf 59930564976683) (lf 9664610320))) (node (node (node (lf 110511187370119) (lf 117659958689846) (lf 110511187370119) (lf 110511187370119)) (lf 4094009387) (lf 50033618231379) (lf 3162371)) (node (node (lf 3422740499) (lf 15033319520) (lf 3422740499) (lf 3422740499)) (lf 3825639475) (lf 136903762043093) (lf 3522881)) (node (lf 221203) (lf 172627352436762) (lf 1035953273856082082) (lf 3178861)) (node (lf 1859747) (lf 14027399367) (lf 1974385) (lf 10201415704))) (node (node (node (lf 11476770955) (lf 1876032) (lf 11476770955) (lf 11476770955)) (lf 26941189349391) (lf 7852433491) (lf 3490077)) (node (node (lf 117110136348821) (lf 16107044970) (lf 117110136348821) (lf 117110136348821)) (lf 16443154581) (lf 8265118743802991411352) (lf 3490127)) (node (lf 8117288054694580748428) (lf 70922862567457) (lf 1612345848116068390) (lf 3342709)) (node (lf 30239724199943) (lf 58829979607051) (lf 64329148555347) (lf 126454307012636))) (node (node (node (lf 3154255887) (lf 15435874371) (lf 3154255887) (lf 3154255887)) (lf 62126769446959) (lf 48934106587207) (lf 3309863)) (node (lf 84023517546404981246148614) (lf 101167352037526) (lf 53332555702301) (lf 3473755)) (node (lf 4362346525) (lf 1728707) (lf 108807456308923179341512744) (lf 85771570872336)) (node (lf 8486285992611741450374) (lf 8707854109071898132620) (lf 2039929) (lf 737315))))) (node (node (node (node (node (lf 1138823) (lf 15435874339) (lf 1138823) (lf 1138823)) (lf 7046766631) (lf 183623811153990) (lf 13872528070710125199416)) (node (node (lf 3154239499) (lf 16107724912) (lf 3154239499) (lf 3154239499)) (lf 62126769446953) (lf 1540279456911474710) (lf 3440943)) (node (lf 118209782161559) (lf 35737953558569) (lf 15101305037) (lf 3293533)) (node (lf 4362346513) (lf 1745091) (lf 132506789404841) (lf 9664200720))) (node (node (node (lf 4765048839) (lf 123156980039726) (lf 4765048839) (lf 4765048839)) (lf 3154485291) (lf 132506252353741) (lf 1941725)) (node (node (lf 114910844690577) (lf 1876058) (lf 114910844690577) (lf 114910844690577)) (lf 3691421747) (lf 53332287348761) (lf 3440955)) (node (lf 6789122479188201341064) (lf 136901614280857) (lf 123709622460577) (lf 3506535)) (node (lf 88521156264080) (lf 127008023060679) (lf 1630361895557480490) (lf 95667712540696))) (node (node (node (lf 900812294652502150) (lf 126456051843126) (lf 900812294652502150) (lf 900812294652502150)) (lf 7315267629) (lf 50033618214931) (lf 3326211)) (node (node (lf 14161191059) (lf 1876074) (lf 14161191059) (lf 14161191059)) (lf 7852204085) (lf 136903762043081) (lf 3260741)) (node (lf 6107127827) (lf 4362575901) (lf 893029) (lf 3375473)) (node (lf 1417385) (lf 15638077641) (lf 13577380161132188991536) (lf 10940022812))) (node (node (node (lf 13624369291) (lf 16643981376) (lf 13624369291) (lf 13624369291)) (lf 1360112928808026126) (lf 14832804051) (lf 3473695)) (node (node (lf 1677910023) (lf 16643981426) (lf 1677910023) (lf 1677910023)) (lf 31339772698647) (lf 50033349713947) (lf 3342675)) (node (lf 2214813719) (lf 11806492703664571351088) (lf 1044962122311188646) (lf 3187075)) (node (lf 88859811084653856798556166) (lf 5436448843) (lf 1666395090623021106) (lf 11677319203)))) (node (node (node (node (lf 1204363) (lf 16107044899) (lf 1204363) (lf 1204363)) (lf 7046897705) (lf 1712209) (lf 136905641238713)) (node (node (lf 385039) (lf 16644595832) (lf 385039) (lf 385039)) (lf 132503030849709) (lf 118211661586583) (lf 3211569)) (node (lf 963853893275631750) (lf 66524279136281) (lf 14832738461) (lf 3440993)) (node (lf 53328528777241) (lf 1745101) (lf 136905372803241) (lf 9664413712))) (node (node (node (lf 13355835527) (lf 11677810734) (lf 13355835527) (lf 13355835527)) (lf 7181000715) (lf 123709085524113) (lf 3129472)) (node (node (lf 7674638256168252850316) (lf 933978) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3691405331) (lf 66526963769429) (lf 3178813)) (node (lf 7969822190145161576584) (lf 1116994424494424216) (lf 123709555343520) (lf 3309929)) (node (lf 319523) (lf 1035937878814244998) (lf 13429720636300764741676) (lf 13087473688))) (node (node (node (lf 2885804043) (lf 136351656640566) (lf 2885804043) (lf 2885804043)) (lf 15906218155) (lf 102158438002440724053245970) (lf 3514795)) (node (node (lf 12013756563) (lf 1876082) (lf 12013756563) (lf 12013756563)) (lf 12416622771) (lf 123709622493337) (lf 3342663)) (node (lf 10403070090) (lf 12684992669) (lf 1941733) (lf 3539313)) (node (lf 1876141) (lf 15638012041) (lf 132507057856689) (lf 10469531676))) (node (node (node (lf 95118293082253) (lf 1597530) (lf 95118293082253) (lf 95118293082253)) (lf 96768768688270) (lf 16443449557) (lf 3195173)) (node (lf 3691175955) (lf 1396146674501730326) (lf 1558295504352788506) (lf 3490135)) (node (lf 157232310468630) (lf 1597507) (lf 66528037642343) (lf 3383707)) (node (lf 100616656707719) (lf 7315529805) (lf 66528305913909) (lf 524323)))) (node (node (node (node (lf 1597587) (lf 16643981347) (lf 1597587) (lf 1597587)) (lf 12416589993) (lf 5436416017) (lf 136905574121656)) (node (node (lf 95667109314694) (lf 15369683030) (lf 95667109314694) (lf 95667109314694)) (lf 132503030833297) (lf 118761685827734) (lf 3408183)) (node (lf 48932092846089) (lf 66524816023593) (lf 53332287299617) (lf 3162467)) (node (lf 35736342700049) (lf 5839069255) (lf 9150666052578913616040) (lf 126453501706256))) (node (node (node (lf 84122371432583) (lf 12214337590) (lf 84122371432583) (lf 84122371432583)) (lf 94569476931722) (lf 1008921229187940496) (lf 8657969249)) (node (node (lf 1812111379) (lf 126458870415456) (lf 1812111379) (lf 1812111379)) (lf 100617462112403) (lf 66526963769369) (lf 3440961)) (node (lf 237595) (lf 3422904347) (lf 106993846205060452603936802) (lf 3457387)) (node (lf 1368227) (lf 7047028807) (lf 132507057627309) (lf 10201374744))) (node (node (node (lf 5033517067) (lf 737344) (lf 5033517067) (lf 5033517067)) (lf 8707709976289488486540) (lf 1744981) (lf 3211543)) (node (node (lf 86321931657363) (lf 131956831289446) (lf 86321931657363) (lf 86321931657363)) (lf 12685090997) (lf 136904298930329) (lf 3408207)) (node (lf 121506572181645) (lf 70922862567481) (lf 57731273252903) (lf 3228021)) (node (lf 30239724216359) (lf 7181393995) (lf 132506990543024) (lf 123155772080156))) (node (node (node (lf 1171471) (lf 1876035) (lf 1171471) (lf 1171471)) (lf 35737416622125) (lf 16443416725) (lf 3326245)) (node (lf 5838659591) (lf 101167352135846) (lf 53332555816989) (lf 3359067)) (node (lf 1318945) (lf 811075) (lf 66527500754985) (lf 3506559)) (node (lf 127005338427527) (lf 14027432077) (lf 16712114357) (lf 1597603)))) (node (node (node (node (lf 2617368583) (lf 11677491246) (lf 2617368583) (lf 2617368583)) (lf 15637881001) (lf 62128917192781) (lf 1121530463204868280)) (node (node (lf 114908697043081) (lf 14362230870) (lf 114908697043081) (lf 114908697043081)) (lf 1080961229026328720) (lf 66526426882133) (lf 3522871)) (node (lf 119307280507029) (lf 136901614297269) (lf 12987084341976047943712) (lf 3359079)) (node (lf 88521223381137) (lf 5839052807) (lf 58830516477995) (lf 136349106503696))) (node (node (node (lf 92919001391241) (lf 12214550582) (lf 92919001391241) (lf 92919001391241)) (lf 3020251149) (lf 63227757764691) (lf 3187075)) (node (node (lf 5570224147) (lf 136354475212896) (lf 5570224147) (lf 5570224147)) (lf 4094074931) (lf 119311441764505) (lf 3547567)) (node (lf 6107127827) (lf 172626681348122) (lf 125359560868002) (lf 3244397)) (node (lf 10773348927599370633250) (lf 14564270279) (lf 62129722695761) (lf 131951596797976))) (node (node (node (lf 10403045515) (lf 15435874368) (lf 10403045515) (lf 10403045515)) (lf 26941189316623) (lf 6241853525) (lf 3522845)) (node (node (lf 954862087250813074) (lf 933994) (lf 954862087250813074) (lf 954862087250813074)) (lf 9002857885867424759956) (lf 9150562459341049888920) (lf 3539279)) (node (lf 8117414157133615939732) (lf 35737953509409) (lf 1612345298024710182) (lf 3252619)) (node (lf 56628540203047) (lf 99740291233316286277107722) (lf 64329148424243) (lf 10469851164))) (node (node (node (lf 139279) (lf 15436636262) (lf 139279) (lf 139279)) (lf 62125695688721) (lf 48934106587159) (lf 3244331)) (node (lf 100615582834835) (lf 100617260679318) (lf 12839352759550854397980) (lf 3490139)) (node (lf 6509830173) (lf 1859779) (lf 108807751456828358694338600) (lf 9663963152)) (node (lf 8486322021408760414342) (lf 5436432455) (lf 66528306077785) (lf 1335386))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2072474c5470b5d 0x1e1a13fc27f0512 0x9fe13f878304fa 0x22fc475c419080d) (w 0xddc2ac48ed91ca 0x6d42ad48ef86e2 0xf141c948f1835e 0x23d613f85ca91e7)) (q (w 0x198238fc76f0e3d 0x23de35a86618ede 0x22fa47cc7650d0d 0x1eea47dc8b70ade) (w 0x1dbc35a48fd896e 0x22ec25b87be91ff 0x5140b7490191ca 0x2416458818b1207))) (q (q (w 0x22da35ec6510d79 0x1aea47ec8db11fa 0x241e334836d0c9e 0x1adc484c7650ec5) (w 0x242e1b686070d6f 0x1a0a486c4c90725 0x1d9438746838ede 0x1c3e304851f0ec6)) (q (w 0x18123b1c18b0a3d 0x514454490f8ade 0x244e330870c9223 0x1db4317491582e6) (w 0x1dbc3b646538ca6 0x2466317870d122f 0x1dbc351491b8a3e 0x1c9632687248d47)))) (q (q (q (w 0x245c3b0491d8abe 0xbe248fc62f122f 0x8542cb49218602 0x24963b787469247) (w 0x249e31785cb0eda 0x1cfa335c6510cd5 0xe042d786c50ebe 0x195638986548b5f)) (q (w 0xdb2494c1df04c1 0x13dc3f0492b84fa 0x1ddc317492d915a 0x24c6334864f125f) (w 0x24ce31786510ef1 0x24d6344874b0ccd 0x1f5249bc3470fc1 0xbe249cc369068e))) (q (q (w 0x75417f493b81c6 0x41424b493d8abe 0x25060a28170927f 0x15bc47a49438316) (w 0x2516116826291eb 0x251e0c581870f21 0x147c4a4c6030b95 0x1ad4386874706da)) (q (w 0x19b43b386909297 0xbaa15ac1bf056a 0x15842ca46918616 0xfd42ea494d8782) (w 0xf1424b494f8bb2 0xef41d74951877a 0x255649a817092a7 0x1b124abc6a30d69))))) (q (q (q (q (w 0x25661c087050ebe 0x160c4adc1f50ac9 0x218c40e883710be 0x132c30e495d90ce) (w 0x258626b861c92bf 0x624b1c58d0c29 0x49a4b2c86b0ff6 0x1c4c38849678642)) (q (w 0x25ae3a586da92d3 0x1ed24b6c42d0a5d 0x1b724b7c7ab0c76 0x25c634586dd8e26) (w 0x1a624b9c2650816 0x244c28e464b8c96 0x1bde3b786f692eb 0x193c35549778e1a))) (q (q (w 0x25ee3b586a492f3 0x215a4bcc9790dfd 0x624bec8a30c76 0x623ffc86f0ffe) (w 0x623f8c8530fe2 0x1b2a401c80310e6 0x25fe33b83810c92 0x1a7a3b9c7730c5d)) (q (w 0x140c1c949339266 0x24324c1c5071303 0x1934344490d897e 0x534007814a930b) (w 0x5363b786948297 0x1baa34ac64f0d39 0x261e33286eb8eca 0xbc24c4c64b0cc9)))) (q (q (q (w 0x624c5c6690d2a 0x1dd23f6c83b0fda 0x1a2631786890e96 0x1944346498d84ca) (w 0x263e37586d88d1b 0x215441e830b1141 0x264e0fa82fe9323 0x18624cac64f0cd1)) (q (w 0xc2c45f49978996 0x1a2a4ccc84110b2 0x193e33482650c9e 0x1a2e44b87fb03a5) (w 0x19da3fdc6c10701 0xbfa324c1bf0c92 0x126233bc1b70376 0x1a5a4cdc37906fa))) (q (q (w 0x1dbc36a499d92f6 0x267e3b586f88edf 0x109c29449a18dd2 0x17d42c689830726) (w 0x22824d1c6190c3a 0x18e443349a58c6a 0x109c29649a78c62 0x217443183931306)) (q (w 0x25ac33349a990a6 0x22624d6c40b1357 0x22fa4d7c89d0b06 0x175a4d8c6310c6e) (w 0x18cc43349b38b66 0x18d445f49b590b2 0x1bb24dac9b50c76 0x26e62ae89b78e4a)))))) (q (q (q (q (q (w 0x260a34cc8f90d31 0x26b40b948f98b0a 0x26f63b286d89377 0x22a24dfc1f504e5) (w 0x1db24e0c8d9088a 0x1db6317836b11fe 0x1f8a47fc3470fb9 0x111443249c3868e)) (q (w 0xdfc2b549c590ae 0x15bc2ae49c786f2 0x241e48381729393 0x1fa63f488210031) (w 0x19de4cd86770031 0x3824e5c5351171 0x4e445149cd85a6 0x254c2ec49cf8fae))) (q (q (w 0x2746228849492a7 0x6dc0fe49d3897e 0x17541e3859483fb 0x4dc3ee49d58bae) (w 0x1dde389877693af 0x24c40b946698cd2 0x22ec31988e493b3 0x154430b49b19362)) (q (w 0xe4426d49db8a9a 0xf2c2ec49dd871a 0x19343a449df878a 0x208c252883493c3) (w 0x279613d836c93c7 0xcb24f3c7650ea5 0xa6a4f4c1c7039a 0xdf424949eb842e)))) (q (q (q (w 0x77c45449ed86f2 0x1dac34b49ef907e 0x27ce10f83d093e3 0xcea4fac6b506d1) (w 0x27e61b489f792ae 0x19b44fdc7670c79 0x18224fec1bf000a 0x1dac3a849ff8bd6)) (q (w 0x280613a85d68ea3 0x2182501c22d04cd 0x12502c8e10616 0x8da31ec63f0c7a) (w 0xc2c3e1463f8496 0x8b441a4a078612 0x206c185881c9413 0x194632886ac9417))) (q (q (w 0x14f2356c1df0abd 0xdb229ec1bd0a96 0x17a42f14a0d8616 0x1b5649286d4941f) (w 0x19363a4864d0d71 0x223a3a4c99d05d5 0x179a492c8530616 0x11bc2fd499d8562)) (q (w 0x284e3a587369423 0x2856126825104dd 0x169250bc2b10675 0x1dac3994a19845a) (w 0x1cd250dc6970e67 0x17842d087530eca 0x287632883388ea7 0x176250fc5850ba5))))) (q (q (q (q (w 0x1d9c3704a2184ea 0x288e2b685588dc3 0x2896418827b0f35 0x2892513c25904fa) (w 0xa9417c4a2584fe 0xc3e18788669453 0x14aa3b2c7650e45 0xd424c4a2b834e)) (q (w 0x7341514a2d8062 0x175c10d8594945f 0x11bc1c94a318ba6 0x12ec26083929467) (w 0x28de1288350946b 0xe4a51cc69904c1 0x27c437c4a3b89a6 0x28062d48a0093e3))) (q (q (w 0xcba51ec2a505fd 0x12b43044a3f838e 0xa840e3829e9483 0x217c29a8860853f) (w 0x290e10b832a8543 0x164a522c5e90c29 0x291e30a8619043e 0x1692524c5e90c0d)) (q (w 0x84c0fe4a4b9426 0x62526c2ff05f2 0x1b023d2c7af0f4a 0x1b061c0800513f6) (w 0xa9e15382af13f9 0x27ee24a84670a55 0xe4a0e0c1c10031 0xfcc2954a4f885a)))) (q (q (q (w 0x25fc0df4a518a5e 0x14b41e2852a92ff 0x224409d87d294a7 0x72c021839294ab) (w 0x295e1df83ac8087 0x24fa3a6c7130e99 0x87c30c493f921a 0x3ac0b74a598c2a)) (q (w 0x297615b82f894b7 0x182252fc76b0cc5 0x146a48bc62f122e 0x267c3b84a619232) (w 0x299631784e914c7 0xac427589f105d9 0xf6436049f1888a 0xef42b44a6787aa))) (q (q (w 0x130c24a4a69878e 0xbb44c4817294d7 0x14ac0d1843894db 0x29be1c7838b0a52) (w 0x29c62d383370bcd 0xa601483c3008d 0x1be2539c5830bb1 0x13b448186f994be)) (q (w 0x10f43604a5f828a 0x1dd43174a75888e 0xe4a53cc74b14ef 0x176253dc4d5099e) (w 0xdb430582750ada 0x133451d4a7d8632 0x293e2138a4e9477 0xf5c53fc13909d9))))))) (q (q (q (q (q (q (w 0x1cdc3a586fc9503 0xf5c2d384e90e6f 0x6411981d29507 0xe4a119c1f703da) (w 0x2a164ef85d50b6e 0x244e0b889130a3d 0x146a543c13702dd 0x5c24bbc4eb12ee)) (q (w 0x19a6047862f0cd2 0x2a263d383190c15 0x1722388c74d0e21 0x106428e474d8832) (w 0x2a3649982ec9517 0xbb434ac6950ddd 0x29e653c86da951f 0x24c40b74a91881a))) (q (q (w 0x5bc4c482ec9527 0x2a5603f89d89313 0x2a5e243898702e5 0x159254cc4190b89) (w 0x147a54dc1f10b0e 0x1dc43174a9d882a 0x1bba54fc76b0ee3 0x12243bbc62f0eee)) (q (w 0x1b2e36583809543 0x1e9a551c0f91541 0x173430a4aa5820e 0x1bbe38986ee954f) (w 0x101a554c1a50a5d 0x19443bc4aab881e 0x1242556c62f067e 0x1afc34f4aaf875e)))) (q (q (q (w 0x2ac653e881c8d3f 0x2ace24880330929 0x186255ac19b14c1 0x2acc5574ab7864a) (w 0xd401982fc955f 0x2aee191861c9573 0x243a55ec4c30a51 0xc40fe4abf923e)) (q (w 0x1462560c2f705f2 0x57c3e44ac38936 0x2b1e1ce8484958b 0x14a2564c0f902dd) (w 0x14a2565c3f907ea 0x247c3054acd954e 0xc640d287a6923f 0x1d842e3860b04fe))) (q (q (w 0x1562567c81d0e8e 0x33417c4ad18ade 0x1594109861c95a7 0x7c42b24ad58b16) (w 0xe0256cc58b15af 0xd41d646c58d8a 0x15aa56dc5630aca 0x1a92491c5631246)) (q (w 0x2a7e19e86a5953e 0x146256ec5830c29 0x51419f4adf9232 0x2b8e0ce878295c3) (w 0x14ba572c0370155 0x8542c94ae782ee 0x2bae0d1878295d3 0x13b2576c07f0f05))))) (q (q (q (q (w 0x2bac2984aef828a 0x1382575c40f083a 0x13862488499020e 0x16ba364c6c90701) (w 0x81c2c04af1848e 0x1472579c5590abe 0x199c0b849199232 0x102c57ac6db0e96)) (q (w 0x1c4c37f4af780fe 0x2be607c82ec8dff 0x2a9257dc6a50675 0x282e40e8a0b0632) (w 0x13aa391c9bd0e45 0x4ec4dec62f14c6 0x2a961ce840694c7 0x174a57ec39d11d5))) (q (q (w 0x1fc0b84aff8b06 0x1b6c1ca840a9603 0x1dd4071874b092e 0xdb236dc62f13b2) (w 0x1fc36d474b8612 0x14f61bf853c8db7 0xae23bac0c51399 0x6dc0fd42b98376)) (q (w 0x17ee2a885fa83f7 0xeb229fc1bd0a7d 0xdf422a43ad86f2 0x8d60dc823488ab) (w 0x114a11bc1b9046d 0x6dc0ff445386fa 0x25362a6894c83ff 0x16ea1d7c379075d)))) (q (q (q (w 0xdec1f045bb8a9e 0xdee1bd83e287c3 0x165a1f1c54d0b25 0x15342ca45938a9a) (w 0x165e2a88a108b2b 0x295a31fc1b90c7d 0x6c411849cd86f2 0x243e318890e8463)) (q (w 0x17c22bec5450af9 0x18ec3b145f18a92 0xe961b883a48ec7 0x15fa1efc37307bd) (w 0x15142c0457f8a8a 0x17ce2a485f28b03 0x16c20f2c1af03c9 0xdd422645b18a8e))) (q (q (w 0x113e1ba844e889b 0x79a0f4c1af03d1 0x6d429c41e7835e 0x14de0da85368a73) (w 0x274a29dc1b50a75 0x6cc15a49d38202 0x28462828a6e856b 0x299a119c1b90465)) (q (w 0xdd453a4a5786e6 0x268e4ed89a294cf 0x252a4a9c37912a5 0x1914002494b8c6a) (w 0x191e32380048c8b 0x12320c6410009 0x19b40df40058c86 0x19b633781be8c87)))))) (q (q (q (q (q (w 0x6fa337c671037d 0x19d40df46718ce6 0xb3634982cc837f 0xe02339c6c30701) (w 0x1de431743818d8e 0xb363b582cc8c5f 0x197232dc7130cb5 0x1afc32f465d8e26)) (q (w 0x19d63b387168cbf 0x190233cc7670cf1 0x1da433646418ed2 0x19ce3b486728cdb) (w 0x1d5a349c75f0e59 0x1d7c33746bf8ebe 0x1b0e3af86c48cdf 0x12362c7450e31))) (q (q (w 0x1d1433840058e8a 0xe063a283808ce3 0x1b92363c70b0da1 0x1c2c37a46d18e16) (w 0x1bd638587068dcb 0x1b22322c70b0c89 0x1acc32346c98e16 0x6de0db80188c8f)) (q (w 0x620e2c1c50031 0x6e400c41bd837a 0x6ee0dd80188373 0x620e1c1c30031) (w 0x205400c46b39012 0x1c2e40880188e0f 0x62389c7c70031 0x203400c47179032)))) (q (q (q (w 0x663c080188e33 0x74a005c00b03a5 0x540e940118022 0x74e3fb81d2802b) (w 0x14da29cc3770a71 0xddc29d453786ee 0x14e62a185388a77 0x14ea29bc5430a6d)) (q (w 0x152c29f453b8a86 0x1cb610a894c8a7f 0x74a0dec37f0379 0x21fc35941d390f6) (w 0x1c1e44587068d67 0x1c4a385c8870e15 0x223c38b47138fa2 0x1c6644187188e2f))) (q (q (w 0x23d200cc78b0031 0x26dc2ac47458c62 0x12a424f86c88eaf 0x103c21487448ebf) (w 0x126c2628a888e8b 0x122c0b6840c8ecf 0x267c375896b09de 0x1da63b8877314ee)) (q (w 0xcea3b5c3d71549 0x2c0dd477992f6 0xf5c27747818022 0xda23fbc1450f8f) (w 0x267c3b84809868e 0x20461eb8a64901b 0xdb240ac3d714bd 0x15dc4bf48198632))))) (q (q (q (q (w 0x33452645758aea 0x4e43e4487b8012 0x253632986b491eb 0x2b223bcc7790cc5) (w 0x16cc51849b78272 0x299657a840c949b 0x29be49786ff1501 0x5cc07b80f10c8d)) (q (w 0xe7c1cb86c094eb 0x10cc57684089513 0x7e417e4aa5881e 0x2c0e323871c83f3) (w 0x14b253cca790811 0x14242148b058346 0x2c261068648960f 0x582585c94d06d9))) (q (q (w 0x82415a4b0d8266 0xdb435b860a961f 0x175c2e982750ada 0x2c4e11482b49623) (w 0x4400a800b0fd1 0x2bd657a84088fd3 0x2c5e0a28b1580fe 0x2c6603f841d15e9)) (q (w 0x168258dc13914b5 0x28943b64b1d8e66 0x2c860bd8af6963f 0x101a591c44b14ad) (w 0x11145314b25872a 0x2c9e37f872694c7 0xf5c1ce855909d2 0x2cae4a683689653)))) (q (q (q (w 0x29ba596c6f909d5 0x25ac2064a6f89e2 0x20844158980965f 0x295c25484849303) (w 0x5c407880f7080a 0x24bc37789951526 0x2cc63b8899f09de 0x2622599c7c90272)) (q (w 0x2c942484b358562 0x125a59bc43b09c6 0xb40db4b3981c6 0x2cf6152893a9677) (w 0x3ac49786ef090d 0x133c59fc7a70936 0x2d0625d8823088a 0x2d0e1cf839714ad))) (q (q (w 0x1cba5a2c5e90bc1 0x60454b472f8d92 0x295a54bc4ad01d6 0x6845994b4781e2) (w 0x2cce0bb87e71052 0x2d26336872b0af9 0x1bb2581cb030a6d 0x14d424285a11426)) (q (w 0x2d2e22283d7073a 0x2c0254bc07f152d 0x1b745524b4d9262 0xd1c5954aa5925e) (w 0x1e0a5a8c177169f 0x2d443e481a3152e 0x207459987a70632 0x2bb44dd4b51888a)))))))) (q (q (q (q (q (q (q (w 0x2a4c09c87c90346 0x12541ca80e302ee 0x14ac5a888230922 0x13ba4ddc529081e) (w 0x2a9437f8a1111ea 0x14a441783d7125e 0x260441a89bb0876 0x2084415839308ae)) (q (w 0xe4c5a088251066 0x209441988211056 0x2a96099815e9377 0x28443e48b4f1039) (w 0xc044c0852b02ee 0xe4c26685f50c32 0x2bb64dd88211056 0xd0432989f51039))) (q (q (w 0xc045768aa70c5a 0x5dc29485f50c32 0x20ac1c984cd0a56 0x26064dd89811042) (w 0x19361b6864d0b95 0x26024ddc39d0ab1 0x34c43d49f594a2 0x9fc40c87a690f7)) (q (w 0x20660bb81a1103a 0x6843c18a970f4d 0x13e42754a978346 0x4e43b88b31133e) (w 0x2a5e2228a970f92 0x1f2440e8347163d 0x20c431786bd1032 0x141c2948429084e)))) (q (q (q (w 0x20d44c089f502ee 0x27d64f386fa9033 0x5940b080c301bd 0x2bb62b685d281bf) (w 0xe5449187451059 0x194c36e8747080e 0x109c1eb8831125e 0x14b4417853f081e)) (q (w 0x141c41a882b1042 0xdaa3a2c8251302 0x174c13a842b15c6 0x9042d84ae38baa) (w 0x2cc62d38b1f8b42 0x191a3f4c82b0fd1 0x13bc0298b418176 0x13d436583d70b4a))) (q (q (w 0x121c2748397073e 0x1bac4cf8733090a 0x115c1eb87730ee2 0x16a42d98393105e) (w 0x207c414882b1042 0x841d24b4f8fce 0x106420488eb074b 0x2d4e0ea856496a3)) (q (w 0x15f25aac41915bd 0x2d5e48b8605041e 0x1dcc48485350bba 0x1b0c395873f1662) (w 0xf5c40884410ce6 0x1682598c7710e66 0x16a441783d70a6a 0x8432386ce96b3))))) (q (q (q (q (w 0x10245a8844b009a 0x106427484ed11d6 0x143428783928d9f 0x10240b4851c96b7) (w 0x267c36e896909da 0x2d761eb8771125e 0x2d4447585550b89 0x1ccc36e87470b42)) (q (w 0x15563b8892f0ca6 0x2d3a5afc6490e85 0x29c42774b4f888a 0x110422586c096c3) (w 0x169c2d5822f16c2 0x15bc29a83990b8a 0xe540108923105a 0x20c420c88eb0812))) (q (q (w 0x1f9c40f88291056 0x2bba5b1c3d7106a 0x2d963b8899f07ae 0x102420386cd0749) (w 0xe9625985130ce6 0x103c2b282110bb1 0xe543f484070b0e 0x11e623c849101ba)) (q (w 0x10ec2358aa509dd 0x208c4f18b4e954b 0x13dc3e48aa508f2 0x2d641c9882d16ca) (w 0x18a431385b30b6a 0x2d8c1eb882b0c42 0x24bc36e8a7713c2 0x279c3b8899f0e66)))) (q (q (q (w 0x20bc410853f0ee6 0x14d45b044799066 0xf5c28983a5166e 0x2a9623d84f309ea) (w 0x174c2b68a0b0c15 0x12441ca8407081e 0x5142774a0b892a 0x2a94505843b166f)) (q (w 0x279c1eb881f1052 0x1ccc4cf87731212 0x2d9449786dd0ee2 0x2cda505c8251066) (w 0x2d964118b4f888a 0x27845b184791415 0x1ccc49786dd14ee 0x2d94410853f13ce))) (q (q (w 0x20d43b98771133e 0x2094419882f07ae 0x4cc09d8ac488f3 0x245c18c881c9417) (w 0x1e9c50584ef0bba 0x16841c9890d08e2 0x16a431486270b66 0x267c417882b1042)) (q (w 0x126c41987710e66 0x10542088b308bbb 0x66c1b445198a32 0xd0440e83191417) (w 0x11bc25f862d0f4e 0x15b41fb85d2958b 0x165c16e860502ca 0xb7624d862d0bd2)))))) (q (q (q (q (q (w 0x147c2c3840f1461 0x20743f4818b15c6 0xb741a0834f069a 0x13dc3e48ac50726) (w 0x126c2ee851909e2 0x2d8c2de8b6508f2 0x1ccc36e896913c2 0x1af44f38909133e)) (q (w 0x1dcc3b8892f14ee 0x20bc29f83d70c5e 0x20a441588211066 0x209441a8827103e) (w 0x252a23cc51105bb 0x1e9c0cf881d04fe 0x147c27b84b70f92 0x12422eec1770a3a))) (q (q (w 0x20ba562c3950876 0x2d82571c41916ba 0x169c02786470896 0x10241d283a10a6a) (w 0x129441783d711d6 0x279c37f86dd0fce 0x1b2c3b887330ee6 0xec440f882909ea)) (q (w 0x24bc4b485dd08f2 0x13cc41a84190ca6 0x80c0df43a595c6 0x243c2ad85cb0bda) (w 0x2d442d6856f0a6a 0x24243b284190aaa 0x155653b89e10ee6 0x121c277804d1681)))) (q (q (q (w 0x10240108555088a 0xe9441783d711d6 0x19cc36486cb0d9a 0xec457184f509e6) (w 0x1bfc4b485dd08f2 0x24bc32986dd0dde 0x1f9c40f88290832 0x33422a43a5906a)) (q (w 0x207223cc4970922 0x16142b145558316 0x191a366c3a70bbb 0x50c2068ae38116) (w 0x1f9c40f8491072a 0x1bfc1eb84ed0dba 0x2044225843b125e 0x20bc5ae84110d96))) (q (q (w 0x126c4f184b3095e 0x2cc641a881f1052 0x25a45988519105d 0x20d440f8829125e) (w 0x66c40e4519874a 0x1ccc552882e9663 0x1dc436e86ff13ce 0x207c414892f0ee6)) (q (w 0x278c24d8519106a 0x67c55887a693c7 0x147c207841b0f06 0x1b34552c2dd02ee) (w 0x20845ac853f105a 0x20d449789690a22 0x174c1e084788d9b 0x67c16e838b0992))))) (q (q (q (q (w 0x147c207841b0f06 0x2ac216ec5110aaa 0x1e9c598851f081e 0x24bc4b486cd05ba) (w 0x14fc2b142dd906a 0xe544168aa50b0a 0x208c2228485073a 0x1af4484873305ba)) (q (w 0x1dcc3b886ef12d2 0x1444410892f0c5e 0x146427b87c9106a 0xb764f183a51062) (w 0x174a1d2c3a70ac5 0x175228cc3c1077a 0x1c6a2aac5d7078e 0x113e29c844f0da2))) (q (q (w 0x17c216ec2dd1065 0x1b36302860b058e 0x101a4f1c107092d 0x191a552c3ed07d2) (w 0x102c2038051003a 0xb7616e88249563 0x1b225a0c3950ac5 0x2d660df8b51882a)) (q (w 0x2d76361870509fd 0x12625b1c71b0a6d 0x1441ef4b65820a 0x2bc25b3c40b080e) (w 0x15bc2e285cb07e2 0x2da61ca849695e3 0x2dae1f883e90b41 0x1cc2349c6930e7d)))) (q (q (q (w 0x1dd40964b6d8c92 0x15ac1e085648eeb 0x2bb6576855896df 0x5ba5b8c3ab092d) (w 0x293c296497592ea 0x2dd62d485da96e7 0x6fa5bbc0f714ad 0x12ec2954b798506)) (q (w 0xef423c4b7b96e6 0xe9c23c4b7d8716 0x15b45ba4b7f8716 0x2e065be852e96eb) (w 0x1d125c1c43b0bc9 0x13045c0474594a6 0x1f244128a631046 0x1d1427889830a16))) (q (q (w 0xb74413882b1042 0x17b45bc47459066 0x27fc48b836d0d92 0x2b3c18c857b0af2) (w 0x1f9c40f8829103a 0x1dcc484865302ee 0x2c022bcc62f0d7a 0x13e43c18139165a)) (q (w 0x68459981a50f92 0x20d441184df088a 0x209c4c0838f02ee 0x1d9c40e44df85ba) (w 0x174c2b687731212 0x209c29388350b66 0x17041b644f985ba 0x20742bc83190ece))))))) (q (q (q (q (q (q (w 0x13143d3849b02ee 0x18bc35e87731212 0x206426f84f91062 0x209c4c083e5104a) (w 0x1d1441a883305ba 0x208c54b882489bf 0xb7441387e71052 0x1d140bb88351066)) (q (w 0x1d140bb86da89f3 0x14a42178783081e 0x209c26f84f90982 0x29bc3e444df85ba) (w 0x209c26f88250a16 0xda216ec82f05ba 0x19fc11844df8602 0xacc2f244f98cde))) (q (q (w 0x15ee397857e8af3 0x15942b1803503f5 0xbf416782b88cff 0x126c30c46db85fe) (w 0xc041b647458602 0x1124078848a8ecf 0x298e2c683929033 0x29be26384bd0725)) (q (w 0x2dc21d2c5890749 0xefc56d4a978216 0x1af43b34acf8ac6 0x136426883928ecf) (w 0x11b41f988f289a3 0x2cce5a2861491e7 0xbf22bdc20d0af5 0x41c30e84970ac2)))) (q (q (q (w 0x84c17981fa968b 0x7ee24b85670062 0x2de62fb831f0c2d 0x1b4a5c0c45b0d95) (w 0x2d9c042808b0c8e 0x1b4e1ce88190816 0x2d9e3b989e70bc1 0x23aa5c2c56d0ac5)) (q (w 0x10ec2738491072a 0x2e1e56a87e889cf 0x4ba5c4c58b1575 0xe3c4c04b8b807e) (w 0x51457b4b8d8716 0x1340a38646971f 0x11141cb84ef0d96 0xd3c3f44b918042))) (q (q (w 0x17d423c4b93869a 0x2e444118b930c5a 0x13c427984f70f92 0x20cc3f3881f1052) (w 0xed43674b91872a 0x2e444088b55088a 0x171420485a90b56 0x162c418841911d6)) (q (w 0x1f9c40f85530b06 0x15b441383d705ba 0x1bfc36e86530e8e 0x20cc412882f125e) (w 0x8bc22586468d9f 0x13d427986cb16c2 0x169c3f3881f1052 0xe841cc8aef0fcf))))) (q (q (q (q (w 0x1b3c41685350ab2 0x1bfc3b289e70e66 0x20cc49787730ee2 0x209c412882f07ae) (w 0x139c27446cf8ada 0x16d45c344e789da 0x17141db857a96c3 0x20c420c88eb0b92)) (q (w 0x207c41485a916c2 0x2c922bdc5530bfa 0x174c2b18b25881e 0x2e441098566970f) (w 0x10644758409072a 0x17dc2bd8b871062 0x13cc27a86150c3a 0x1e9c505881c8acf))) (q (q (w 0xcc4158881b064a 0x18742f483010bc6 0x20b429a85a70c2a 0x1bfc4f387330ace) (w 0x1dc435a87470dba 0x20cc329892f0ee6 0x20bc1eb88210a7e 0x1b3c16e8827104a)) (q (w 0x206e5c388308acf 0xe4c1f2857b09ce 0x1114220882316fe 0x20443a386dd0dfe) (w 0x20cc4158653125e 0x20bc1eb88210a7e 0x17d42b38827104a 0xb7436786150bee)))) (q (q (q (w 0x17a419b85e289cf 0x1ccc27685a70c2a 0x1dcc3b886ff13ce 0x139c4168535125e) (w 0x20cc16e86cf0ace 0x139e412882f07ae 0xe541ce84791045 0x15ee57588f48acf)) (q (w 0x172c294842904fd 0x20cc22284ef0af6 0x2604412882f07ae 0x139c410882b1306) (w 0x2af459284788d9f 0x1b7437f86cf1046 0xb74329892f0e8e 0x2e34412882f07ae))) (q (q (w 0x139c410882b1306 0x15b42c185891062 0x2d845c346cf85ba 0x101a47ac6150bee) (w 0x13bc278857b1682 0x20c437f84451022 0x20cc49786dd11ea 0x20941eb84e70d9e)) (q (w 0xb74410853f105e 0xe545558abc8af7 0x208c5bf81fb1306 0x20ac49786dd0af6) (w 0x20bc1eb88210a7e 0x139c367861d104a 0x1a4c2d841fb85ba 0xfbc2df824115e6)))))) (q (q (q (q (q (w 0x15642d085a70776 0x1b743b28733080e 0x159c49787730ee2 0x2e340fd882d0a6a) (w 0x20a441783d709ce 0x20cc41282dd0bfa 0x139e2208b2283f7 0x16a43e48b930c59)) (q (w 0x2d542e284f109ee 0x194c41887470832 0x15b430685830b16 0xb740fd849b104a) (w 0x23ac2dc881a8acf 0x158c56c83950fd2 0x20ac4108a6f16f2 0x1b742b381fb05ba))) (q (q (w 0x2b3c0fd457b925e 0x16fe410853f0ace 0x101c418840f0bb1 0x19fc1ca821111d6) (w 0x16fc2bd85630aca 0x208429f892f0dba 0xf5c41745678ace 0x159e41388250ace)) (q (w 0x2b1a2bdcb310a35 0x15ec41345bf888a 0x132c3d386530e1a 0x24bc37785bf1046) (w 0x209424d8567105a 0x15ee16e81fb1066 0xf5c1d083990fcd 0x7c3f346938a6a)))) (q (q (q (w 0x101c206855f082a 0xf5c29a857b0d26 0x1d944f38733105e 0x1dcc3b886dd0dfe) (w 0x209c2b3882d125e 0x2cfa2b3c833104a 0x130c411844509ae 0x20cc0fd82dd0ace)) (q (w 0x1ddc2df41fb904a 0x159e14b85da85bb 0x7e22bdc0e902dd 0x80c4bf41f98206) (w 0xa2c336868e8d27 0xe2c2fa8a468517 0x179c16185f28d1f 0x17d41c946cf8bc2))) (q (q (w 0x67c037815a8eef 0x1f2602689fc8f4f 0x19223f3c5e90c3d 0x156a3f4c283050e) (w 0x5ca0edc57703b6 0xe3c26d481b81f2 0x3e448148298712 0x136e1e584da91eb)) (q (w 0x26062e287110a3d 0x1872523c46508a9 0xdb2555c58b0652 0x1ad428f860b0b86) (w 0x1dcc32989691212 0x1c442e54aeb925e 0x2bce22284868e23 0xbda591c4450909))))) (q (q (q (q (w 0x17dc30c4b25854a 0x2cfe2fb861e9663 0x20725a0c4730725 0x27c2413c8270c76) (w 0x260a4f8c0ed0276 0x2d56297852d09a6 0x2d862df898f0ed5 0x7ec41886391039)) (q (w 0x16fc29a87569063 0x160c416882f073a 0x208c41985d30ada 0x126c51d84c30b66) (w 0x18523abc82b1042 0x16342e9882d8c56 0x20843ab85291306 0x1d5e41388251056))) (q (q (w 0x2e1e41a86351039 0x1d5e41881fb0eae 0x109c0fd8a3b170d 0x2c5a5c3c82b1042) (w 0x1e0c207882f07ae 0x140c29581770866 0x1e0e4158821149e 0x1e0a410c6dd0e71)) (q (w 0x20944188757170e 0x174a0fdc1fb104e 0x158a3abc39307f2 0x19143ad47838b06) (w 0x209e30685d2904b 0x172a388c7110a3d 0x86c2c9482b8832 0x4ec275482f8796)))) (q (q (q (w 0x2e1e4cc86069063 0x2e3601880cd036d 0x213a5c8c4c5092d 0x8941374b938632) (w 0x2e5e1eb84ec972b 0x191a5ccc4b714c1 0x190a5cdc13d0282 0xe4a5cec27704f2)) (q (w 0xda25cfc5090a0a 0x6fa5d0c3430622 0x1fb25d1c27704f2 0x1fb642280150022) (w 0x1fb25d2c3170c91 0xa5413747ed8016 0x2ea6147826e974f 0x18fe138863f04e5))) (q (q (w 0x15925d5c29504e1 0xf5c2d34bad83da 0x13bc4d08484975f 0x1fb642287ec9343) (w 0x5925d8c63b125d 0x7fa061c1610186 0x7b41364bb3842a 0x2ede12885d6976b)) (q (w 0x9ca5dcc13902e1 0x1c945764bbb83aa 0x1cd43b2855a95db 0x12445c68496977b) (w 0x71c14789d4971b 0x2ef60ea8bbc977f 0xeba5e0c0cb0375 0x2f0e24c8495077e))))))))) (q (q (q (q (q (q (q (q (w 0xbf25e2c23d13f9 0x6dc1394bc783ea 0x66c3d94bc98372 0x2f3611682609797) (w 0xbe23a4c7490675 0x7f40e482130572 0x7644fe4bcf8db6 0xac42f241e183c2)) (q (w 0x2f4e3a885e497a3 0xbaa5eac68d04c1 0x9f43a54bd78562 0xf2c1e084968e97) (w 0x296416b832a97b3 0x126c5b44bdb8c32 0xb4017856a96d3 0x2f7e3a885e697bb))) (q (q (w 0x98419c81d51649 0x2f863468651164b 0x28f25f1c5830ac9 0x14d42f14be583aa) (w 0x2fa62c685d297cf 0x172a5f5c39d0815 0x1a241334bed883a 0x18dc20c898097df)) (q (w 0x2fc604789d89303 0x1e424c6c1df1319 0x3e42434bf3883a 0x1d2e31c874a97eb) (w 0x2fde42c81890f0d 0x2fda5fcc1370fc1 0x5dc0598947928e 0x29b607c8a6c97ef)))) (q (q (q (w 0x2a625fdc4190811 0x28743174a998c6e 0x440058706943b 0x6dc1364bfd919e) (w 0x74c008800b0372 0x9b402f8b3a97ff 0x545ff4b3b84de 0x4400a87f097ff)) (q (w 0x215a600c85d0016 0x2dbc1d64c0387ae 0x217c1ce8854980b 0x85c109826c980f) (w 0xf601e81289813 0x147a605c5b5177d 0xe3c21b4c0d8832 0x22c425b87b2981f))) (q (q (w 0x304e5ec85949823 0x101a60aca4f0bb1 0xf5c2044c1787ae 0xe5459786fc9833) (w 0x14d44234b2f89d2 0xf641ea8a669837 0x1254559810c983b 0x2f740fb8270983f)) (q (w 0x308626b852a83ef 0x308e214842f0725 0x3096015803104e1 0x185c30c83cb15d1) (w 0x303e1c58c0e95d3 0x30241388061046d 0x302610b8213038e 0x4a2613c56f0b8d))))) (q (q (q (q (w 0x263c2034c298082 0x160c2ea4c2b890a 0x29e61eb8a78985b 0x2ad2617c07704dd) (w 0x293c2944ab58c76 0x30ce207891a9863 0x185a61ac5f70c29 0x30de2fb862d05ae)) (q (w 0x30e63b8899f172d 0x156261dc4310725 0x241d74c3d8e46 0x164a61fc45508f2) (w 0x184c10f8c418796 0x311611685a29887 0x992623c58b0ac9 0x19c0a74c4992e2))) (q (q (w 0x2d6c1a7862c80cf 0x18ec1848b0a9897 0x247453b4c4d8336 0xf1c2c9491d8a6a) (w 0x129425687b4989f 0x1f0c25388be895b 0x12dc3d844ad895a 0x34c15c4c519126)) (q (w 0xe742ae4c5385aa 0xe2c1c7843898ab 0x12b462888a098af 0x314616a82f6895b) (w 0x125233bc67712c9 0xf045574c5981a2 0x129c45e4c5b8922 0x18413644a78f82)))) (q (q (q (w 0xbdc06582b898bb 0x103c2944c5f85fa 0x89403b826a98c3 0x140c2dd862c98c7) (w 0xebc24b4c65871e 0x31a61e4804498cf 0x25b262ecc5d04e1 0x9c2635c38914f6)) (q (w 0x15ea636c21b042a 0xf0c0224c6f82f2 0x31ce20c884a98e3 0x5d2415c7471055) (w 0x28d42974c75811e 0x31e6047817298ef 0x4c263dc08f02e1 0x31f62ca83cb079e))) (q (q (w 0x1e0229fc37f0a7d 0x73c6054781802a 0x2df61e28b7c9817 0x2a2a58dc1791635) (w 0x18ec5054a8b8c6e 0x24fe006893e9417 0x2ba2347c3910d1d 0x73c6254ae993b6)) (q (w 0x2afe3188abe9897 0x782542c1cf1509 0x15142ba41e1835e 0x2c4631a8b108aeb) (w 0x1e0253ec63514f9 0x73c5df478183a6 0x2bc63188af0977f 0x16ea63fc3470ed9)))))) (q (q (q (q (q (w 0x7cc36d4c81849e 0x321614a8c149907 0x156a643c24912fd 0x15845d94c898a6a) (w 0x9c0f24bb3806a 0x323620d877c9917 0x9b462e824f046d 0x32460158094991f)) (q (w 0x324e03b81d504e1 0x2f0a64ac71d0a75 0x240fe4c978876 0x175264ccc5f0572) (w 0x275264dc54d0a9e 0x1f3264ec1f503d6 0x19459d418f831e 0x15945b785929677))) (q (q (w 0x328620c840a993f 0x792651c4f70f1d 0x2db42bf4ca58cf6 0x2db62c186168aff) (w 0x592653cbc105ed 0x15bc4734ca981b2 0x545e44cab91b2 0x4400a87169793)) (q (w 0x15aa656c8d30016 0x2bcc4494c05980a 0x2362657c8bd1146 0x31746484cb1873a) (w 0x41c17c4c9184e2 0x32d622285e09967 0x2c00880150379 0x540db41bd8a96)))) (q (q (q (w 0x32e620e879c996f 0x191a65dc56f0c0d 0x1fa43654cbd81ce 0xf1c1e2861c997f) (w 0x330e3368ca49983 0x2ca2662c21b193d 0x42417c4b29888a 0x33260fa82f6998f)) (q (w 0xbb2665c39d0abd 0x543d24ccd8562 0x1ee400587b90022 0x440058718999f) (w 0x250238cc8c7002a 0x334e03f8cd19262 0x6e600a800b0371 0x1f5266ac2b705ed))) (q (q (w 0x5c44a08cd7826e 0x19fa327c64f19b3 0x189430b4cdb8b06 0x337629a88a88c4b) (w 0x335a66fc3d71145 0x260c2954cd7828a 0x14d4594896499c3 0x1c1c24886b30ffe)) (q (w 0xde400980171106 0xbaa594c00d06fa 0x14d40ef8c451436 0x11743974a1b8562) (w 0xedc106858107d6 0x157c2d385e70bc6 0x8b450d82610ab6 0x284c39289850a6a))))) (q (q (q (q (w 0xbac34b87510d36 0x1ec234bc1df0562 0x212234dc0f901d2 0x18cc48c472f845a) (w 0x1f043198b989437 0x2c4014b99917a 0x246a671c011002a 0x5142bd4ce58c66)) (q (w 0xb411b826e8af7 0x3ac41e4ce7800e 0x1e42674c69b0f52 0x2502675c181030a) (w 0x62676c263126a 0x22d46714cef8022 0x5400586b299c7 0x2f5a461c8c30022))) (q (q (w 0x1a645eb4cf183be 0x22dc11681df04c2 0x156a34cc8411172 0x1d942f18bd70c02) (w 0x1a1434387510c96 0xac429a81df04c2 0x20fc45888a9045a 0x2ff2342c8ab115e)) (q (w 0x25c42044687802a 0x23c4b94bfd84c6 0x33ce03e8cec92e7 0x179a5eacbd50c5d) (w 0x23c2064cf58182 0xbba67cc39d19ef 0x13c5e24cfb81f2 0x31ba67ec26504c2)))) (q (q (q (w 0x9f41b54cff826e 0xc240c183689a03 0xabe15782f09a07 0x152410282c7037d) (w 0x341e2fb89b49a0b 0x2f42684c6ef195d 0x4dc57d4bd1888a 0x15442a686149a17)) (q (w 0xe741eb88d49a1b 0x218a687c40b0812 0x2392688ca2704fe 0xa72689c6390c6a) (w 0x86605780ab0432 0x2c2a68ac1830f75 0x73451f4d178616 0x20f46748b34947f))) (q (q (w 0x51403e81709a33 0x33ce1168cf280fb 0x321a68dc3191415 0x321e2e585c7083e) (w 0x347625784b30d91 0x17c468fc7e90eb9 0x182c30384af0596 0x16ac68e4d2186d2)) (q (w 0x29dc4f085c519ca 0x1a2a68ec1bf0832 0x2a72691c28d0522 0xbc6024a9d8966) (w 0x3312692c56b04e2 0x2b6a662c95b03ea 0x7a2693c563077a 0x34a61308263003e))))))) (q (q (q (q (q (q (w 0x1812695c02303cd 0x321e64384af0bd6 0x24ac1a283431749 0x327a5d2c27d06d6) (w 0x1a2a636c56518da 0xcc6024d2d83d6 0x1ac0ad4d2f8ad6 0x190c33c8d289a63)) (q (w 0x34a4231890e9a67 0x1a34257867914c2 0xd1431786cb0c86 0xc4c1b5822d174a) (w 0x156a487c92b062e 0x2e962b78ad11916 0x79a645c1451121 0x16ba694c6430cf2))) (q (q (w 0x2f741d645af87e2 0x168a69acb6f0ad6 0x168a69bc3310b82 0x50431e4d399426) (w 0x34f626b86189a77 0x311a69fc4191235 0x10cc2eb41ed83da 0xa4c147868a988f)) (q (w 0x350e0c58b2a9a83 0x2f5a6a2c4330bb1 0x14146114d478d3e 0x29ec6a4c52f0a56) (w 0x1e343e98d4b960e 0x1ad40b383689a9b 0x353e3298afb151a 0x61c0be8d4d1125)))) (q (q (q (w 0x21ac44b81770316 0x2bec1728a929a9b 0x60c6a687b09aa3 0x354e1448bec9a9b) (w 0x2e526aac41b1231 0x5c419e8b9580ee 0x9aa352c9310d4a 0x308c2974d5783aa)) (q (w 0x356e07a863c9ab3 0x35761a6834f0d15 0x32fa088c0d70221 0x2c043c64d5f883e) (w 0x358e37c8a809ac3 0x2c26b2c3331519 0x13dc4184d678082 0x35ae31d876c9ad3))) (q (q (w 0x35b613a88551126 0x22826b7c76d10a9 0x35ce31a8d719842 0x21546b681a11ade) (w 0x11742f94d6d84ea 0x35d633c86429adf 0x3bc07a804f0c79 0x5144818941155a)) (q (w 0xdb418386431122 0x2ec431789950d7a 0x225443488930c76 0x20f444f82b10ff2) (w 0x21541a1834504ea 0x35cc68b8d709aef 0x215441e8d770342 0x6846104d7184ea))))) (q (q (q (q (w 0x18d444988a11843 0x35c46b64d738c76 0x89461789409adb 0x5144978aad132a) (w 0x21544488d73185f 0x35b441e889f0562 0x35c62da868a9adb 0x342a6b9c71d0a6d)) (q (w 0xd1c41e889f0562 0x10cc2984d0b90aa 0x135c580878d034a 0x18e444988a1113a) (w 0x2654685863b0c6a 0xd1c09b833b0d56 0xac442a8d6d0fa6 0x227a685c83d113e))) (q (q (w 0x35de41e8d6d8562 0x22425c1c5e91705 0x333434e89951206 0x1ec46748309113e) (w 0x342e42a883d1a16 0x35e622c83e70d81 0x147407780f500a2 0x250457784eb0a36)) (q (w 0x265437f89691206 0x51431d833b0d56 0x142c44883b11126 0x225c44a886916b6) (w 0x35ee278886b0ff2 0x1a2a4fbc13713ed 0xa3c149858d167e 0x224c44e898309ae)))) (q (q (q (w 0x18ec31c83011322 0x225c13a836b06ca 0x18f259fc85510d6 0x5c407780f50096) (w 0x9143218137150e 0x1aac32e899502aa 0xda418383030676 0x1fe444a886906d6)) (q (w 0x4dc2788855107a 0x9162c68c148097 0x228444e89830a06 0x18ec31a86391126) (w 0x1f4c4fb8b3f0096 0x20f443588971af6 0x13c6bc404b90aa 0x146c28e80ef01ea))) (q (q (w 0x5c419f8aef09d6 0x1a8c37b896902de 0x51435a86bb0cc2 0xcfc4bc8aee8cbb) (w 0x3d431e804f00a2 0x5140b7817101de 0x146c22084b88def 0x19844cf870d09d6)) (q (w 0x1b9444f86f70cc6 0xc2c1838643037e 0x20f43fc889510d2 0x18ec0a283b10226) (w 0x10c46b346e590aa 0xa1c3c6889d033e 0x1bdc03b8643050a 0x1fe444a886902e2)))))) (q (q (q (q (q (w 0x8c237bc275028a 0xf9c364868107ae 0x146c28e805708b2 0x1c3419f8aef09d6) (w 0x198c330897b133e 0x1974372836d0dee 0xec444981450c76 0x1f4c5ad850b1122)) (q (w 0x12c1a283470686 0x1fe444b889510d2 0x215412c883d10d6 0x1164349404b89e2) (w 0x13ac174851b068a 0x340c5d0836d07ce 0x25d44cf864b0e1a 0x198c33286610cba))) (q (q (w 0x5144818a5f0c76 0x142c44883b11126 0x225c44a886916b6 0xc24278886b0ff2) (w 0x4dc3bc8cfe85d3 0x33a417487d3068e 0x35dc685804b0f62 0x21546a68855107a)) (q (w 0x2dcc266852a8097 0x19760a48aac85d3 0x308a349c47102c9 0x1b96295852d099e) (w 0x285a37bc2b115f5 0x34623bcc6b50d46 0x30246b849759916 0x27de3188cba92f3)))) (q (q (q (w 0x285a52fc4f71231 0x3d40b94b3f92f6 0x50431e80891977 0x35445ce8995027a) (w 0x62c6a1876d1762 0x342c1818d429a17 0x157c1db85809a17 0xfe41c94d198ab6)) (q (w 0xbaa6a8c5d713be 0xbc26b3c30d03ae 0x226a6b8c26702da 0x4f469d4d79845a) (w 0x356a6bdc6431a77 0x8b450e4d5b81de 0x14bc2848a3a943b 0x21a468545098a5a))) (q (q (w 0x224c31d87f9112a 0x21540258823107a 0x35f631d8d429a17 0x35be2f18d6f0bcd) (w 0x192433a875d0a6e 0xc1c1818d7f8c86 0x9e404182a69b03 0xcc41338261003a)) (q (w 0x1a3434f869105de 0xd1431d81df0c5e 0x1914115865c9b07 0x179c2f580bf089a) (w 0x1b443b887510bc6 0x8b469d8aac8cbb 0x190c33a865d0a6e 0x2f5c6b381dd037e))))) (q (q (q (q (w 0xac43178a8d0d3e 0x22544348d83113e 0x12c411883d0ff2 0xd0c1a288930c76) (w 0x264445088551a16 0x1b4651c86908cbb 0x2244230846312ed 0x191405f85e50be6)) (q (w 0x1d741158335003a 0x6fc324826104ca 0xbc4183835506a6 0x1a7c44f82b117ae) (w 0x1dc431787510d1a 0x1fe444a886903be 0xd0c1a288930c76 0x2f346c049778bfa))) (q (q (w 0xac41a282eb06a6 0x2f360a488909473 0x2f3432281471121 0x35bc29b822d155a) (w 0x190c32486750eba 0x28e40ee81d7037e 0x18bc3a8868d0d3e 0x25dc44f82b10ee2)) (q (w 0x18ec3fc889510d2 0x17f41a183451126 0x20f442a8d0b0cba 0x178a32ec04b1046) (w 0x1c6c0df85370bda 0x224041864492ef 0x342e11382609473 0x1a426b3c05109dd)))) (q (q (q (w 0x18d40ef8d6d1266 0x176447c852c9267 0x5dc44e878d0866 0xda413a827d04f6) (w 0xce435186b506ce 0x225c6bb889b045a 0x24cc44c863510d6 0x197445088551322)) (q (w 0x23e641e804b1046 0x1e34499c4331609 0x1b4413e827b113a 0x2ec5e686448da3) (w 0x1fe44348a8d155a 0x1b440ee81d7037e 0x142c6bb889b045a 0xd141a383430fa6))) (q (q (w 0x21544c8863511f2 0x208c41e87f9112a 0x1b46450865d0096 0x5d247cc46d1aa1) (w 0x356c32149919262 0x283e2998a0e960b 0x2f364bd8d79067d 0x264411582271609)) (q (w 0x1fe444a8869155a 0xac46a74b05811e 0x30862858c209a9f 0x1f4c6108ce91519) (w 0x20f41588d4f068e 0x15945078adc9843 0x77c4f38899135e 0x285c3a486a703aa)))))))) (q (q (q (q (q (q (q (w 0x227415884d71916 0x1ec40c189748d4f 0x2f343318c7a8e93 0x1d2464586a706ba) (w 0x20f41588c210c72 0x227c1588b0486bb 0x6fa353cc8b107a 0x3bc1308a39044e)) (q (w 0x26540b7817105ce 0x285c35486ab130a 0x1a9c1b1835706c2 0xd7418383031916) (w 0x1fe444a8869113e 0x19740258823107a 0x98a025c8550da2 0xc8c3454357926a))) (q (q (w 0x1bcc25c435d863e 0x16dc53143618ce6 0x30ea1b1c5d70bb2 0xd8e1b184b98856) (w 0x256a32ec22d0671 0x30945e046a78ada 0x7d45e382f718ba 0x1b46567861c8d53)) (q (w 0x12b4379cc3314f9 0x1d8435a88a10f62 0x1d26449863b0ca6 0x15542b68a491895) (w 0xc7434589790baa 0xdb43e982750e92 0x350c35a8761068e 0x21ac1808c090ca6)))) (q (q (q (w 0x228402588930c76 0x24d629a85e6907b 0x18f41528899017e 0x1e403d82f9178e) (w 0x2244481894101c6 0xaec1a283170c86 0x35043b6836d0f1a 0x22544348275052a)) (q (w 0x194c35a804b0ff2 0x1dc43a8862f0cd6 0x5c40128d3a92eb 0x15dc03b864302e6) (w 0x8a448e855b04de 0x323c2d181d5044a 0x72415d89d50b52 0x1dc4399862f0cd6))) (q (q (w 0x26be29a87730eca 0x302c4d78d2d18bd 0x227c4ba86a91132 0x2254434883d1136) (w 0x18ec43587f9112e 0x20f6450804b1126 0x25d662e823704d9 0x20f642a883d1139)) (q (w 0x25a428e84f71121 0x1f4c1a383690d76 0x1554307840f1896 0x35044bc85d50bae) (w 0x21ac180831f06ba 0x1db235dc04b0c76 0xd0431649798682 0x1db4507c4f1135f))))) (q (q (q (q (w 0x173c30c849b14c2 0x9d46a08b790bee 0x2926025889d0c76 0x5146178b3d1525) (w 0x12c31d8a491122 0x224c41e889d0d76 0x34841b646bb90aa 0x20f631d86b50ec2)) (q (w 0x2592524c6531295 0x14fc64f496581fe 0x298e0258c0903ea 0xa0c1a18d751749) (w 0xdb41b48535050e 0x1dcc35a883d0eca 0x225444c856f0ca6 0x18ec02582e10ff2))) (q (q (w 0x226c531883d9142 0x16f444988550602 0x3472531c8230d76 0x1fe444a88690506) (w 0x18ec18983170ade 0x321c44f4b059126 0x2c143b6894b0842 0xc5c18987470ec2)) (q (w 0x226441e856f0ca6 0x18ec3fc889510d2 0x331241ec8a11126 0x16f443586a90a7e) (w 0x298c44d883d0096 0x20f641186bb10aa 0x156c2ac80270c89 0x168c2d385c107ba)))) (q (q (q (w 0x1d746b782b30662 0x2e8414387e9037e 0x1d443b2836d06d2 0x1dc43b986b50e66) (w 0x227c44885350ca6 0x1fe444a88691132 0xc0444d85fd0c76 0xd7411c83250f62)) (q (w 0x1a9c2e54a638096 0x1ae4212853f13c2 0x9d4691836d0f1a 0x34d2353c04b0c76) (w 0x7d435382710a7e 0x12c180831f14c6 0xf8c1e586188d4f 0x2e0235ccb790bee))) (q (q (w 0x192448d8a61083e 0x2d9c30e82ab0936 0x15c42b982390bc6 0x156c34585e90ada) (w 0x317c0ea81eb15d2 0x16f43fc889510d2 0x1dc43a8889f0096 0x298e44c87730eca)) (q (w 0x14d453181c90d71 0x224c0258899113e 0x14fc6974a638b7a 0x1a9c53181f5178e) (w 0x208c35d883d1136 0x2154449863b0096 0x1aee10f8ad68d4f 0x17c217dc1d505f5)))))) (q (q (q (q (q (w 0x1186303860b08c2 0xc5c2f8cb5f0b61 0x1db41b683450686 0x1b0a41ec6530d6a) (w 0x1cfc2ac84570732 0x16c42b6842b0726 0x17542eb85550f1a 0x20f413a827b04ee)) (q (w 0x31142d385a907d6 0x21a42de889f0a6a 0x21ac3fc8897112a 0x1ccc44c822d1142) (w 0x18ec3b987650ee2 0x1084487483d9126 0x9f4487c94b083e 0x1ad43b0883d113a))) (q (q (w 0x1fe444a88690ca6 0x224c31d804b05c2 0x16c241ec89b1142 0x31142d38a6387d6) (w 0xc5c6994ad78e66 0x1a341a2834306da 0x194c317876d0d6a 0x12c17087f9112a)) (q (w 0x8b445088930c76 0x1af426f4ae98aa6 0x311401c873b0446 0x16a453483ad0a66) (w 0x17542ec85650ad2 0x176201cc58703e2 0x57a26fc5850862 0x35745ad819f01b2)))) (q (q (q (w 0xcf4345813314aa 0x12c43588970072 0xb7a01cc4df045a 0x2f341c982a50bf2) (w 0x57c0b2813300e2 0x2d6c025831d01b2 0xb7e0cf889710d6 0xd046ae8a550679)) (q (w 0x2d6c0cf81608bf3 0xe40998a5500de 0x8b44358897067a 0x11dc2fd403989be) (w 0x16d40378c4b02ca 0x2d6c0cf82df0d16 0x17e401c83470fa6 0x1dc43a486511536))) (q (q (w 0x1e3426f853f0c5e 0x225c574827504f6 0x224c31d804b10d6 0xe641e889b045a) (w 0x243a16fc27d0ed9 0x18ec32986b50ec2 0x226c01c889d04fa 0x1fe444a88691142)) (q (w 0x224c42a804b05c2 0x7642f840398d4e 0x31142d3826107d6 0x1dc453b8733130a) (w 0xd141a1889f0a6a 0x16f43fc88950eda 0x1d0c2d845f9845a 0x31142d3864907d6))))) (q (q (q (q (w 0x287439982ab0e93 0x225444f85350ee2 0x9e411685bd0ff2 0x1dc23c6c5f904ee) (w 0x1d0c44f853515ae 0x9dc3c683430c92 0x226c11685f904f2 0x18ec3fc88951132)) (q (w 0x146456d45f98b7a 0x2b642b1868b0b6a 0x17e42c18b790a7e 0x17e6025889310d6) (w 0x1e3613e863b12f1 0xacc41ec75d1add 0x81402881e10c92 0xdb42d3894504c2))) (q (q (w 0x1ad43998751130a 0x14d4329877114ee 0x1fe444a8869113e 0x1db41a28343045a) (w 0x227413e85fd1132 0x1a8c592490f9136 0x18ec1b586b50d06 0xd7444d822d04fa)) (q (w 0x16a44c046a38096 0x18645ad849b0c5a 0x2de42fb856d0b12 0x1f4c29f8ad90d16) (w 0x225c1ae86a3068e 0x22743c6890f10d6 0x224c31d804b0bf2 0x1e3613e8d6a8d47)))) (q (q (q (w 0x1ad41b683010da1 0x15940ea82610d06 0x9f4449863b10d6 0x20aa368c5f9113a) (w 0x317c0ea82610d06 0x15b42c48c4b0c1e 0x224c31d886b0da2 0x17e444e827d0096)) (q (w 0x18ec34446d1839a 0x1d3c3b38c5e9057 0x7542b2856d0b8e 0x1b442d4882b04c2) (w 0x1e341a387d30a7e 0x8b448786a3039a 0x17e444e827d1136 0x18ec02586a70072))) (q (q (w 0x249a01cc8551126 0x136430e45f98ade 0x169a26cc3250b12 0x14d4351c7710e66) (w 0x224c0c580388d4f 0xb5c17b403990aa 0x51433446d185a2 0x25023c6c8910ecf)) (q (w 0x1aac4ca882b811e 0x1a92355c145067a 0x352c6b046a584ea 0xc643e987b10342) (w 0x21ac44b836d18fe 0xf5c35347b18c6a 0x1ec413a826f044a 0x24bc4ca894100ee))))))) (q (q (q (q (q (q (w 0x228431a80391132 0x1f4e44f814510aa 0x33142e782d50c59 0xc0435482f718be) (w 0x7d41b5836d0682 0x9d4692490f92b6 0x7d45b78983121e 0x194c35a87d30a7e)) (q (w 0x12c43588971136 0x228431a88910072 0x198441547d390aa 0x25e631a8652921f) (w 0x1ec451cca391745 0x265415582b31282 0x2254434892f155a 0x51411686350ff2))) (q (q (w 0x29560478cec8f63 0x1ad401c87b1113d 0x1f4c411889b12f2 0x1ec644888551142) (w 0x38c31f800f0db5 0x1f4e4a0890300ee 0x350434585b50ba9 0x14d42ad856d16f2)) (q (w 0x7540fa81eb1132 0x12c44f87d312f3 0x224444d871f0cc2 0x1c7c48788228e3f) (w 0x22443298639113a 0xdaa38fc7b110aa 0xcc435346a58d4a 0x19243ae8d6f07ae)))) (q (q (q (w 0x227429a855b0ae6 0x7540fa89791132 0x19ac3a887650fa6 0x225431787710ee6) (w 0x226c44f85fd0ff2 0x1a941a283430096 0x1c7c35a8855028a 0x18b2352c8910f62)) (q (w 0xa4c30681a71aba 0x2dcc2eb85d3052a 0x133428385b3084e 0x21ac44b8a3b09ae) (w 0x260c6258a2a8e3f 0x175c2aa860f0866 0xd746a085b50baa 0x1c7c4d1831f064a))) (q (q (w 0x227401c886b112e 0x1a9431c804b0f62 0x1e34411403990aa 0x8b4355435d8072) (w 0x1a9644d88231122 0xd74352835b14a9 0x224401c8823045a 0x286201cc89b10aa)) (q (w 0x7ac62f435b87ae 0x1a9651d852a86bb 0x2152355c1a50dc9 0x1f2a01cc0391a9a) (w 0x245428f46e58616 0xdc41ba848a8a3f 0x97c13881fa8e3f 0x1e3613a807703aa))))) (q (q (q (q (w 0x190a3d8c05d02c5 0x94461647d38606 0x160c42547f984aa 0xf3c0224823908e) (w 0x106c20c879a808b 0x243e240840a879f 0x245632986b513c9 0x25e65038b930f51)) (q (w 0xc3e503830f0f55 0x31e2503c3230f01 0x440dc4a1981d6 0xc9c30c41b983a6) (w 0x11fc2754a2b8bee 0x84433f4a558dfe 0x24bc52a8a9294d3 0xe7448e4a5594c2))) (q (q (w 0x1a1e467868695af 0x2b663cf830b0f09 0x1d32574c5910bb1 0x75456b474d84fa) (w 0x6de0db82f695af 0x1e1a582c41910c5 0x1dac42f4b258102 0x1cf259ec85710c2)) (q (w 0x358c5dc4b5f8c7a 0x13f427d86ca9703 0x21b4408888089f7 0x18ec42a44fd86ea) (w 0x51452a48119126 0x224e0a28a929103 0x2bea52ac1d518a9 0x8b45564b93854a)))) (q (q (q (w 0x7c60f88c5e974b 0x18125e0c22d153d 0x6fa5e6c5490a8a 0x1b241898317068a) (w 0xcd619a82629843 0x20fa617c5830c39 0x158a619c89101f2 0x13b261dc37f06f2)) (q (w 0x1dc448c899f07ce 0x1bc0b04c7b89ea 0x2c00a8cee990f 0x3316038815c9917) (w 0x321a676c5f50c31 0x30c0334c87869e 0x364093406787fa 0x6de0dd81b699df))) (q (q (w 0x257a0ddca0911c1 0xc845c54a098b1e 0x3f632b80fc9717 0x195e0d881af04cd) (w 0x4aa68ec3470ef9 0xdcc5324d2181b2 0x9f468b4d2386e2 0xf345ad4d258c6a)) (q (w 0xb7a696c12b024e 0x19c0b042df8c72 0x6540ce877c80cf 0x13b427384ea9a5f) (w 0x35060ef8c5489cf 0x18ec18584a50c15 0x4c00b86b29a87 0x288e511861c9a9b)))))) (q (q (q (q (q (w 0x1f926a7c04f0c89 0xc2c65646e58dca 0x65463f4d518fda 0x358620a891a9abb) (w 0x543854d638946 0x179a6b5c0110016 0x35726b6c2b1088a 0x21b44bf4d5d8c76)) (q (w 0x19126bbc8a50ffa 0x2a626bcc1470292 0x1b025c2c395170a 0x5fc3e64d81887e) (w 0x2b861168ae09b07 0x2bfa6c2c4f70f99 0x59c2754d878b66 0x13ba6c4c44515e6))) (q (q (w 0x6e26c5c14307ba 0x77c6444d8d8496 0x36462df88d49b1f 0x2c626c9c13702e1) (w 0x1e626cac3d70272 0x1dd4659407d80fa 0x24c466c4775820e 0x1f603e88aa9263)) (q (w 0x1eaa6cbc5351889 0x30026ccc18b030a 0x2c3ff4d9b869a 0x35aa6cec0150022) (w 0xe7446b4d6b9196 0x368641588ac9b3f 0x36726d1c1451161 0xc7c5984d9d914e)))) (q (q (q (w 0x106c6518c8c9b4b 0x322e3ca8c8a991b 0x328e43282dd10bd 0x6160c481850ef5) (w 0x2e5a6d3c6d118bd 0x238a6d4c1710df2 0x106c3ce4dab8832 0x36be4a088ac9b5b)) (q (w 0x21ec36d8035179d 0x7c60e481f0979f 0x147e04784190a3d 0x440e9800b196d) (w 0xe544b58c16996f 0x36ce2b7891e9b63 0xcea6dac2d50571 0x17a43164db7828a))) (q (q (w 0xcc24689cc9b73 0x36ee0718c78939b 0x7f252ec0ff14b9 0x23c1314035806a) (w 0x2b0664c8ac083fb 0x326654389030fa9 0x4b24aac95504c5 0x2043cf412d88d6)) (q (w 0x344612c8d109b7b 0x354a682c1af1a09 0xe0c6354d538c72 0x24ae31c892a98d7) (w 0x2752613c631184d 0x15142bf49d59936 0x9161c582448aff 0x352a2d7c5470b5d))))) (q (q (q (q (w 0x5ec6ca4d4b833e 0x17c62a385f09b2b 0xa9a387c6330e1d 0x73c1b142a78366) (w 0x31ae1c68c6a86c7 0x91254ec6331539 0x18e43a642458706 0x345e31a8d168e9b)) (q (w 0xd8a47ccc9b11f1 0x2c8c4344363852e 0x22b26dfc3711112 0x93c0dc4dc1984e) (w 0x37162da85d69b87 0x14aa6e3c0eb150d 0x1aaa282c5050d26 0x133c5b9469389e2))) (q (q (w 0x22a26e5c52b1b93 0x37362448af3073a 0x21a26e7c41d17d5 0x7d464f471f8e3e) (w 0x374e03f87909ba3 0x37560fa89c70d51 0x25d26e3c1791b8d 0xe1c2704215842a)) (q (w 0x1fc3ce44e186f2 0x2ce61ca8b389baf 0x25fe2b9857112fd 0xcea1aec1c906b9) (w 0x28d44fd4dd9826e 0x27ee214899b1846 0xad433d800103d1 0x3112000c1b30cda)))) (q (q (q (w 0x80c00085430a8e 0xcf41338243057e 0x2614116894515c2 0x198c333897b0e66) (w 0x37044584001828a 0x1b41fe42b59152 0x227425288ba80db 0x13dc4584dc191ca)) (q (w 0xe540ea89c89bb7 0x179c5f2855e9bbb 0x125424b843b072a 0x41c4818c1097cb) (w 0x7546444ddf81c6 0x6000882a9bc3 0x13826f1c39515a1 0x3172270c38306fa))) (q (q (w 0x1ac0d44de583d6 0x99a0d4c0b1015a 0x41c33b4de7811e 0xbfc06986da9bd3) (w 0x252c33081729bd7 0x37b613e8419011e 0x1f024b2c10712c9 0x12dc28f4def8632)) (q (w 0x22a228fc0e30f56 0x37b428f4df19126 0x34fa28fc0e303f6 0x147c0838039094a) (w 0x37b65ad8c868a3f 0x3282524c27d1491 0xe54497808f0dba 0x126c2528039092e)))))))))) (q (q (w 0x147e0fd851f1a7e 0x125a650c4f315e1 0xf5c65080e31586 0x2fec1ca8c070732) (w 0x23c0ba84190816 0x1d1c4ca86dd028a 0x215c329892f0e1a 0x7ec428885b10be)) (q (w 0x57a28fc51f0316 0x1045ad8c871b36 0x2b0e429885d007e 0x328606b819f024d) (w 0x321c0af834d0029 0x16645784d9b96b6 0x13bc27585130b8a 0x166625984af0ade))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,282282671486287042300231286798),(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(20,109412682498185),(26,1035937327380496551),(28,1753174),(30,65289410570967669760229511),(33,7822338328240803946633),(34,1049431081818857606),(37,14362787926),(51,584374197137547170308611612812),(54,71334740861516989502693515),(62,1288108665379086368),(97,8117414157133615882380),(111,544757697290793403921059741836),(126,118477903405421912725274630),(136,64684246671374755394920582),(150,65289853522526062416937096),(165,1278107),(166,3383607),(194,83572548182049),(199,702614872478982169),(212,554660008236408864685138469000),(219,7158165463545855164550),(220,1026919682631098536),(221,136351119769643),(222,124806650757288),(223,14905419600110310195234),(224,873791246241448070),(225,873793445264703622),(226,873797843311214726),(233,107214464712872),(237,13208413748962376736809),(240,2089335797133173826439968242941962),(242,10846928735012546469894),(243,10847144907794660253702),(244,10847144912192706764806),(246,1121523315976298665),(248,127005942538409),(251,1040455770549117063),(252,1040432681274515591),(253,1425454),(254,166029477404714),(255,1035927981128999046),(266,1049435481946030249),(268,594274089419844137426158207116),(280,10994736874783114616842),(281,571997214079711165617330774162),(282,11678351531),(283,11544125578),(290,9187564041576979701936),(319,95667176218673),(325,2271877479334687806636249575604240),(335,131953275027600),(336,126451555524672),(339,247607957162471252242194317318),(343,1396146123604934675),(346,111230326070596805665177648),(348,12081062034),(358,126034796609696959604080660),(366,4722884453457749278807),(367,508942496047685664),(372,75264524628598618993475744),(381,828762948696719399),(391,136349642858551),(410,11142108166489272180750),(427,1292559484488859662),(429,1630362445917413423),(430,101167352111273),(432,2434136767347830231678982132613144),(433,9187564032778806075537),(445,1663114),(448,14794739153262386675778),(466,1121523315976626377),(470,117661167575174),(471,126457260597382),(487,131951059804241),(495,12175328519691929477130),(496,1671371),(497,1080992019110232232),(550,12470404365078758055954),(551,34458149440711615975153682),(553,14363033811),(554,14228807826),(560,931043344366741608341088698420),(572,118761685942470),(595,1008889887065841751),(598,1117015867252736089),(604,8892357580805304238225),(616,9187505488733100589209),(620,1121523314298642585),(621,9150634522432981614804),(623,1085494517279621265),(624,1117015867320197303),(627,7017998479299053705291418459914246),(636,2150183021712667094620374800023562),(637,123314123386407213708361757),(638,8590688323),(642,8301994203254759858316),(644,75264044999732556069077149),(652,132506990485703),(655,69519986919868867269238881),(667,194620672491619),(668,194621209362531),(669,194621209395299),(670,1884387),(671,227),(682,132506990485680),(691,8892393620597372199057),(698,2454431560583041301546289728946210),(700,1666395641519685651),(701,1288079524898275353),(702,13282160193960348811304),(703,297137347494716228791800496162),(704,13282196226605859799080),(713,1117024664621220008),(714,1117020816129196200),(715,136355885293748),(716,275401898899659093160856027669226090820969502511480858),(727,32947139713123221101887532),(728,1639371844329504812),(733,131957301805228),(735,12618090917005437370455),(750,1085494518957547718),(760,33853944681719847509622818),(761,1675405039931916340),(764,4722911480553876881456),(765,136355885252788),(786,136904768463032),(791,3539072),(798,14351864145614343323654),(799,96218408665226),(800,14499438098204019736582),(801,14315123789751604543522),(802,14942159955973048975366),(803,15089733908562725388294),(804,15089887040847405711394),(805,3449143),(806,316946806048744554688024018976),(807,5755600349620567539726),(808,3547451),(809,3383424),(810,3514641),(811,166029410197518),(813,3514649),(814,1414189110893363247),(815,3547421),(816,3383583),(820,70371898556442),(821,3547423),(822,14499591230488700059682),(823,14647165183078376472610),(824,14794739135668052885538),(825,14499591248083033849922),(826,3187043),(827,6752183951195412414550),(828,3186983),(831,8560329705972183711912),(833,3383599),(834,9150620988535831134255),(835,98967590600818),(836,2482304),(837,963869287847886934),(838,3547439),(839,1121528264047395029),(840,11437526296992653131814),(841,8412728714190610636893),(842,2810167),(843,19940752691209069401735408180477222959),(844,569520124632306155255121707055),(845,117657945169943),(847,3547447),(849,576519582752784426),(850,75264044999739153810210976),(851,4722884455657577725994),(852,8523269561548874842287),(853,8412728728487013326993),(854,13208332681418425950255),(857,1035908187906162790),(859,3088705),(860,75264487744095128357609640),(861,1040455771153162409),(862,3547457),(863,3252597),(864,2028448957264014187361744988487686),(865,14647165200672710262850),(866,3285347),(867,3318091),(868,14942313105852063088706),(869,15052993570294320398402),(870,931043344366741608341088960596),(871,112443752355270242096283730),(872,103916131229862),(873,465561775549407417097021457150760245018658),(874,3023183),(877,100616455241874),(878,3514703),(880,3187027),(882,9150404801458388541468),(885,3449175),(887,3514711),(889,62480206769690003587344518972996583449),(890,3318109),(891,576523978249003034),(892,2842911),(895,3514715),(899,80273610948722),(901,1080944184179867760),(903,36574286124865180886564896),(904,316946806048821128527683649568),(905,702641815480746012),(907,1116972981198831736),(908,98967590600810),(911,188030850195478),(913,2941263),(914,3481959),(918,136355079839911),(919,100059182391339),(921,3416427),(923,2974043),(930,136905572950073),(932,492747478663925329136374149912835142254626),(933,96718234826095207838384153),(934,13577312604388260847663),(936,3416435),(937,35063092006408789468790858),(939,596757225045801650684908077250),(943,122408203798455938494070850),(945,1585320401054597185),(946,3449191),(947,70374851469344),(948,4722776358269995270214),(949,12322906983029065572432),(950,576496490458251296),(951,3383631),(952,3408000),(953,3440768),(954,534855084556336815274632355976),(955,9187582055974079889602),(956,1445718706331508762),(960,1026919683100868776),(961,1121528813870399686),(966,3288653839),(978,684627416971264024),(979,56825896802486888877424785),(984,66497856824778177679360139),(995,1558304301049856026),(996,16616688715104353167133541411229655046),(1001,960671696029278924051612762146),(1011,1121523865061097589),(1012,123616834470152191827386402),(1014,819754099772031030),(1016,80273610948672),(1019,190222692999250),(1020,1121528813870096557),(1021,14315123807345938333762),(1023,80273610948698),(1025,1008886590141939808),(1028,11806492703664302719005),(1030,2842752),(1032,123159664664662),(1034,481935743770689558),(1036,1540294300318351379),(1037,1288077325875019790),(1040,2974031),(1041,9187527987483609186358),(1042,13761568335255637671942),(1043,9187582063123053093072),(1044,1117015867454570701),(1045,157236270063648),(1046,1121526614914212056),(1047,1117024664621359281),(1048,1558296054712647709),(1054,123324084731801904668377138),(1085,1035943925054292115),(1088,4722803382617142648864),(1097,70374851346454),(1121,1035926881885814886),(1140,1639370194860736556),(1141,1504264404458881094),(1142,100954456603869159950467142),(1143,196819561537603),(1144,196819561537571),(1145,1026942225639678146),(1146,1288079527045947424),(1147,2629919),(1148,8892326058356624605360),(1149,9150621011627119288416),(1150,9150621011629736509529),(1151,1035913683047817277),(1152,9150666047626010296409),(1153,157236269940758),(1154,10552654568846659166230),(1155,38688024556625685391785998),(1156,3449209),(1157,316949224343213728106459562016),(1158,8412692696941886718105),(1159,12322825909438941159438),(1160,15435874331),(1161,38689205292379183065022478),(1162,4722659247634904252433),(1163,576527280542253112),(1164,576514084792041504),(1165,576514084523606048),(1166,4722884455657577693222),(1167,576527279736946744),(1168,100617260548153),(1169,74962256293719262832951494),(1170,136352528539703),(1171,576522881690370096),(1172,11142297321521979711530),(1173,11806425149669892284448),(1174,1080949679992873053),(1175,3506304),(1176,85770497163278),(1177,1085491220019650705),(1178,13651108587333000773682),(1179,1080949679992610877),(1180,96719821529831566045806624),(1181,101167352135703),(1182,108205613165563492789141574),(1183,8412683683694915035271),(1184,157236269940750),(1185,1288082825849348110),(1186,1360145914559586318),(1187,15033565217),(1188,911162559004888571988586995760),(1189,1020099166546597742856454406176),(1190,2629760),(1191,132506722082992),(1192,118211527385238),(1193,8892375605098747134086),(1194,1771099123350495248398),(1195,2629947),(1196,12876277769596593307714),(1197,1044962122311065775),(1198,68308736531263476317208622),(1199,1121523864993988761),(1200,1121523865665077401),(1201,1121530463808848073),(1202,6752197464743073595478),(1203,55314591967526261657600136),(1204,3514721),(1205,3481935),(1206,1085491219751575712),(1207,123155503915032),(1208,2744623),(1209,360326456318222374),(1210,96768768704678),(1211,549957784193497929607120731413282958934050),(1212,1116992773347090489),(1213,3416379),(1214,15033442394),(1215,18777475348516194467834805788690710562),(1216,4169450606599229603872),(1217,1026944424931295426),(1218,3481903),(1219,2810143),(1220,2066283061724913549334),(1221,1292563332980850710),(1222,4722830383871055749134),(1223,2810191),(1224,70370489188366),(1225,1040432131183337622),(1226,3514655),(1227,1121530462063755417),(1228,1117015865104793657),(1229,14430003350),(1230,1666395090623021111),(1231,3416411),(1232,27506309415048039130251290),(1233,9187564039927108223160),(1234,1117010363989803073),(1235,16644055153),(1236,8301989706252201885760),(1237,2744607),(1238,157785287868430),(1239,134156258082877),(1240,136355549806721),(1241,132505111470256),(1242,16644833409),(1243,10551947485560401297437),(1244,1544791853705510950),(1245,1612345848116297815),(1246,576511335945879578),(1247,1040432130981970062),(1248,126450683011155),(1249,85769557909565),(1250,5839151168),(1251,15503745190),(1252,13208413754460270542886),(1253,1008869545362612320),(1254,14564253847),(1255,123155772080155),(1256,972895731307430035),(1257,118211795427475),(1258,9150670557827942449320),(1259,126454307012635),(1260,70370891841550),(1261,16711983288),(1262,1117018616703426774),(1263,132505715417264),(1264,3481969),(1265,972895730301067417),(1266,96718788228417968880746513),(1267,3449203),(1268,136351858475181),(1269,833263249520951440),(1270,118761685803158),(1271,1035927975893524519),(1272,284754017687187865070553243673),(1273,65289669010057027776749704),(1274,3039579),(1275,13872496542763753201720),(1276,38688024574644483155820570),(1277,68917073721255861844885649),(1278,2028404384168011861222355525255174),(1279,113643749955256794804297784),(1280,132505110683697),(1281,1360145914492403726),(1282,136346555850807),(1283,75264044819574826139541676),(1284,9187564034427402395801),(1285,11806353092076122865689),(1286,96718788480624496352821280),(1287,134156257042493),(1288,1080987620124303517),(1289,3481963),(1290,103915594293390),(1291,1414193508939915290),(1292,1288077325338148889),(1293,544988887400448032),(1294,576519580202450991),(1295,1085497268072218825),(1296,132506722107441),(1297,108208048306936699987705926),(1298,1080959577744744497),(1299,1080943079768596527),(1300,101167351906355),(1301,136903694655641),(1302,118211594215559),(1303,1080963428250878096),(1304,74962293209726508034818248),(1305,9039931536143424225474),(1306,8412728726839155589314),(1307,103915929870492),(1308,2028404388097315963414624241598479),(1309,9187505493132019597506),(1310,100616455241779),(1311,136351858401432),(1312,113643749955257344492765209),(1313,833265998702715032),(1314,136904768684149),(1315,14564352146),(1316,316949224232501746713751838752),(1317,1914089222441615402),(1318,74962293182703809416765640),(1319,8892357587952331268290),(1320,123709555318944),(1321,123709823721632),(1322,1612380482799722583),(1323,247615514018863101733507317766),(1324,136905573990569),(1325,1288077324331466777),(1326,828762948898070675),(1327,4722803382066648186909),(1328,576514084792107040),(1329,1639371844329496620),(1330,333304857480085518),(1331,2028466291749516060052333485178886),(1332,70126220951324129169359015),(1333,1121520016703504534),(1334,3209985700644520198158),(1335,9187505488733838868674),(1336,916185041101089603360561643547),(1337,1121528813870252208),(1338,1012721393541574235948188811274),(1339,3473536),(1340,576519582283071502),(1341,8412728726838417309849),(1342,7626978365443625745080110658355225),(1343,1558296054712582173),(1344,1558304301117038621),(1345,3948044635120968810538),(1346,72846340898429289400500397),(1347,157232310493206),(1348,2028456387322249135360833805762570),(1349,1585329197751697440),(1350,576491542320398358),(1351,1544765462205054998),(1352,70373710807054),(1353,70370891874326),(1354,70370891841553),(1355,1040450275608289415),(1356,1657386792527921249),(1357,1085494518957400233),(1358,1585333595798052896),(1359,70372771053594),(1360,576509136654090262),(1361,576509136654090295),(1362,183624683593798),(1363,9187577559523492823249),(1364,1013428677374058641),(1365,1121523315305160857),(1366,70372099964954),(1367,8486475169637500256450),(1368,1012735900393173226457181380626),(1369,118761685926023),(1370,436899747295928345),(1371,1121530462130856089),(1372,109413756493959),(1373,1121523865061089449),(1374,1121520017039089872),(1375,544999334170386520),(1376,8486331036855224877224),(1377,396188268592027868981948915776),(1378,118761684885575),(1379,1540287703315832914),(1380,1288077325875019802),(1381,130307229155533),(1382,75264635367616453812125912),(1383,8560329705974532849858),(1384,13208413754460270772294),(1385,950360688727310483),(1386,1121523315976634537),(1387,6161789044600393752663),(1388,9150404794861318774800),(1389,8560329705974331408578),(1390,1121530463808970968),(1391,576514084792107088),(1392,1414189112973738031),(1393,15089733908562725429258),(1394,62870046267194771252543623),(1395,123709555343393),(1396,1085481872895901865),(1397,316949224232501751111798423584),(1398,128457260727661745998151750),(1399,190221686366282),(1400,500915750973232424705161973518060919259202),(1401,12618090910408166268950),(1402,360328654267564046),(1403,360326455244308497),(1404,1396163716999209010),(1405,70372771119130),(1406,12322934004627232448586),(1407,1121528814205984976),(1408,157232310468625),(1409,262474119589653374185372729350),(1410,131947905556544),(1411,123708816728209),(1412,123616539322239865447612450),(1413,576496490189815840),(1414,8117414157133615824923),(1415,2312442300053332916468614301057042),(1416,596758433233301074223644999712),(1417,2312459644209835472649726114201618),(1418,360328654267564049),(1419,409871551522144273),(1420,508947441970790417),(1421,1288079527045734425),(1422,1878060425422848074),(1423,901329760518984575619112189995),(1424,360326455042981905),(1425,12618090910408166268998),(1426,79169132552207),(1427,2941275),(1428,1035946674638094428),(1429,576496490458316832),(1430,1292583676697788442),(1431,7342218522535402225678),(1432,136903694680245),(1433,111834825837855774541103186),(1434,4243003368771047079958),(1435,190221619183690),(1436,118761684787223),(1437,7158129430351393734795),(1438,1504328725218066496),(1439,1878064270559076378),(1440,9039931538342447481026),(1441,247615514129584100224161562642),(1442,75264155639668449299849369),(1443,2028466291749552949036881277018118),(1444,2271889873848535090615370251567138),(1445,34760602292582301121052759),(1446,70370891874321),(1447,1558308699096408138),(1448,122407429021691294629068866),(1449,127558852821031),(1450,9187505493131415535776),(1451,7627077366491404415415201427030088),(1452,16617317549041412775322158930233458722),(1453,1026942224498704541),(1454,247616118703174372530829410332),(1455,13466420430076284846086),(1456,34760565381073157921366096),(1457,222108463186019),(1458,968389381894381703),(1459,576524531696156754),(1460,118207567044679),(1461,1630361895557636173),(1462,1121530463808970936),(1463,127008761258150),(1464,1040450275608019079),(1465,72846193360509895997669536),(1466,1085481871217631337),(1467,2028466291749552949036881277018130),(1468,136904768413877),(1469,72846193360509896198996128),(1470,14430118089),(1471,127008090284233),(1472,3948017612969488916494),(1473,1666466566462398514),(1474,111229698818183583327068231),(1475,7626800096939074717809861051875424),(1476,1121523315305275561),(1477,65288746528717261354746001),(1478,7969961822627082592394),(1479,409871551253708817),(1480,1013428126947156118),(1481,98414881112090),(1482,96768767647759),(1483,1558304301117038618),(1484,8264825958693344084000),(1485,1842008533760172038),(1486,117269494144196338226946082),(1487,8412728729037172129949),(1488,11806492703664101392409),(1489,122105197422654854925770786),(1490,576519579531337754),(1491,1085463728873414798),(1492,1085463729074946190),(1493,1085463728604979342),(1494,1044962122311000233),(1495,1630361895557619754),(1496,28723388481),(1497,128106460790951),(1498,1040428282691272873),(1499,1085497266528559277),(1500,1288079523354746894),(1501,96218677100583),(1502,1634898480936575074),(1503,9150670557827942441133),(1504,576519580202426394),(1505,1035946125889290374),(1506,16616688737389691836617105506075492358),(1507,1040432681274695830),(1508,4624869764775942602002249773301894),(1509,684600475714592801),(1510,1693423836756484184),(1511,8486452642841458229398),(1512,13651113095329869389879),(1513,1878064824006098994),(1514,576487143736950822),(1515,1396179110161997862),(1516,128107534688406),(1517,9187577545776375971992),(1518,127008760782983),(1519,1878064273109434418),(1520,130873009199294453656182826),(1521,1121528813870399654),(1522,7505377983709173572520184189345890),(1523,13651113095330943262770),(1524,1121528814205796553),(1525,1504258906229702670),(1526,13577380161131920097297),(1527,576486593645559822),(1528,70371898556438),(1529,1008885488952279121),(1530,1540279456911474743),(1531,8265078190510791786529),(1532,131951865233435),(1533,1504264404458881038),(1534,2951812344557387202574),(1535,8412526042313250930856),(1536,98967590600768),(1537,7181262912),(1538,1040455773099180166),(1539,126458199072832),(1540,12416573609),(1541,1117025214175502509),(1542,12987084350772745011232),(1543,123159598211216),(1544,1116976276981891161),(1545,9150634525731381903510),(1546,72846340947976033335263408),(1547,1504261105521393734),(1548,1504261105521393678),(1549,8486321992267675230262),(1550,247615514129579596624601300998),(1551,7969961829223346929810),(1552,20106601885204116591857460577044996130),(1553,8412728724089973784721),(1554,96768768532615),(1555,13577348635934797389872),(1556,65289410570967669760229521),(1557,3247018815225808371782),(1558,1121528814205984944),(1559,1121528813870317752),(1560,72846193360509896266252482),(1561,117659958722583),(1562,136904768684213),(1563,1121526065158389941),(1564,576519582350270490),(1565,15571148995),(1566,1508763056686776390),(1567,8486475169637634564296),(1568,1117024664621359272),(1569,131957033476281),(1570,1630362445917470767),(1571,1085497267669303441),(1572,1508732266602610702),(1573,9003074067446503940253),(1574,436884901674221593),(1575,1117024664621293736),(1576,1103483076057931942),(1577,16443400371),(1578,1612345848116207654),(1579,131955691233424),(1580,972895727415115923),(1581,8597218685024632193218),(1582,96768768655499),(1583,101167352152230),(1584,123709823844433),(1585,792729752825061391),(1586,9003092095590183960748),(1587,8486475169636828758150),(1588,941344690761965702),(1589,1085491218744606873),(1590,74962256293718159898493070),(1591,1288059731944095769),(1592,896308694488260742),(1593,1080963972637270070),(1594,157233317101590),(1595,68917073721255315042222240),(1596,157233317150742),(1597,4722803382066446860314),(1598,614088687900872197106937569428),(1599,576496489652813853),(1600,131957301805227),(1601,824254949143756935),(1602,596757225045819665082477830289),(1603,8117346603139205382289),(1604,13208386729564038815782),(1605,810742502202146832),(1606,702640713217318993),(1607,130303940485286),(1608,792729752825946256),(1609,96768767614991),(1610,224308023345251),(1611,1035946121862627411),(1612,157240632016918),(1613,16175112368),(1614,614091105974070521880817033383),(1615,9150666051479267508390),(1616,55616380669045303061651592),(1617,8486078784692382523456),(1618,14462490573459618586630),(1619,58639691477378641496719494),(1620,66497856869815823421874316),(1621,1117019159076413545),(1622,1116991675178483832),(1623,12618581870388051640342),(1624,126451488317511),(1625,968375087236792473),(1626,13651113095330339184727),(1627,1026919682631073959),(1628,79172488536145),(1629,1288059732145324039),(1630,123615100178949695544115210),(1631,18777373889419200718953653516160606242),(1632,136903225057464),(1633,2028374673607142817089751238328326),(1634,66498483964537087903039633),(1635,968375087236792467),(1636,1040432681274720431),(1637,1612345298024849446),(1638,1396179110161997846),(1639,810742502202212376),(1640,70374851346446),(1641,70374851346449),(1642,828762948898177171),(1643,1277979),(1644,157240632016910),(1645,75264524642109965081100456),(1646,1035891143395270746),(1647,123152483745867),(1648,8412728726288393060512),(1649,1008905284121591904),(1650,544988887132012576),(1651,792729753228730503),(1652,117659959230487),(1653,123154966257689),(1654,136903694917816),(1655,55617266144289887205113992),(1656,11437499296285676986415),(1657,3948013085731368206353),(1658,13651108582381641228307),(1659,183623408468015),(1660,1504258906229653551),(1661,1396163716999208998),(1662,3367548648892260790728930442054176270729756678),(1663,157233853997081),(1664,96718788444595699669393440),(1665,11806492703664571342873),(1666,1819518574713471015),(1667,134705208270977),(1668,15828315339213513621526),(1669,1360113478899441702),(1670,16711983320),(1671,12323460919185893883918),(1672,131951059410991),(1673,136355549028417),(1674,1035911484024561697),(1675,544971292731113504),(1676,891425031574052344718489354278),(1677,11806461196059701379097),(1678,702640711069573136),(1679,112736502093620529255030818),(1680,65288783476248604570755222),(1681,36835787227150),(1682,4464621008333423632416),(1683,8560329705974331482306),(1684,2069053383298060412922936460328966),(1685,10847144907794660253719),(1686,4624936617769636368532381105307796),(1687,702640713217089569),(1688,56825417187140972093513867),(1689,411078048925814595148352666896638757109794),(1690,1040455773099180175),(1691,896302744545095595916033155121),(1692,1914089222441812010),(1693,1751936541212762118),(1694,1121530462734844057),(1695,576522881220673568),(1696,13208337187767973240879),(1697,113643491624268673533354039),(1698,1085495068646047889),(1699,1950121864328568870),(1700,68917073725751215135105169),(1701,8412728714190879137937),(1702,126456924520550),(1703,122406174399872410482499590),(1704,74960116241692341310070841),(1705,1657386792259166225),(1706,576514084791648273),(1707,792729753094307879),(1708,68917073725761113021481105),(1709,14351864157160289263626),(1710,53330676416541),(1711,153824247165813226898073070772647151149090),(1712,576514084523548704),(1713,576514084456439840),(1714,4722641233236931600406),(1715,12765556771654822125579),(1716,1558298803491717149),(1717,1080962878159519856),(1718,13651108582384393183287),(1719,112443752355270242096021554),(1720,767614100285683728870908674075),(1721,224307486441571),(1722,10884029392041627942946),(1723,27203930336646697224339496),(1724,14942272563556993163270),(1725,247607957051759260403119644678),(1726,53330676514872),(1727,503637843795665278203456558679590902759458),(1728,156546505898354161178027518096747805097990),(1729,85768417050657),(1730,702614874425614400),(1731,1121528813870252237),(1732,856757874586225719177231654945),(1733,1558304301049856011),(1734,1026919682966642856),(1735,108203104088588605979025455),(1736,103371643597296938202628183),(1737,157232310493198),(1738,508965587872096273),(1739,13355960682703672369199),(1740,10201341985),(1741,37887054842162348742659905155327221905),(1742,98967590600794),(1743,1080990361923018823),(1744,1288161442339872800),(1745,16643981339),(1746,136903694672053),(1747,103916198355110),(1748,3948017612969488891918),(1749,131949046538321),(1750,79172488405073),(1751,1288161442339749902),(1752,1914139250220818512),(1753,4722911480553876947000),(1754,16443138194),(1755,172629432959026),(1756,129757137567861),(1757,157240296595488),(1758,1116971880478531599),(1759,1540348726412509251),(1760,9150666047630171045977),(1761,1067478468093370536),(1762,132505111232685),(1763,157236001480729),(1764,596756016009297070761687908505),(1765,72846193360509894789431449),(1766,12618608837559453409302),(1767,12322934004626560786446),(1768,74962256293718160435437736),(1769,123154966773775),(1770,1040432681274704047),(1771,9664610319),(1772,172627352502301),(1773,1116958684795871261),(1774,13208765064919227703399),(1775,708176663804977817697685020704),(1776,13208620921142909927527),(1777,13208765039629923311714),(1778,824255500577480843),(1779,166029410254886),(1780,64986515001748312434982998),(1781,116010759012502),(1782,564561111363230048119044653201),(1783,684613671464738873),(1784,1035898289884758038)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400873,get4 s2400873 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400873 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x126c25284950071 0x3240688d3f1be7 0x3244b287a49beb 0x26546d081fa9bef) (w 0x37ca6d0c51f125e 0x24b46b48a610876 0x62c6d04df98fc2 0x378a28fc51f10c6)) (q (w 0xe421d84970b32 0x34fc24d84a51be6 0x2144449814501c6 0x1bfc329874710b6) (w 0x215c3b98765125e 0x924613459990be 0x1b2c3f486490eda 0x2afc18b831308c6))) (q (q (w 0x15bc47788f11b66 0x2f343b987650e8e 0x11826d0c6530ec2 0x75436d4d1f9a3e) (w 0xd0c19d4de39392 0x18f44a580bd0fd2 0x13ac3fd86cb0a26 0x25040a2801d18f6)) (q (w 0x21f446088a91be2 0x10ec1ca8de3100e 0xe46ef8df3092e 0x126c25284af0966) (w 0x194c024800f1a7e 0x194449786ff132a 0x16643b987650c5e 0x107c2108da08b33)))) (q (q (q (w 0x37aa4a5cce514c2 0x4246f984971bba 0x126c25280391b43 0x1dcc3b287f11a7e) (w 0x1e966f487a49bbb 0x129425b80391b42 0x1d946ee894b0936 0x1e9c3cb4da18ee6)) (q (w 0x230c3ee82890682 0xc746b4836d06d2 0x22a435a86ff0602 0x194c49781eb198e) (w 0x37ac21d80c701a6 0x23f401c81071be6 0x217c3598d3f094a 0x166428f85111b42))) (q (q (w 0x714089832e818f 0x44e3d281b70382 0x19da0e0c47b09c2 0x252c25284b71bee) (w 0x215a33bc7f10d66 0x37d433b47a59b0a 0x360a063c599018e 0x5dc69885998316)) (q (w 0x19de15c82d105a6 0x1294243818b1389 0x23f652a82f48f4f 0xc0433b893b0f4d) (w 0x251c01c84a51b66 0x252e288892f0dde 0xc042ae8b691b65 0x19dc36d82f903aa))))) (q (q (q (q (w 0x19de3b987650ade 0x34c642e8ded1801 0xe5424b84c90316 0x5dc0ea81eb0aba) (w 0x41c2cc8511128e 0x41c33b4d839b32 0x14444a38d991296 0x252e0c5885e8cef)) (q (w 0x62c3f846778cee 0x366a33bc6771b0b 0x4ac01f804113ba 0x12946d983011942) (w 0x35c00b85110072 0x29746c182fc93bb 0x366e6cc80ff002e 0x360c6d0cdeb1be5))) (q (q (w 0x366c180831d1b66 0x15bc3b9876513ba 0x16642888947002e 0x252c0bb8d9901fe) (w 0x19de063851f0cee 0x24bc37780e30f4d 0x34b40b247a78072 0xae40e882d105a6)) (q (w 0x3c009817711fa 0x1e9c01c85991b32 0xe42528db30602 0x1e9e3b987650ade) (w 0x23f643087c710ad 0xe5424c843b0316 0xc0417e81d50aba 0x15724eecd99020e)))) (q (q (q (w 0x172c1ca82751aae 0x36cc24d8517092e 0x1d943d3810713ba 0x24bc3b987470dfe) (w 0x252c6cc856f0ca6 0x4cc02d805f00ca 0x252c4908db28f4f 0x33c06480d11be6)) (q (w 0x147c33b87a71b0a 0x240c45640c7818e 0x19de497899501c6 0x22b449786ff1bf1) (w 0x191c6b186ca8f4f 0x15d2490c01d01e2 0x346c5d0891f068a 0x277632986b50632))) (q (q (w 0x108c3b68c2106d9 0x26632986b50132 0x2bc06c82911ad5 0x1ac0cf815d190e) (w 0x27743df80990f36 0x339427884f3081e 0x2324442880f14c2 0x167c2ac4c2180ee)) (q (w 0xd141a182310aea 0x2f41ca8afb067e 0x1a04323849709de 0x37cc36486cb0876) (w 0x126c25784b31b82 0x743d38c211a37 0x224c0a2894318f6 0x203c12c8511115a)))))) (q (q (q (q (q (w 0x265402488c9110a 0x18bc328892f0dfe 0x19dc43187730eca 0xfc650467791ae) (w 0xd346be8d6b0602 0x67c643815f0682 0x2643df879b01ae 0x250c27980e313ba)) (q (w 0x203c456892d1126 0x24bc4ca88c9110a 0x298467283ed09e2 0x13bc00e8a568f4f) (w 0x22b444981451286 0x24044b28df30876 0x1e9c25284af0966 0x144449789950dfe))) (q (q (w 0x2d4464880f10c6 0x235c28f86770e16 0xd046544677818e 0x9d4146876d0022) (w 0x67c05580af007e 0x277404c87bf0f36 0x339427884f3081e 0x2324442880f14c2)) (q (w 0x250c00e8d1b1196 0x1bfc328876501c6 0x1dcc5498c7b132a 0x964288892f0c5e) (w 0x2324442880f10c6 0x4cc456814b0092 0x235c28f805f00b6 0x370228fc677018e)))) (q (q (q (w 0x24823d3c49b092a 0x2214407889d010a 0x22b463d8a931192 0x2f0c497899502e2) (w 0x4cc4568a6109e6 0x144406480d10f4e 0x31c33b851f0e16 0x6fc00e8d4e8193)) (q (w 0x218c0c580c88a3f 0x20ac41a40c7818e 0x31c49789951162 0x116415e8cbe8193) (w 0x298463d8afb0842 0x4ec52f8d6906d2 0x1ad41a384f71aba 0x19de49786ff0ca6))) (q (q (w 0x172c27a84f312fd 0xd141a184191516 0x234444688170eda 0x194c3a3870d10ce) (w 0x31c45888e511b6 0x358c5a38afc8f4f 0x2a2c279892f0dba 0x2b2480c6530e1a)) (q (w 0x125c1d789510786 0x34fc24d89010072 0x24144a080e3003a 0xa243cf809100d6) (w 0x19dc3f287a704ea 0x234444688171162 0x24bc4ca80c910ce 0x32606388e511b6))))) (q (q (q (q (w 0x138c52b801d0915 0x2fac57e8a8b093a 0x106469f8d63073a 0x2d446888171162) (w 0x1c3445080c90e2e 0x24bc37786dd0ca6 0x19de06388e511b6 0xec43d3c08b14ad)) (q (w 0xe541d7840b11da 0x126c22f88b108f2 0x106469f8a8b08a2 0x24bc38686dd1786) (w 0x2d433b81090ca6 0x205c28880c90e2e 0x62c06388e511a2 0x319a063c0c710ce))) (q (q (w 0x32622a838b08ca 0x6ce0d981b50bcd 0x3c41cd86cb0c8e 0x11145798b2301ee) (w 0x19de0488ba688cb 0x38c5f28a471785 0x23b645488af17e2 0x2182480c4451269)) (q (w 0x24d642f8865123a 0x25341b6827512a5 0x32c42444943926a 0xecc533494d95e6) (w 0x122424388130746 0xe8e57988d915e6 0x2502064c0c91785 0x119440989219242)))) (q (q (q (w 0x279c49786ef132a 0x298427a84f30ee6 0x201c49044658092 0x36fc5e683a308ca) (w 0x1bbc48484f309ea 0x1dcc5308ce5132a 0xe42528049125e 0x32407188928747)) (q (w 0xe4a1d1c3a3001e 0xa4c6f24465949a 0x42443d8bc29243 0x1d9e3b381fa90f7) (w 0x129435982dd0e0d 0x201c6c5863c8d67 0xecc3fd8d9105ba 0x11145798b23004a))) (q (q (w 0x1e724a9c0b5179a 0x250403b8099174e 0x1acc4a988651026 0x13cc27a8bcd1b7e) (w 0x1d844ca86ef0dfe 0x194c4978a611236 0x12940638c0b046e 0x2661d187670072)) (q (w 0x10ec1eb8a7111f9 0x42443085351786 0x1dcc4f3892f0dfe 0xdb2359c7710e66) (w 0x7ac1808c131442 0x2f0c0698deb198e 0x1acc43249538212 0x1ad4207895310be))))))) (q (q (q (q (q (q (w 0x14440e086531236 0xe8c3b38099018e 0x1cb418089428d67 0x37ac1ca8cc703aa) (w 0x126c6f9849701a6 0x2640e081090d66 0x26606383a30a22 0x18b20e0c3191481)) (q (w 0xb5615c82d505a2 0x22a42e9856d1375 0x8b429a85a30b52 0x22ac3b28733081e) (w 0x22a43b987711236 0x34121d1c4a5115e 0x247c2ad84230d92 0x8a433b85750f1e))) (q (q (w 0x16a421f85a3044a 0xa9416a85e70bc6 0x12943fe88a510da 0x1ccc3b989e70eca) (w 0xb5645785350ee2 0x24bc37780e31b99 0xbd656b82f48847 0xaec18e82d50846)) (q (w 0x29f46ce88ab0f66 0x13c41f6840f1816 0x298448d86b50ec2 0x22bc45488570ca6) (w 0x7ec3ff8921094a 0xb5606380390746 0x108e14981eb04d9 0x5415b831d05e9)))) (q (q (q (w 0x22ac3d980ff0846 0x103c6058a7d046e 0x194c48d86b50ec2 0x22bc45488a710ae) (w 0xb540078039094a 0x31c01c83a303f6 0x1d9447642d58132 0x22ac29a877313ce)) (q (w 0x21ec45788a903f6 0xe8e08380c885eb 0xe8c3d98c110de5 0x31c32986b50ec2) (w 0x27743d946b390ae 0xc0418e8b6b13fe 0xadc24d82f914c2 0x108c29a8d9d17ca))) (q (q (w 0x1ccc60582371156 0x1dc43b0876513ce 0x21b442b86530ee6 0x42400788a90ffa) (w 0x22bc16a82f50d66 0x2b4a04cc099018e 0x10c1e840d381a6 0x11146b340438b22)) (q (w 0xbd60688bc285ab 0x21521e8c46d155d 0x328c42b44238316 0x108e21184a50316) (w 0x62c60045918132 0xe8e1d18d988d67 0xc7419084c91a61 0x41c5618ca10252))))) (q (q (q (q (w 0x13841d1818b01ae 0x36644a385990b22 0x138604c81770a22 0x108c08382f50745) (w 0x26604c84e11b32 0x1e1a17ac535175d 0x64e69787cd0326 0x36021d1c18b10b9)) (q (w 0x12743fd44238892 0x33e416e8d6307aa 0x2fc407880f70c7a 0x234444688171142) (w 0x24bc36e88e70092 0x36ec064404991b6 0x26540c588b10092 0x2644338717125e))) (q (q (w 0x2382024c099106a 0x1e7c33b822505ea 0x1dc44ca87331602 0x236c4588145125e) (w 0x12438b88670316 0x12604c88e7018e 0x12743b48b770915 0x111416e8d63073a)) (q (w 0x2382270c92f0dde 0x10ec0a284ef07ae 0x138445081091786 0x205c473892f0dfe) (w 0x219c0c588db11a2 0x2644588049016a 0x138629f856a8093 0x34322c8c9830a51)))) (q (q (q (w 0x75462e46778986 0xdf41bc84908de7 0x15342a785d28e5b 0x7c635d81f08ecf) (w 0xe4a35dc1210219 0x130c26088d3111e 0x21ee1d48492906b 0x22863c28d531095)) (q (w 0x2f5a476c583159d 0x2a9c316492183aa 0x254e1de84909287 0x259646588870725) (w 0x20da4bfc3771605 0x323c2eb49dd861e 0xbc015849693ff 0x61c0be877c9483))) (q (q (w 0x276403f878e949b 0x3a43dc4a719126 0x5142754ac3908a 0x61467587b495a7) (w 0x2b5e0c58860830b 0x62c42b4b039172 0x1ed25f2c8a3168f 0x304e6cc88590306)) (q (w 0x1eaa610c17d0fa9 0x1e820bcc7cd02f2 0x3a44494c678306 0x2f2e5e58856990f) (w 0x2fba650c18310a5 0x30e445c4bef83be 0x328e2c78aba9873 0x2b92654c3251965)))))) (q (q (q (q (q (w 0x5f46334a419482 0x319e20c88ac95cb 0x2aa2658c82b1145 0x18d442b4aa9885e) (w 0x344c4314cb39162 0xea449f49a7934e 0x21640be87d6927f 0x4040944cbf8b32)) (q (w 0xe5457b4cc781ae 0x344e13e836699d7 0x346e31b863b10c5 0x260a696c22d1505) (w 0x24dc4314d2f8982 0x34c64bc836c926f 0x2cba0bccae502f1 0x2b9624a84970876))) (q (q (w 0xf42597c4c50a5d 0x61c58043d188ce 0x235c0ef884a9a9f 0x1f345c088609aaf) (w 0x358e1128bae9abb 0x22fa6b3c17d0fb5 0x62c4204d6b8316 0x14bc2198a4c9b03)) (q (w 0xf4461f4d8382ee 0xa944fc43d1955e 0x7d45e382ff0602 0x36462da8c2c93f3) (w 0x18742fb82170d0d 0x2fa42c682530c2a 0x134e46784d3048a 0x1646467888b0b21)))) (q (q (q (w 0x157418482051625 0x1c941b2833b067a 0x1bc437686bd0ca2 0x366e17c884c9627) (w 0x2c4c4a680e301da 0x1f8c09d89a1088e 0x1a1c15d834d05a2 0x18b41ce834104a2)) (q (w 0x9d446c817707ae 0x15b42c7860d0c26 0x2bfc5aa88af11be 0x16cc3e085d30bae) (w 0x164424d8a3b09ae 0x134c4c18abd113e 0x233444588cf10ca 0x18b41a6868689a7))) (q (q (w 0x222c52c8aa71896 0x13342168b9f0bea 0x268644588cf149e 0x1dc040826f03f5) (w 0x9b452a889e9627 0x9ec21d81fb18b6 0x267c3b2836509de 0x1b7c36b86d90d7a)) (q (w 0x4ec1268b130812 0xd0416b83d70d0e 0x1744180862d115e 0x296430c8aa70ada) (w 0x64446c88df0c2a 0x260c2fa886515ba 0x10cc3ce842d081e 0x222c4678a4f099a))))) (q (q (q (q (w 0x134e26989a10fc6 0x12124d0ca8f090d 0xde447649b99372 0x152c52748ed8f06) (w 0x30f42064a5586fe 0x290c2ed4a8f873a 0x261e4c3848a9487 0x2a9e30a858d1305)) (q (w 0x29b644c8a6d108d 0x230a4d0c0ed1341 0xb40ff4c3d873a 0x211c1588a6c9b77) (w 0xf5c687889a94db 0x22a45f588909137 0x22446a0883e9b83 0x1fc0b94d419152))) (q (q (w 0x2ce659c840a9bbb 0x377e25884b50d95 0x2ff26f1c2db0655 0x361a5fec3d7045a) (w 0x1aa40fd4de5884e 0x34041b4830104ea 0x314430c46a986d6 0x7d462f4de9863e)) (q (w 0x23e647c852e9bdb 0x17224e8c10913a1 0x1d1c28e8df187e2 0x102a20fc41f0e1a) (w 0x16dc0364df5811e 0x104427a851c80db 0x2f665ec83e29bef 0x191a6fcc2890f39)))) (q (q (q (w 0x85c1ae4dfb81ca 0xd5e1ab81729bfb 0x30622d80c10d81 0x2f126ffc20504c1) (w 0x2ec0298023040a 0x5cc0b8826504c6 0x2f16162866b0d1a 0x2b72700c5b5176d)) (q (w 0x94c5394e038bea 0x8b44744e0595fe 0x15fe107857e91d3 0xdaa6ffcdff1a65) (w 0x2f1635e836d178a 0x39408c80b702dd 0xc0c1a18366816f 0x89c1158645037e))) (q (q (w 0x99413181d703ba 0x2b7a115c6bd0d1a 0x219256fc633094a 0x28c0b24e078316) (w 0x38260a281748147 0x222c46789830a59 0x1e740c388649c17 0x5f46a587e29c1b)) (q (w 0x381c45e888b119e 0x2cea703ce0d10ca 0x4940594b3b801e 0x383e0388e0d82ba) (w 0x219470381830f81 0x11e1e680469c0f 0x103c20c85291179 0x38460c087aa879b)))))))) (q (q (q (q (q (q (q (w 0x27d62f389f509dd 0x16fa709c09910cd 0x15aa4c7cbeb131e 0x11144de4e1583ea) (w 0xd5e11683569c2f 0x7ea70cc6ef1645 0x11142774cf999f2 0x2c8620e8b209c37)) (q (w 0x7ea39bc7370b41 0x1be42774e1d8526 0x104192812e8df3 0x1efc425879b034a) (w 0x2c6c4db8b0101c6 0xf5c46e49b782de 0x10a42984e1f89de 0x1e6c4c18965034a))) (q (q (w 0x2c6c58089b70f7e 0x16c24dbc8871196 0x9940fd4b5f96be 0x440058bc89c43) (w 0x1fc4d68ddc9793 0x300431d8ce2935b 0x1e4467988b89c47 0x1e1c67988609c4b)) (q (w 0x33ce4a38e250c76 0x346c45d863910b1 0x2f6c0e68c649c4b 0x73c7114bdb8656) (w 0x214a713c1d10396 0x239a714c8730c76 0x6e2715c8650c6a 0x186416b8a59049a)))) (q (q (q (w 0x217a716cc810c5a 0x18b2717c8b70c76 0x2192126c5b5049a 0x6e2718c8e30c72) (w 0x21820dcc329064e 0x20da719c8b90c76 0x186271ac8410c76 0x17d47128a5917b6)) (q (w 0x25664ac850097b7 0x187a71bc4451c61 0x219230fcd07064e 0x218271cc8bd0c76) (w 0x300271dc8e10c6a 0x1fc2656ccad0c6a 0x1eaa38bc7170c6a 0x1f3271ec7c30c6a))) (q (q (w 0x1f3271fc7e50c6a 0x22b2720c7e10c72 0x1eaa721c8570c72 0x2272722c7bf0c72) (w 0x2152723c8550c72 0x2bb437649a5934a 0xe745a585bf0b52 0x105c3c846ed8a6a)) (q (w 0x116c28a83750d86 0x35bc19b8b9709de 0xa3c35f8e230576 0x16c40fd873f052a) (w 0x305c5d78229045a 0x1b7437f87330ea2 0x17f42ac87270e42 0xf5c71285bd136a))))) (q (q (q (q (w 0x13ba20bc5470a6a 0x1d0431e8d790896 0x8bc11485b10e7a 0x1bfc3998baf0362) (w 0x14561eb87270e42 0x1afe22582b313e9 0x1c86117822916bd 0x1d0619e8a0f172d)) (q (w 0x1cec39c86510dfe 0xf5c35f8721175e 0x279c23185e093eb 0x2ebc22087351506) (w 0x51c31e87210ff6 0x145447889f50292 0x105c1b883990742 0x14d471285bd0a8e))) (q (q (w 0x1b3c2318752882f 0x168439a89e709ca 0x22cc31d885a89cb 0x52411787408a2b) (w 0x51e0a386be8293 0x110427784e509d1 0x51c323875d0d96 0x156401383990292)) (q (w 0x1bfc47788f10ab6 0x1cd439c86510eca 0x163c20b85a10e76 0x175c2e9856d0c1a) (w 0x204453783e50b66 0x389424d85350dda 0x26d42fe8e291c4e 0x25f471c83d70a2a)))) (q (q (q (w 0x105e31d87cc8293 0x52671781491c65 0x29bc272c53f159d 0x5242c18aff0b66) (w 0x38a47138e25136a 0x2c9431d87908293 0x2ff44be45158102 0x52413a840f1c66)) (q (w 0x38e44c7897c8d7f 0x38944da8c2d1c5e 0x1ccc1ad46cf881e 0x25f41eb84090dae) (w 0x1b3c2d48e33081e 0x26d425c84bd1022 0x126c7138e290d7e 0x253a367c1491c4a))) (q (q (w 0x169a39dc62d0c1a 0xf5c11684091042 0x38bc4be8e330a6a 0x10dc1fa8e39185a) (w 0x38944da86bf0d9e 0x1afe0a483c5081e 0xe541ce87831c5d 0x126c71c84451856)) (q (w 0x26d425e8811081e 0x38cc25c897d07ae 0x38947148e270292 0x1afc28a86cf8a7e) (w 0x30dc1478e228a2b 0x26d42c18c2d03da 0x30dc71146bf9c4a 0x26d42e8828f0526)))))) (q (q (q (q (q (w 0x1c8c2ad47419c4a 0x9b403b81d50812 0x1e0e1268a150e47 0x3172391c72304dd) (w 0x89411b8baf177a 0x25f41eb87830e46 0x15b43068e330a6a 0x38bc3a0873b0baa)) (q (w 0xfd471c853f0d7e 0x14540fd86cf086e 0x52420788f3078a 0x26d47128e271c52) (w 0x156c64984088293 0x1cd439c87650dba 0x38ea21bc535175e 0x14560a488831476))) (q (q (w 0x1c8a21bc3d7086d 0xf5c29a8437044a 0x1afe2698e2a886f 0x18d446d887f1475) (w 0x32ca367c14910be 0x1afc21b886f1476 0x109c64d840f0a2a 0x5c38b47238292)) (q (w 0x268238bc00d0026 0x213c3e187838562 0x1e0a410c63512f2 0x208441b87ab13ba) (w 0x30ac1ca856b193a 0x28d453d8039088a 0x160c65983d70e2e 0x14fc28a86bf0d9e)))) (q (q (q (w 0x326c2ea856d0e46 0x524213840f0936 0x30ac1ce86ce8e47 0x14fc22283d7159e) (w 0x145401c8cb30d7e 0x1c5c65681d1146a 0x524213840f0936 0x36745b088c28f07)) (q (w 0xe452a88ed0e32 0x134c26184cd186e 0x174414782930f06 0x1484207849b0e46) (w 0x30ec36747238292 0x4c00b87ff1696 0x130c51d886b001a 0x17342d4849b09a6))) (q (q (w 0x109c391854f0a2a 0x1c5c27247838292 0x1e0c38b8a350b9a 0x52421387230a9e) (w 0x1afc5a589a489cb 0x28d465984e50d9e 0x16a428a87830e2e 0x109c24d87230a9e)) (q (w 0x312420444e58292 0x18d43cf8dbd04f6 0x10244b882668e47 0x7541168723164a) (w 0xe541ce86cf0ad6 0xf5c4d284451856 0x133428a853f1966 0x103c24d83910976))))) (q (q (q (q (w 0x13940fd8433084e 0x2dca391c1490d7e 0x30ea3c1c71711a6 0x263c43748218b06) (w 0x6404088210d9e 0x34009801710d6 0x10cc207849b149e 0x109c41a84e503f6)) (q (w 0x10b44d486350f06 0x52429085270b7a 0x73c14d8c9a884f 0x1c8c213429b8396) (w 0x10cc272829b0d7e 0x3b441b429b8292 0x3b442744278f56 0x139621386350f86))) (q (q (w 0x1486374899f166d 0x1afc222851507ae 0xe4465984bb134a 0x1c8e0a484cd071e) (w 0x284c1308a0106b5 0x13bc38086fd0d1a 0x7d40fd8145045a 0x13941ca856b03aa)) (q (w 0x16fc5798b230d9e 0x1afc29f84450e46 0x269428a8cb307ae 0xe3c25d84cd099e) (w 0xa6c0a4849b0722 0x8b404789548723 0x52429681771c76 0x139614d85d704ea)))) (q (q (q (w 0x1b4431682db18a1 0x345c3cf472383ea 0x14023c1c7850f0e 0x131438281a702a2) (w 0x11141d980390d86 0x25ac27784090882 0x29946d48d23133e 0x2c0403f86630cce)) (q (w 0x5dc1eb81490a22 0x253e4bc89dc906b 0x25c671d885b1069 0x25c431a88d11069) (w 0x287c1c983e51c76 0x1e0c3b387170722 0x5dc2eb8275052a 0x1c8c0a4829b0a5a))) (q (q (w 0x13940fd828f195a 0x32cc2eb85d30436 0xf2c56744e58536 0x1392391c393146a) (w 0x1c8c28385b3028a 0x1d9c38b83910292 0x2692272ccb30536 0xe2426086cf0dda)) (q (w 0x14fc65984e508ca 0xa6c24d87671c76 0x1c5c0a486bf0722 0x72c0e78cac8723) (w 0x1bb46a644e583a2 0x34435882110de 0xa6c24d8a3b0a2a 0x5241c884c30d7e))))))) (q (q (q (q (q (q (w 0x211c18483648a2b 0x2532367c85f0f76 0x1af437586cf1276 0x275c27787010df6) (w 0x27041eb834d05a2 0xd0446188a911aa 0x1b4450b88488d9f 0x1bc409d81d50ca2)) (q (w 0x11142df87df1372 0x1bee1ce83410dda 0xc2407182f9107d 0x1af437783650912) (w 0x14d42ac87290e4e 0x1bec45588570f66 0xb441a68341073a 0x1c643768d9c85a3))) (q (q (w 0x18b470086cf05a2 0x15b410d860d0c26 0x175c2e9817704ea 0xe1428385b316aa) (w 0xe429f851511da 0xe4426184d70ece 0xa6c0a4849b0d7e 0xb4631c88d68537)) (q (w 0x111424d8521090d 0x130c72383d71c62 0xd9614d8149134e 0xd92168c2d110bd) (w 0x39142618e4701d6 0xa6c0a489a709ae 0xd960c18a188293 0x52614d81491c85)))) (q (q (q (w 0xa6c0a4863911b9 0x14aa0a4c14910c2 0x13aa14dc50b0346 0x267c58d87ab0d26) (w 0x2bcc37886e90cd6 0x4e4429885d088a 0x52414d8e411c62 0x307420443919c4a)) (q (w 0xe5c375896b090e 0x26b43328667073e 0x390228ac07f02e6 0x5dc0bd852b0a16) (w 0xe443c3841d0a2a 0x1fbc42d8e250292 0x3654430439190c6 0x14ac0d08e410a43))) (q (q (w 0x263c16884d91306 0x2174712841d00fe 0x1eac718886310a6 0x3e441b814901d6) (w 0x260a168c9a70722 0xb443c386ab1552 0x5241c880eb0f56 0xb46429885d1c4a)) (q (w 0x5e4075881510c1 0x13c44c18aa91c8a 0x389414d885310ba 0x38dc47e43918292) (w 0x391458d8663133e 0x390409c83910d56 0x217471281490536 0x1484431439190a6))))) (q (q (q (q (w 0x13aa26cc3910f0e 0x1b0c09f87050a02 0x25ac20483d514ae 0x11f41cf84eb933e) (w 0x5cc4d686630cce 0x391407584ab0942 0x5dc26c8e410342 0x389468d81490a56)) (q (w 0xb4442887ef10b6 0x1e1c03f8863083a 0x11f459644ab8722 0x5ec09c8b211772) (w 0x12ac278850b1c82 0xb441c8878700fe 0x1852168c8631c4a 0x11e41e083918c46))) (q (q (w 0x524255c9830a06 0x391c429885d1c4a 0x218226cc9a705a2 0x5bc333896b182e) (w 0x125424880e3072a 0x14a420782d11c8e 0x52426c852b02ee 0x11e2290c1391c4a)) (q (w 0x1e1c5908693872a 0x218c429885d1846 0x136429482d11c8e 0x1afe09c8e250292) (w 0x7ec0fa8c5d0fe1 0x38c047883716e2 0x19ac0b7817118de 0x69472288fd0e02)))) (q (q (q (w 0x315c3478451014e 0x4e4290843b0d7e 0x14a44d382d11c8e 0x52426c852b02ee) (w 0xf5c43042d19c4a 0x1e1c0bb88631632 0x14ac1688e410346 0x514712814909b2)) (q (w 0x307470f42d19c86 0x11e4723839f072e 0xe544cf896b0812 0x2ee457b86630cce) (w 0x315c7208bf900fe 0x221c35581a10f36 0x18e446588c9101e 0x5dc294840f05a2))) (q (q (w 0x390c71281490a56 0x11f425084ea89b3 0x377428a86630cce 0x69c075807f02a2) (w 0x2324442880f1a36 0x14ac0bb8529081e 0x39147218e250292 0x1e6c1cb839f09b2)) (q (w 0x387a1cbc2d10c72 0x38dc58d8663133e 0xe5c14d8e4117f2 0x38940a482d10c72) (w 0xe5e26c8e451c86 0x38dc07589871635 0x38940a4829b1c82 0x1e6c07589ac873f)))))) (q (q (q (q (q (w 0xb4431c8397073e 0x14ac0bb8529081e 0x39147218e250292 0x103c5c7439789b2) (w 0x1e6c721852b02ee 0x389429482d10c72 0x1a4385439f8292 0xf8471689d1152e)) (q (w 0x17d4347814b17b6 0x28404e84291846 0x232c44389a70536 0x38940a4852b0a52) (w 0x315c349839e80d3 0x13641cb889d00d2 0x52429482d10c72 0x183c62f40699c4a))) (q (q (w 0x267c54088dc8143 0x2fe40be89b70cc6 0x13c44d381491c8e 0x390c16886390a06) (w 0x3894034850b1c82 0x221c2558e24872f 0xe5c16886391196 0x1a60348149134e)) (q (w 0x21aa168c62b1485 0x316c30a43978e5a 0x25b4670439f95ba 0x30c430782d087c3) (w 0x52468689a3149e 0x1852168c5f50bee 0x52430a44a18bea 0x114e61f84528957)))) (q (q (q (w 0xe846bc44d98bea 0x156447888ef09de 0x17cc3b286ff0eb6 0x16843a987350e72) (w 0x115c15d8e390a6a 0x160c1c98e231c5e 0x1a42b6858d0b1e 0x26d42fe8e291c4e)) (q (w 0x1d4a275ce3307ae 0x14561eb8535148a 0xf5c29a873709d1 0x34441886f1a9a) (w 0x173429484f11306 0x14862d4854f0b1a 0x1a4e57f8551149d 0x1afe2ac8b2709dd))) (q (q (w 0x1dac5f58b130f1d 0xe742ac87270dba 0x357442b46cf8a6a 0x1c5c1f0817709e2) (w 0x52403489b509ca 0x10241eb8e3a8dd3 0x2ee4376c66712d6 0x1fc1f081771966)) (q (w 0x14a4207871709ca 0x1bc64da80690292 0x1e1c3e6807f0dd2 0x1c5c1f081a50342) (w 0x26d40a4806909ca 0x68437887e48df7 0x69437d86350f3e 0x1a4272871707c2))))) (q (q (q (q (w 0x38ea378c9b50292 0x13c465981391b52 0x1e7c3f2807f0de2 0x6840d286fb0c6a) (w 0x139438b83e102ee 0x1bc60a48069136a 0x36a431a81390fc9 0x32140fd808f0dd2)) (q (w 0x69c23c8e3b0782 0x140c28589831966 0x1c5c1f0817709e2 0x52403489b509ca) (w 0x1bb44a046e98de2 0x1c5c1f0840f02ee 0x1ba40a4852909ca 0x1e1a378c069136a))) (q (q (w 0x32ca37dc79f0c6a 0x10cc37d807f0de2 0x1a44da86e90a52 0x68471f46e98292) (w 0x5cc5dc80eb1c7a 0x1bb4378c177136a 0x1c5c1f0840f1966 0x52403489b509ca)) (q (w 0x1f92376c6e9134a 0x38ec6ae8a810c6a 0x32cc3788663133e 0x1bb429484f10a16) (w 0x139438b83e102ee 0x26940a48069136a 0x189c2eb44e58dd2 0x1bec21982950a52)))) (q (q (q (w 0x1394047807f03f6 0x13960348149136a 0x1d9c4c1862717d1 0x1eba374c06909ca) (w 0x6438981a51636 0x1ba40068013002e 0xf5c27487010cd6 0x1a427284d3088a)) (q (w 0x1ba6292850b09e2 0x1e3c4c1858d1909 0x7ec3b386e910de 0x1394034808f00fe) (w 0x122a374c5250a06 0x267c37584ef02da 0xe743b586d70db2 0x30ec56d46d987ae))) (q (q (w 0x1b643cb85830ddb 0x10cc03f878f088a 0x1ba4294840f085a 0x134c23d81490a7e) (w 0x1e62374c06909ca 0x1bc6294843300fe 0xa5412288831305 0x1fc0fd87670f32)) (q (w 0x1ba43788525011e 0x1ba603484e50292 0x1bee00980170031 0x1fc3ca878b07c1) (w 0x524374852f0866 0x18ec3c346e980d2 0x14d435f47018f22 0xf5c0a28e39088a))))))))) (q (q (q (q (q (q (q (q (w 0x38bc2b68e33073a 0x13940348a730bb2 0x1b642228e388d7f 0x12e47018e2f1c66) (w 0x1c0414a86bf081e 0x25f4047807f03f6 0x5243748e271c52 0x38e235fc4e500d2)) (q (w 0x38bc719856d086e 0x12e42fa8e030c2a 0x38a47138149081e 0x1b66034829509ca) (w 0x16d42d9843b09d5 0x17642eb8c5b0b52 0x38a4034814914e6 0x1c0414a86d909ca))) (q (q (w 0x2044047807f03f6 0x13ae35f806912fa 0x34344c1858d0721 0x174421b46d9872e) (w 0x380c30a87970ada 0x1e543c78a4f0bea 0x10cc04781fb00fe 0x1b6429486f1081e)) (q (w 0x1afc27584d3072e 0x10de27280690292 0x1852275c82d0bb5 0x60c42c46bf9a0e) (w 0x44236cc96f1b32 0x88c098812f0062 0xa64194803f12be 0x343a018c58f1946)))) (q (q (q (w 0x206c207866712d6 0x22a444c88470a52 0x52465184371c5e 0x1f2a088c4e500d2) (w 0x38d409c852b0342 0x206c0b88c3319d2 0x524651843702e6 0x38ca098c4e500d2)) (q (w 0x14a44be86e987ae 0x25ac5f5840d081e 0x5241ce81310cce 0x14fc56a4131886e) (w 0xe409881108de3 0x4460a484e50de2 0xf5c0b989ab0819 0x25f471a8e3301d2))) (q (q (w 0x11e4618896f072a 0x296430e85f50652 0x72c21b81110e5a 0x524034858f1946) (w 0x85c275411189ca 0x1cb41e8861d16fa 0xb42098c6f10b1e 0x102444d897d10de)) (q (w 0x103c0b9866712d6 0x85c19485db19d2 0x10dc52c861d0c56 0x4c43788ca30b1e) (w 0x52403484e50222 0x38a42858d828223 0x4c6034814910a6 0x251c65f80310db1))))) (q (q (q (q (w 0x5dc27280690292 0x4c41f042d18222 0x4440bb82d10a56 0x44603481490396) (w 0x52471481310a55 0x360c42e413182ee 0x52429583e10a16 0xb46098817700d2)) (q (w 0x388c2da82970ba9 0x1a40a4861f0653 0x1b644a3811109ca 0x17d41b1461f85a2) (w 0x388a1b1c5b51896 0x187c2c683631456 0xb444a38cbf0db2 0x139403481490262))) (q (q (w 0x14d458e41318222 0x250471c85a90cc6 0xd34719862d07ae 0x38bc168ce231a0e) (w 0x1a42c6858306c6 0x4c4088843709ca 0x1afa30fc97d1c52 0x187c19486bf8292)) (q (w 0xca608884e500d2 0x9d43a08cf303f5 0x388c2da85d30baa 0x44427280690d7e) (w 0x2042194c32912fa 0xf5c29a8c5b151e 0x312c71984d91c72 0x38a421b81490b6a)))) (q (q (q (w 0x38bc2c6856d12fa 0x139403483290b06 0xca42c18e2f05a2 0x44421b84e500d2) (w 0x1c82168c97d0262 0x16842d38b6b11e2 0x1ccc3b283a1028e 0x348c6d48a650a6a)) (q (w 0x51471c86630cca 0x16f471983d719b2 0xb444be8131086e 0x1a42c18e2f0ada) (w 0x105c4e7414789ca 0x2042194c97d0272 0xe54277844508f2 0x52471c897d14ca))) (q (q (w 0xca40b88663133e 0x1ba4098843705a2 0x13940a486150bea 0x13920a3c14712fa) (w 0x36a471942d18956 0xb442c68b5b0652 0x4c421b84e500d2 0x13c44be8e291c4e)) (q (w 0x188c0a342d1828e 0x1114696414785a2 0x2b9453680390a6a 0x187409083250602) (w 0xa5c14781a703f6 0x13ac70284f10a16 0x1634216896d1862 0x10dc0a483830716)))))) (q (q (q (q (q (w 0x13940a384d30262 0xb461eb8069039e 0x4c00b8b810e25 0xca62858983001a) (w 0x102436f866b1281 0x10dc0a48529081e 0x105e1eb81470262 0xb4420b84f10651)) (q (w 0x73c0a38131086e 0x260c5278be885a3 0xb4444184e50a06 0x1a40a381cf0b6a) (w 0x198c59f88488653 0x34f409c8bb9064a 0x18b40d387df0682 0xe2c2fa84331896))) (q (q (w 0xf841948c310a52 0x73c2da82d11106 0x134c09884370292 0xb4603484e5028e) (w 0x1c64194c2d71345 0x220c61885f50c5a 0x173461a8718882f 0x12ac68684168957)) (q (w 0x343452744178a52 0x231c5f483928957 0x141c28188830956 0x258c1c944ab882e) (w 0x12ac2a7862b1106 0x105e20b85030a0e 0x30c427881451b51 0x140c56644ab8a9e)))) (q (q (q (w 0x1a427281470bea 0x148428a44eb8292 0x20841cb887f088a 0x105c2d484eb0956) (w 0x4c40a384d305a2 0x1a427284370222 0x51453244ab8292 0x20841cb887f073a)) (q (w 0x1b5c3a88b3289d7 0xe74547840d0ada 0x145622283d70a6a 0x14860a286f91281) (w 0x187e56e8e030d25 0x10ec222839f0071 0x187c46185f70a42 0x134c20b83d709d6))) (q (q (w 0x10dc088813105a2 0x1a427281470956 0x2b1453244ab8292 0xf5c0a285210072) (w 0xb4420b84ab0a2a 0x51c26981110262 0x524272843700d2 0x14a4207840885a3)) (q (w 0x36a433384f112d6 0x250a20bc3d702e2 0x2a9c2fb85290652 0x21bc45384e50bee) (w 0x524034814705a2 0x260c2928be88653 0x36742da88a707c2 0x51c43781110652))))) (q (q (q (q (w 0xb440a4806909ca 0x335c6758496886f 0x1b3c69e81211122 0x15b42e881a71156) (w 0x12843c78c4b049a 0x103c219842d0bea 0x22a421b85291862 0xca46ce85b50c3e)) (q (w 0xb4443788a707c2 0x444098814709a6 0x1a60a4806909ca 0x1f5a088c4450915) (w 0x48603488591012 0x4c62f189e70ee5 0x15620a3c27d0c99 0x27844a441498736))) (q (q (w 0x296a126ca771616 0x1bbc24542d18306 0x10de13e8b0a8653 0x1dc2250c89b0811) (w 0x101424544ab97a6 0x7ea202c4ef02ea 0x29da245c0e3178e 0x2e7c6e544d39496)) (q (w 0x40c4b344e598d6 0x1a4497403b8076 0x145635a892a89d7 0x2ca292c5870bb1) (w 0x5722c3c0710856 0x23c5e2462b81ae 0x38623a80e08d27 0xa760e481cd0539)))) (q (q (q (w 0x11d630a8de30c39 0x2caa35fc78d05dd 0x36ec13646cf8682 0x1a4c31746d784de) (w 0x1ba631c84368db3 0x260c26ac4d51551 0x161460a46f98d56 0x2d222c2c9830a06)) (q (w 0x6842724701841a 0xb8e1718d1889cb 0x174c13a856d1215 0x2045e247058bae) (w 0x134e1eb84d28e17 0x23f2389c8a1106d 0x11143e34717938a 0x215a38cc83f1092))) (q (q (w 0x1b02391c0691272 0x2bbc05f845900a2 0x7437f8c7b1062 0x2a4c497899502e2) (w 0x246453083b9026e 0x1166568885e8773 0x13c00e822913f9 0x26545498171067a)) (q (w 0xcf63b8897b125e 0x1c9e24e84a30d95 0x1ca635a876114f9 0x27f239ac39d1541) (w 0x82c00d82430592 0x46c1b680b70232 0x130c1e8401b82e6 0xf5c58a40b7957a))))))) (q (q (q (q (q (q (w 0x4663cd88dd079e 0x1f8208dc17d1011 0x2f744df420b82fa 0x6e00d83688593) (w 0x1dc21e8c49b1445 0x308442b473780d2 0x2c8c61984888e73 0x1c8e39c87228e83)) (q (w 0x1d4e433817d0fc9 0x1d6e4268e071035 0x18f23c1c1451159 0x16d44ea47c780a2) (w 0xac45564811838e 0x98613e8260902b 0x3b424486951999 0xd146bd81708913))) (q (q (w 0x19ac07a8303060e 0x18bc4ec8b0b0eda 0x1344617469580d2 0xc2418587c111ce) (w 0x20b644588cf0602 0x356c19d83430c85 0x34ec3e9483182da 0xa9c4188a93151a)) (q (w 0xa9e034862f0ca2 0xd1418380850116 0x1ad41b5836d0d2a 0xda23e9c0690ca6) (w 0x80c10482eb0662 0x67c614483180d2 0x21ae5088434906b 0x14b244cc1a114a5)))) (q (q (q (w 0x28a44dc50b0342 0xa3c3c040a3814e 0x22764f385e28f03 0x7f2098c5350261) (w 0x1a45f841fd9a22 0x242e4e588b69143 0x2e7c58381a30d49 0x4461ce81108d4b)) (q (w 0x22bc49ccbe71155 0x11522f2c5e5088a 0x291c30c893b88d2 0x258e2668cec9293) (w 0x22ea1d1c3a31169 0x251a4b3c3cf17e6 0x2bd24b6c1770152 0xbe24b7c8b907ae))) (q (q (w 0x35624b8c0e31726 0x23c6ae497d9a1a 0x263e20e840a930f 0x1e122bfc3bb0afd) (w 0xc944b049a180fe 0x2696410888692c3 0x11bc4ef8a4f09b9 0x326c5b68c2f14e6)) (q (w 0x2ffc0f5897488df 0x1376099815c83d7 0x215a4b8c9711525 0x217c42a88651202) (w 0x4c4432490190c2 0x4c6034886110be 0x269e1c989df1861 0x370a4d4c58f0bb1))))) (q (q (q (q (w 0x1fc3cf49ab8a9e 0x1f340bd8786935b 0xe34122417b949a 0x26d618e8a5c848b) (w 0x2cea4dbc6391a01 0x18dc60649b98026 0x272e3968b8c938b 0x24fa04cc6330131)) (q (w 0x18dc20f46338712 0x187e410861e883f 0x2aba49fc7671461 0x30ec56749cf8e5a) (w 0x27763968c5a93ab 0x349a388c6370e21 0x1a470949df9876 0x27f60e98bc893eb))) (q (q (w 0x1c0227cc1b109f1 0x18e432647018a8a 0x17e631885f88c9b 0xc2021c38b0085) (w 0x16cc39d4031833e 0x1aa631c86a88e77 0x383a060c3750181 0x11ec3a04a01833e)) (q (w 0x108e1ba84228e83 0x2baa435c38b10d5 0x6c4390463b8c76 0x90612088e88e43) (w 0x13620a3c639028d 0x18d438244d98c1a 0x1c16034836a8c6b 0x18ca04cc5fd0131)))) (q (q (q (w 0x18c46d94633871a 0x24d6034893491d3 0x34fa35cc31f0d71 0x10c402146378c6e) (w 0x21ae1c7886a8087 0x1eca250c4a11b81 0x337c58b4a0f81d6 0x3ac3dd4a119146)) (q (w 0x29dc39289ba942b 0x13ac36e84a09377 0x28443c844a1811e 0x1d442f289c09423) (w 0x4240e145e58956 0x3a441f49c18216 0x16c0b24a1f8f66 0x2ed202dc14f0296))) (q (q (w 0x22b20a5cbad0436 0x321c3da41198232 0x2aea511c8a31082 0x17c0a74a3194de) (w 0x284650888b880bf 0x252521c06306f5 0x3552522c009001e 0x58465f41898312)) (q (w 0x23ec5c34a4b82ee 0x23ee4d888bb117e 0x23924d8cd6b10cd 0x293642588630616) (w 0x228a1dcc4f70771 0x334c3c3496f92de 0x58a52ac06910ae 0x57a02cc05900be)))))) (q (q (q (q (q (w 0x15d4380405b80b6 0x1e0614987808aeb 0x6fc3f4831506d9 0xd861b086c90d96) (w 0x14f42f382a51325 0x3e4423453d8a66 0x11b4479875694bb 0x211c07687ba8eaf)) (q (w 0x1e42532cac7090e 0x64c3eb88590322 0x29b651d861c8327 0x26a253ec04d0035) (w 0x8ec27c49a98526 0x2a0e19d833900a6 0x9dc113834517c1 0x142421786a4951f))) (q (q (w 0x308c219886a885f 0x21ae5838c77146a 0x142c14d8a531465 0x209e413862c9467) (w 0x34f254bc6270ba5 0x214c37c4aa7864a 0xf1c2e883e29553 0x16ee56585ba955f)) (q (w 0x1ebc1cb830113e1 0x36945158b311076 0x21bc0e987d10e0e 0x260c0068013002e) (w 0xd424f8c4f10a16 0xb5c15181d30d4a 0x86c2a6860f0c5a 0x74c61182a286a3)))) (q (q (q (w 0x258c294821b0a9a 0x15344f883511662 0x74e2c485830436 0x229441f87d310ad) (w 0x3472151c7fd10da 0x1bdc6688a5500fe 0x3654424435180d2 0x1a9642587cb0f0a)) (q (w 0x5141a88dd719a1 0xd4615186a500d2 0x25841928ded155d 0x73413a81a706a2) (w 0x29c14f8177038e 0x27c65858a548d4b 0x9d4557861d0602 0x2844ad4abb80d2))) (q (q (w 0x14fc0e38abb03ea 0xa7c0e6838f0bf6 0x291449d8c1e8143 0x15ac139802f075a) (w 0x203c3e98862875b 0x1c4c2e5871f1192 0x29dc3b989e10dd6 0xeb45d9847919d2)) (q (w 0x28423a856d155e 0x71c13a86a50342 0x5dc207853f0496 0x7341c785fb0712) (w 0x286053829f00d2 0x29dc585896b1679 0x284295424b8072 0x94412985290c5a))))) (q (q (q (q (w 0xf1c3bb8c4e8143 0x23821d6c1cf038e 0xf1e4308849141a 0x14a429580a718ad) (w 0xcac0d083508d4b 0x9d435285fb14da 0x5dc0e781c7039a 0x2841d6852b014e)) (q (w 0x944129862d0a52 0x2df4180824a8657 0x7342fd839314da 0x315c034840f039e) (w 0xeb4195829f12b6 0x14fc31682750142 0x14a429580a702ee 0x1282050c25104a6))) (q (q (w 0x25ca125c1fb139e 0x158c2b2839503aa 0x10b423481fb0496 0x28461885d1051e) (w 0x14fc31681cf04ea 0x9441298529081e 0x92e0348b668143 0x220c61d887f0a6a)) (q (w 0xa7c2e88438853f 0x21bc4458397088a 0x29c0508383070a 0x18b42f485290a56) (w 0x214a050c25104a6 0x5dc13a806918fe 0x73c1c9850b0fa2 0x162405085030a0e)))) (q (q (q (w 0xcae0348926853f 0x259414f852f081e 0x140c13a861f0b12 0x94c2b680a10a0e) (w 0xeb62b68b28853f 0x13a4250c99f0e6d 0x1a9627885d187ae 0x385a3bbc4450142)) (q (w 0x1f7c09d892780d2 0x284278850b0eee 0x15b403489ba8eef 0x22ac14f88a90a6a) (w 0x1bf453f47778eee 0x32e41468cf88dfb 0xf5c37e896b0ed6 0x1f8c45788e309e2))) (q (q (w 0x236446f80a10a16 0xeb44c1858d0eee 0x73c05084f1053e 0x1dde23c889e8dfb) (w 0xf0437e84790071 0x73c14f83ad1306 0xa7e050850309e2 0xeb60348b0b10ad)) (q (w 0xa7e050829f0721 0xef4297817713e1 0x266c24b89830df2 0x1a451f89e9020e) (w 0x28413a8301039e 0x1dd41a84391853e 0x1a120d3c177034e 0x7ec5608d31130e)))))))) (q (q (q (q (q (q (w 0x9d40d3828d0df2 0xe4428584f1038e 0x11e41e08a970786 0x1af45be852f02ee) (w 0x1cb44c18b7f0c5e 0x140c14f8069039e 0x4a2050c1cd0142 0x260a0d3c12f05b2)) (q (w 0x260a14fc85310ba 0xd4628587db0fa2 0x1c5a1c8c4450fed 0x214a1e1c069101a) (w 0x2afa342c7d102fa 0xf941c046fd8bd2 0x1ecc18488568703 0x20dc0c387848e2f))) (q (q (w 0x215c0c3878e8eeb 0x20360a2883e8fb7 0x21944718d530f39 0x1e6c0c38bc492cb) (w 0x232444280691a22 0x1eca4b9c863101e 0x224442b88b10382 0x28643d541c180d2)) (q (w 0xda44db8a4c9123 0x284c2d0498780d2 0x215c43083d714ee 0x1a541a549bb80d2) (w 0x9cc13a86b100ee 0x754102826d0cde 0xb14112822903f6 0xcfc5708ccd05e2)))) (q (q (q (w 0x19944bd864b1b6e 0x1f643e78c990cc6 0x1f7c66b87d50f8a 0x1f3219fc7e30562) (w 0xc940fc46638632 0x2e41608b0e83f3 0x54c1b4836b047e 0x2e632f86bd02aa)) (q (w 0x54e09d8347153d 0x5565308c8d1235 0x1e8211fc0ed0e69 0xed436542c18cc6) (w 0x2e7468586428cbf 0xaba331c303060e 0xfbc2d042af81e6 0x8142ad43ef87ce))) (q (q (w 0xfd4539420f841e 0x2ad40c74665985a 0x1ed40ca87aa831f 0x66c3d246b18f42) (w 0x6343eb418f831e 0x63e358818f10b2 0x246a358cc1b1091 0x8b449449e9894a)) (q (w 0x1a46038a9093e3 0x283642b886107ae 0x2f8c616821119b5 0x116110804494ff) (w 0x88643181870f35 0x214c3c384e51c21 0x1e542724aaf90ba 0x61c3cac77b0f16))))) (q (q (q (q (w 0x246a557caaf0306 0x1c2a0ccc41b0332 0xc64474470b84f6 0x233465a88949577) (w 0x22562a48543114a 0x34222f2c5e50ee1 0x18ba562c92f1236 0x246414acb8e16)) (q (w 0x2b3e18e8cee959b 0x1cc12b83f902c1 0xfe61808ab880e7 0x125a388c27d0e21) (w 0x359c42e4035806a 0x5dc29789fb15ab 0x32fc0bc84c502f6 0x2b6e0bc810713f7))) (q (q (w 0x2f1a517c1c9145d 0x87c64f4ae5820e 0x40c566421f8aca 0x1e84074833e95d7) (w 0x1e641448860867f 0x32dc0de8be295db 0x2bde261852e837b 0x1f7a4a9c953139d)) (q (w 0xcc36d4aff9ad2 0x14fc2708c050012 0x138636a8bec8067 0x6c40da8baf1015) (w 0x58c02e826e8dab 0x26e600789b900b2 0x5cc0b7807b1a75 0x21ae0d1886a80f7)))) (q (q (q (w 0x172c22d83b712b1 0x278460b8b9709de 0x24bc53b86dd0dfe 0x29dc4f08df107ae) (w 0x256649786ff172e 0x28cc282806f18c9 0x142c2968b071846 0xfdc58689588a0b)) (q (w 0x14143ce84390512 0x222c46788cd1112 0x238c2888151115e 0x103c529886500d2) (w 0x239a4acc50b0a5a 0x1e7421786f91bde 0xd041b583690512 0x238c44588cf12b2))) (q (q (w 0x18bc35e88651c0e 0x1fc60c495980d2 0x68c3ce8cb91467 0x1a449786dd12b2) (w 0x21924acc8e3115e 0x35ea529c1a31bf2 0x3ac39a4b0d9742 0xeec2088574961f)) (q (w 0x246c165824308c6 0x2e645858917123e 0x1a444488131656 0x219418c819b0a22) (w 0x35822bac7c1096e 0x2e8c32486c91bbe 0x2cac13b82790686 0x13d4184819b189a)))))) (q (q (q (q (w 0x2334444881309e6 0x2c5603488651066 0x19240ef82bf05d5 0x9e453986cb11b2) (w 0x103c208827504ee 0x239c25884b50c96 0x1dcc48c8c4d1656 0x2224409857514c2)) (q (w 0xc2421b88e3119a 0x21943e0819b1066 0x22bc3e08b1500d2 0x107c1a28360962b) (w 0xb7c32983110d6a 0x2224409827d086e 0x66c0348833119a 0x12dc25a84b110ca))) (q (q (w 0x13c424d894286c3 0x12e448c891b0bea 0x9d41a08dc5081e 0xc8c1b68a0b0d0e) (w 0x222c4678301063e 0x194c35a88650336 0x3644560441f80d2 0x15d4473841f0d0e)) (q (w 0x1f0458a884d0b7a 0x160412d8c54886f 0x28c439584d3113e 0x176c39d86730b52) (w 0x13c4279841511b2 0x298448d8a9b0972 0x126c29f88df0bea 0x22242c78ca30c2e)))) (q (q (q (w 0x1d9444588cf119a 0x24bc4b48df70ee6 0x9d447385bd00d2 0x96e432883304f2) (w 0xaec2f8835b11bd 0x204c1a0825b086e 0x239c20f8a771426 0x25a46fb85bd0aea)) (q (w 0x2134034819b125e 0x9d43e088af162a 0x2194419827904ee 0x246c2798b5084b7) (w 0x2e8c3248ddf14c2 0x9e412d83690622 0x2334444881304ee 0x25a46fb86530d6a))) (w 0x1f040cd8833125e 0x96e03488af10ca 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,282282671486287042300231286798),(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(13,239478555724340992991440336951216474191485872852090890),(20,109412682498185),(24,75264524574524632911257745),(25,127007955804326),(26,69521204589650608743833750),(28,1753174),(29,6752269527285920596103),(30,65289410570967669760229511),(33,596752388456989396940082192529),(34,128102769434758),(35,977373488317800582),(36,9150620989088540393569),(37,14362787926),(44,66497856761722834556936331),(45,8117414157133615890578),(47,10403070095),(51,584374197137547170308611612812),(52,129),(54,72845898136035275971076235),(57,507612242114560930430376452250),(61,117578587792389118355488785),(62,1288108665379086368),(76,1035928528602734689),(80,1013428677844017325),(81,66498631664601462463430801),(91,75264118786712700137832642),(92,39553315463145642715806163736004528017219766165530),(96,2028471242300489109506482273075206),(97,8117414157133615882380),(99,74962256289190918019350625),(100,1035946121862725766),(105,116010826260627),(111,544757697290793403921059741836),(112,995394484165582994),(126,118477903405421912725274630),(136,12618090917005437362198),(137,614083246406513842272831848534),(140,8855085735306087104538),(141,1441222253865271325),(144,11806925099258993901600),(150,65289853522526062416937096),(152,126451622346802),(163,34155991687204313848209440),(164,13208337187768711700553),(165,1040455770481967273),(166,3383607),(169,576510784444907549),(170,5756032739718975914016),(188,10470228001),(189,10470162465),(194,123155504037921),(196,70375254491153),(199,1008892088639225889),(201,123155772473377),(204,576514084523155473),(211,7969808679346279465096),(212,554660008236408864685138469000),(217,203417369329699),(219,7158165463545855164550),(220,9187505471138766872729),(221,136351119769643),(222,75264524642111064458494120),(223,14905419600110310195234),(224,13873068553795116367962),(225,873793445264703622),(226,873797843311214726),(233,616565474784699833593200255148),(237,13208413748962376736809),(240,2089335797133173826439968242941962),(242,10846928735012546469894),(243,10847144907794660253702),(244,10847144912192706764806),(245,8412539555311223431340),(246,1121523315976298665),(248,127008761110697),(251,1040455770549117063),(252,1121523313090437255),(253,1425454),(254,1360219038525284394),(255,1035927981128999046),(261,1080949679992610849),(263,1612345298024603689),(266,1049435481946030249),(268,594274089419844137426158207116),(271,9150666051479267647654),(272,131951059927073),(277,589390329183402365469957920360253899292686),(280,10994736874783114616842),(281,571997214079711165617330774162),(282,11678351531),(283,11544125578),(287,4722830402015614918681),(288,1639370192847233067),(290,1121528813467541680),(293,63779392733266),(294,316949224232465717916732882976),(301,72844200783345924304543793),(304,11142342363015744405542),(319,95667176218673),(325,2271877479334687806636249575604240),(333,123709554925713),(334,131953543487662),(335,123709890822208),(336,126451555524672),(337,100061598318624),(339,136123914217833421882641177194563043934214),(343,1396163716931960851),(346,111230326070596805665177648),(348,12081062034),(352,702645112874147868),(356,8523413676186657964167),(358,126034796609696959604080660),(360,1288077326546059289),(362,104576326557677773400432651),(366,4722884453457749278807),(367,508942496047685664),(369,59822521210098784730594229708680224808),(372,75264524628598618993475744),(378,13355960682153648021546),(381,828762948696719399),(391,136349642858551),(404,1932092074401251350),(405,62129386946608),(410,11142108166489272180750),(414,174242352316368503129206535781290741022738),(415,702645108444758044),(424,123709890822172),(427,3947819430396628746254),(429,1630362445917413423),(430,101167352111273),(432,52592479519845265057693721),(433,75264524502480783842451601),(434,1288077326546231321),(445,1663114),(448,14795212040019890470978),(456,1558308700170182743),(459,14497112150),(463,75264635367604908268863682),(465,15369764897),(466,1121523315976626377),(470,49481781739552),(471,126457260597382),(476,316942876781625930255452864541),(481,5838995482),(483,96723215973956401953636384),(486,990910672928645201),(487,131951059804241),(488,108208048162776981355307078),(495,12175328519691929477130),(496,8892357587952599580832),(497,1080992019110232232),(503,1630361895557537869),(508,109413688991801),(514,856757880895007686586844528662),(523,68010046828697923658924046),(529,2332724718724998253256490438705158),(531,819738700904136727),(535,75264044999724857205956753),(550,12470404365078758055954),(551,34458149440711615975153682),(553,1035946675779821768),(554,14228807826),(556,108207346902780901425987648),(560,931043344366741608341088698420),(562,614091105752709608941368705218),(567,616566985868110797346587410584),(570,9187523502580377649304),(572,118761685942470),(580,34759864332729215900639257),(581,1040432681273638935),(592,347),(595,1008889887065841751),(597,576524531696025650),(598,1117015867252736089),(604,8892357580805304238225),(616,9187505488733100589209),(617,576520133112717354),(618,123708548259985),(620,9187582058724603879624),(621,9150634522432981614804),(622,8117288054694178029595),(623,1085494517279621265),(624,12359895052267089690641),(626,8892357587951122882713),(627,7017998479299053705291418459914246),(629,428),(636,262473513392659557448776220682),(637,123314123386407213708361757),(638,8590688323),(642,594280135930609200676377698449),(644,75264044999732556069077149),(650,15200626059232449781792),(652,132506990485703),(655,16616688715104353277841031299877453839),(656,409872651033772046),(658,1085494517749383337),(667,194620672491619),(668,194621209362531),(669,194621209395299),(670,111834013960417611940257874),(671,227),(682,132506990485680),(691,8892393620597372199057),(700,1666395641519685651),(701,1288079524898275353),(702,13282160193960348811304),(703,297137347494756763937762803746),(706,72846304054487886520139952),(707,72845344589573134576918664),(712,1013428677374443634),(713,1117024664621220008),(714,1117020816129196200),(715,136355885293748),(716,10469777441),(727,32947139713123221101887532),(728,1639371844329504812),(733,1080994217798074540),(735,12618090917005437370455),(744,58830046847058),(750,1085494518957547718),(754,8486078798438089809970),(760,33853944681719847509622818),(761,1675405039931916340),(764,544997684231667760),(765,136355885252788),(783,9187564045975429062872),(786,136904768463032),(789,66496823744058005826723980),(791,3539072),(793,118210990121095),(794,596758433233301089616807788576),(795,62128917250080),(797,36574175444400737622622240),(798,14351864145614343323654),(799,96218408665226),(800,14499438098204019736582),(801,14315123789751604543522),(802,14942159955973048975366),(803,15089733908562725388294),(804,15089887040847405711394),(805,3449143),(806,34155991687204313848217632),(807,5755600349620567539726),(808,3547451),(809,3383424),(810,3514641),(811,166029410197518),(813,3514649),(814,1414189110893363247),(815,123314123350373469155549250),(816,3383583),(817,7870322672226120318008302663680034),(818,1121528813870227632),(820,70371898556442),(821,3547423),(822,14499591230488700059682),(823,14647165183078376472610),(824,14794739135668052885538),(825,14499591248083033849922),(826,3187043),(827,136904567431383),(828,3186983),(831,8560329705972183711912),(833,3383599),(834,13087506465),(835,98967590600818),(836,2482304),(837,963869287847886934),(838,3547439),(839,1121528264047395029),(840,11437526296992653131814),(841,8782600301256811104263360223658016),(842,247607957531424150313515614222),(843,19940752691209069401735408180477222959),(844,569520124632306155255121707055),(845,117657945169943),(847,3547447),(849,576519582752784426),(850,121503216263250),(851,4722884455657577725994),(852,792351447766887042228163149856),(853,8412728728487013326993),(854,13208332681418425950255),(856,1035927977571672118),(857,810742502201761825),(859,3088705),(860,9187559539074045223080),(861,6826115050925536198790),(862,3547457),(863,11437233557518913028111),(864,2028448957264014187361744988487686),(865,14647165200672710262850),(866,3285347),(867,3318091),(868,14942313105852063088706),(869,15052993570294320398402),(870,931043344366741608341088960596),(871,851250702679736352),(872,103916131229862),(873,465561775549407417097021457150760245018658),(874,24294154275),(875,8486322025807343861928),(876,316942875637810694200416813088),(877,100616455241874),(878,3514703),(880,3187027),(882,9150404801458388541468),(884,508942495779250208),(885,3449175),(886,1044962122311319752),(887,3514711),(888,136904701575337),(889,96768768434215),(890,3318109),(891,576523978249003034),(892,1026944423118971025),(893,107212048482320),(894,1103448436743397464),(895,3514715),(896,277330306866150144393750085666),(898,1441187618913386528),(899,80273610948722),(901,8782600301256811104262809595412497),(903,36574286124865180886564896),(904,279805884528870633537433624608),(905,13577884602226021564470),(907,83568923975735),(908,12765966617366948659226),(911,188030850195478),(912,277331515976455221854708318214),(913,175932330164280),(914,3481959),(915,123314123386405015691821122),(916,1020135437826175646525613670425),(918,14497276099),(919,100059182391339),(921,3416427),(922,576517383058546710),(923,416),(924,10469720097),(928,12618392664777339625542),(930,136905572950073),(932,492747478663925329136374149912835142254626),(933,96718234826095207838384153),(934,13577312604388260847663),(936,3416435),(937,136349911810081),(939,72846340947973834647601346),(941,1288129556637212686),(943,122408203798455938494070850),(945,1585320401054597185),(946,3449191),(947,16175112400),(948,4722776358269995270214),(949,12322906983029065572432),(950,576496490458251296),(951,3383631),(952,3408000),(953,3440768),(954,100065222246433),(955,972894081033060438),(956,1445718706331508762),(960,8892357563211104788655),(961,16107044891),(966,3288653839),(970,8892344039765488893968),(978,85768417288256),(979,247615514018863101733507317775),(984,66497856824778177679360139),(995,117570803266390011985125382),(996,16616688715104353167133541411229655046),(1001,30225580753347674598817824),(1005,9664413729),(1011,1121523865061097589),(1012,123616834470152191827386402),(1014,819754099772031030),(1016,80273610948672),(1019,190222692999250),(1020,1121528813870096557),(1021,14315123807345938333762),(1023,80273610948698),(1025,1008886590141939808),(1028,11806492703664302719005),(1030,12214255643),(1032,1117025214175510701),(1034,576523977913352218),(1036,1540294300318351379),(1037,1288077325875019790),(1040,136905372786883),(1041,9187527987483609186358),(1042,13761568335255637671942),(1043,75264524664624667032158396),(1044,1117015867454570701),(1045,157236270063648),(1046,72846303946340462097801271),(1047,1117024664621359281),(1048,792375319291987964199147216928),(1050,65289410557456870878118033),(1054,123324084731801904668377138),(1077,8412728725738234290321),(1085,7969961829224621981831),(1088,4722803382617142648864),(1096,10552222205138275000352),(1097,70374851346454),(1098,24832032869),(1100,1013430875927584921),(1101,123709018054809),(1102,1896079222515712050),(1104,3154378774),(1121,1035926881885814886),(1140,544997684231733304),(1141,1504264404458881094),(1142,9187564043226314383574),(1143,196819561537603),(1144,196819561537571),(1145,1026942225639678146),(1146,1288079527045947424),(1147,2629919),(1148,72846082662024456953004192),(1149,931005871798895180185370263648),(1150,190221015056410),(1151,1035913683047817277),(1152,1666458320326098994),(1153,157236269940758),(1154,10552654568846659166230),(1155,38688024556625685391785998),(1156,3449209),(1157,1035951067315855456),(1158,8412692696941886718105),(1159,12322825909438941159438),(1160,15435874331),(1161,38689205292379183065022478),(1162,4722659247634904252433),(1163,576527280542253112),(1164,576514084792041504),(1165,576514084523606048),(1166,4722884455657577693222),(1167,576527279736946744),(1168,1396207701423751223),(1169,74962256293719262832951494),(1170,136352528539703),(1171,517964540790104090),(1172,11142297321521979711530),(1173,11806425149669892284448),(1174,1080949679992873053),(1175,3506304),(1176,85770497163278),(1177,1085491220019650705),(1178,126448535339046),(1179,131951865233469),(1180,13651113095330674720818),(1181,16443400338),(1182,108205613165563492789141574),(1183,9150670557827942711496),(1184,157236269940750),(1186,1360145914559586318),(1187,15033565217),(1188,136903359135890),(1189,126450683093025),(1190,12618608824365313875990),(1191,136351656902713),(1192,118211527385238),(1193,1035946675981140177),(1194,1771099123350495248398),(1195,2629947),(1196,1080987616164069483),(1197,1044962122311065775),(1198,68308736531263476317208622),(1199,1121523864993988761),(1200,1121523865665069209),(1201,136904298897592),(1202,1657456613932286056),(1203,131956428898385),(1204,3514721),(1205,3481935),(1206,8264934056631018258465),(1207,8264573734568719499278),(1208,6789226048229694767130),(1209,15975961310915394396174),(1210,96768768704678),(1211,549957784193497929607120731413282958934050),(1212,1116992773347090489),(1213,3416379),(1214,75263934278737916188688529),(1215,32040297801453765893636102),(1216,4169450606599229603872),(1217,1026944424931295426),(1218,3481903),(1219,792356587398716329195192311840),(1220,2066283061724913549334),(1221,1292563332980850710),(1222,4722830383871055749134),(1223,1504264402646474766),(1224,70370489188366),(1225,1040432131183337622),(1226,3514655),(1227,1121530462063755417),(1228,1117015865104793657),(1229,14430003350),(1230,1666395090623021111),(1231,3416411),(1232,100065222246415),(1233,9187564039927108223160),(1234,136904701403248),(1235,596756016009297068013580206256),(1236,1121528812326477993),(1237,130304208887976),(1238,136349106503695),(1239,134156258082877),(1240,136354475212833),(1241,132505111470256),(1242,100617461899411),(1243,11806425149670160719904),(1244,66497856847306071622189195),(1245,7248560192),(1246,576511335945879578),(1247,1040432130981970062),(1248,7932973750639742083210),(1249,85769557909565),(1250,1585329197751664672),(1251,15503745190),(1252,13208413754460270542886),(1253,972895730300936330),(1254,14564253847),(1255,1035946675981140168),(1256,972895731307700371),(1257,118211795427475),(1258,1044962122311344342),(1259,126454307012635),(1260,70370891841550),(1261,16711983288),(1262,1049465171511795922),(1263,1044962122311319761),(1264,3481969),(1265,972895730301067417),(1266,96718788228417968880746513),(1267,3449203),(1268,4722911471756710117408),(1269,833263249520951440),(1270,118761685803158),(1271,1035927975893524519),(1272,11142315362309238030383),(1273,65289669010057027776749704),(1274,9150620989088540139584),(1275,13872496542763753201720),(1276,4685689757393953524971057843535898),(1277,118207970197537),(1278,8412526041763293757582),(1279,1085481871218172070),(1280,4462667441652123926058495919726737),(1281,1360145914492403726),(1282,136346555850807),(1283,75264044819574826139541676),(1284,9187564034427402395801),(1286,126458199015438),(1287,83568924221463),(1288,1008885487811297312),(1289,3481963),(1290,1035911484024741911),(1291,1414193508939915290),(1292,1288077325338148889),(1293,544988887400448032),(1294,576519580202450991),(1295,100065759412247),(1296,132506722107441),(1297,8264961083725534986272),(1298,1080959577744744497),(1299,1080943079768596527),(1300,101167351906355),(1301,136903694655641),(1302,118211594215559),(1303,131953543487632),(1305,1504261105521393681),(1306,8412728726839155589314),(1307,103915929870492),(1308,2028404388097315963414624241598479),(1309,9187505493132019597506),(1310,100616455241779),(1311,136351858401432),(1312,534855084408654759800486330503),(1313,1663119),(1314,9866182799),(1315,14564352146),(1316,316949224232501746713751838752),(1317,8265132240304329556001),(1318,1117024661197946937),(1319,8892357587952331268290),(1320,123709555318944),(1321,8301759999028618993713),(1322,9664200736),(1323,247615514018863101733507317766),(1324,136905573990569),(1325,1288077324331466777),(1326,1035927976699158551),(1327,4722803382066648186909),(1328,576514084792107040),(1329,1639371844329496620),(1330,103371643899063401802555474),(1331,2028466291749516060052333485178886),(1332,70126220951324129169359015),(1333,1121520016703504534),(1334,75264192587205291147804856),(1335,9187505488733838868674),(1336,79173427396630),(1337,1121528813870252208),(1338,1012721393541574235948188811274),(1339,3473536),(1340,576519582283071502),(1341,8412728726838417309849),(1342,1961808328493801414585879240304365356576652271504041623567),(1343,75264524664630714949877934),(1344,1558304301117038621),(1345,6368939089060312347606961734664232),(1346,72846340898429289400500397),(1347,157232310493206),(1348,2028456387322249135360833805762570),(1349,1585329197751697440),(1350,576491542320398358),(1351,15975709130773584273453),(1352,70373710807054),(1353,70370891874326),(1354,70370891841553),(1355,132506722214096),(1356,1657386792527921249),(1358,1585333595798052896),(1359,70372771053594),(1360,576509136654090262),(1361,576509136654090295),(1362,183624683593798),(1363,1121530462734835865),(1364,1026944420367441984),(1365,1121523315305160857),(1366,70372099964954),(1367,1085491215791685665),(1368,1012735900393173226457181380626),(1369,118761685926023),(1370,436899747295928345),(1371,1121530462130856089),(1372,109413756493959),(1373,4464621029226359300121),(1374,1121520017039089872),(1375,544999334170386520),(1377,125906296438807),(1378,67707741681391917655654422),(1379,1540287703315832914),(1380,1288077325875019802),(1381,316942875637810693649788567569),(1382,100617059221639),(1383,55315034689386229911437448),(1384,13208413754460270772294),(1385,190221686366290),(1386,15369207841),(1387,7114334241),(1388,9150404794861318774800),(1389,118209782186017),(1390,1121530463808970968),(1391,544988887400505424),(1392,1414189112973738031),(1393,15089733908562725429258),(1394,8523364137141049614489),(1395,123709555343393),(1396,1085481872895901865),(1397,100617059246215),(1398,79172421369905),(1399,190221686366282),(1400,500915750973232424705161973518060919259202),(1401,12618090910408166268950),(1402,360328654267564046),(1403,1121520016703488160),(1404,1396163716999209010),(1405,70372771119130),(1406,12322934004627232448586),(1407,12765849518829506093138),(1408,157232310468625),(1409,15033253921),(1410,131947905556544),(1411,123708816728209),(1412,123616539322239865447612450),(1413,576496490189815840),(1414,3568293472953451970429802359976174214271148038),(1415,576517383058546713),(1416,596758433233301074223644999712),(1417,96768431890447),(1423,901329760518984575619112189995),(1425,12618090910408166268998),(1429,576496490458316832),(1431,1013428127618302105),(1434,4243003368771047079958),(1436,12323397936960361390094),(1440,9039931538342447481026),(1441,247615514129584100224161562642),(1442,75264155639668449299849369),(1443,6510297121),(1446,70370891874321),(1447,1558308699096408138),(1449,127558852821031),(1450,9187505493131415535776),(1451,7627077366491404415415201427030088),(1452,16617317549041412775322158930233458722),(1453,1026942224498704541),(1454,247616118703174372530829410332),(1457,222108463186019),(1458,968389381894381703),(1460,118207567044679),(1461,1630361895557636173),(1462,1121530463808970936),(1463,127008761258150),(1464,1040450275608019079),(1466,1085481871217631337),(1467,2028466291749552949036881277018130),(1468,136904768413877),(1469,72846193360509896198996128),(1470,14430118089),(1471,127008090284233),(1473,1666466566462398514),(1474,111229698818183583327068231),(1476,1121523315305275561),(1477,65288746528717261354746001),(1480,1013428126947156118),(1482,96768767647759),(1483,1558304301117038618),(1484,8264825958693344084000),(1485,1842008533760172038),(1486,117269494144196338226946082),(1487,8412728729037172129949),(1488,11806492703664101392409),(1489,122105197422654854925770786),(1490,576519579531337754),(1491,1085463728873414798),(1492,1085463729074946190),(1493,1085463728604979342),(1494,1044962122311000233),(1495,1630361895557619754),(1496,28723388481),(1497,128106460790951),(1499,1085497266528559277),(1500,1288079523354746894),(1501,96218677100583),(1503,9150670557827942441133),(1504,576519580202426394),(1505,1035946125889290374),(1506,71947061667895796566125446952206467086),(1507,1040432681274695830),(1509,83569394008097),(1510,1693423836756484184),(1511,8486452642841458229398),(1512,13651113095329869389879),(1514,576487143736950822),(1515,1396179110161997862),(1516,8855486620552029077654),(1519,1878064273109434418),(1520,130873009199294453656182826),(1521,1121528813870399654),(1522,15033122849),(1524,1121528814205796553),(1525,1504258906229702670),(1527,4722830383870988599310),(1528,70371898556438),(1530,1540279456911474743),(1531,8265078190510791786529),(1532,131951865233435),(1533,1504264404458881038),(1534,3948013103323621482510),(1536,98967590600768),(1537,7181262912),(1538,1040455773099180166),(1539,126458199072832),(1540,12416573609),(1541,1117025214175502509),(1543,123159598211216),(1544,1116976276981891161),(1545,15033630753),(1547,1504261105521393734),(1548,1504261105521393678),(1550,247615514129579596624601300998),(1551,7969961829223346929810),(1553,8412728724089973784721),(1554,96768768532615),(1555,13577348635934797389872),(1558,1121528814205984944),(1559,1121528813870317752),(1560,72846193360509896266252482),(1561,117659958722583),(1563,1121526065158389941),(1564,8264717858556915441690),(1566,8486313016408595423303),(1568,1117024664621359272),(1569,131957033476281),(1570,1630362445917470767),(1571,1085497267669303441),(1573,9003074067446503940253),(1574,436884901674221593),(1577,16443400371),(1579,131955691233424),(1580,972895727415115923),(1582,96768768655499),(1583,101167352152230),(1584,123709823844433),(1585,792729752825061391),(1587,131947905630289),(1588,941344690761965702),(1589,1085491218744606873),(1590,74962256293718159898493070),(1591,1288059731944095769),(1592,896308694488260742),(1593,1080963972637270070),(1594,157233317101590),(1595,68917073721255315042222240),(1596,157233317150742),(1597,4722803382066446860314),(1598,614088687900872197106937569428),(1599,576496489652813853),(1600,131957301805227),(1603,576510783773736985),(1604,13208386729564038815782),(1605,810742502202146832),(1607,130303940485286),(1608,792729752825946256),(1610,224308023345251),(1611,1035946121862627411),(1612,157240632016918),(1613,16175112368),(1614,614091105974070521880817033383),(1615,9150666051479267508390),(1616,13086498841),(1617,1121528812863414441),(1618,14462490573459618586630),(1619,58639691477378641496719494),(1620,1121514516997619865),(1621,1117019159076413545),(1623,12618581870388051640342),(1624,1288152645173108768),(1627,1026919682631073959),(1628,79172488536145),(1629,1288059732145324039),(1630,123615100178949695544115210),(1631,15033663521),(1632,136903225057464),(1633,2028374673607142817089751238328326),(1634,66498483964537087903039633),(1635,65289927079803932852248712),(1636,1040432681274720431),(1637,1612345298024849446),(1638,1396179110161997846),(1639,810742502202212376),(1640,70374851346446),(1642,828762948898177171),(1643,1277979),(1644,157240632016910),(1645,75264524642109965081100456),(1646,1035891143395270746),(1647,123152483745867),(1649,1008905284121591904),(1650,544988887132012576),(1651,792729753228730503),(1652,117659959230487),(1656,11437499296285676986415),(1658,13651108582381641228307),(1659,183623408468015),(1661,1396163716999208998),(1662,3367548648892260790728930442054176270729756678),(1663,157233853997081),(1665,11806492703664571342873),(1666,1819518574713471015),(1672,131951059410991),(1673,96718788444595699669467183),(1674,1035911484024561697),(1675,544971292731113504),(1676,891425031574052344718489354278),(1679,4192714342002506581849561790602810795084881954),(1680,65288783476248604570755222),(1682,4464621008333423632416),(1684,2069053383298060412922936460328966),(1685,10847144907794660253719),(1687,8412728729038313152706),(1689,411078048925814595148352666896638757109794),(1690,1040455773099180175),(1691,896302744545095595916033155121),(1692,1914089222441812010),(1693,1751936541212762118),(1694,1121530462734844057),(1696,108207347321653600325419055),(1697,113643491624268673533354039),(1698,1085495068646047889),(1699,1950121864328568870),(1700,68917073725751215135105169),(1701,8412728714190879137937),(1703,157234525061137),(1704,74960116241692341310070841),(1707,8855473083357954695207),(1709,14351864157160289263626),(1711,153824247165813226898073070772647151149090),(1713,1630397080533745755),(1714,4722641233236931600406),(1716,1558298803491717149),(1718,13651108582384393183287),(1719,112443752355270242096021554),(1720,767614100285683728870908674075),(1721,224307486441571),(1722,10884029392041627942946),(1723,27203930336646697224339496),(1724,14942272563556993163270),(1725,247607957051759260403119644678),(1726,53330676514872),(1727,503637843795665278203456558679590902759458),(1728,1008906376451637281),(1730,657601420891791393),(1731,1121528813870252237),(1732,856757874586225719177231654945),(1733,1558304301049856011),(1734,1026919682966642856),(1735,108203104088588605979025455),(1737,157232310493198),(1738,508965587872096273),(1739,13355960682703672369199),(1741,828760198038306870),(1742,98967590600794),(1743,1080990361923018823),(1744,6752256010987332444249),(1745,16643981339),(1746,136903694672053),(1747,103916198355110),(1749,131949046538321),(1750,79172488405073),(1751,1288161442339749902),(1752,1914139250220818512),(1754,16443138194),(1756,129757137567861),(1759,1540348726412509251),(1762,132505111232685),(1763,157236001480729),(1764,596756016009297070761687908505),(1766,12618608837559453409302),(1767,12322934004626560786446),(1768,74962256293718160435437736),(1769,123154966773775),(1770,1040432681274704047),(1771,9664610319),(1772,172627352502301),(1773,1116958684795871261),(1774,157232310435857),(1775,123314123386405014953541657),(1776,13208620921142909927527),(1778,1121528813870391501),(1779,166029410254886),(1780,1121515066753458342),(1781,116010759012502),(1785,945838393240854617),(1786,183623811121199),(1787,12987084341976249245728),(1789,123615100178949695544049670),(1790,100617193644201),(1791,411078048925822023393198867443441444667426),(1793,1121528813870317781),(1794,1121528813870252205),(1795,933921),(1796,157236269858830),(1797,1013424278790733938),(1798,36558171682005433899783182154179158156),(1802,1040455772025577647),(1804,15827824379233628250182),(1805,12765664862997775466522),(1806,132503030800430),(1808,1360182748199043086)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400873 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b2a20fc34510c9 0x298448d84f3082a 0x24bc4b48df71bbe 0x9dc20f876c886f) (w 0x107e03488651066 0x1924188825b06d9 0x10dc32986b51026 0x1a420f8889119a)) (q (w 0x21943e0819b115e 0x9e418a8b0a84b7 0x18dc2538360883f 0x20cc20f825b11c6) (w 0x1f040cd851100d2 0x195404d425b90ca 0x66448a892f022e 0x20420d827b0336))) (q (q (w 0x1e7443280691066 0x14b2040c7c104b6 0xd24595409b91f2 0x4d431e8b9d0622) (w 0x39c44f886b0fc6 0xd945e2817101ca 0x222c467808f17e2 0x2334385879d0cd6)) (q (w 0x1a431788131112 0x1f0404088bd0306 0x1e72040c83310ca 0x222c467827b0df2) (w 0x1a4c04088651066 0x20cc46688891026 0x381c034862f10ca 0x2a4c05f84ee822f)))) (q (q (q (w 0x204c13e86d8826b 0x1a441988cd1112 0x4d20ccc8651c0e 0x4d649786ff027e) (w 0xc8411180db09b5 0x2b3c03786870076 0x45c01b802d0166 0x3832016c081033e)) (q (w 0xb4058425b833e 0x67c06b81250e0e 0x115c1c9402d8102 0x49c5d180410d92) (w 0xd046be83010626 0x96c035802d02be 0x134444f88e70eb6 0x222c4678a01121a))) (q (q (w 0x2f1413a8bf101c6 0x2334409862f1112 0x20cc04781710266 0x103c040819f132a) (w 0x13c448d84150822 0x24bc4b488bd0a36 0x219408b8e0700d2 0x57c18086ce805b)) (q (w 0x10c343415f8256 0x2cc1c9802f00de 0x233c01b85870162 0xff2021c19f1116) (w 0xfc1c986870b6e 0x2bc05980630082 0x364021870700d6 0xb40af80d701b6))))) (q (q (q (q (w 0x246c28d840f09e2 0x238c45e888b119e 0x2fc407189690332 0x18bc4448bc504ea) (w 0x5c409988cd1026 0x45c7038833011e 0x1a4497899510ca 0x1b2016c081033e)) (q (w 0xe4c343807302b2 0x1840318041007e 0x1c1c03580af0166 0x36c06c84b90086) (w 0x67c44588cf01ae 0x20d45ad815e8087 0x67c016849b0086 0x238c040888b119e))) (q (q (w 0x9d45f880e30332 0x204c3178889178a 0x23c0b88133119a 0x26544328e071066) (w 0x22ba016c069125e 0x5c401687e30272 0x20cc4978995011e 0x2b2a016ce0700d2)) (q (w 0x20cc46688891026 0x1e744328e0700d2 0xccc176402d805a 0x381c335869f1592) (w 0x347a021c84d01f2 0x1b6466881306a6 0x1f02039c36b10c9 0xc2c18c884d0206)))) (q (q (q (w 0x157420189d88103 0x4e644988ae822f 0x11820acca33115d 0x90c1a18643041a) (w 0x1dcc68b8b2b1212 0x219403488cd1026 0x9d4039415f8eaa 0xa546eb817080e7)) (q (w 0x6664978995005a 0xa9407182e51b35 0x24bc4ca816f0602 0x27743b5889e84b7) (w 0x160c30684d911b2 0x22bc12d860711ce 0x103c46f862d0bd2 0x15542eb856d16b6))) (q (q (w 0x1b7444588cf0baa 0xd263b98909125e 0x237c2d484d3115d 0xd040cc89c30692) (w 0x14e20cccaad153e 0x168c67381ff0aa6 0xb42d485b5191e 0x66443241ff91be)) (q (w 0x8560e382148333 0x6621a4c1d512e9 0x96c585419980d2 0x9d44328069155a) (w 0x239c3188c8684b7 0xd9619282f886c3 0x222c4678a530a09 0xa243ce89c30b7a)))))) (q (q (q (q (q (w 0x115e1a086391616 0x101622380f10809 0x118631b8419121d 0x129e702858313bd) (w 0x297a25bc2cf1325 0x4d432344d9832a 0xf5c60c80850116 0x305c32f8a7712d6)) (q (w 0x22244098a7712d6 0x13d448d845f119a 0x237c0348e071232 0x16066fd8dde8aeb) (w 0x1a422bac575115d 0xe7444f45878662 0x227c24089d88b1f 0x7542ae83951396))) (q (q (w 0x1a43b987651c0e 0x1bc6d645b78936 0xae406780c502c6 0x26e40db40c5839a) (w 0xb4c15b862d0b9e 0x1a1c2fb8b790d72 0x2f1c56682f9018a 0x316016835d1116)) (q (w 0x3140718e070271 0x2c2c18083410aea 0x1db44e18a6109e2 0x2132062ce0700d2) (w 0x204c06281398fa6 0x31670388cd1112 0x227c27f845b090d 0x2f1c07181071126)))) (q (q (q (w 0x6fc37a8aeb0132 0xc6418b884d0f82 0xd1406288e71a2e 0x204c53083ed068e) (w 0x1dcc375802d119a 0xc043b682c50aea 0x31670380691616 0x2e642528107113d)) (q (w 0x15d428985111c0e 0x7d408b88d882c7 0x187462f856d03aa 0x38c0b188e71b4a) (w 0xc043b98765005a 0x15d4062849b1616 0x16da08bce0700d2 0x36d42ae800f0806))) (q (q (w 0x317c17c856d03aa 0x1d946d2861d0c32 0x126c2ba80690ee6 0x6de0168bc711b2) (w 0x239c5cc8aeb0131 0xb408b8bc7036e 0x144c58583010a22 0x381c0348575018a)) (q (w 0x233444488130272 0x7cc04c40c59c0e 0x1c0208bcdd505fa 0x37cc305863b0776) (w 0x2642a981f51bd6 0x17644714139959a 0x182c31d856d036f 0x90c1a1813902c6))))) (q (q (q (q (w 0x381c016881306d2 0x194c35a87731212 0x9d42ba840f00d2 0x20404c4139818a) (w 0x4e41808dd5022e 0x239c0628275005a 0x1b62e1806c8103 0x8540ea858703fd)) (q (w 0x238c2eb85d913fe 0x57c1a1867500da 0x1dcc3258909005a 0x9d42078a771426) (w 0x381c426830b06d2 0x1a404086530d6a 0x1b647380c50aea 0x103c01689ff1b55))) (q (q (w 0x3694537858e8103 0x175c2da85b303d6 0x23642ae841911c6 0x233c04081d503ea) (w 0x1dcc3b2802d1116 0x2062ba840f00d2 0xffc2ae81d513fd 0x236436b82250b4a)) (q (w 0x175c53985a911be 0x1dcc3b2802d1352 0x103c0348a771426 0x36ac13a80810aea) (w 0x170c0db40818aea 0x103c03680810ada 0x219406282750aea 0x213457287c080db)))) (q (q (q (w 0xc04016830b0632 0x239c2618c2e8103 0x1b445e83010102 0x381c03488651616) (w 0x164a040c275113e 0x2845bf85bb03a6 0x314261882e818b 0x130c1b087c0818b)) (q (w 0x22f47038117898a 0x36543ce413980da 0x4e42958529014e 0x158c42683a71306) (w 0x8940a580c512b6 0x25643f1813b04b6 0x238c29f88df115e 0x381c44588cf0102))) (q (q (w 0x227c016806d117a 0x29e0348a768103 0x4e660b80c592d6 0x260c08b815f879a) (w 0x158c4268395074e 0x381c44588cf12b6 0x238c44f88af0a7e 0xb403688bd11be)) (q (w 0x58e2618c40822f 0x11e406686bb12c5 0xe5470a84970922 0x14fc0fb88df02be) (w 0x14ac2c988e3115e 0x233c4458b7f1306 0xb4040821502c6 0x1b445e889f022e))))))) (q (q (q (q (q (q (w 0xd3409d87e2822f 0x233c11282330332 0x57e703802d1116 0x18b40af8b130a41) (w 0x173421d80cd1276 0x158c2b584970922 0x237c1eb853f1c0e 0x10cc3ce889f115e)) (q (w 0x222c04085850a52 0x1b445e8117119e 0x3341ca8138819b 0x22bc46f8529081e) (w 0x1b445e80810b0a 0x33608b88cf1116 0x33451a85271365 0x233c08b858516f6))) (q (q (w 0x227c03688bd1116 0xc0422b40818102 0xb44458dd50d52 0x33603688bd1c0e) (w 0x33442688f5115d 0x194c31786b50cd6 0x33603480811c0e 0xc2c4168de511cd)) (q (w 0x2caa08bc06d117a 0x57e0348a931aca 0x20470380f9022e 0xca066c0cd11c6) (w 0x334426803383ea 0x336040847b005a 0x3e418586bf1a2d 0x204703884d0eb6)))) (q (q (q (w 0x1a4317869f0cd6 0x3360668864822f 0x32c4e181a1021d 0xbdc2b58bc71572) (w 0xb403688bd03ea 0x1db429f808108f6 0x381c4328b0b0602 0x32e03480cd04ea)) (q (w 0x1f04087c1a11385 0x2c2c065884d0612 0x1b445e8e070eda 0x219403480cd04ea) (w 0x30141fc8b0a8197 0x9d4040847b1c0e 0x15ac4328069019a 0xb6016853f03ea))) (q (q (w 0x14ac5288cc11681 0x1f0469e84d70a5e 0x45c180830911ce 0x32c016884d1616) (w 0x33413a806910ca 0x22f4703888b119e 0x233c4c1402d80da 0x20603688bd1116)) (q (w 0x135c040810f0a55 0x1db458583090f82 0x381c68b806911ce 0x2a52065c06d117a) (w 0x8fc44f40cd9c0e 0x1f04076894c821f 0x2dec267889f115e 0xb444588cf149e))))) (q (q (q (q (w 0x1b445e852b0936 0x32ac4a7891e822f 0x22f426684cf11ce 0x126c034802d00da) (w 0x1e7414480ca82c7 0x238c0b180cb9846 0x233c4c1852b022e 0xb8403688bd1116)) (q (w 0x1a449786ef10ca 0x222c46780ca822f 0x238c62b806d117a 0x33fc3e040cb90ca) (w 0x22f40d181a50fc6 0x58e317866b00da 0x3363e080e90199 0x66603f8bb9115d))) (q (q (w 0x32c06684e50fc6 0x19ac08b81630f3a 0x222c46780690c5e 0x32e03688bd1c0e) (w 0x1f8c3ce8e070331 0x3a40d087c0819b 0x22f47038a95019a 0x19ac3ce806900da)) (q (w 0x22f2066c0690c5e 0x1f0208bc06d1c16 0x345c18488e709ae 0x1b445e8e071616) (w 0x1aac066416380d2 0x20408b888b119e 0x336065806d117a 0x1ca447384c3021d)))) (q (q (q (w 0x14a424d80cd0f82 0x381c03486530102 0x22f4065802d11b2 0x22f2066c86500da) (w 0x43e065806d0b22 0x31bc0b9830914f9 0x1f8c0d287c101d2 0x19ac1448a530f3a)) (q (w 0x18bc0b186b50cb2 0x14b403488650ca6 0x204c087849b0102 0x22f470388cd1112) (w 0x33447180cb00da 0x32e22b8b2a8103 0x381c26a87c10612 0x336040806d117a))) (q (q (w 0x1f044e1850b1131 0xa243b68b0b0612 0x22f470380cd0f3a 0x22ba066c08100da) (w 0x29ec61884f11502 0x22f41c5838911be 0x43e467888b00da 0x1f0418489c31655)) (q (w 0x1bfc70387e3021e 0x20406688e3125e 0x1304021889e821f 0x1f0429483091a06) (w 0xb8408784e50a16 0x293c32986b50c5e 0x2041c580cd11c6 0x233c445806d117a)))))) (q (q (q (q (q (w 0x22bc3b587768087 0x2192040c02d11b2 0x1f02021c0690086 0x233c24d8a7b0e52) (w 0x1b445e8e071116 0x2aec3e040cd90ca 0x233c51d8a7b11ce 0x236403688bd1116)) (q (w 0x43e24d8865005a 0x4ec0a980b90675 0x219470388cd1386 0x10c034862f0ca2) (w 0x25644e140438fc6 0x237c4328e070eda 0x16f4034806d117a 0x308c266868e8173))) (q (q (w 0x233c05c82890f3a 0xb403688bd1116 0x32a05cc5bd10ca 0x259437c87c10632) (w 0x16f405c88e71956 0x2194703888b119e 0x1b445e86530e8e 0x1e7205cc02d00d2)) (q (w 0x2e4471843302b2 0x1a446f892f0dba 0x2e6207806d117a 0x1b445e8e070195) (w 0x1f02065c86500d2 0x15bc18c89650df2 0x1b445e888b119e 0x16f4432802d11b2)))) (q (q (q (w 0x227c3b588ae822f 0x237c01688d90986 0x2020a9c06d117a 0x14a430e89830782) (w 0x239c4b188df02a6 0x233c0658301022e 0x2e403688bd1116 0x24bc36e86530e8e)) (q (w 0x142c021408180d2 0x10e29488af09e2 0x2e403688bd02a6 0x54e034892f0dba) (w 0x5661c485b3127d 0x239c0ac80cd0085 0x22f404088e302a6 0x1a432980b900da))) (q (q (w 0x10c45e4081805a 0x227a021c0b900da 0x239c3e080b7161e 0x43c08b86f90712) (w 0x222c46780cb1972 0x1d1c05c806d117a 0xb446c80690ca6 0x206021849b0102)) (q (w 0x174c039860d135d 0x233c51d85b30bae 0x1b445e8e071116 0x1a432986b50172) (w 0x1ce04088e30086 0x2e447381590199 0x10c01680690ca6 0x1ca016c08111c6))))) (q (q (q (q (w 0x10c0168b550a46 0x1b445e888b119e 0x1804595402d8172 0x300c206404380d2) (w 0x207470a839510c2 0x1dc0348a7712d6 0x27346f4406d8a7e 0x14fc70a81f500e7)) (q (w 0x6046ee4081903a 0x18bc083866b0f56 0x327c14a8787180a 0x3c36d80e30102) (w 0x9c431f8d8d000e 0x217403481f100da 0x1b640e853f03ea 0x8dc0e180ff147d))) (q (q (w 0x2b6c55781848103 0x1a46028a95020e 0xa543c380e30592 0x9b429f814b193e) (w 0x2e640e81f500da 0x32e0fa81091809 0x3363c384e1131d 0x257406587f10122)) (q (w 0x1a417080b90bfa 0xe544ad856d0aa6 0x1dc29f82c91c2a 0x1b41368275137e) (w 0x218a05cc81d03ea 0x30043c0828d019a 0x2e45e38993059e 0x9b40a5807704ea)))) (q (q (q (w 0x15b41ca806d137e 0x1a429f895b1c2a 0x1b640e81f510ba 0x179a05cc63710b1) (w 0x18f436182ad0886 0x16c42f8873d0e7e 0x84123820d0b82 0x99c5ea83b700a2)) (q (w 0x1c94317868d1912 0xfac3b8875114ee 0x29da065c5350d46 0x18c420e89231b62) (w 0xd046dc40cd8b7a 0x15b41b58605021f 0x175c2e9817704ea 0x45e52785b316f6))) (q (q (w 0xd1c08d89f9129d 0x7ec3d0814502f2 0x27343bd8cf7160e 0x1efc49180cd072a) (w 0x1af43b086dd022e 0x14fc3178653125e 0x1f0c25d8a350936 0x1ef43d983d70986)) (q (w 0x13043dc87af1306 0x1dea066c7ab00d2 0x8a42d1411790d6 0xe6436586490b5a) (w 0x83c2f58a1315a2 0x2afc53b8765058e 0xb429a8773123e 0x1e8c3df86310ade)))))))) (q (q (q (q (q (q (q (w 0xf9424d87b70f5a 0x1ef43dc87af146a 0x130c3e180cd0f76 0x12ec52781588297) (w 0x1ebc51a80cd0296 0x1dea066c4c30f72 0xf0454b414b84f6 0x30c4527898308f2)) (q (w 0x54e3d787b9019a 0x1ecc3de8145082d 0x1ebc3dc83e102ee 0x14a4219877b00fe) (w 0x54e06681530a06 0x56643581370f41 0xdac144877b12e2 0x54c3df87af0f72))) (q (q (w 0x31820b1c7ab00d2 0xd4c3d085cb0a16 0x54c3df80cd068e 0x1bda0c2c7ab00d2) (w 0xa243d4877b02b2 0x15b40c2836b02c6 0x1ebc3dc83010c3a 0x1eac0a987bf019a)) (q (w 0x1a432987470d6a 0x1e84144811682b3 0x1ebc3dc811b1616 0x1eac03481530f7e) (w 0x1ec385848a822f 0x190c3dd886b0ef6 0xd1c1a2856f0f42 0xc4c18b8163030a)))) (q (q (q (w 0xc040ac87c3129e 0x1edc3d687a3022e 0x54c3df87af0f72 0x194c3a386b50f56) (w 0x45e034862f0cd6 0x5e40acc50b0a55 0xb4066811702ee 0x1fc59c8ddc819b)) (q (w 0x13cc27a87fa822f 0x6160c587b482c7 0x32ba0ccc27d13e1 0x2dea0dbc7b501da) (w 0x37220e9c3e11a5e 0x7fe63583e11306 0x33da11fc3cb152d 0x33212dc37106e6))) (q (q (w 0x314c24a42ad81d2 0xae629f867e856f 0x273a164ca690ac9 0xdf41c182cf8986) (w 0xd8607c804a85f3 0x1a6a1b5c08f1c11 0x1fc6e742ad855a 0x8bc1ed85a68713)) (q (w 0xede0348734874f 0x1db21e0c107065d 0x1a443189370416 0x5ec56a8aa8879b) (w 0x1be21f5ccbf02f2 0x5e40bd8ad50d0a 0x1a433443f9997e 0x3b40c2842687ff))))) (q (q (q (q (w 0xa3414886b281db 0x1e5c0c3885e830b 0x109e0348d12882f 0x1dea221c0691529) (w 0x7ea22bc1870306 0x1a45a6448b9c2a 0x50c1ec84ee8977 0x101609f84048983)) (q (w 0x102222cc45910c5 0xc0c54144cd9686 0xdb2267c2090562 0x1a41b3436d80d2) (w 0x1356034851a86cf 0x182a270c0690c11 0x1a4302451180d2 0x148603486068a37))) (q (q (w 0x1712291c0690b91 0x1a42e3452780d2 0x1476034851c8aeb 0x172a1b4c06906d1) (w 0x1a44ec458580d2 0x163e03489068b0f 0x2a322c8c06914c1 0x1a4551459380d2)) (q (w 0x169e03487688b4b 0x245a2d8c0690ca5 0x1a45ab45b780d2 0x170e034862e8b77) (w 0x1b322e2c0690ee5 0x1a455645c780d2 0x172e0348a928b93 0x2e8216ec06905b9)))) (q (q (q (w 0x1a448d45cd80d2 0x181e0348a788c0b 0x31fa304c0691239 0x1a448c460b80d2) (w 0x18c60348afa8c5f 0x287231cc0691521 0x1a43b6463f80d2 0x19560348a5e8ca7)) (q (w 0x2f5232cc0690d4d 0x1a427e465f80d2 0x19a6034888089fb 0x279233fc0691799) (w 0x1a44c6468780d2 0x1a6e0348c7a8d27 0x1bda353c069153d 0x1a449846b380d2))) (q (q (w 0x1afe034891e8d77 0x224a063c069018d 0x1a402446c380d2 0x1b3603489f88093) (w 0x26f2367c06917dd 0x1a453846d980d2 0x1bde0348df68deb 0x2c2a383c0691789)) (q (w 0x1a4115470b80d2 0x46e034811a8457 0x2052344c0690d11 0x1a419e472980d2) (w 0x1cd60348c86867b 0x6a39dc0691011 0x1a4126401b80d2 0x1a8e03486a2849b)))))) (q (q (q (q (q (w 0xee2269c06909a5 0x1a44c843b980d2 0x1da60348aa08eb7 0x12aa3b5c06912e1) (w 0x1a448944ab80d2 0x55603481548edb 0x2e923b8c0691655 0x1a4668477380d2)) (q (w 0x1e060348a228eef 0x107a1e3c069078d 0x1a4565441f80d2 0x1eb60348bc08f3b) (w 0x6223e0c0691871 0x1a4524418980d2 0x179603485e48fc7 0x2c3221bc069086d))) (q (q (w 0x1a4562480980d2 0x4d603481349027 0x27a226cc06909b1 0x1a4065481580d2) (w 0x32e13f8e2080d3 0x98213fcad90f0d 0x20b645688ab045a 0x32a408384cb056d)) (q (w 0x171215bc325132e 0x376c45f482f8c96 0x217c17a88569067 0x186e24d861a909b) (w 0xa36148828d0021 0x164a432c9790e15 0x1943d848818562 0x29c29a8d388f63)))) (q (q (q (w 0x134c66e85a29113 0x1b0a445c0a71426 0x218445587bd0306 0x228c25288b09127) (w 0x8942d4888a9133 0x227e22989ce9117 0x6e44d58da519d1 0x444310861914b2)) (q (w 0xe4127854f1156 0x3c45bb85a6915f 0x22bc47084a9093e 0xb7422281110936) (w 0x231401c839d1156 0x169e27586ef1016 0x5dc424816115b5 0x38c0a286c30e52))) (q (q (w 0x22ac06486290c4e 0x174032800f000e 0x23542d3824f046e 0x1ca22d3c2251116) (w 0x37a46e8488b844a 0x1b6c24689ab0b9e 0x256c70a81f104e2 0x184007853f03ea)) (q (w 0x2122457c24f046a 0x169c0a288af1116 0x21240a2888a917b 0x8d42d388bd0066) (w 0x5143944033849e 0x8dc01988aa9117 0x134c42b4033849e 0x22f601982250b52))))) (q (q (q (q (w 0x173e64785cf0ac9 0x20fc34f830b17ad 0x233626985c31162 0xcc11285a9117a) (w 0x14fc2e781f503aa 0x22f62d3824f046a 0x29cc56e8a6f13bd 0x173c13488bd0b06)) (q (w 0x169c29f854f0b66 0x188412782350026 0x259c0aa8a10917b 0x1ec405689fb02ab) (w 0xb6424d8047091a 0x158c30b86150372 0x18402e80070a9e 0x7b44d586210c52))) (q (q (w 0x8d413485a70a7e 0xfd43138abd049e 0x2102023c8bd1902 0x432246c8231302) (w 0x2ecc23c84990996 0xe3c22a8007008e 0x7d400788bd1902 0x11e12782350b4e)) (q (w 0x208e15880f905e1 0x1a7c41184d3107d 0x7d402380390b86 0x169c11285a903aa) (w 0x11e12782350066 0x307a246c88b0919 0xa8c246849b1456 0x9d44578abd1496)))) (q (q (q (w 0x11c6478565180a 0x8942d481ed1356 0x1c2d385530a7e 0x93c11a805d00ca) (w 0x11541fa86270c52 0x3c45e8c81071e 0x134c4668856808f 0x31b40ea81f50547)) (q (w 0x8942d488bd008e 0x18401985a70a7e 0x552023c24f046a 0x16cc1fa81a91496) (w 0x2754261802914de 0xa8c30a81b90936 0x8942d482d90f62 0x189c030805d0066))) (q (q (w 0x7545d685630c42 0x3c009854f0466 0x169c4ad856504d2 0x93c11a86290a7e) (w 0x176023856d00ca 0x75402e86170545 0x11c2b6895b0aca 0x8942d482350c42)) (q (w 0xcc2d3853f049e 0xce016824f046e 0x1fda023c4970071 0x16c435a405d8876) (w 0x30c0a7816080c3 0x22fc6b487e480cb 0x5564c58174829f 0xac42c9830b10ad))))))) (q (q (q (q (q (q (w 0xb4458883f02c3 0x11f4248803882eb 0x35dc18b85110936 0x24e42f385eb0876) (w 0x317c17b82bb054a 0x22ac016853510ae 0x14bc45141a9872a 0xeb424d81770a2e)) (q (w 0x103c0d483010a22 0x32242c283b303aa 0x15bc2d685ab15a2 0x374445482b50a6a) (w 0x22ac29f82751bfa 0x29c39289e1115a 0x171448487370ea2 0x9b20d4c02d1162))) (q (q (w 0x30941798c5d0102 0x75462e8ca68103 0x3754454856f1912 0x21bc0d48c250102) (w 0x29c39288ad1156 0x38c0ba802d1162 0x14d467a81e08353 0x327c3b988a9009a)) (q (w 0xbdc1a181c9054a 0x14fc5478be118be 0x1cdc3a888a510da 0x9f4131882d03aa) (w 0x22b4071817510ae 0x22ac0d481fb045a 0x6e601685c30d1a 0x2b441d985eb1aed)))) (q (q (q (w 0x17e40ec89f70b56 0xad41a283430a6a 0xc0410f84271152 0x20b413e81d50372) (w 0x14fc42b81a903f6 0x1a3435e88ad1156 0x29c39289e10b86 0xb445885c51212)) (q (w 0x179c51e81748353 0x125c01c847d0902 0x23a4568849b072a 0x14fc10f88a90a6a) (w 0x29c39288ad1156 0xb445887370ea2 0x32220dcc3010352 0x3744454821f8ade))) (q (q (w 0x20fc42b882d03f6 0x6e40ea821317ae 0x22b4455853f0602 0x1c942e1869f0d1a) (w 0x6e601688b1014e 0x7d442b882d03f5 0x35c43b9423583aa 0x1a4442b424f845a)) (q (w 0x22a411a883f0562 0x22b445581d5043e 0x1c942e1869f0d1a 0x9a601688b1014e) (w 0x93c151c97503f5 0x327c2b281c70436 0x22ac29f821f1152 0x170c34f868d115a))))) (q (q (q (q (w 0xac445880a70e4a 0x6a413482fd107e 0x11a127c02d0372 0x126c23f8047872a) (w 0x14d44748ad10bce 0x1f2411542b5805a 0x215c05d834504fa 0x7ec2f687730cba)) (q (w 0x15b410d82150a42 0x22a464f85650402 0x93c01182e7056a 0xbf441f81750562) (w 0x24240d481b904d2 0x171432887250ea2 0x22c42e180a70e6e 0x1ff4436802d0a7e))) (q (q (w 0x5d645688ab114a 0x9f4495816904c5 0x1dcc42b868d0d7a 0x19020d4c5c3045a) (w 0x19ec05a87290282 0x7dc0f381c3044a 0x80c4ba8c5d04da 0x1ff4436853f04ea)) (q (w 0x7542a9802d10de 0x319c45141b983f6 0xb8466b8a1f1136 0x29c4f08585081e) (w 0x20942f94201915a 0x179c22e82cb017e 0x1acc2cd822f0bc6 0x6e42ba82010e52)))) (q (q (q (w 0x8c2b2856d0352 0x14fc5eb82ed03aa 0x22b445587fd10da 0x1a7c15881750bfa) (w 0x1d4405389e10b86 0x20920d4c02d0e6e 0x6e62f38d6f017e 0x806291857f0ae9)) (q (w 0x1d5407d86e10899 0x6e422e80bf0457 0x166c2f185e71ade 0x8bc11482c50402) (w 0x278415887290d66 0x93e39b8751014e 0x35bc0dc845d0455 0x8042cd85e30bce))) (q (q (w 0x8ae18188568373 0xac411782290371 0x1cdc3a880a713c2 0x1a5205dc24f0176) (w 0x1ff4436885706aa 0x5b405d8339114a 0x22ac3fe886d049e 0x170c32882b10bfa)) (q (w 0x2ee016822b0aa6 0x190c19c822f1ab5 0x82442b828306a6 0x1ff4436822b0176) (w 0x194415888ab114a 0x35ea05dc02d0b86 0x21b43c685750b5a 0x29c4f088a50ffa)))))) (q (q (q (q (q (w 0x251413e88568373 0x1dcc32e82c50372 0x814328868d03ba 0x6e62e1869f05e2) (w 0x215c11283530671 0x1a52127c27504da 0xce442b8355003e 0x1d740f38d6f0b36)) (q (w 0x16b432186490cf2 0x7ec115824f0aea 0x8142b2856d0372 0x6a405d82f103aa) (w 0x1ff4436853f0aa6 0x17f445688ab114a 0x194434f82b102ea 0x1d4405389e10b86))) (q (q (w 0x85205dc02d0e6e 0xf8c0fd81a98436 0x18642b683cb1b1e 0x1c940ba88ab0c2e) (w 0x22a449c85e9014e 0x1cdc3a882b10176 0x120c01c41b9805a 0x38c2b68bd90ab2)) (q (w 0x120c24c8038842b 0x86e071843b072a 0x113453783810dc5 0x15642b887410072) (w 0x85430a849b0436 0x27bc05f81fb1812 0x6e41808bd705da 0x24e42f385e908ba)))) (q (q (q (w 0x1d4405d88a90a6a 0x1cdc34f86ef0e4a 0xac42e184eb014e 0x21b4453802d05c2) (w 0x22b4455886f114a 0x1fa441e40bb82ea 0x1e3a0dcc36d0b9a 0x65c45187d5085e)) (q (w 0x65e0bb8bcb031a 0xc0419287b30372 0x229c49c85e90c2e 0x17f443788a50ffa) (w 0x22ac016853510ae 0x21bc4538196842b 0x1dc20cbc7b310ae 0x29c509836d1a6e))) (q (q (w 0x32fc311805a8437 0x185c31280ff023e 0xc941b289610c3a 0x1b2207fc177032e) (w 0x130c1f28039087e 0x13ec5ae422b94da 0x2ad430283ed08b6 0x1a8418d822b1146)) (q (w 0x8e433881bf0c92 0x20b40fd835d1b3a 0x126c2f481d50496 0xc0430e861718be) (w 0xa9415580ff0436 0x15cc2b88b79042a 0x1ff443688a70ada 0x17f4456886f114a))))) (q (q (q (q (w 0x2ec41f885702ea 0x16c435a88ab0a6a 0x1cdc3a885c30d1a 0x72435c40ff805a) (w 0x1ba41018cc2842b 0x65c11c85cd06da 0xc8c1928d9d0f66 0x9c10a8c5f0602)) (q (w 0x3fc644855903aa 0x14d405386b50e4a 0x1ff401685530b62 0x5d445688ab114a) (w 0x3fe05d883f10ae 0x7ec6478c4b0fa9 0x1dc43748275068e 0x2dbc307886f0e16))) (q (q (w 0xc0442b88ad0aca 0x22a40f8831f1b3a 0xc940cb853f01fe 0x86e0ba80bb107e) (w 0x7d4341851503f5 0xc940cb821b046a 0x215c0ba88ad0602 0x3fc45480bb107e)) (q (w 0x20fc34482348437 0x8ae07f88a90176 0x15ac17e807318bd 0x3fc454821b0456) (w 0x14fc0ba80bb107e 0x2ee37784ea80e7 0x14fc2b583951646 0xb403980390936)))) (q (q (q (w 0xf2c0d483e281ff 0x179415886b08353 0x17a42fb8c5f0496 0x2fd210dc02d088a) (w 0x8ae27586ef088a 0xb403986b10936 0xf740f042358072 0x322462286590b5a)) (q (w 0x211c39782b30556 0x35b42f388491096 0x284c3b28445046a 0x13ac3778dbf014e) (w 0x279c44a849b00e6 0x317c01680390b8a 0x6a41f181fb0392 0x86c30b856d0796))) (q (q (w 0x3fe01c807301fe 0xe424d822b0059 0xb416e88468437 0xe424d80730436) (w 0x121c16e8a148437 0x86c192802d088a 0xe424d84eb0dde 0x3fc621856500e6)) (q (w 0x10846af40ff8a7e 0x18142e6821b89e6 0x1af40cd8ab5189a 0x63c090419b8b86) (w 0x312a0c7c5c30d7a 0x664420422b8b72 0x22e4604832303f6 0x5940bb81b88333))))))))) (q (q (q (q (q (q (q (q (w 0x30dc42083fb0562 0x338c35c82d705b2 0x63c5ad822b0332 0x22cc48587b50726) (w 0x21cc45a88bb1002 0x279c18085fd005a 0x170c34686bd0b8a 0x1ba46cb88dc831f)) (q (w 0x18b42d48c8f03f6 0x284c13a834109e2 0x29c38587710b22 0x131c24d802d031e) (w 0x18446218301097a 0x3fc26584c31826 0x16441a1821a831f 0x22dc38587710c0a))) (q (q (w 0x201c460887d11ae 0x126c0398c13031e 0x3fc18084c30996 0x1fb411587ca831f) (w 0x3a41158cce8333 0x266c1c98199067e 0x66636180e31586 0xbfc1158215140d)) (q (w 0xe4c07187cd106e 0x216436183b90e6a 0x21443f787ab10a6 0x12f4263885d10b6) (w 0x132c261818f0c22 0x132c609807301fe 0x4c20c7c0ff0986 0x20da0dcc8370562)))) (q (q (q (w 0x132c60942159b1e 0x2e4431421b8986 0xb411682f48173 0xbf4424422b80e6) (w 0x224c3de874b01c6 0xd14699423591ba 0x107c4db874b04fa 0x23043dd88d70b9a)) (q (w 0x8d4116822b100e 0x3fc0c7821b0996 0x1a3435e87370e66 0x1cd4425422b8b86) (w 0x317c3c086370f7e 0x7ec0d486170bee 0x86c05c80730456 0x3fc26584c3031e))) (q (q (w 0x1f3c0cd40b98936 0x1e843e287cb0fb2 0x212a0c7c4f7125a 0x854430419b8c6e) (w 0x18dc42041a990be 0x1cd442042159096 0x86e60980730f6a 0x894139829d0159)) (q (w 0x1ddc0cc872900ee 0x13dc0c78071028a 0x16442078b05079e 0x66c039802d0c0a) (w 0xe4c17e8c130436 0x310c3068029139a 0x15942b5854d0b16 0x130c25e80b9138e))))) (q (q (q (q (w 0x126c07f84c70996 0xac43b940298a7e 0x2e62838828815b 0x20fa07fc18d106d) (w 0x65424d859109ee 0x3fc3b8418f8f96 0x130c26280cd129e 0x1f2c1a3818f1082)) (q (w 0x4ec38c40ff906e 0x1f2c41f84eb0dfe 0x20fa07fc0ff0096 0x33a427586ef15e6) (w 0x1dda0c7c49b0096 0x60441f81959342 0x1ea40c7886b0f0a 0x63e07f883b108a))) (q (q (w 0x103c36e8c19107d 0x226c27588491342 0x20ec422818f0df2 0x2ec579418f81fe) (w 0x50c16a81708177 0x16441d981630c7a 0x2ec07880f719ca 0x66627586ff132a)) (q (w 0x8520cdc1250155 0x1a9a10dc49b031e 0x2d641148345101a 0xc4c18b85eb1092) (w 0x1fac42185110a36 0xfb43b0884f1072 0x1c3424d87630b22 0x63c420818b0b62)))) (q (q (q (w 0xd14584870a8457 0x17b402186010d96 0x1ac412540438bd6 0x1b2c2dd845b0aa6) (w 0x210c33686490e56 0x1d8424d88390fd6 0x1c1211ac5bd0b62 0x86c11a83451442)) (q (w 0x10c2db8313062e 0xfb4115856d0776 0x62c3b18591081e 0x16c435a870d106e) (w 0x20e43f58843109e 0x86e0c788410936 0x211437c8d81106d 0x60c41b422b9076))) (q (q (w 0x8ae3ba822b0f52 0x3522030c06106cd 0x63c01642358346 0x8d6422883b046a) (w 0x20fc11a822b0329 0x19843b78116832b 0x15b42c18712846b 0x9a66748442849f)) (q (w 0x2b7a136c725014d 0x10c42b3429d881e 0x4ac0718880856b 0x71c17081cd065a) (w 0x1d8457981c085ab 0x333434e814d0dde 0x5dc16a84ad01da 0x73c1f082e10096)))))) (q (q (q (q (q (w 0xa5c4a340ed82ee 0x16d40e0c555029b 0x10ac14b85d685ab 0x17ec1c98c4b0326) (w 0x64e2da81cf039a 0x11fc16cc2b10955 0x312c3a985b71102 0x3b416a819308ee)) (q (w 0xf84170804b0b6a 0x32fa076c177039e 0x73c1f085b51896 0x70407685e902ee) (w 0x5dc2da81cf07c2 0xf1454b862c81db 0x16d4625834f0796 0xe4a0e0c1cd0b2e))) (q (q (w 0x23cc23680b9047e 0x15b435f40b9839e 0x2e431682510baa 0x126c2cb81c10ea6) (w 0x2e62da81cd01da 0x18b2076c34f0d09 0x17ec22280ed0d4a 0x2e41c3886f1106)) (q (w 0x16d4170804b039a 0x3b61a78cbe8173 0xd4400681910df5 0x10b45278433053e) (w 0x2e605c802c853f 0x1f4421981910031 0x34009801710a6 0x94407681d30bae)))) (q (q (q (w 0x5dc2da81cf069e 0x6461a8862c81db 0x214c2db818d0bd2 0x126c26281530706) (w 0x73c0e9888f0e5a 0x2e407681770b6a 0xb5628c847882a7 0x32fc03780c300b5)) (q (w 0x5dc3168477181e 0x30c2868cbe8187 0x5346e285550326 0x361443940c38b6a) (w 0x340098017029b 0x54c061c0c30327 0x30a05cc0b901da 0x30e0bb81cf03a6))) (q (q (w 0x2ec1eb85390d45 0x218411283b70cea 0x95c42d87ef0c86 0x3e41868305094a) (w 0x2d1c03782970316 0x8e465f89471362 0x2494061804b0b6a 0x7fc17080b91332)) (q (w 0x5dc0e7830f124a 0x1e9414e40c38172 0x1d4c4cc830b176e 0x5dc2da81cf03fe) (w 0x2e4492830f069e 0xb8406180ed0096 0x21bc0ff81968173 0xe1c14f40c382ee))))) (q (q (q (q (w 0x135c0ff852f0a56 0x6343d740ed82ee 0xa7a0a9c8530fa2 0x54c1748b550a06) (w 0x32fc076c17701da 0x54e05c81cf069e 0xa5c0378d6304ad 0x14d405386fb1426)) (q (w 0x21cc429887f033a 0x3443789a51106 0x6362da802d0b7a 0x16d41b1858d0569) (w 0x32fc0c68947032f 0x12a0a9c0b902a6 0x130c4d2887f05ba 0x142c29582e90936))) (q (q (w 0xb40a980c301da 0xb842de81770172 0xac444e40b9839e 0x220c43f85350b8a) (w 0x30c2061c5bd134a 0x17d40618a4f104e 0x73c285862d0bd2 0x3b61a785b5005a)) (q (w 0x1a3445c89f1116d 0x7ec15c85c30c0a 0x2a142078275051e 0xb8424d860d104e) (w 0x30c2fa80b9038e 0x16d4016862d0bd2 0x54e5be889e8187 0x54c02582b10bc9)))) (q (q (q (w 0xa3c66d415385c2 0x35020c6c1c7185a 0x15b402581fb17a2 0x1d944f3889f051e) (w 0x17145f485d70ba6 0x14fc061818d02a6 0xb8431685e90bea 0x3b41a785b5005a)) (q (w 0x21fc34b81fa8187 0xa3c18088791106 0x2fa42eb861916b6 0x17f40e785bd0c46) (w 0x16d40168e0509fa 0x30620a9c0c309e2 0x21cc45c81971ba6 0x29c317896b1146))) (q (q (w 0x2e40a9840f09e2 0x21ca0a9c0c301da 0x1bac0db41978b22 0x134402585c50b22) (w 0x54c24d819714de 0x3b406184f10a1e 0x30e05c81cf05c2 0x18b4278850b032d)) (q (w 0x73424d81c10b2e 0x30c1a780b90b6a 0xe5c22285d081db 0x17720a9c86f1106) (w 0x54c5ad41978a32 0x65c07681cf09e2 0x1b0a0a9c5b50a7e 0x103c09c419d81c6))))))) (q (q (q (q (q (q (w 0xac41858592836f 0x38c0ce81608383 0x111416c4161892a 0xd3c0a9862d0bd2) (w 0x9a43c742578b6a 0x1c3a134c29b09ca 0x103c13488a3094a 0x95c42b830b0c6a)) (q (w 0x2e40e782e108f6 0x17ec1c385e901da 0x16d41a781530c5a 0x12a12bc0c3039a) (w 0x2e4170825702c2 0x7342fd846901da 0xd3c0a9862d0186 0x67424a41618b6a))) (q (q (w 0x12c22284aa833b 0x58445882b1033a 0x18b42f485fb08d2 0x2e40e682e102a6) (w 0x3b4061834f0b6a 0x54e4f888da81db 0x54c68b89f110bd 0x170c35e868d078e)) (q (w 0x302c40881fb04ea 0x30c05c82e101da 0x4b424a40c3805a 0x4b6440802c81db) (w 0x266c25c890d01d9 0x294215812d01c6 0x73c0d582970bae 0x3b2052c0c30b6a)))) (q (q (q (w 0x4b2022cb71008a 0x1754527804501c6 0x311c39688110bae 0x73c05284c50142) (w 0xb840e6832d0b6a 0x2c443f240a5838e 0x18143d2840f0e76 0x3b62e186bd0b22)) (q (w 0x129423f814f1161 0x267c0908ccd01da 0x170c39b86bd0d3e 0x2b2076c2e10096) (w 0x19ac03e812d99ae 0xb406180b90b86 0x3b40d2807d83f6 0xb406180b90b6a))) (q (q (w 0x20bc67d40ed814a 0x12c29f8c0503aa 0xa3c5df81f705c2 0x3b4052853f0b6a) (w 0x335c07c85ca814b 0x38c379815481db 0x274c022807f0386 0x175c2ea81f7149e)) (q (w 0x1314050807d1022 0x9fc66b80ed0096 0x2e42da81cf034a 0x734196853f0186) (w 0x2941588925038e 0x9c2022c02d05c2 0x274c0fd8ba70466 0x175c04e84b907fe))))) (q (q (q (q (w 0x6ac66b82971022 0x2e42da81cf039a 0x29402289250186 0x205441987e480fb) (w 0xa3c2eb840f0c5e 0x1f4025812d03f6 0x2940228999140a 0x30c05c85b505c2)) (q (w 0x4ec0564045805a 0x21940fd88570f9a 0x1f61708275051e 0x4e43c6886510ad) (w 0x7542b583950816 0x2f5c050c0a712d6 0x1a7c170894f0a7e 0x20442eb840f0b86))) (q (q (w 0x30c05c85b500fa 0x1de203ec045005a 0x218409d873b068e 0x1f4052c8ab0fbe) (w 0x2e41708045129e 0xcfa022c02d0186 0x2e40618771068e 0x351a03ec2e1129e)) (q (w 0x175c20785c30142 0x2b40fd828f177e 0x1f442b87cd0276 0x253c052853f0b6a) (w 0x2e4061802d05c2 0x1f543c6860680fb 0x1c2c34f834717ae 0x2162050c5c30ee2)))) (q (q (q (w 0x215c3e681ff0caa 0x136445f40ed90a6 0xc2c37281ff1162 0xb8407680a1124a) (w 0xb406180b9039e 0x7ea022c07d008a 0x11203ec28f025a 0x16d403e85d7081e)) (q (w 0x292022c02d0186 0x30c05c8045140a 0xd1c3594045805a 0x22ac3ef88610276) (w 0x1f5203ec02d0186 0x213429a8347175e 0x194450989d70672 0xac42e180a70e52))) (q (q (w 0x30c0e386d7044a 0xb429f8045031a 0x2862da807d05c2 0x17144eb87651b1d) (w 0x15b405081fb015a 0x1140c680c30baa 0xb842da802d0a7e 0x77c32f40a180fa)) (q (w 0x7ec056822d13ae 0x30c0508275051e 0xb429f8045031a 0x11603e82e10b6a) (w 0x1d6439882e31add 0xc0c18386710c92 0x2864cc812080fb 0xc2c29086b706d1)))))) (q (q (q (q (q (w 0xbb469582ea814b 0x34009814c8173 0x1afc25280388187 0xc740fd84910d32) (w 0x15b41e589b10602 0x2fa463e8275052a 0x65c28c85550ba6 0x11540618b5b0972)) (q (w 0x14fc31381d10392 0x304c06c850d005a 0x3b64a38177197e 0x1d9434c8d430351) (w 0x16c42e281fb0ec2 0xa5404b4121974e 0xc0423c80390242 0x9d42b683cb1362))) (q (q (w 0x15542e98be918fa 0x8dc11581970a32 0x3c4da8b5b0972 0x3640768009002e) (w 0x14fc65f8c130a1a 0x5dc0168627128e 0x3b60e881cd0392 0x48614b806f0165)) (q (w 0x48400a829915d1 0x2d6c25c804101da 0x5dc4a383a31826 0x5665f850d002e) (w 0xac41a84c91419 0x55c03580771b0a 0x5dc26f8bf70162 0x304c0208cbf002a)))) (q (q (q (w 0x3002096c18b128e 0x62c096829901da 0x251c60980410242 0x338a096c177197e) (w 0x104090829901da 0x200a076c177197e 0x55c03581290056 0x5dc0768bf70162)) (q (w 0x12e40968c130082 0x540618393128e 0x8fc65f850d0a1e 0x251c06183930972) (w 0x32fc287850d002a 0x4cc0ad40158746 0x155c2b4885e8057 0x1b742b680cb131e))) (q (q (w 0x170c275832b0d1a 0x107440e85bd1a22 0x10fc5ae40c38f0e 0x210c4238a650b7e) (w 0x212c29f88ed1072 0x54424d8419082a 0xfb40c7884101fe 0x20ec537804b09a2)) (q (w 0x118c12540cb908a 0x32c2c840ed887e 0x210424d822b0c0a 0x32e2e286eb031e) (w 0x1d0207fc3bb0291 0xeec021412d8332 0x24344a786bf0b6e 0x213c41b812d0096))))) (q (q (q (q (w 0x181406584f50dd6 0x126c41f85910b8a 0x8ac41c87eb1086 0x63c42088451076) (w 0x1fec3e38e1a8087 0x5141d9802501e2 0x1d0405d877709e6 0x1814375899f107e)) (q (w 0x12c2c885c50e6e 0x20e43f588430936 0xf940c788410456 0x2143bb40438086) (w 0x191c21b40cb8456 0x1b0c07380e50196 0x8ac41c87eb1086 0x132c3d4818f1082))) (q (q (w 0xe544c740438086 0x86c021883e8197 0xe342a686ec8087 0x4ee1158214825b) (w 0x21020a4c9e70b89 0x4b20a6c8a317a2 0xb6c0de412d8a96 0xa4c1478c2f15ba)) (q (w 0x54e3788474829f 0x6420aac30b06d1 0x15441c68341068e 0x30f409c415b8a9e) (w 0x176c2198c8a82c3 0x72c0e8827504f6 0x232c2a7854d039e 0x1984481418f84fa)))) (q (q (q (w 0x1ad40ad83688323 0x1a2c0c180eb0322 0x276c33b87b90602 0x229c6008551154e) (w 0x6460e881cf0396 0x231a0cbc40f0a4d 0x111439b899f0fee 0x72c0e881cf0d16)) (q (w 0x1d9a0cec8a7119e 0x30046a78c8b0866 0x6ae0e781d10396 0x75462f83c105fd) (w 0x6ac46588c7043e 0x13ac4ca85c50eca 0x234c0168631054a 0x72c600815b1186))) (q (q (w 0x229c0a281cf03a2 0x9920c8c19d0322 0x15342a5808f16a6 0x7ec0c780a7130a) (w 0x15342a5819112b6 0x73c0e881cb1802 0x56c0a286b2831f 0x7440e58c01108a)) (q (w 0x233c453818f039e 0x63e180876a82b7 0x72c60083a30ca5 0x6460ad81cf03a2) (w 0x18ba0cecc9b04ea 0x13c454b840f0746 0x15440ce83410c5a 0x56c45a854f0a9a)))))))) (q (q (q (q (q (w 0x6ae1808c5e833b 0x70e18584a50c75 0x2b320e3c15b0745 0x256c063810b8216) (w 0x56c45a854d0a96 0x71c54541cd833a 0x674465815b116a 0x7de2d8870d09e2)) (q (w 0x11ec096841902c1 0x22d40e781cb03a2 0x67403988cb02b6 0x7346a8412d918e) (w 0x71c1b4830113b6 0x18b41a0812d112e 0x15442d886b503ee 0x7440e58c010a9e))) (q (q (w 0x112c36c412d839e 0x6fc1ee863d1af2 0x14d40ec86a30c86 0x1594278801f1186) (w 0x1a340ea862d128a 0x197c1a08343068a 0x9f411681910b86 0x1cc463812d03f6)) (q (w 0x15042a8854b005a 0x21dc402854f0a9a 0x73c0e881cb1802 0x257a096c19d1196) (w 0x3614401415b864a 0x64619484ea82c3 0x1b3a0cec90510cd 0x38c3ad41c7845a)))) (q (q (q (w 0x736096886a8397 0xe4a0e7c38f08a9 0x4b44c141d1825a 0x7de096890c83b3) (w 0x293a0ffc12d1469 0x4b451d4215825a 0x4609680108437 0x29ba005c12d0015)) (q (w 0x4b44794233825a 0x8fe09684d0846f 0x308a12bc12d16b5 0x4b464e4269825a) (w 0xa4e09686aa84ff 0x352a14bc12d0a11 0x4b4232429b825a 0xa7e0968b9e853b))) (q (q (w 0x27f215ac12d0971 0x4b427242b9825a 0xb6e0968c7685b3 0x3632171c12d0df1) (w 0x4b40f542ed825a 0xbce0968cb683d7 0x10ba182c12d0ead 0x4b40de430d825a)) (q (w 0xc3e0968504837b 0x74a174c12d05d1 0x4b44d341d3825a 0xa36096828c8637) (w 0x1d1a096c12d029d 0x1334205414f8b62 0xb9e173870a863b 0x96e27586dd04b5))))) (q (q (q (w 0xc7e1ba83771339 0x207a194c0c519ed 0x52418f432d84b6 0x5dc3b8431f805a) (w 0xddc5ef8736867f 0x37621a8c02d06ea 0x1d9449e4363868e 0xd9e1a885c5054a)) (q (w 0x21440c583330ca5 0x207a1c0c35110e2 0xe0413a825f04e2 0x1d9403b855f03aa) (w 0xdc42e285870b96 0x21c4428818b06ee 0x21f41b380e310fa 0xc7c41c837706e2))) (q (w 0x22145d5878884bf 0x1034475841b00ee 0x3141b98371080e 0xc7c41c81f510e2) (w 0x96e12f825b103e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,282282671486287042300231286798),(2,14794586003383372562438),(5,98967590600839),(8,98967590600843),(10,132506185343009),(12,657604719695413264),(13,29233222134314316329596799643072931738253458063370),(20,136905305563302),(21,6936696433976766726171),(22,114),(24,75264524574524632911257745),(25,1941675),(26,69521204589650608743833750),(28,1753174),(29,6752269527285920596103),(30,65289410570967669760229511),(33,119309226369078),(34,16174653495),(35,118757322833991),(36,1117019163707097185),(37,14362787926),(44,66497856761722834556936331),(45,8117414157133615890578),(46,190229672452187),(47,10403070095),(48,35738154893360),(50,8117414157133615825034),(51,584374197137547170308611612812),(52,156548001685547136136507382776407676731426),(54,127005874454574),(57,1966170),(61,117578587792389118355488785),(62,33801217360022313011377338762068873468206637219874),(64,74960558986074156327886999),(76,1035928528602734689),(77,8892344067806392090784),(80,96723216163137276472983584),(81,66498631664601462463430801),(82,36574286156377732552253472),(83,424),(86,517972784711065626),(91,75264118786712700137832642),(92,767611684168065468537604784168),(93,517963990832963606),(96,2028471242300489109506482273075206),(97,59848248285538505636446222),(98,335),(99,9150666050926625734753),(100,1035946121862725766),(101,1504311684532150286),(102,123709487775768),(105,116010826260627),(111,544757697290793403921059741836),(112,995394484165582994),(118,517967839459205205),(126,118477903405421912725274630),(127,13208332681419567013961),(133,118209782341767),(135,129757136986173),(136,12618090917005437362198),(137,614083246406513842272831848534),(139,100955858448327420332474385),(140,8855085735306087104538),(141,175926222979101),(144,72845455256526777952116872),(150,9187564043225642967215),(152,126451622346802),(154,50032745381907),(156,58829979648070),(157,1080987068085764150),(163,34155991687204313848209440),(164,371),(165,5608458752491461664792),(166,111833903275417132113592407),(167,369),(169,9187523510828996673688),(170,11806461178467179749408),(172,123709554950301),(173,1121523864993980569),(175,292764765795909654),(176,1008886590141939745),(177,117269494288334069109948482),(186,16644964442),(188,10470228001),(189,10470162465),(194,6641625099886482169889),(196,6510313489),(198,75264524664630714949877933),(199,824191720983101466),(200,47834259308566),(201,15033983009),(202,123707273224246),(203,1657439569421631592),(204,164715775270654772721044123433514182131744),(205,537328847096122236276697055372),(206,1288165840923664406),(211,7969808679346279465096),(212,108207347177501578609819695),(213,100617394896953),(217,203417369329699),(219,114906146496582),(220,1035927977638912064),(221,136351119769643),(222,9187564043223227007144),(223,14905419600110310195234),(224,544998781192953878),(225,36574175444400187866800160),(226,873797843311214726),(227,481941788668846094),(229,10133651470),(230,1013428126678753425),(231,14161649810),(232,116561924391106),(233,1085491219684409504),(236,123709890822338),(237,13208413748962376736809),(240,2089335797133173826439968242941962),(242,10846928735012546469894),(243,10847144907794660253702),(244,10847144912192706764806),(245,824257699667894444),(246,1121523315976298665),(248,127008761110697),(251,977399330331181209),(252,1121523313090437255),(253,1425454),(254,1360219038525284394),(255,1013429227600052418),(256,61146921975065661993044060364001869858),(261,1080949679992610849),(263,1612345298024603689),(266,1085491219483205826),(268,594274089419844137426158207116),(269,1121520016837673154),(271,108203325485551235583762470),(272,131951059927073),(277,12214255649),(280,10994736874783114616842),(281,1121515618656944322),(282,15237983500606470619153),(283,121510599205058),(287,1121515617918664857),(288,1639370192847233067),(290,1121528813467541680),(293,63779392733266),(294,36574175408367542557081632),(295,111230362932560310414999606),(299,121509458231453),(301,1835075),(304,11142342363015744405542),(308,1013426478418247825),(310,359),(319,74962293209700666021634215),(325,2271877479334687806636249575604240),(326,810745251450986635),(329,1013430875457790097),(331,9187491972985744785565),(333,1013416579323601041),(334,74962293182695013323702466),(335,1013431425616593053),(336,126451555524672),(337,96768567328814),(339,136123914217833421882641177194563043934214),(342,123705259122711),(343,1396163716931960851),(346,1085484072456175761),(347,136903627563161),(348,810744151738220686),(352,702645112874147868),(356,8560329705972183736494),(358,126034796609696959604080660),(359,9187514500331140169928),(360,1288077326546059289),(362,8892393611801749258441),(364,1085491218274820249),(365,8302003221452083970208),(366,517970588104065111),(367,508942496047685664),(369,123708078497937),(371,2398324453952643661847),(372,9187564039927376658592),(374,98967926169768),(377,98967590600871),(378,13355960682153648021546),(380,1121522766153703619),(381,828762948696719399),(386,8892375600152152965314),(390,9187491965286881665169),(391,72543851085512612322189457),(397,72846082657523057020125360),(398,6774572423133787505701352387002382),(399,548919),(404,4966629423),(405,62129386946608),(406,1425475),(410,11142108166489272180750),(414,17780452848009835958736776225416757266),(415,88515048603704),(420,96768768704551),(424,548914),(427,3947819430396628746254),(429,1630362445917413423),(430,101167352111273),(432,117659958435863),(433,172627688046621),(434,1121496924475826326),(436,1441187618913452064),(437,157236270063638),(438,1441187618644951072),(445,1663114),(452,1504264404861640721),(456,1558308700170182743),(459,14497112150),(463,75264635367604908268863682),(466,1121523315976626377),(467,199018786078731),(471,126457260597382),(475,56630755123222),(476,30226724568579881277063197),(481,5838995482),(486,131951865233456),(488,108208048162776981355307078),(495,12175328519691929477130),(497,1080992019110232232),(501,10469507105),(503,1630361895557537869),(508,1277985),(511,3154378778),(514,12766687287315840819219),(523,126453501706273),(529,2332724718724998253256490438705158),(531,11806425149670160793647),(539,123314123386406113793802265),(550,12470404365078758055954),(551,34458149440711615975153682),(553,1035946675779821768),(554,14228807826),(555,83572547919905),(556,108207716328559133046915136),(560,100949475338879189205049358),(567,616566985868110797346587410584),(570,9187523502580377649304),(572,118761685942470),(580,34759864332729215900639257),(581,1040455772025577518),(592,347),(595,9187564043226314358957),(597,63779392602162),(603,8523229028602338467990),(605,2147696657),(608,190221619183627),(615,52174531574135881825911141957540126766),(618,1585320401323098144),(621,9150634522432981614804),(622,8117288054694178029595),(624,1693419988130136120),(627,7017998479299053705291418459914246),(629,428),(636,262473513392659557448776220682),(648,1693419987324829752),(654,1585320401323032608),(655,16616688715104353277841031299877453839),(656,1693419988130267192),(658,1085494517749383337),(659,1657386792527921232),(667,194620672491619),(669,194621209395299),(670,111834013960417611940257874),(671,227),(698,1657386792527921200),(700,1666395641519685651),(701,1288079524898275353),(702,13282160193960348811304),(704,16617317561419301641822431885672923142),(706,1657386792259289136),(707,2147663886),(711,2398328957551801188366),(712,53332488683552),(713,30790016974870),(714,1117020816129196200),(716,10469777441),(722,48384350666807),(727,32947139713123221101887532),(728,413),(737,432),(738,420),(739,113652751966364216383438932),(740,3355787290),(741,2147696662),(743,8892398123648451731622),(760,33853944681719847509622818),(761,1675405039931916340),(770,53332220182560),(772,517972787932479526),(773,35737349390365),(781,1121530463204606041),(783,9187564045975429062872),(789,66496823744058005826723980),(791,53332488618016),(792,4026941466),(793,118210990121095),(795,62128917250080),(796,4966629390),(798,14351864145614343323654),(799,58827899027503),(800,14499438098204019736582),(801,14315123789751604543522),(802,14942159955973048975366),(803,15089733908562725388294),(804,15089887040847405711394),(805,3449143),(806,34155991687204313848217632),(807,5755600349620567539726),(808,3547451),(809,35738154827808),(811,166029410197518),(813,3514649),(814,1414189110893363247),(815,26391433527334),(816,3383583),(817,7870322672226120318008302663680034),(818,1121528813870227632),(820,436899747497435168),(821,3547423),(822,14499591230488700059682),(823,14647165183078376472610),(824,14794739135668052885538),(825,14499591248083033849922),(831,206716307021912),(835,11806208971939372072977),(836,303),(838,3547439),(839,1121528264047395029),(840,11437526296992653131814),(841,463901001410535438),(845,436899196801646618),(847,3547447),(849,58830449360938),(851,4026875930),(852,792351447766887042228163149856),(854,13208332681418425950255),(857,63225945579546),(861,10469244942),(862,3547457),(864,2028448957264014187361744988487686),(865,6107168790),(866,3285347),(867,3318091),(869,15052993570294320398402),(870,571983612963129057768741535770),(872,103916131229862),(873,465561775549407417097021457150760245018658),(874,24294154275),(876,50583642456090),(877,100616455241874),(878,3514703),(884,508942495779250208),(885,3449175),(887,3514711),(888,136904701575337),(890,9663938582),(891,1585320401255899168),(894,1103448436743397464),(895,3514715),(896,277330306866150144393750085666),(898,1441187618913386528),(899,8782530966338704686193726175051790),(901,35737886392352),(904,279805884528870633537433624608),(907,83568923975735),(908,12765966617366948659226),(911,188030850195478),(912,277331515976455221854708318214),(913,175932330164280),(914,3481959),(915,123314123386405015691821122),(916,63225609928730),(918,14497276099),(921,3416427),(923,416),(924,10469720097),(930,136905572950073),(932,492747478663925329136374149912835142254626),(933,96718234826095207838384153),(934,13577312604388260847663),(936,3416435),(941,1745010702),(943,122408203798455938494070850),(945,1585320401054597185),(946,3449191),(948,48384350666774),(949,828762940776906778),(950,3579064711049474424846),(952,35738154893344),(953,58827227914266),(955,6107168782),(960,1008906382290452512),(961,16107044891),(970,8892344039765488893968),(974,30225580753343275612766225),(978,85768417288256),(979,247615514018863101733507317775),(982,58827899002906),(992,1008859099263885338),(1001,30225580753347674598817824),(1005,9664413729),(1009,36574175444396339576037408),(1011,1121523865061097589),(1012,123616834470152191827386402),(1014,819754099772031030),(1016,80273610948672),(1019,190222692999250),(1020,1121528813870096557),(1021,14315123807345938333762),(1023,80273610948698),(1028,435578046347548524027308050943971300679686),(1030,12214255643),(1033,8265105163726017003542),(1034,544988887064903712),(1036,1540294300318351379),(1037,1288077325875019790),(1040,136905372786883),(1041,1396179112242372646),(1045,157236270063648),(1048,792375319291987964199147216928),(1050,65289410557456870878118033),(1062,13356478600509110353962),(1085,7969961829224621981831),(1088,63225677144086),(1092,517973337956999210),(1096,10552222205138275000352),(1098,24832032869),(1100,1117015858930720855),(1101,123709018054809),(1104,3154378774),(1140,544997684231733304),(1141,1504264404458881094),(1142,9187564043226314383574),(1143,196819561537603),(1144,196819561537571),(1147,2629919),(1149,931005871798895180185370263648),(1150,190221015056410),(1151,1035913683047817277),(1152,1666458320326098994),(1153,157236269940758),(1154,10552654568846659166230),(1157,1035951067315855456),(1160,15435874331),(1168,1396207701423751223),(1170,136352528539703),(1171,517964540790104090),(1172,11142297321521979711530),(1173,11806425149669892284448),(1177,1085491220019650705),(1178,126448535339046),(1179,131951865233469),(1180,13651113095330674720818),(1181,16443400338),(1183,9150670557827942711496),(1184,157236269940750),(1186,1360145914559586318),(1187,15033565217),(1188,136903359135890),(1189,126450683093025),(1192,118211527385238),(1193,1035946675981140177),(1194,1771099123350495248398),(1195,2629947),(1197,1044962122311065775),(1199,1121523864993988761),(1200,1121523865665069209),(1203,131956428898385),(1204,3514721),(1205,3481935),(1206,8264934056631018258465),(1207,8264573734568719499278),(1209,15975961310915394396174),(1210,96768768704678),(1211,549957784193497929607120731413282958934050),(1212,1116992773347090489),(1213,3416379),(1214,75263934278737916188688529),(1215,32040297801453765893636102),(1218,3481903),(1219,792356587398716329195192311840),(1220,2066283061724913549334),(1225,1040432131183337622),(1226,3514655),(1228,1117015865104793657),(1229,14430003350),(1231,3416411),(1232,100065222246415),(1233,9187564039927108223160),(1234,136904701403248),(1237,130304208887976),(1238,136349106503695),(1240,136354475212833),(1245,7248560192),(1247,1040432130981970062),(1248,7932973750639742083210),(1250,1585329197751664672),(1252,13208413754460270542886),(1256,972895731307700371),(1257,118211795427475),(1262,1049465171511795922),(1263,1044962122311319761),(1264,3481969),(1265,972895730301067417),(1267,3449203),(1269,833263249520951440),(1270,118761685803158),(1272,11142315362309238030383),(1273,65289669010057027776749704),(1274,9150620989088540139584),(1275,13872496542763753201720),(1277,118207970197537),(1279,1085481871218172070),(1281,1360145914492403726),(1284,9187564034427402395801),(1287,83568924221463),(1288,1008885487811297312),(1291,1414193508939915290),(1292,1288077325338148889),(1293,544988887400448032),(1295,100065759412247),(1298,1080959577744744497),(1299,1080943079768596527),(1300,101167351906355),(1302,118211594215559),(1303,131953543487632),(1307,103915929870492),(1308,2028404388097315963414624241598479),(1312,534855084408654759800486330503),(1313,1663119),(1314,9866182799),(1315,14564352146),(1317,8265132240304329556001),(1318,1117024661197946937),(1320,123709555318944),(1322,9664200736),(1323,247615514018863101733507317766),(1325,1288077324331466777),(1326,1035927976699158551),(1329,1639371844329496620),(1331,2028466291749516060052333485178886),(1333,1121520016703504534),(1337,1121528813870252208),(1338,1012721393541574235948188811274),(1343,75264524664630714949877934),(1347,157232310493206),(1348,2028456387322249135360833805762570),(1349,1585329197751697440),(1356,1657386792527921249),(1358,1585333595798052896),(1362,183624683593798),(1363,1121530462734835865),(1365,1121523315305160857),(1367,1085491215791685665),(1368,1012735900393173226457181380626),(1369,118761685926023),(1371,1121530462130856089),(1372,109413756493959),(1374,1121520017039089872),(1379,1540287703315832914),(1380,1288077325875019802),(1382,100617059221639),(1383,55315034689386229911437448),(1384,13208413754460270772294),(1385,190221686366290),(1387,7114334241),(1388,9150404794861318774800),(1390,1121530463808970968),(1392,1414189112973738031),(1393,15089733908562725429258),(1395,123709555343393),(1398,79172421369905),(1399,190221686366282),(1400,500915750973232424705161973518060919259202),(1402,360328654267564046),(1403,1121520016703488160),(1404,1396163716999209010),(1406,12322934004627232448586),(1407,12765849518829506093138),(1408,157232310468625),(1409,15033253921),(1410,131947905556544),(1411,123708816728209),(1423,901329760518984575619112189995),(1425,12618090910408166268998),(1431,1013428127618302105),(1434,4243003368771047079958),(1442,75264155639668449299849369),(1447,1558308699096408138),(1454,247616118703174372530829410332),(1457,222108463186019),(1458,968389381894381703),(1460,118207567044679),(1461,1630361895557636173),(1462,1121530463808970936),(1463,127008761258150),(1466,1085481871217631337),(1468,136904768413877),(1471,127008090284233),(1473,1666466566462398514),(1474,111229698818183583327068231),(1476,1121523315305275561),(1477,65288746528717261354746001),(1480,1013428126947156118),(1482,96768767647759),(1483,1558304301117038618),(1485,1842008533760172038),(1486,117269494144196338226946082),(1491,1085463728873414798),(1492,1085463729074946190),(1494,1044962122311000233),(1495,1630361895557619754),(1496,28723388481),(1501,96218677100583),(1505,1035946125889290374),(1507,1040432681274695830),(1511,8486452642841458229398),(1515,1396179110161997862),(1521,1121528813870399654),(1522,15033122849),(1525,1504258906229702670),(1532,131951865233435),(1533,1504264404458881038),(1534,3948013103323621482510),(1536,98967590600768),(1538,1040455773099180166),(1539,126458199072832),(1541,1117025214175502509),(1544,1116976276981891161),(1545,15033630753),(1547,1504261105521393734),(1548,1504261105521393678),(1550,247615514129579596624601300998),(1555,13577348635934797389872),(1558,1121528814205984944),(1559,1121528813870317752),(1561,117659958722583),(1563,1121526065158389941),(1570,1630362445917470767),(1571,1085497267669303441),(1573,9003074067446503940253),(1579,131955691233424),(1580,972895727415115923),(1583,101167352152230),(1585,792729752825061391),(1587,131947905630289),(1588,941344690761965702),(1592,896308694488260742),(1593,1080963972637270070),(1594,157233317101590),(1596,157233317150742),(1604,13208386729564038815782),(1607,130303940485286),(1608,792729752825946256),(1610,224308023345251),(1611,1035946121862627411),(1612,157240632016918),(1616,13086498841),(1617,1121528812863414441),(1618,14462490573459618586630),(1624,1288152645173108768),(1629,1288059732145324039),(1630,123615100178949695544115210),(1631,15033663521),(1632,136903225057464),(1634,66498483964537087903039633),(1635,65289927079803932852248712),(1636,1040432681274720431),(1637,1612345298024849446),(1638,1396179110161997846),(1642,828762948898177171),(1643,1277979),(1644,157240632016910),(1645,75264524642109965081100456),(1647,123152483745867),(1649,1008905284121591904),(1650,544988887132012576),(1651,792729753228730503),(1656,11437499296285676986415),(1659,183623408468015),(1662,3367548648892260790728930442054176270729756678),(1663,157233853997081),(1666,1819518574713471015),(1672,131951059410991),(1674,1035911484024561697),(1675,544971292731113504),(1676,891425031574052344718489354278),(1680,65288783476248604570755222),(1682,4464621008333423632416),(1684,2069053383298060412922936460328966),(1690,1040455773099180175),(1693,1751936541212762118),(1698,1085495068646047889),(1703,157234525061137),(1707,8855473083357954695207),(1709,14351864157160289263626),(1716,1558298803491717149),(1718,13651108582384393183287),(1719,112443752355270242096021554),(1721,224307486441571),(1722,10884029392041627942946),(1724,14942272563556993163270),(1727,503637843795665278203456558679590902759458),(1731,1121528813870252237),(1732,856757874586225719177231654945),(1733,1558304301049856011),(1737,157232310493198),(1742,98967590600794),(1743,1080990361923018823),(1744,6752256010987332444249),(1745,16643981339),(1746,136903694672053),(1747,103916198355110),(1751,1288161442339749902),(1754,16443138194),(1763,157236001480729),(1766,12618608837559453409302),(1768,74962256293718160435437736),(1774,157232310435857),(1776,13208620921142909927527),(1778,1121528813870391501),(1779,166029410254886),(1780,1121515066753458342),(1781,116010759012502),(1786,183623811121199),(1790,100617193644201),(1791,411078048925822023393198867443441444667426),(1793,1121528813870317781),(1794,1121528813870252205),(1802,1040455772025577647),(1804,15827824379233628250182),(1805,12765664862997775466522),(1806,132503030800430)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2400873 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21a41a2833f03a5 0x221433d84850cda 0x81c0f286010bfe 0x1d942af88ef15a2) (w 0x92c2e286ef0586 0xdbc1b884eb06a2 0xc3f9887506ee 0x96c18f885106ea)) (q (w 0x21f4016832d04b2 0xb6451b4003911a 0x33243688081065e 0x17a4152862d1326) (w 0x173c0a485e10bce 0x2dbc0f881d91ba2 0xdbc00181f50a7e 0x96c016837506ee))) (q (q (w 0xe18f8839065a 0xa24138809d0f11 0x317c180864d04ea 0x14ac6f4840f02ee) (w 0x76444280290a52 0x256c5b78be30ada 0x96c428836f0a7e 0xcb418f883903ea)) (q (w 0x130c38f40818006 0x15b417f861501c6 0x1d942af88ef03aa 0x171437782a50bd2) (w 0x21f427583510496 0xdd41bb83710102 0x20e4001825b005a 0x50c0b84003863e)))) (q (q (q (w 0x39465e4081810a 0x4fc571409d8006 0x20404e816f0b0e 0x216c3d58c13086e) (w 0x170c33588590fde 0x17a43a2409d8006 0x4fe25585930176 0x172a0a1c3850399)) (q (w 0x2152074c7b501d2 0x353c3cb41498786 0xa240c3870a83a7 0x5c447b836c840f) (w 0x13842f687008497 0x304243425b8a22 0x1eac0c087868183 0x32843d7418188ae))) (q (q (w 0x16c435a898684bf 0xb9c42187068587 0x22840478265035e 0xc05389850b86) (w 0x21c31e42e784fa 0x356a043c003011a 0x99c00183ff00a6 0x2f415f8b9d010e)) (q (w 0x293417782eb1a2e 0x203c4258d5711ca 0x171432582e71192 0x21e16180a7130a) (w 0x13bc0268aa50d81 0x127c52b863909d2 0x23600184450952 0x6bc0da8ccb100d))))) (q (q (q (q (w 0xb0e2308586857f 0x58a0c7c18f0ee1 0x1054175c0811ab6 0x13ac3028591132a) (w 0xed409c42ef8006 0xbfe001851302c6 0x317a18fc0031511 0x3146fa432d99aa)) (q (w 0x331c10e812a818b 0x4ae06b84c50342 0x87643189370ee1 0x2654197c25d1b25) (w 0x1f8427583cd0d4e 0xcfe431820b126e 0x8ec104851f1b25 0x8741e689950556))) (q (q (w 0x13ac2e586310d4e 0x24dc3f088c9101e 0x87600188630416 0xd463b484030c09) (w 0xbc468281e30c89 0xd9e00180f915f2 0x251210ecbf90439 0x7ec46e836f8d12)) (q (w 0x280c51c865e86e3 0xdce00180a7130a 0x31a1bac53511b9 0x23721b2c99306ca) (w 0x138c56343779832 0x1b7437784070703 0xe1e46b8d9f09d6 0x103c27586dd0639)))) (q (q (q (w 0x1e6c03f8776863b 0xe4e2788926871b 0x14b21d1c7831669 0x2eba16dc2db0a0e) (w 0xbaa1d6c3d7163e 0xc3af42eb8006 0x1600180048777 0x191a1e0c0030c89)) (q (w 0xc53a43c38006 0xf1e0018af0878b 0x1fea1e5c00316b9 0xc36543cd8006) (w 0xf760018672879f 0x19021f0c0030c79 0xc55843f58006 0x100e00186d287f7))) (q (q (w 0x782203c0031735 0xc67e41e18006 0x107e0018d5a881b 0x16ba210c0031a75) (w 0xc6bc442b8006 0x10be0018706885b 0xcf2218c0030e41 0xc153433d8006)) (q (w 0x6e001801a854f 0x1c9a21fc0030fa5 0xc1dc44438006 0x112e001879c8773) (w 0x202221bc003086d 0xc03d44578006 0x1a6001806880f7 0x16020b1c00302c5)))))) (q (q (q (q (q (w 0xc0cc44618006 0x66635a83688007 0x2da232c15119ad 0x339c4ba40b785f2) (w 0x5fe0bf83b888d3 0x1c1202cc00f00b1 0x1a340b883b9866a 0x13ac2e189950d7a)) (q (w 0x251c557817a88db 0x11f609b86a688ef 0x194c1b4828915b1 0x378223fc5c30d7a) (w 0x120e30e832d0ada 0x2722242c3e10799 0x3222243c8e916d2 0x10bc2e1426d84da))) (q (q (w 0xd461a88586891b 0x127e0fa829513fd 0xcfa256c0eb0ef5 0xaa4166433f97f2) (w 0xd0c18985ef01aa 0x19ec1fa83dd0cda 0x107c32140d583ca 0xce4029833a8553)) (q (w 0x22ec14d87be80a7 0x82c110818b0306 0x172a105c863110e 0x1f2110c63105ca) (w 0x14d41a2872513ce 0x194c05385c50e16 0x203c46488dd1a2e 0x8bc41882a6859b)))) (q (q (q (w 0x1ca43bb86b50d3e 0xb34172c5b10b86 0x237440788c911ae 0x2324172843e8677) (w 0x1dc2172c8dd101e 0x3d445682e5068a 0x190a172c7830746 0xd3405143dd87c2)) (q (w 0x8aa051c599030a 0xd5419c41858d66 0x170c3258651199a 0x15aa25cc2b10b8a) (w 0x131408644c786f2 0x1822086c99b0e5a 0xe7431c44cd83aa 0x5be330816e89a3))) (q (q (w 0x92a25bc4b7178d 0xbb418089bf00ee 0x7d46fe827518be 0x285c4ab815489a7) (w 0x1104259848489b3 0x135428e83e700a2 0x25a40b88aef1ad2 0xf9e27b89950dfe)) (q (w 0x104420483e90c5d 0x1492204c4eb0dba 0x22c27344118532 0xb2c1b4448582e2) (w 0x10aa1b4c5f30622 0x14743a684b1096a 0x10bc38a874f138a 0x12c620c808f04fa))))) (q (q (q (q (w 0x121225ac14510ad 0x58a175c5cb05d6 0xfd407e448587c2 0x2504481808b01fb) (w 0x12bc1e644d58102 0x2654040841f05de 0x105417544df89d6 0xbae27586ff132a)) (q (w 0xd0c1a282030515 0x13860aa8d170d22 0x138e0828037034d 0x432272c0cd0f69) (w 0x41401e410d802e 0xdbc45c403d8992 0x2c41fb80a889cf 0x7fc0a181808153))) (q (q (w 0x2c1d489f28163 0x34038806f03a2 0x50e0bb8a4080df 0x5dc0a1852f128d) (w 0xea62978c128287 0xea20a1c1770286 0x55c01e43a982ee 0xf60068531053e)) (q (w 0x4bc09480db00dd 0xf44a3803709c6 0x5dc0a183a9020a 0xf42978cbe807b) (w 0x252c45b403d82ee 0x1dc1b78b0280df 0x24c0fd80b304ea 0x1c40bb80370156)))) (q (q (q (w 0x251c65f800d03ee 0x2c2049c03d098a 0x5e4609803d001a 0xa7c295403d8126) (w 0x6044a3817b098a 0xf41e4800d02ee 0x304c0e681788127 0x24e0068093006e)) (q (w 0x2c60bc81cd0301 0x85c1764143801a 0x21ea0abc27104e6 0x36c295829f08aa) (w 0x414094800d0012 0x24c0bb8143098a 0xa7c070852a853f 0x41426281a70252))) (q (q (w 0x24c00481770286 0x2acc0e781d081c3 0x4a406d80090c66 0x304c0498177020a) (w 0x4a600680e1197e 0xa440fd808f0d25 0x49c11580d90016 0x32fc60981771572)) (q (w 0x49e0378275128e 0x49c16b82170015 0xbc1d580a904a2 0x7dc082809302ee) (w 0x3844a38c130252 0x2d94609400b801a 0x240058a4701c2 0x7dc1fb80650252))))))) (q (q (q (q (q (q (w 0x304c65f8129046e 0x1c006803d01c2 0x4c0e6400782ee 0x3666b86b28017) (w 0x44a005c00b07f1 0x9a40ff830d13a2 0x10a4003817708f6 0x97c262872c805f)) (q (w 0x4340e6402f805e 0x2c1fc802f000e 0x331c0958c688017 0x131400381770202) (w 0x640c387f0805f 0xf652884388033 0x24e4a884c502ee 0x2a635983551101))) (q (q (w 0x51404980e3005a 0x6400982d90fb6 0x6040bd8007005e 0x72c24940938016) (w 0x294421c8455077a 0x12d43c3807f18ae 0xb6426281770126 0x1c01780190026)) (q (w 0x24e005818102f6 0x8ac08389510079 0x6400982d90126 0x6040bd84c5005e) (w 0x2e00381770016 0xfcc1fb862b08a9 0xd340084019871e 0x6dc5f2402f869e)))) (q (q (q (w 0x2c581800b072a 0x640688454807b 0x24e09c8b028033 0x32fc0bb80190931) (w 0x6660981f7097e 0x17c030827512d9 0x16c0ae830b0682 0x41c080811f0456)) (q (w 0x32fc0bb80190246 0x8dc26589b1007a 0x2c60981f707ee 0x119c26e80a88033) (w 0x5dc24b849101c6 0x1242030c0db005a 0x2c0c9801908aa 0x5840358061007a))) (q (q (w 0x8ac4a38cbf000e 0xf40c9801913c6 0x125a030c00b1826 0xf400c80610202) (w 0x6600581931826 0x7441f98c5902b9 0x5dc6638835013e 0x24a030c0d70202)) (q (w 0xf424c4093872a 0x8dc1fb815d01a2 0x40406b806103ee 0x251c65f8c1302ee) (w 0x2c0a030c00b0326 0xa340fd808f17fa 0x49402f896d04ea 0x5dc02d8a4b01b2))))) (q (q (q (q (w 0x32fc0358be51826 0x128447e409f928e 0x1dc051896c81c3 0x47c3d6875b03f6) (w 0x10ec24c80e30246 0x27c1a080e11606 0x6425a8859081e 0x1c030816100d6)) (q (w 0x304c11b8947197e 0x103c049800b0326 0x382030c00b17ca 0x124421d8019096a) (w 0x25b200cc03d00c2 0x17c017803f0532 0x304c0bb805b02ba 0x32fc003816100d6))) (q (q (w 0x36c4e98015128e 0xe3c21a8cbf1826 0x2e00580190716 0x66609825f0161) (w 0x640058177165d 0x24fc1c582d4807b 0x87c5218bba80c3 0x95c038820b07fa)) (q (w 0x12fc26481f7053a 0x24408081608127 0x7541ca8273092e 0x184105821f15a2) (w 0x8b42d481fb0126 0xf5c17a85a1044a 0x32fc0038b030a6a 0x26c40c98be5128e)))) (q (q (q (w 0x17143b287370e66 0x19241e7406180de 0x2c01e80608127 0x1fdc58140198032) (w 0x2ac01f802e807b 0x5740b2805f00c3 0x6600c802c813f 0xc044a489dd12bd)) (q (w 0x38c083822b1102 0x28e26580070192 0x274c5e1883508a5 0x1c051810101ae) (w 0x304c2658947197e 0x7440688cc48147 0x40406b89d3092a 0x5dc57b80a28163))) (q (q (w 0x66016800b0032 0x20d2051c01704ad 0x116c22740e18992 0x1ccc27684ef0b42) (w 0x16a427587370dfe 0x2c0c1bd83d707fa 0x4cc05a800f0aa6 0x16cc10c410597ca)) (q (w 0x1acc1158993012e 0xd04003817704aa 0x7ec4c98184812f 0x25c1fe83d30652) (w 0xd0424c8395020a 0x131409980d1019e 0x1c4058815d02ca 0x11ec07081d10146)))))) (q (q (q (q (q (w 0x3c00b800b02ee 0x35c00c89d30202 0x2e446388cc6801f 0x3c4a384c50256) (w 0x27ec080800702ee 0x2c573400f8202 0xe5c5bf825680e3 0x640388cbf08f6)) (q (w 0x25e1928b448033 0x27a051c29503f5 0x584035800b02ee 0x251c65f8007001e) (w 0x2ff204fc01900e2 0x2c0c1b884e70832 0x1dc01781fb0532 0x2cc0558275051a))) (q (q (w 0x2f940058177023a 0x1c007816100d6 0x32fc04f80d9128e 0x85c09740cf80e2) (w 0x33c017803f0166 0x584035800b02ee 0x32fc4a38007001e 0x94c033402f80e2)) (q (w 0xfc020801103a2 0x292c02f80ab015e 0x27c06c80db005e 0x251c0b0806b0032) (w 0x11ec1cb8071197e 0x3c005800702ee 0x59402f819a8023 0x251c65f81771496)))) (q (q (q (w 0x64c264800b04ae 0x1c007816100d6 0x442628947197e 0x64c12b8cbe8033) (w 0x16a41ad8b02805f 0x1cdc399802f07fa 0x7ec4a38cbf00d6 0x2f9400580630122)) (q (w 0x64c25f84c903a2 0x251c003800f02c2 0x640308011098a 0x32fc4a3816100d6) (w 0x5dc0078011098a 0xb6a003c00b000e 0x2c0038c1304be 0x23c4b7400782ee))) (q (q (w 0x3e13e848c8017 0x12bc20c83c71515 0x1bdc26f40118966 0x662d8870d0d86) (w 0xfea017c08b080d 0x215a01fc0f10902 0x6a020c4b5124e 0xd146ff401b809a)) (q (w 0x18613a897480bf 0x30741e18c9501fd 0x2ec40018e1880c7 0x1341f680c08007) (w 0x164437783b30042 0x13ac3b485cb0b0e 0x1ff445288131146 0x1ad400d40218176))))) (q (q (q (q (w 0x161c38b865b132a 0x20fc27585b10b96 0x6e3fe88a510ae 0x19e1db8351116d) (w 0x1342038cd8b07c1 0x108c042817100aa 0x25ac5528415158e 0x181407b866b0dd6)) (q (w 0x170c2e280a70b22 0x19f204fc39d076e 0x228a055c1e70782 0xd4c26740af828a) (w 0xc9c69040b3999a 0x3060f88dd08177 0x10641ce8aa50805 0x2cc21f40cf9516))) (q (q (w 0x2004459884101f2 0x1a7c39b897b10b2 0x18dc46b40d18b86 0x1d9415f809e81af) (w 0x3dc03840db8b8a 0x1114334816301e2 0x22640ce88e1102e 0x1c601c84a3094a)) (q (w 0x218c40780031159 0xf842a283cc8007 0x2fac29a808b0ab2 0x33c552881907b6) (w 0x2a2c1ce8afd0832 0xe3445640cf857e 0x1e1c06580c281c3 0x13ac36e8973085e)))) (q (q (q (w 0x7ec688826503aa 0x14c2061c5c30d1a 0x64424d81670726 0x13ac37781771646) (w 0x2b2438c40cb888a 0x1ad4071816e81ff 0x22ec1a386a90d9a 0x55c5e341018fae)) (q (w 0x2e66ba80b8820b 0x412086c67f11a1 0x20fa082c1f5096e 0x210c3f587cb02fe) (w 0x18bc20084ec8227 0x1f6427087e4823b 0x1e9427b82b10f8a 0x170c34f86bd023a))) (q (q (w 0x1f541a384d8823f 0x44c08f88571162 0x2c0403b81050142 0x267c4ca86bd02e2) (w 0x13ac2e181fb01c6 0x16f41ff85cb0e6e 0x2860168cd7197e 0x5c407180770209)) (q (w 0x44e27589950b96 0x127c3c7411f828a 0xf2a091c40f0836 0x339450d84af154a) (w 0x14fc70a83950246 0x25a454e88a50dba 0x2bc08f88b109d6 0x107c17f41238226)))))))) (q (q (q (q (q (q (q (w 0x234442788e105de 0x49627589950102 0x10c424805d0929 0x150c1d688c480bb) (w 0x49e20f84df0e7a 0x4740928a9d00ba 0x5c404089690dee 0x172c07184eb132a)) (q (w 0xac427041298daa 0x22cc42c88bf1082 0x3fc36a80390252 0x267c2de81451602) (w 0x13ac4ca87370e66 0x9642e1869f0d7a 0x4a605081510246 0x106c095c49b022d))) (q (q (w 0x2204270825b1866 0x2a7415881550486 0x22c441f843f0616 0x1ff445288a310ae) (w 0x16f42a981230252 0x1b744ca80a102a2 0x1a7c35e84eb12d2 0x9642d887610b86)) (q (w 0xf6222803c8143 0x284003803917ca 0x1dda050c737133e 0x4a60fd8123811e) (w 0xf401c412f8142 0x1cdc4cf812f000e 0xd0c05281e8807b 0x2e7433d857d0bd6)))) (q (q (q (w 0xf841fa8731079e 0x29613c80230786 0xf041ef802519ed 0x99c19b89770d8e) (w 0x9e413b80a51406 0x31e41dc8141027a 0x22c454e840907fe 0x22944518be510ae)) (q (w 0x7ec0478657007a 0x25a435e868d0142 0x170c3a889950dba 0x16f42a9873709d6) (w 0x4d41f04025805a 0x210c42483cd07ae 0xf627589950102 0x4942798a9d024e))) (q (q (w 0x1b544b486f7023a 0x5c404585cb0102 0xab2050c4eb132a 0x213c4d680a585c6) (w 0xb643ec4125911e 0xac4156836309c2 0x3fc01c899b00ba 0x1fc0a285bd0daa)) (q (w 0x7ec0718077020a 0x20dc0528a54824f 0x414092812710a6 0x1ccc4ca869f03f6) (w 0x38c03b897b133e 0x13ac2e183ff0d6a 0x16c436187770e6e 0x3622052c145004a))))) (q (q (q (q (w 0x267c37784f10936 0x1cdc275852d0a5e 0x1c01c84770866 0xb401280a502ee) (w 0xb8c4bc811a814b 0x1482092c9a10f96 0x15b418c8771021e 0x142c4ad85cf0f66)) (q (w 0x7d466b853f05b2 0x16c43b0886f0226 0x1c8c16c8a1e821f 0x20fc158830b0b26) (w 0x170c35e885710de 0x10cc0d1809a824f 0x10bc35d878f04ea 0x43c0fd808f0896))) (q (q (w 0x170c43788a50ffa 0x60c16c87b2821f 0x4be42b886f0e72 0x4bc42b810f024d) (w 0x9405288b1005a 0x29652286da804b 0x43e1ff811303f5 0xe408381f51b41)) (q (w 0x1f8c40a8c1103f6 0x22b445184190c6e 0x47c0fd41079162 0x9408381138246) (w 0x13c14382a8820f 0x1ddc36183450686 0xac431885c9087e 0x234440b884f11ca)))) (q (q (q (w 0x12cc177411f828a 0x11ac02d40198032 0x12545bf80b108aa 0x641d140b1833e) (w 0x212c40788c9149a 0x295a093c025023e 0x2a642a285ff0af2 0x4e447581b30856)) (q (w 0x125c24a83950876 0x22c07180390506 0x93436e87470ea2 0x205424d84b3095e) (w 0x1cdc3bb86c30c5e 0x106431b84eb0b62 0x41c012811f024e 0x4ce14382a6824f))) (q (q (w 0x3d43bb8d17010a 0xac426c8989068a 0x200445988bf1176 0x51409388411332) (w 0x2c2093c107004a 0x1e3c27880e30682 0x164c3b887230072 0xa24317849b1822)) (q (w 0xac418581c30d7a 0x170c68b84190c6e 0x22c445688a3107e 0x94083812710de) (w 0x49e0d1830e820f 0x44c4258a4d05c9 0xd140994143804a 0x11fc3bf87931a2e)))))) (q (q (q (q (q (w 0x65409241339342 0x131a092c2e3055a 0xdfc41d89251242 0x2140458133024a) (w 0x1ddc36186bd0d3e 0x47c0a184bb0b86 0x940838113028a 0x82a083c02502ea)) (q (w 0xbea089c107004a 0x23c63a826501c6 0x18c41528cc903f6 0x1a34180835506be) (w 0x642092c5c30cd6 0x14f407680e3063e 0x1c01c80c10a66 0xf0c6b985e68183))) (q (q (w 0x109c13180f70662 0x7ec047827d18ea 0xe42a981250182 0x1af40c588b31002) (w 0x1c2e1866b0d1a 0x8ac07c80a8824b 0x1fdc26083d5024a 0x1bfc3a8840509de)) (q (w 0x1cdc493866b0dde 0x2bc22285c309d6 0x62c01c802517ca 0x44e0898107000e) (w 0x1c7429b80ed0a01 0x3dc1f083c30e06 0x130406081fb06d6 0x19ac2a984050fee)))) (q (q (q (w 0x1d440d986ef0b86 0x1bfc27783e90e6e 0xe4493844509d6 0x1d4444a8145000e) (w 0x5f40c580250e6e 0x16a012c107000e 0xbdc62f8da705a6 0xa6c3d9405b865a)) (q (w 0x30643787390fb6 0x44c0838183004a 0x3e40a280a8804b 0x22c2076c0070072) (w 0x8ac07c80ed0382 0x41c0038039004a 0x1eac1718858804b 0x19ac41b857b0032))) (q (q (w 0x170c361810f14aa 0x215c42d87ef10a6 0x12d40a44019896a 0x944338019000e) (w 0x151c2ba4019805a 0x29408240258a8a 0x23c23640a583ea 0x8c41e0868081db)) (q (w 0x19ac36e812a820b 0x41e2e184eb0c0a 0x2e2089c4190fc5 0x4961a28343050e) (w 0xa1c042808b054d 0x4ae21f85870506 0x364a099c08f001d 0x37aa0a1c4f9010a))))) (q (q (q (q (w 0x106c0834149891e 0x22cc09988ba820f 0x2e14552415d9002 0x151c54c416187e2) (w 0x4940aa41638a8a 0x2a1c042841e824b 0x5961e583cd1b26 0x46a0b7c2290671)) (q (w 0x1ad409b83470442 0x984407417f8b62 0xbc2e54185835e 0x3bc1e1402f8b0e) (w 0x23920c3c02f01ea 0x64646888170266 0x66e15e80bd0679 0x2c043d581a50f0d))) (q (q (w 0x228a0cec13719fe 0x2bfc45c41a78f82 0x1fdc39141b79156 0x13ac37f85b10d6a) (w 0x2b3406980c88383 0x70418083ff03f6 0x335c24a843b036e 0x1bfc4ca8c9901c6)) (q (w 0x337c70d41b789d6 0x2b340fd41c19146 0x26441580e30387 0x22ac45c88e10d86) (w 0x2620e5c4eb132a 0x228c0fd80998216 0x73e4818c791162 0x12540248acd179d)))) (q (q (q (w 0x1fdc45141e7892e 0x1bfc24a843b03ce 0x28b436d41e789d6 0x260248009148e) (w 0x4d42d0808b0861 0x2dac0f4c777175e 0x228c0578cdf034e 0x38c0f380091216)) (q (w 0x26542de81cb039e 0x240c44c400989d6 0x19e275899500ce 0x20c1d981b30909) (w 0x1bbc3bb8b23088a 0x16442e289e709d6 0x27c45440838c0a 0x2b340fd80830ffa))) (q (q (w 0x1bfc4ca80710092 0x17144f3889509d6 0x19c07880f701c6 0x702024c0190072) (w 0x1bfc0e58049015e 0x2401c801909d6 0x2600c87370e66 0x20fc420880d0141)) (q (w 0x1cdc37f87330012 0x11f2004c5bd09d6 0x5140504049868e 0x592033c4eb0dfe) (w 0x17ac03f81890812 0x22a449c84e1153a 0x19c3fe88a51162 0x16c438686b505c2))))))) (q (q (q (q (q (q (w 0x279c32584eb132a 0x71a038c2b10b8a 0x1c445488ab011e 0x1382033c2e100ce) (w 0x22cc45f8cb11602 0xac403380af1002 0x13ac4ca85b10d6a 0x1cdc39985c50c96)) (q (w 0x16f400480678032 0x2bbc1f881e88013 0x2b3406340718b42 0x241442781fb01c6) (w 0x28627589950322 0x31e1ff81130f05 0x225425286370005 0xe2e289e70072))) (q (q (w 0x210c09d80111095 0x7ec0018099108e 0x1c3400480a1018e 0x4600c85b10e8e) (w 0x190a089c11f1161 0x47e3c1842102c6 0x47c0b88c630e51 0x7540d780230406)) (q (w 0x9d40af8343068a 0x345c18581550d22 0xac404381fb0226 0x1ad4004801105c2) (w 0x13ac4ca85b10e8e 0x4600c85c50c96 0x34c0ea8301090d 0x42c5e180c91bd6)))) (q (q (q (w 0x2b1c1ce808c81a7 0x13e208fc0f1088a 0x345c2f6823b1062 0x34c42088fb0e52) (w 0x22c071811f0072 0x1ddc361808103f6 0x22fc45b8cb11176 0x228c05788011166)) (q (w 0x1d8435a80090022 0x1bbc36e89950b62 0x1d9432584eb0dfe 0x34a2008c0190b8a) (w 0xa0c14380f50686 0x345c09581550d22 0x230440388470562 0x171432585b10d6a))) (q (q (w 0x26406381fa823f 0x6417080a10006 0x19c42540038012 0x107c01740678012) (w 0xe841e683cf01aa 0xa1c1d3855916d6 0x15bc29a81af0506 0x47c10f824d095e)) (q (w 0x58c20c86371516 0x44c54e801100ce 0x1d1c3868003010e 0x1ccc2e287650b62) (w 0xe00c80090e6e 0x4d41f084410799 0xe9c3fb839916d6 0x13ac37f81a719be))))) (q (q (q (q (w 0x22cc40088b91146 0x22ec568821f004e 0x2bc45c88bf116e 0x17143b280031216) (w 0x6400487370e66 0xc2c69281248007 0x201c42382b11a2e 0x16c435a88d71182)) (q (w 0x190a004c5c50c96 0x7841b940118842 0x18fc0a0813d0556 0x23440fd81bb0f5a) (w 0x1a8a017c8e1102e 0x35bc19885a314c6 0xd1432487430eba 0x19e2e289e70686))) (q (q (w 0xacc1558da30679 0x279c40b88d10bc6 0x91c2d140878b8a 0xd2468c40a18452) (w 0x192401787311816 0x9d404382c70142 0x234410780670ca6 0x238429a85bd102e)) (q (w 0xbe2e2876511b6 0x834063c20304d9 0x14d43b8870b00ce 0x1cdc399802f01ab) (w 0x205c46885bd11c2 0xf02017c01911b6 0x5c4351801d00a2 0xacc19983310b96)))) (q (q (q (w 0x19240df875d1ade 0x13ac4ca8343068a 0x22c2089c5c513ce 0xda42ef846315a6) (w 0xb8c3ae87c31ade 0xa24163879f0fd2 0x83c0898653010e 0x1ad4447881711a2)) (q (w 0x1d9427586ff0b62 0x21e29a85c513ce 0x1dc438582870225 0x23944708535010e) (w 0x234440b88db005e 0x1eea017c0030032 0x5c2043c7dd05b2 0x39422b83c100f2))) (q (q (w 0x190c145807b01ce 0xab46664079837e 0xb6403f8cd880f7 0x21e43f808681cb) (w 0x7943018023076d 0x14d41ce86090ab2 0x33433680390cf6 0x1d943de87b70f46)) (q (w 0x8e12c80870b8a 0x1f4417180e50ef9 0x194219807481cb 0x68444d8013070a) (w 0x19607282d90a16 0x13ac4ca8c0b0046 0xb8c3be40238032 0x8c07681fa80eb)))))) (q (q (q (q (q (w 0xc2c18c831706a6 0xd0c1a383410006 0x15dc06340e7868a 0x1f143ec87a100f2) (w 0x1e5a063c7df0fba 0xe2c14285951a8a 0x21fc3dd831b00f2 0x9d42de88c1100e)) (q (w 0x16404a40ed84b2 0xcc2ec826f0866 0xc6c1c580dd0b2a 0x1662d981c90a16) (w 0x1ffc29a83d700e1 0x16400980171106 0x72413f85b301da 0x6540f5846912ea))) (q (q (w 0x16f403d80c70a16 0x1bfc4ca85b10d6a 0x9d42e2864b09d6 0x19460582590e16) (w 0x4e27589951816 0x5e29a822d0e91 0x1f7c3ee87c50fb2 0x1dfc3c9801680cb)) (q (w 0x142c49987990f2e 0x7ec13d827900ca 0xd14073870b0026 0xc1a083470686) (w 0x1cdc39985bd005e 0xacc19e40138032 0x1edc3d1813706c6 0x170c32882c10f7a)))) (q (q (q (w 0x1dc418b83190626 0x13ac4ca80e4802f 0x1245ca8d92812b 0x9d42758995012a) (w 0x1941978048812b 0x5c04a81fb04ee 0x194c27589950b7a 0x5e3b883170626)) (q (w 0x8c02c82810f15 0x11a44ba834d04fe 0xc4c00c8c0b03d6 0x54413a83170632) (w 0xc2858933032a 0x7ec13d87948047 0x5c28589330046 0x1dc432981550632))) (q (q (w 0x1cdc35a87330026 0xbc00180190b62 0x1f4410380748027 0x50c0244017926e) (w 0x65a011c4eb132a 0xa2403a40598b52 0x412032c7e10fa2 0x8ec027801d0566)) (q (w 0x364c1b181b104ba 0x13ac4ca8049150e 0x1bf2027c5c30ca2 0x16a42d5862d0776) (w 0x309c01c81bf0a16 0x1edc3d187bb0582 0x1d63de87bf019a 0x1df433d844b03c9))))) (q (q (q (q (w 0xb8c3368ad1004e 0x1f143ec8535043e 0x24dc47f87df0fa2 0x1d418585c50eca) (w 0xd0418c831706a6 0x74a04ac5b10e8e 0x21fc45482e3028a 0x22b41c38926818f)) (q (w 0x15bc2c240dd8f06 0x131401c80c701ba 0x226c295840f0936 0x1d404a850b0342) (w 0x1d1c18c831706a6 0xd0427589950b62 0x1d61a28343068e 0x156404ac0271949))) (q (q (w 0xa1c10f85350cda 0x1f143ec856f1256 0x39649b88ff0fbe 0x289c3cd828500f1) (w 0x203c46487bf024e 0x49c3cb40e7910e 0x16431640ed90fe 0x27dc24d85e90a52)) (q (w 0x81c076856f11d2 0x1ec072850b01ce 0x16c43b087470d6a 0x1d9432584eb132a) (w 0xd0c1a383410b8a 0x16603a870b068a 0x131447480dd0071 0x14ac20780c70936)))) (q (q (q (w 0x5c28581a11136 0x26541a3807500b2 0x254568401789d6 0x87c050827d0cda) (w 0x1edc3d187bb0a6a 0x230202cc7bd0f7e 0x87419e81d5043e 0x1dc15981fb04d6)) (q (w 0x13c3d681b1044a 0x4dc0248d9306c6 0x1d94275899500ca 0xc4c2e186510b8a) (w 0x194c13a8771062e 0x5d40a2876a809f 0xc5c02c804f032a 0x55418083130632))) (q (q (w 0xc00b87710ca6 0x16c435a8013005e 0x1cdc39985c50eca 0x16ac29340038032) (w 0xc4403c401387de 0x131401c40178412 0x2f4155833c805f 0x26ea027c5cb0c62)) (q (w 0x167442640598542 0x16f402c885700e2 0x1cdc39984eb0dfe 0xc43080190542) (w 0x7ec04c883680b3 0x23c6038a9d09be 0x16c4386885b0fde 0x1cdc39988610026))))))))) (q (q (q (q (q (q (q (q (w 0x15bc15085b10e8e 0x59441b406590be 0x2a740fd8099095e 0x23c60386371516) (w 0x1c34032885b0fde 0x1d1c39b87330026 0x218c2b784590b62 0x172c2e2876510be)) (q (w 0xa8443084b502e2 0xf2032c4eb132a 0xb8c22d80d3055a 0x23f41cc8b9703f6) (w 0x214c0478c0714aa 0x1ccc00986ff0fde 0x9c2d887470e6e 0x1d9442f856f0ab6))) (q (q (w 0x13ac4ca81710b8a 0x218425a85cb01c6 0x19442c88570542 0x17143b282a108b2) (w 0xc433805910c6 0x1932001c02d0032 0xa9a009c4250512 0x10fc04282870506)) (q (w 0xf614987aa804f 0x101408880f70119 0x1b744ca82dd073a 0x16627586ff0dde) (w 0x20044d8801900de 0x1c01c818b1166 0x1960018be50006 0x335c6e6849b02b1)))) (q (q (q (w 0x1bbc01c817702ce 0xc72038c00709d6 0xb74065845f02d6 0xe744938111080a) (w 0xe440b88db1162 0x13ac37f86ef132a 0x1c2e289e7112a 0x1f7414d8d1480eb)) (q (w 0x1940be841710fe 0x30203cc0190006 0xe415f807900b2 0x279c44a87650306) (w 0x1c403a80070b8a 0x19600c800300ca 0x2141db84a914cd 0x13bc268816b0116))) (q (q (w 0x171a038c0070072 0x13b421e83d50776 0x1bfc2d887610db2 0x1b143ac871b09d6) (w 0x1c41dd838080eb 0x1b7438d8075154a 0xe7427586ff0dde 0x1c203ac0070072)) (q (w 0xe745cb83d7154a 0xb2038c0070072 0x18c5f5406580ca 0xedc1ec816b01ee) (w 0x1bfc36e82bf00e2 0x111c2e2876509d6 0x13b408680070072 0x14bc278849b0db2))))) (q (q (q (q (w 0x5dc23b84331266 0x1bfc2d8876107f2 0x1d429d406389d6 0x13ac37f86dd00e2) (w 0x1c62e2876511e2 0x2e2c23884db0445 0xec14c832103de 0xdc0908acf1802)) (q (w 0x2fac4fa840f160a 0x1b74071816b0456 0x5dc27583b70b4a 0x12944a38c1310be) (w 0x301c01c886710b2 0x19400c83eb000e 0x15bc03840378006 0x18c3b2886308b2))) (q (q (w 0x215c25a80590b8a 0x219c42d87ef0072 0x194603803710be 0xe00c8003000e) (w 0x20841198e0303a1 0x23c06f864e806f 0xa3c0ad81fb035a 0x30dc179818d0ff2)) (q (w 0xfcc1fb82750422 0xe3c3328d870b66 0x7542c183a5006e 0x27aa01bc00317c6) (w 0x23b45398c2f025a 0xdc2c189df094e 0x336a01bc0030a7e 0x10440de829516f2)))) (q (q (q (w 0xee2c18e0514e6 0xad44ef84bd1c05 0xee41085830076 0xde001853f006e) (w 0x1d1a02cc5f503a1 0x18e1278785046a 0x1e3a032c7830231 0x16141448aed0272)) (q (w 0xe54038c5b10e8e 0x1bd203ac56d08f2 0x1e630280710902 0xc30c85f500e9) (w 0x36940fa815680eb 0x1ec153806280f7 0x2bd403b80850116 0x1e4c3bf83d7028a))) (q (q (w 0xa1c1418aed0f1e 0xc043268013144a 0x15b403c803900ea 0x1e3a009c0650006) (w 0x81c36e8aed182e 0x11e41ca84eb0e16 0xfc1e740638602 0x1e3c3bf86f71206)) (q (w 0x265436e849d0946 0x181410385450e1a 0xe403c85b109d6 0x185418085f500c6) (w 0x284403280130c3a 0x4e001803712ce 0x181401fc0af01d1 0x1a3432b842e80c7)))))) (q (q (q (q (q (w 0x18e031804280cb 0x26540578d4f0f21 0x4c24d84eb0c0a 0x256a009c03712ce) (w 0x232417540758a7e 0x10646338783101e 0x10643c1810e80f3 0xdc03c8c7300f7)) (q (w 0x323c3078c4a811b 0x7d408084d318be 0x2562c58ce30b12 0x266337873f0481) (w 0x1d3c18a83110aea 0x9f44aa842f0496 0x8e404a81fb011e 0x369404b8ce309ca))) (q (q (w 0x2004396858b0ada 0x25645d80af1166 0x4ac3bb801d004d 0x104c04a80bd9082) (w 0x200445988a31176 0x23601b8003011a 0x14fc69a815718bd 0x31ca04acda503ea)) (q (w 0x7ec04a80c180f2 0x342063cc670246 0x2bc0e0882b021e 0x265437f80c71146) (w 0xc046803909d6 0x7d4014408d806e 0xc4404c82008197 0x92c4f08227062a)))) (q (q (q (w 0x104c13e866712aa 0x2bc45d84e51282 0x23c40088b31146 0x17f406581fb00f6) (w 0x26626580370aa6 0xfa068c08d0006 0x34401fc04300f2 0x23401b80030996)) (q (w 0x20e0418c6680f3 0x10c5e381fb02ba 0x3e407b80f1112a 0x171401089e701c6) (w 0x126c30980790072 0x1e601b8003011a 0x7ec047827d0495 0x1ec05788bb00ea))) (q (q (w 0x1e430e8301006e 0x2f445d407b8006 0x23640088b31146 0x1ee01b807b0182) (w 0x132c01f80030132 0xfe01b800300f6 0x187406383250f69 0x1d40fd8c7901d6)) (q (w 0x1ee01c84eb132a 0x1ec24d80831961 0x7ec63c80f701e2 0x2254275899500ea) (w 0x1ee01c85c513ce 0x185406385e90299 0x1ec01c85c513ce 0x10c07c80208107))))) (q (q (q (q (w 0xe403d80830936 0xdc0018079007e 0x2704030858e8043 0x1dc048849501c6) (w 0x55c2b581490602 0x1cb40fa853f18be 0xc040a38376807f 0xe5423c85f50c32)) (q (w 0x20ac333896b0816 0x4541ab4061811e 0x1c440a3827d0962 0x36743d988ad0472) (w 0x23c03087fd114a 0x18604b8da51712 0x1af4335892b1b5d 0xe540478df50dbe))) (q (q (w 0x185418085f508f2 0x186030856d0c3a 0x184005c0af0015 0x1866d2803f03f6) (w 0x1e63c1808f0ed9 0x1c442a2808f00c9 0x1d8c38a807904fa 0x32c0fd800b0936)) (q (w 0x12046fa400b80c2 0x265463c86dd0c0a 0x1860ae803909d6 0x1840fd80cb0129) (w 0xd4c172400b8016 0x232442586b3087e 0x13fa030c783101e 0x117c0b687090812)))) (q (q (q (w 0x1814317812b030e 0x5040a287fd114a 0x9c2032c465101a 0x38c13a84970ac2) (w 0x1ddc361832b00ee 0x53c0b140798ada 0x38c0588a1e80f7 0x4ac3ea834109e2)) (q (w 0x20fc0bf86b30c5e 0x19403d80790ffa 0x24ea03cc72d0016 0x38c07e8495016a) (w 0x6cc013846108f6 0x1254042808b0876 0x26544f380e302e2 0x13ac2e286050b96))) (q (q (w 0x7441f2806500f6 0x2dfc03c86150bea 0x8400580610e5a 0x1e601b80030026) (w 0x200445980bd1145 0x1e417381fa8107 0x8400580610106 0x18600180370026)) (q (w 0x18424d84cb00c5 0xdc00980210016 0x1e9c3bb40618006 0x20fc3f58405169e) (w 0x13ac37f86ef132a 0x2b24032878280c7 0x1274275899500c6 0x225404686050946))))))) (q (q (q (q (q (q (w 0x18401c85c513ce 0xdc00180210016 0xa1c1b6400b8026 0x22c65d4013860e) (w 0xde005802c8043 0x1865668c970071 0x10040fd8b4f09de 0x1ddc1ff86ff01c6)) (q (w 0x18e0a284eb0d86 0x8943078a290b91 0x16d45d4862d0baa 0x63c15c8341051e) (w 0x126c2788da51946 0x18bc071807703f6 0x1b0c3bb83ff0c0a 0xb4001814500c6))) (q (q (w 0xadc3d94063806e 0x1ff42de8259002e 0x10242f84017914a 0x23c32e8c450556) (w 0xf4203cc5c30ca2 0x5c01c80db073a 0x194c050807903f6 0x354107830100ce)) (q (w 0x16f42fe88ab0a6a 0x16c435a88a50ffa 0x17143b284eb132a 0xc39b87331152) (w 0x5e0168063006e 0xec41d7868f08f1 0x1fdc462843680c7 0x2d421d84d50786)))) (q (q (q (w 0x21436a80c91786 0x1bfc39980e3003a 0x1cdc3618777132a 0x42c170847b09d6) (w 0x2c8a03cc0370252 0xf3c22180d70736 0x14400e80f10786 0x1b0c3bb869b09e6)) (q (w 0x6cc0a28669169e 0x1bbc37f89e7112a 0xe422284eb0b8a 0x14600b803700f2) (w 0x54445280630795 0x18e001810b036e 0x18c01c84a3019d 0x7ec455853516d6))) (q (q (w 0x1bbc3b287330266 0x1c3424d845f0dba 0x18bc27585c50e6e 0x319c45685b10c0a) (w 0x14445487fd114a 0x5e0168017006e 0x7ec0e080610fed 0x172c1ff86ff01c6)) (q (w 0x22e405788a309d6 0x5e01b8017005a 0x84013806502e1 0x2294633883f115a) (w 0x8627589950ffa 0x8c42a182ff05dd 0xd143ae86811ade 0x61c20f83c10686))))) (q (q (q (q (w 0xac43948a1701de 0x20ac04086d5023a 0x38c00e803900ba 0x514361877701fe) (w 0x13ac37f89950bfa 0x170c32885c513ce 0x14600187370e66 0x132c077801b0f65)) (q (w 0x11ec1cf844d0936 0x6e21d883f10de 0x6c01c844906cd 0x61c2f4845d0dce) (w 0xe9c05089390bce 0x22ac21f82b10a6a 0x22a43fe88a5107e 0x17144f3864b00a2))) (q (q (w 0x6e00187370e66 0xd1419d807b004d 0x1bfc02e86d5142e 0x5142e1865109d6) (w 0x1ddc361801d01c6 0x26540a280ff0072 0x6c01084eb0dfe 0x5c01b87370e66)) (q (w 0x114671401b805a 0x22ec0cf80310176 0xe401387910996 0x3e407a807f0fae) (w 0x1b0c3bb817f01c6 0x22cc45188410f02 0xc00b801b1002 0x6e191835c802f)))) (q (q (q (w 0x8627586dd0585 0xea013c9dd0c29 0x16d43f640318a7e 0x4b423a8327185a) (w 0x160c02186f1185e 0x354050807c806f 0xd14153403b8a6a 0x3c16f81410112)) (q (w 0x16c435a8013015a 0xee01d82cc801f 0x14610281af0155 0x1763e5813707fd) (w 0x333409e805105e1 0x2b5c27340518562 0x5a419a4061928a 0x178c22e844c80c7))) (q (q (w 0x35bc1a583e70bce 0xb2c35787550dc6 0x178c20f80050a92 0x14d411e81b1045e) (w 0x279c35982b10e52 0x13ac4ca8ac90b8a 0x162e580f501de 0x2fea032c45b0b21)) (q (w 0x156042817100aa 0xbe15680f9005d 0x21ba03cc50b1265 0x27b401c407b828a) (w 0x172c56480e3005e 0xbe03d84eb132a 0x20607d897f1ad9 0x2d8a034c0690d59)))))) (q (q (q (q (q (w 0x3112041cd6d085a 0x7cc0fd406980d2 0x2260fa81fa810b 0x336a045cba703f5) (w 0x7b40fd408d84b2 0x25e5d681fa8123 0xd204cc25914fd 0x964164403584b2)) (q (w 0x2ae1b281fa8143 0x7ea057c2590185 0xfc0fd407580ea 0x29605281fa807f) (w 0x7ea00dc01b03f5 0x32440fd4095812a 0x2d608581fa8163 0xe201bc03703f5))) (q (q (w 0x111409f40bb800e 0x162402c8618817b 0x5dc0ac83f880b3 0x18645c189dc8183) (w 0x3ec20640c38c3a 0x24a417882af0362 0x32e19880c783be 0xd1406388071afd)) (q (w 0x4c37482c50562 0x16c435a827d05be 0x279c2e1869f0d1a 0x150c2f140c78b8a) (w 0x75c6bf40cf8a92 0xac41a28bd70686 0x3462138cf1100e 0x42069c41d022d)))) (q (q (q (w 0x208c564801f035e 0x2c1c0bc40119036 0x30426b821b0302 0x30e26180c281ab) (w 0x35406084d704bd 0xbc400e83e08183 0x190c0ef8693055e 0xce40d882271afe)) (q (w 0xd54183830300a6 0x33c05d827d01a2 0x15b43f340d58562 0xe5421d855d0956) (w 0xbc40718497092a 0x17143b285c30d3e 0x36e02580d78996 0x130c0e680d30f0d))) (q (q (w 0x68c18640d390a6 0xb1418380ca81bb 0x1a34329870b1252 0x2e2065c5c30d3e) (w 0xd141a18203035e 0x1a7c3b8870b17ae 0x17144f380cf0b86 0x77417840b98562)) (q (w 0x16430e40df81f6 0xc9c0de4059847e 0x208411f8c2f1556 0x19ac02a818681cb) (w 0x39e27586dd0b86 0x216443084b50009 0x2f92002c01710be 0x2c0c03785351ada))))) (q (q (q (q (w 0x17144f380050176 0x2600488da81d3 0x1d94407803b11ad 0xac406787370e66) (w 0xab201dc5c513ce 0x4ac3ef8aed0536 0x235a076c17f087e 0x30c1b040ef86ea)) (q (w 0x2e400483010256 0xb840da80ef0a6a 0x17144f382b1019e 0x9e26180268013) (w 0x76c2f683990125 0x1174013886715a2 0x17a42d685ab0876 0x6e44dd89010bce))) (q (q (w 0x217c43188610542 0x33c3b282e10fde 0x24e2e289e70562 0x30e40580ed11b9) (w 0x12c07c82bf0255 0xac4067876505c2 0x9c01d85c513ce 0x10ec2f480030bfa)) (q (w 0x30c00485e70bc6 0x279c15880cf005e 0x2607480930b8a 0x3a4013c0c10005) (w 0x3112004c0090077 0xa840d489f10b82 0xb8442f886310c2 0x77c18080da8127)))) (q (q (q (w 0x235406887bd018e 0x16c435a82e111ba 0x279c15880cf0d3e 0x1cdc39980090126) (w 0x170c34685c50eca 0x34943a588e10bfa 0x24c2d886b511ba 0x1d9439b87330012)) (q (w 0x30e2e1868d0b8a 0x77c4f8835317ad 0x1ca063c2b10c7e 0x9840df81dd085a) (w 0xd1406388d70026 0x2b431f81850686 0x33c04980c3045a 0x1a342d886b50562))) (q (q (w 0x279c3b285c30d3e 0x2439b87330b8a 0x170c34680928187 0x1cdc39985c50eca) (w 0xc2c67840938012 0x1ad446e88d501aa 0x170c328869f0b62 0x24c00485c513ce)) (q (w 0x297425c40d18186 0x2ec068822d018e 0x1a7c34682e10186 0x2604980090b86) (w 0x7c02840938032 0x3e440d8ac90282 0x4e4039401f9046 0x39c1e74051876a)))))))) (q (q (q (q (q (w 0x2a2c22f816100a2 0x1fbc42c8b05138a 0x16c43a3870d10b6 0x14643184eb0dba) (w 0x14ac069819d0f99 0x214c1d284c303b2 0x13ac36e85c30cd6 0x12a028c86300a2)) (q (w 0x24c02880c3803e 0x242a9853f05c2 0x21842e1869f0cd6 0x3e405e807280a3) (w 0x14400c80bb0562 0x2400580518012 0xe5403889368017 0x12ac21d8491001a))) (q (q (w 0x68420785e90ada 0x186430e852b05c6 0x130c06681d90a52 0x30c158853f074a) (w 0x1a7c33582e1005e 0x6400583090b86 0x154c02880b90602 0xe44039400b8012)) (q (w 0x13ac37f80bb1606 0x30400c400d8016 0x2e0058009001a 0x15c079859f0101) (w 0x1bfc39480a91c36 0x11140d98d6d09d6 0x362e289e70176 0xac4028cae100e5)))) (q (q (q (w 0x2c2e1865110c2 0x1c60d8818480af 0xc0c1a2800f1afd 0x1ad4009892b05be) (w 0xac406785fd0b62 0x2372007c5c513ce 0x154c158800f00a2 0x1c400480190ca2)) (q (w 0x2c2e1868d00ae 0x3cc0eb83dc801f 0x12e41308343068a 0x20c0064013809a) (w 0x2ec2e289e71156 0x18fc0098944801b 0x9f4006822d015a 0x17144f380cf0d1a))) (q (q (w 0x170c34f82b101be 0xd64031400d8176 0x3446e80ad0c7e 0x154c02b80710562) (w 0x2c2e1868d0012 0x135c2974009801e 0x26004802c8017 0x360ea82750545)) (q (w 0x84c02c823308dd 0x23405085b30de2 0x3e2c185650132 0xaec1f087551add) (w 0xa8c70e8c01074e 0x33340ea81e3017e 0x1a7c2fe804517ae 0x1fbc39b87330b86))))) (q (q (q (w 0x279c15885e710c2 0x4e00180090b8a 0x1c2a00cc16f00f9 0x1a7c0228bd7001a) (w 0x62006c0090b86 0x170c328853500ce 0x33c39b87330eca 0xc1c2e289e70562)) (q (w 0x16002802c8033 0x17dc5eb830116d9 0x2442b281bd03aa 0x1362c180450a7e) (w 0x170c34f8005005a 0x1a2028c0030012 0x217c150822d03be 0x1ccc3b287ef10c2))) (w 0x279c15880cf0e6e 0x578b8a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,282282671486287042300231286798),(1,248),(2,126458870030368),(3,1761313),(4,1966135),(5,1121520016233332889),(6,4243043901718992896032),(7,75264524642109965886472239),(8,51513385890568569843872796851120177184),(9,34760417784587724553379886),(10,132506185343009),(11,15032918048),(12,2434173912501107104684787261431842),(13,136901479964718),(15,767609266796248768371084345376),(16,508960090045546510),(17,2150183025641897378304553142976541),(18,202317723639856),(19,1843233),(20,136905305563302),(21,6936696433976766726171),(22,114),(23,123708144803872),(24,136905372786833),(25,1941675),(26,69521204589647310141702191),(27,75264524642085771328012334),(28,1753174),(29,126451555164193),(30,8302025731749678940184),(31,4685771473527022275555519187238944),(32,63228093325376),(33,119309226369078),(34,16174653495),(35,118757322833991),(36,4362420253),(37,14362787926),(38,93700938584176979903701038),(39,284758551490931207269289033754),(40,123148993675296),(41,172627352502283),(42,12323713132860325232651),(43,1035891140509229103),(45,8117396155380094206109),(46,819740897712660512),(47,3367551376800496292246586264113355109792301090),(48,11142842253228533620750),(50,436897548071493664),(54,127005874454574),(55,126458870415393),(56,1360219033223684131),(58,127558852468782),(60,132506251927697),(61,1597467),(66,100616522227758),(67,8892366595144202551320),(68,127005875298350),(69,1085460978416599086),(74,9187518998982897885230),(75,1044962122310950958),(77,8892344067806392090784),(78,123155503603776),(79,284757342565278252218162888736),(81,132503030603822),(82,1040432129304035374),(83,424),(85,594266533780959924692275961902),(87,72540862289556782375501838),(88,792724804016930862),(89,52178486666293329288804680621378355222),(90,118209782013998),(91,9187514500331140153544),(93,704545),(98,5369282607),(99,767614102499549753682684207151),(100,1035946121862725766),(101,255045874448304935399619682336),(103,203417369485362),(107,5050852361142391573011155040747558),(110,1121520015293784209),(112,131951059927072),(114,9187564043224837619865),(131,118204009807889),(141,175926222979101),(151,132506251378721),(152,126451622346802),(153,4169414556358378012704),(165,5608458752491461664792),(169,9187523510828996673688),(188,10470228001),(189,10470162465),(192,10201727009),(199,824194469963497498),(201,15033983009),(202,123707273224246),(204,1855518784631537696),(205,17780452833153648756054013807327133719),(213,100617394896953),(222,9187564043223227007144),(225,100615381377070),(226,873797843311214726),(230,1013428126678753425),(232,116561924391106),(233,10552573517247841574938),(252,1121523313090437255),(254,1360219038525284394),(263,1612345298024603689),(266,1085491219483205826),(269,1121520016837673154),(277,12214255649),(281,1121515618656944322),(290,1121528813467541680),(325,2271877479334687806636249575604240),(329,1013430875457790097),(331,9187491972985744785565),(336,126451555524672),(343,1396163716931960851),(347,136903627563161),(359,9187514500331140169928),(360,1288077326546059289),(364,1085491218274820249),(367,508942496047685664),(369,123708078497937),(372,9187564039927376658592),(380,1121522766153703619),(386,8892375600152152965314),(390,9187491965286881665169),(406,101167352037523),(415,131951865233455),(452,1504264404861640721),(456,1558308700170182743),(475,56630755123222),(482,123623216985037856403734538),(487,1837523629186318408),(496,1751918947952836614),(497,1080992019110232232),(511,3154378778),(516,53331481591822),(545,15052993577442018517068),(553,1035946675779821768),(554,14228807826),(560,2028481147634191950828891317288966),(566,292760367212527630),(571,16174415905),(577,7261719197535645616398669905223783),(580,34759864332729215900639257),(581,1040455772025577518),(598,684626314036174864),(602,524315),(605,2147696657),(614,752164366870962246),(629,428),(671,227),(728,413),(737,432),(738,420),(741,2147696662),(770,53332220182560),(772,517972787932479526),(773,35737349390365),(781,1121530463204606041),(783,9187564045975429062872),(791,53332488618016),(792,4026941466),(795,62128917250080),(799,58827899027503),(808,3547451),(809,35738154827808),(816,3383583),(817,7870322672226120318008302663680034),(821,3547423),(824,14794739135668052885538),(835,11806208971939372072977),(838,3547439),(839,1121528264047395029),(847,3547447),(878,3514703),(884,508942495779250208),(887,3514711),(890,9663938582),(895,3514715),(901,35737886392352),(914,3481959),(921,3416427),(923,416),(946,3449191),(952,35738154893344),(953,58827227914266),(961,16107044891),(1040,136905372786883),(1041,1396179112242372646),(1092,517973337956999210),(1096,10552222205138275000352),(1104,3154378774),(1151,1035913683047817277),(1160,15435874331),(1171,517964540790104090),(1178,126448535339046),(1179,131951865233469),(1184,157236269940750),(1187,15033565217),(1193,1035946675981140177),(1200,1121523865665069209),(1205,3481935),(1209,15975961310915394396174),(1214,75263934278737916188688529),(1218,3481903),(1226,3514655),(1233,9187564039927108223160),(1234,136904701403248),(1237,130304208887976),(1256,972895731307700371),(1264,3481969),(1267,3449203),(1284,9187564034427402395801),(1287,83568924221463),(1292,1288077325338148889),(1303,131953543487632),(1320,123709555318944),(1322,9664200736),(1325,1288077324331466777),(1333,1121520016703504534),(1363,1121530462734835865),(1371,1121530462130856089),(1374,1121520017039089872),(1379,1540287703315832914),(1390,1121530463808970968),(1408,157232310468625),(1409,15033253921),(1410,131947905556544),(1461,1630361895557636173),(1462,1121530463808970936),(1466,1085481871217631337),(1468,136904768413877),(1515,1396179110161997862),(1525,1504258906229702670),(1538,1040455773099180166),(1539,126458199072832),(1545,15033630753),(1559,1121528813870317752),(1563,1121526065158389941),(1570,1630362445917470767),(1571,1085497267669303441),(1579,131955691233424),(1583,101167352152230),(1612,157240632016918),(1617,1121528812863414441),(1631,15033663521),(1632,136903225057464),(1643,1277979),(1644,157240632016910),(1672,131951059410991),(1703,157234525061137),(1719,112443752355270242096021554),(1737,157232310493198),(1746,136903694672053),(1747,103916198355110),(1754,16443138194),(1763,157236001480729),(1774,157232310435857),(1778,1121528813870391501),(1779,166029410254886),(1780,1121515066753458342),(1781,116010759012502),(1804,15827824379233628250182)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2400873 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x32c1f0835300a5 0x35c02580fb055e 0xbc440587bd0cc6 0x1a3417081df018e) (w 0x33c2e186510d3e 0xc042e289e70562 0x14fc00740538612 0xb840288005134a)) (q (w 0x1600180090b7a 0x122434e8e190f65 0x16cc119804b009a 0xc041938305186e) (w 0x2b745b6849b077e 0x25c1ca81bd0bee 0xb8429f800f0ac6 0x160c2de89a5008a))) (q (q (w 0x4a007c0090006 0x36006885f0542 0x1dc43cb807911fd 0x3402b868703be) (w 0x1ad4002800917ae 0x362e1869f0b62 0x8a444482490671 0x35bc10787590ce2)) (q (w 0x4c442f82a1058e 0x170c32887ef10c2 0x17144f380cf0eca 0x13626189a28027) (w 0x641a280b30ca5 0x3e400f8011035e 0x194434f866b1046 0x279c15880cf0b86)))) (q (q (q (w 0x12c18383030b8a 0x242de82e1009a 0x340098301000a 0xbc00185fd0562) (w 0xd1c31f4011800a 0x4402988d5010e 0xac400680130612 0x1400185fd0012)) (q (w 0x3940a9400d805a 0x26942c18de50436 0x16f41708005001a 0xec0018009008a) (w 0x16016800f005a 0x2621980a30135 0x8a006c20f009d 0x1dc411d8287057a))) (q (q (w 0xd1c02486530c62 0x2504507400f826e 0x364c3d0401182e6 0x1a341a1805e8027) (w 0x9f42e182df0dd2 0x5c41b4019845a 0x126c023401f800a 0x18dc062802101c6)) (q (w 0x36d2010c08f1142 0xc9455b80ab0906 0x740e184610f56 0x12d42e5817101c6) (w 0x126c001885b0fde 0x1b442f85c50eca 0x1b743998b6b00aa 0x181439b862f132a))))) (q (q (q (q (w 0x218c03682a109d6 0x2c140108b0510c2 0x5c00f886310b2 0x14d4006401d805a) (w 0x4dc08d83470e4a 0x1f2c05386b5001e 0x210c0ca88470b62 0x3600288370fd6)) (q (w 0x142c462800f0fbd 0x75455e89350c12 0x11442298395077a 0x29ac06484971bd6) (w 0xc00680b50986 0x142c64c401f803a 0x1a3c22a8953157a 0x19ac00f80e30212))) (q (q (w 0xc261800d0b86 0x73447f401f803a 0xbe425d818f0f2e 0x3400f891110be) (w 0xf200fc003003a 0x12d40208a5b09e2 0x25843d7402190a6 0xe0c03d83e314b6)) (q (w 0xd1c17187a08047 0x326466b80eb031e 0x19ac00e802301ba 0x6c01080238b86) (w 0x19ac01c801d001a 0x86001801f0b86 0xe243c783910f31 0x13ac37f80a712d6)))) (q (q (q (w 0x8600f80390042 0x217c488802303a5 0xe42e1866b0042 0x74006801b003e) (w 0x37449b400d8006 0x218c3c180e1031e 0x14006884b110e 0x360168003003a)) (q (w 0x6c4047885b015d 0x34053898503fa 0x374688808f08da 0x6e001800d003a) (w 0x7e0478d930f99 0x1c413e80250265 0x6c19f801f0043 0x13ac4f08985132a))) (q (q (w 0x221a00dc00d014e 0x1fd443c88530266 0x66a006c00d0036 0x172c3188771050e) (w 0x3c09b83470c16 0x210c42581950f96 0x7400288370fd6 0x37a401f8094801f)) (q (w 0x3403680890052 0x28bc0d5870a8037 0x22405280b104ea 0x6c006800f00da) (w 0x2ba007c003001e 0x216c047801f01ba 0x13ac4ca801d0fde 0x2784010800f0006)))))) (q (q (q (q (q (w 0x6e00780a7130a 0x23c19f80dd12e5 0x3c001801b0b86 0x23c009400f803a) (w 0x443040139432 0x6002808f10ae 0x221c24580191105 0x1fd443c883b10a6)) (q (w 0x154c007837f06f2 0xeda006c005001a 0x15b40718db50c36 0x156417e82f7065a) (w 0x2c0c304853503aa 0x1c941ce8c13064a 0xc05d806f014e 0x3e002800d0456))) (q (q (w 0x66081808505f9 0x25f2007c00f0059 0x135c553829308e6 0x3c00dc30d02f2) (w 0x34115800302ee 0x29440e8400f800a 0x135c1928c571982 0x251c0bd8181052e)) (q (w 0x34115800302ee 0x14fc602401d800a 0x3c00380890032 0x8ac6098325003a) (w 0x1e0018005001a 0xa94035802b0ee5 0xbdc19680d9038a 0x379c0ea8da718be)))) (q (q (q (w 0x5dc0fc8b03045a 0xc9465f801d001e 0x1c002822b1826 0xc00680a7130a) (w 0xc0bb801d0036 0x1e002800d0456 0x1c00680270325 0x304c0048180800f)) (q (w 0x317a006c177000e 0x15b42ae81d51bd2 0x1c9404f849b0c3a 0xe4603802d014e) (w 0x216442f8325056e 0x143f7885b106e 0xc944d1400f802e 0x1c00288370033))) (q (q (w 0x2c04145401b89ae 0x19ac11d8209057a 0x1243b886530c62 0x1f2c09b83470b86) (w 0x16f400287eb1086 0xb6400c801d800e 0x3c00d84d7000e 0xd417e400f8006)) (q (w 0x6e19284cb1412 0x110c1e78065158d 0xe45f583c5082a 0x25ac37781410036) (w 0xffc20480e30cd6 0x22842e180a709d6 0x2164047885f000e 0x5c3f7885b106e))))) (q (q (q (q (w 0x1402e401b800a 0x135c00c800705b2 0x1c001800f0036 0x3c04e8856801f) (w 0x37452a4019802e 0x91405b401b8006 0x2c043c380a30866 0x1c00d87cd026e)) (q (w 0xc2e1866b0032 0x1f3406e87868037 0xe40758dc71bba 0xc2e1866b0036) (w 0x6e00787ab0032 0x6400281950039 0x142c55e401d8036 0x1bd407180c8803f))) (q (q (w 0x7c10a89d1016a 0x86261800701ba 0x369405189ab188d 0x1dc1a3877d0116) (w 0x335c66c818f1602 0x1c65185c30cd6 0x130c00e801b0042 0x1bd200dc0030032)) (q (w 0xcc623401d895a 0x1fc00e808b0146 0x170c335801100ee 0x6400780070072) (w 0x103c00f40118036 0x265404780c519b2 0x38c24b839509d6 0x6426180111142)))) (q (q (q (w 0x3740a5401b8006 0x23c0098a1908da 0x265444884eb132a 0x44007800309d6) (w 0x3e00d80390032 0x46002806d106d 0x160c0028075006d 0x120401c4013800e)) (q (w 0x22840838605018a 0x1c01887870836 0xc007801310b2 0x5c0084019802e) (w 0x5c2a980008023 0x600780190022 0x30bc33083010331 0x1f2c02183471b26))) (q (q (w 0x1441b8195011e 0x6f2008c013000e 0x86c651861f0b6a 0x442c18b791bca) (w 0x1c001800f0002 0x13345814001805a 0x5dc003801500b6 0xe7465f80050456)) (q (w 0x8ac192806f0176 0x5dc0068009000a 0x1c00084770006 0x9d45ba8558800b) (w 0x2c0c0308535188a 0xe745f5840f000e 0x1ccc27586dd00de 0x1a3405387250e6e))))))) (q (q (q (w 0x404780bb0b86 0x249c0974005800a 0xba406e84f119ae 0xc0038477000a) (w 0x1600080bb02ee 0x1c00280310005 0x2623b8006800b 0x400480050059)) (q (w 0x214c0c980168003 0x69400540058002 0xb443c587af0866 0x170c01c866b1a9e) (w 0xe0c001807b059e 0x14003885306fa 0x208400140058002 0x8007000a))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h15 h29 h31 h39 h55 h59 h61 h62 h79 h95 h96 h123 h125 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u117 := (R u127 (R u126 (R u125 Z3152 125) 126) 127)
  have u109 := (R u127 (R u126 (R u125 Z3153 125) 126) 127)
  have good : Claims4 f s2400873 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3999,(R u1 Z9 1),(R u1 Z9 1)⟩,Z970,(R u39 Z1962 39),Z3086⟩,⟨⟨(R u39 Z310 39),(R Z4093 u117 117),(R u39 Z310 39),(R u39 Z310 39)⟩,Z1196,Z2179,Z3524⟩,⟨Z542,Z1394,(R Z2355 u62 62),Z3741⟩,⟨(R u15 Z782 15),(R u34 (R Z1729 u2 2) 34),Z2673,Z3899⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4021,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1012 82),Z2028,(R u126 (R u125 Z3208 125) 126)⟩,⟨⟨Z394,Z4122,Z394,Z394⟩,(R Z1233 u96 96),Z2227,Z3585⟩,⟨Z597,Z1428,Z2472,Z3786⟩,⟨Z816,(R u39 Z1765 39),(R (R Z2721 u55 55) u61 61),Z3918⟩⟩,⟨⟨⟨Z185,Z4041,Z185,Z185⟩,(R u18 Z1083 18),Z2070,Z3319⟩,⟨⟨(R u1 Z424 1),Z4141,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1296 18),Z2254,Z3632⟩,⟨(R u29 (R u15 Z632 15) 29),Z1500,Z2541,Z3816⟩,⟨(R u82 Z901 82),(R u98 Z1828 98),Z2872,(R Z3937 u121 121)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4074 u96 96) u117 117),(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2131 34),Z3460⟩,⟨⟨(R Z510 u66 66),(R Z4160 u117 117),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1341,Z2275,Z3697⟩,⟨Z721,Z1624,Z2630,Z3858⟩,⟨Z936,(R (R (R Z1899 u103 103) u109 109) u117 117),(R (R Z2933 u59 59) u61 61),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4006,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z981 18),(R (R (R u39 Z1982 39) u47 47) u55 55),(R Z3094 u59 59)⟩,⟨⟨(R u15 Z317 15),(R Z4097 u121 121),(R u15 Z317 15),(R u15 Z317 15)⟩,Z1202,(R (R Z2195 u47 47) u59 59),Z3540⟩,⟨Z554,Z1400,Z2370,Z3749⟩,⟨(R u15 Z786 15),(R u98 Z1735 98),Z2681,Z3904⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4026,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u29 Z1032 29),Z2052,(R u126 (R u125 Z3212 125) 126)⟩,⟨⟨Z400,(R Z4127 u109 109),Z400,Z400⟩,(R u29 Z1241 29),Z2231,Z3594⟩,⟨Z613,Z1440,(R (R Z2482 u111 111) u128 128),Z3792⟩,⟨(R (R Z826 u79 79) u96 96),Z1781,Z2753,Z3923⟩⟩,⟨⟨⟨Z194,(R Z4045 u117 117),Z194,Z194⟩,(R u18 Z1094 18),Z2080,Z3328⟩,⟨⟨(R u65 Z443 65),Z4145,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1305 18),Z2258,Z3639⟩,⟨(R u29 Z638 29),Z1512,(R u34 (R u18 Z2561 18) 34),Z3829⟩,⟨(R u82 Z907 82),(R u98 Z1838 98),(R Z2883 u55 55),Z3943⟩⟩,⟨⟨⟨Z244,Z4081,Z244,Z244⟩,Z1156,(R u98 Z2151 98),Z3465⟩,⟨(R u15 Z518 15),(R Z1362 u31 31),(R (R Z2297 u47 47) u61 61),Z3718⟩,⟨(R u15 Z726 15),(R Z1629 u31 31),(R (R Z2645 u119 119) u123 123),Z3868⟩,⟨Z941,(R u34 Z1910 34),Z2965,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4010,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z997 82),(R u39 Z2013 39),Z3113⟩,⟨⟨Z329,(R Z4114 u109 109),Z329,Z329⟩,Z1214,(R (R Z2217 u111 111) u123 123),Z3553⟩,⟨(R Z564 u79 79),Z1406,Z2435,Z3762⟩,⟨Z791,(R u98 Z1742 98),Z2692,Z3909⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4030,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1046,Z2056,(R u63 Z3269 63)⟩,⟨⟨Z404,(R Z4131 u109 109),Z404,Z404⟩,(R u29 Z1248 29),Z2236,Z3601⟩,⟨Z617,(R u29 Z1452 29),(R Z2487 u128 128),Z3800⟩,⟨(R u18 (R u1 Z836 1) 18),Z1799,(R Z2779 u62 62),Z3929⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4065 u96 96),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1113 82),Z2094,Z3339⟩,⟨⟨(R u65 Z450 65),Z4149,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1319 82),Z2265,Z3668⟩,⟨Z671,(R (R Z1547 u93 93) u96 96),(R u98 (R u82 Z2587 82) 98),Z3835⟩,⟨(R u82 Z914 82),Z1850,Z2904,Z3948⟩⟩,⟨⟨⟨Z288,Z4085,Z288,Z288⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2158 98),Z3491⟩,⟨(R u15 Z525 15),(R (R Z1367 u31 31) u59 59),Z2329,Z3724⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R u34 (R u1 Z1663 1) 34),Z2653,Z3882⟩,⟨Z952,(R u34 Z1922 34),(R Z2990 u62 62),(R Z3988 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4014,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z1008 82),(R u39 Z2019 39),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z363,Z4118,Z363,Z363⟩,Z1227,(R (R Z2222 u111 111) u123 123),Z3575⟩,⟨Z588,Z1413,(R Z2456 u47 47),Z3771⟩,⟨Z795,(R u39 Z1752 39),Z2706,(R Z3913 u117 117)⟩⟩,⟨⟨⟨Z173,Z4036,Z173,Z173⟩,Z1076,(R Z2060 u103 103),(R u63 Z3273 63)⟩,⟨⟨(R u1 Z414 1),(R Z4136 u117 117),(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1286 u93 93) u121 121),Z2247,Z3617⟩,⟨(R u15 Z622 15),(R (R (R u29 Z1469 29) u31 31) u61 61),Z2512,Z3808⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1810 34),(R u126 Z2799 126),Z3933⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4070 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1129,(R u34 Z2119 34),Z3432⟩,⟨⟨Z497,(R Z4155 u121 121),Z497,Z497⟩,(R u82 Z1328 82),Z2269,Z3683⟩,⟨Z716,Z1620,(R (R Z2615 u55 55) u59 59),Z3847⟩,⟨Z924,(R u39 Z1867 39),(R (R Z2910 u119 119) u128 128),Z3953⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4089,(R u15 Z302 15),(R u15 Z302 15)⟩,Z1187,Z2166,Z3498⟩,⟨(R u15 Z531 15),(R (R Z1390 u95 95) u123 123),Z2336,Z3735⟩,⟨(R u15 Z778 15),(R u98 (R u65 Z1689 65) 98),Z2664,Z3886⟩,⟨Z963,(R u98 Z1948 98),(R u126 Z3010 126),Z3995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4000,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u18 Z971 18),(R u39 Z1965 39),Z3091⟩,⟨⟨(R u15 Z314 15),(R Z4094 u117 117),(R u15 Z314 15),(R u15 Z314 15)⟩,Z1197,Z2185,Z3536⟩,⟨Z546,Z1395,(R u126 Z2367 126),Z3742⟩,⟨(R u15 Z783 15),(R u98 Z1730 98),Z2678,Z3900⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4023,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1021,Z2029,(R u126 (R u125 Z3209 125) 126)⟩,⟨⟨Z395,(R Z4124 u109 109),Z395,Z395⟩,(R Z1234 u96 96),Z2228,Z3589⟩,⟨Z600,Z1429,Z2474,Z3787⟩,⟨Z818,Z1766,(R (R Z2722 u55 55) u61 61),Z3920⟩⟩,⟨⟨⟨Z186,Z4042,Z186,Z186⟩,(R u18 Z1087 18),Z2074,Z3323⟩,⟨⟨(R u65 Z437 65),Z4142,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u18 Z1297 18),Z2255,Z3633⟩,⟨(R u15 Z633 15),(R u29 Z1501 29),(R u34 (R u18 Z2551 18) 34),Z3817⟩,⟨(R u82 Z902 82),(R u98 Z1829 98),Z2878,Z3938⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4075 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2134 34),Z3462⟩,⟨⟨Z512,(R Z4162 u121 121),Z512,Z512⟩,Z1343,Z2281,Z3703⟩,⟨Z722,Z1625,(R (R Z2641 u119 119) u123 123),Z3860⟩,⟨Z937,(R (R (R Z1904 u103 103) u109 109) u117 117),(R (R Z2934 u59 59) u61 61),(R Z3958 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4007 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z982 18),(R (R (R u39 Z1983 39) u47 47) u55 55),(R Z3096 u59 59)⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R Z4098 u121 121),(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,Z1205,(R (R Z2196 u47 47) u59 59),Z3542⟩,⟨Z558,Z1401,(R u126 Z2371 126),Z3756⟩,⟨(R u15 Z787 15),(R u98 Z1736 98),Z2682,Z3905⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4027,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u29 Z1037 29),Z2053,(R u126 Z3220 126)⟩,⟨⟨Z401,(R (R Z4128 u109 109) u117 117),Z401,Z401⟩,(R u29 Z1242 29),Z2232,Z3595⟩,⟨Z614,(R Z1441 u96 96),(R (R Z2484 u111 111) u128 128),Z3794⟩,⟨(R (R Z827 u79 79) u96 96),Z1792,Z2756,(R Z3925 u96 96)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4046,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1103 82),Z2083,Z3333⟩,⟨⟨(R u65 Z446 65),Z4146,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1306 18),Z2259,Z3641⟩,⟨(R (R (R Z667 u79 79) u93 93) u109 109),(R Z1526 u62 62),(R u98 (R u82 Z2577 82) 98),Z3830⟩,⟨(R u82 Z909 82),(R u98 Z1839 98),(R Z2884 u55 55),Z3944⟩⟩,⟨⟨⟨Z275,Z4082,Z275,Z275⟩,(R Z1176 u95 95),(R u98 Z2152 98),Z3467⟩,⟨(R u15 Z519 15),(R (R Z1363 u31 31) u59 59),(R (R Z2299 u47 47) u61 61),Z3719⟩,⟨(R u15 Z729 15),(R Z1630 u31 31),(R (R Z2646 u119 119) u123 123),Z3875⟩,⟨Z948,(R u34 Z1911 34),Z2968,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4011 u121 121),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z998 82),(R u39 Z2014 39),Z3117⟩,⟨⟨Z332,Z4115,Z332,Z332⟩,Z1215,(R Z2218 u111 111),Z3564⟩,⟨Z565,Z1407,Z2446,Z3763⟩,⟨Z792,(R u98 (R Z1745 u66 66) 98),Z2696,Z3910⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4031 u121 121),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1052,Z2057,(R u63 Z3270 63)⟩,⟨⟨Z405,Z4133,Z405,Z405⟩,(R u29 Z1254 29),Z2240,Z3613⟩,⟨Z618,(R u29 Z1453 29),Z2488,Z3803⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1800 34),(R u126 Z2793 126),(R Z3930 u109 109)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4066 u96 96),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1115 82),(R (R Z2111 u109 109) u121 121),Z3341⟩,⟨⟨(R u65 Z452 65),Z4150,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1322 82),Z2266,Z3670⟩,⟨Z694,Z1617,Z2594,Z3837⟩,⟨(R u82 (R Z916 u66 66) 82),Z1852,(R (R Z2906 u119 119) u128 128),Z3950⟩⟩,⟨⟨⟨Z293,Z4086,Z293,Z293⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2160 98),Z3493⟩,⟨Z528,Z1375,Z2330,Z3726⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R u34 (R u1 Z1666 1) 34),Z2654,Z3883⟩,⟨Z960,(R u98 Z1942 98),(R Z2991 u62 62),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4017,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1009 82),(R u39 Z2020 39),(R Z3121 u123 123)⟩,⟨⟨Z378,(R Z4119 u117 117),Z378,Z378⟩,(R Z1229 u96 96),Z2223,Z3577⟩,⟨Z590,Z1418,(R Z2458 u47 47),Z3773⟩,⟨Z796,Z1754,Z2707,Z3914⟩⟩,⟨⟨⟨Z175,Z4037,Z175,Z175⟩,(R u18 Z1077 18),Z2064,(R u63 Z3274 63)⟩,⟨⟨(R u1 Z417 1),Z4137,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1288,Z2250,Z3618⟩,⟨(R u29 Z628 29),(R (R (R u29 Z1470 29) u31 31) u61 61),Z2513,Z3809⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1811 34),(R Z2802 u117 117),Z3934⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4071 u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1130,(R u34 Z2122 34),Z3437⟩,⟨⟨Z498,Z4156,Z498,Z498⟩,(R u82 Z1329 82),Z2270,Z3684⟩,⟨Z718,Z1621,(R (R Z2616 u55 55) u59 59),Z3848⟩,⟨Z926,(R u39 Z1868 39),(R Z2911 u128 128),Z3954⟩⟩,⟨⟨⟨(R u15 Z305 15),Z4090,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1190,Z2170,Z3500⟩,⟨Z532,(R Z1391 u123 123),Z2342,Z3737⟩,⟨(R u15 Z779 15),(R u98 (R u65 Z1692 65) 98),Z2665,Z3895⟩,⟨Z964,(R u98 Z1950 98),(R Z3015 u121 121),Z3996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4002,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z972 18),(R u39 Z1971 39),(R Z3092 u59 59)⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z4095,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,Z1199,(R (R Z2191 u47 47) u59 59),Z3538⟩,⟨Z547,Z1398,Z2368,Z3745⟩,⟨(R u15 Z784 15),(R u98 Z1731 98),Z2679,Z3901⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4024 u109 109),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1023,Z2031,(R u126 (R u125 Z3210 125) 126)⟩,⟨⟨Z397,(R Z4125 u109 109),Z397,Z397⟩,Z1235,Z2229,Z3591⟩,⟨Z606,Z1430,Z2476,Z3789⟩,⟨Z821,Z1770,(R (R Z2724 u55 55) u61 61),Z3921⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4043,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1088 18),Z2076,Z3325⟩,⟨⟨(R u65 Z440 65),(R Z4143 u117 117),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1299 18),Z2256,Z3635⟩,⟨(R u29 (R u15 Z634 15) 29),(R u29 Z1502 29),(R u34 (R u18 Z2557 18) 34),Z3823⟩,⟨(R u82 Z903 82),(R u98 Z1836 98),(R Z2880 u55 55),Z3941⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4076 u96 96) u121 121),(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2145 98),Z3463⟩,⟨⟨(R u15 Z513 15),Z4163,(R u15 Z513 15),(R u15 Z513 15)⟩,Z1344,Z2283,Z3704⟩,⟨Z723,(R Z1627 u31 31),(R (R Z2642 u119 119) u123 123),Z3861⟩,⟨Z938,Z1905,(R (R Z2935 u59 59) u61 61),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4008 u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z983 18),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3111⟩,⟨⟨(R u39 Z319 39),Z4099,(R u39 Z319 39),(R u39 Z319 39)⟩,Z1211,Z2205,Z3543⟩,⟨(R Z559 u79 79),Z1403,(R u126 Z2374 126),Z3758⟩,⟨Z789,(R u98 Z1737 98),Z2690,Z3907⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4028,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u29 Z1038 29),Z2054,(R (R u126 Z3229 126) u128 128)⟩,⟨⟨Z402,(R Z4129 u109 109),Z402,Z402⟩,Z1245,Z2233,Z3596⟩,⟨Z615,(R Z1442 u96 96),(R (R Z2485 u111 111) u128 128),Z3795⟩,⟨(R (R Z828 u79 79) u96 96),(R Z1794 u103 103),Z2757,Z3926⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4047 u121 121),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1107 82),Z2086,Z3335⟩,⟨⟨(R u65 Z447 65),(R Z4147 u121 121),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1311,Z2261,Z3644⟩,⟨(R (R (R Z668 u79 79) u93 93) u109 109),(R u126 Z1545 126),(R u98 (R u82 Z2583 82) 98),Z3831⟩,⟨(R u82 Z910 82),(R u98 Z1840 98),Z2897,(R Z3946 u96 96)⟩⟩,⟨⟨⟨Z283,(R Z4083 u109 109),Z283,Z283⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2154 98),Z3488⟩,⟨Z522,(R (R Z1364 u31 31) u59 59),(R (R Z2300 u47 47) u61 61),Z3721⟩,⟨(R u15 Z735 15),(R Z1631 u31 31),Z2647,Z3880⟩,⟨Z950,(R u34 Z1916 34),Z2969,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4012 u121 121),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1000 82),(R u39 Z2016 39),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4116,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1218,(R (R Z2219 u111 111) u123 123),Z3572⟩,⟨Z575,Z1411,Z2449,Z3764⟩,⟨Z793,Z1746,Z2697,Z3911⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4032,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1071 u93 93) u117 117),(R Z2058 u103 103),(R u63 Z3271 63)⟩,⟨⟨Z406,Z4134,Z406,Z406⟩,Z1259,Z2241,Z3614⟩,⟨(R u15 Z620 15),(R u29 Z1455 29),Z2499,Z3805⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1801 34),(R u126 Z2794 126),Z3931⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4068 u96 96),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1120 82),(R (R Z2115 u109 109) u121 121),Z3397⟩,⟨⟨Z469,(R Z4153 u117 117),Z469,Z469⟩,(R u82 Z1323 82),Z2267,Z3680⟩,⟨Z695,Z1618,Z2597,Z3842⟩,⟨Z917,(R u39 Z1854 39),(R (R Z2907 u119 119) u128 128),(R Z3951 u109 109)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4087,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1182,(R u98 Z2161 98),Z3495⟩,⟨(R u15 Z529 15),(R Z1388 u95 95),Z2331,Z3730⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u34 (R u1 Z1668 1) 34),Z2655,Z3884⟩,⟨Z961,(R u98 Z1943 98),(R u126 Z3003 126),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4019 u96 96),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1010 82),(R u39 Z2021 39),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z388,Z4120,Z388,Z388⟩,(R Z1230 u96 96),Z2224,Z3578⟩,⟨Z593,Z1423,(R Z2459 u47 47),Z3774⟩,⟨Z797,(R u39 Z1763 39),Z2710,(R Z3915 u121 121)⟩⟩,⟨⟨⟨Z176,Z4039,Z176,Z176⟩,(R u18 Z1081 18),Z2065,Z3317⟩,⟨⟨(R u1 Z420 1),(R Z4138 u121 121),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1290 18),Z2252,Z3619⟩,⟨(R u29 (R u15 Z630 15) 29),(R (R (R u29 Z1471 29) u31 31) u61 61),(R Z2538 u121 121),Z3810⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1826 98),Z2859,(R Z3935 u117 117)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4072 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1132,(R u34 Z2125 34),Z3456⟩,⟨⟨Z504,(R Z4158 u117 117),Z504,Z504⟩,(R u82 Z1334 82),Z2271,Z3686⟩,⟨Z719,Z1622,(R (R Z2619 u55 55) u59 59),Z3849⟩,⟨Z934,Z1872,Z2920,Z3955⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4091,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1191,Z2172,Z3505⟩,⟨Z536,(R (R Z1392 u95 95) u123 123),Z2344,Z3738⟩,⟨(R u15 Z780 15),(R u98 (R u65 Z1694 65) 98),Z2670,Z3896⟩,⟨Z966,Z1955,Z3071,(R Z3997 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4005,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z974 18),(R (R (R u39 Z1979 39) u47 47) u55 55),(R Z3093 u59 59)⟩,⟨⟨(R u39 Z316 39),Z4096,(R u39 Z316 39),(R u39 Z316 39)⟩,Z1200,(R (R Z2193 u47 47) u59 59),Z3539⟩,⟨Z548,Z1399,(R u126 Z2369 126),Z3747⟩,⟨(R u15 Z785 15),(R u98 Z1732 98),Z2680,(R Z3903 u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4025,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u29 Z1025 29),Z2051,(R u126 (R u125 Z3211 125) 126)⟩,⟨⟨Z399,(R Z4126 u109 109),Z399,Z399⟩,(R u29 Z1236 29),Z2230,Z3593⟩,⟨Z612,Z1436,Z2479,Z3791⟩,⟨(R (R Z824 u79 79) u96 96),Z1780,(R (R Z2726 u55 55) u61 61),Z3922⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4044,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1089 18),Z2077,Z3327⟩,⟨⟨(R u65 Z441 65),(R Z4144 u117 117),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u18 Z1303 18),Z2257,Z3637⟩,⟨(R u29 Z637 29),(R u29 Z1503 29),(R u34 (R u18 Z2560 18) 34),Z3826⟩,⟨(R u82 Z906 82),(R u98 Z1837 98),(R Z2881 u55 55),Z3942⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4077 u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2148 98),Z3464⟩,⟨⟨(R u15 Z517 15),(R Z4165 u121 121),(R u15 Z517 15),(R u15 Z517 15)⟩,Z1349,Z2294,Z3706⟩,⟨(R u15 Z725 15),(R Z1628 u31 31),(R Z2644 u123 123),Z3866⟩,⟨Z940,(R u34 Z1906 34),(R (R Z2938 u59 59) u61 61),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4009,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z985 18),Z2011,Z3112⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z4100,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,Z1212,Z2211,Z3546⟩,⟨(R Z560 u79 79),Z1404,(R u126 Z2375 126),Z3760⟩,⟨Z790,(R u98 Z1739 98),Z2691,(R Z3908 u109 109)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4029 u117 117),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u29 Z1043 29),Z2055,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z403,(R (R Z4130 u109 109) u121 121),Z403,Z403⟩,(R u29 Z1247 29),Z2235,Z3598⟩,⟨Z616,(R Z1446 u96 96),(R (R Z2486 u111 111) u128 128),Z3799⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1795 u103 103),(R Z2778 u62 62),Z3927⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4048,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1109 82),Z2088,Z3337⟩,⟨⟨(R u65 Z449 65),(R Z4148 u121 121),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1316 82),Z2262,Z3651⟩,⟨(R (R (R Z670 u79 79) u93 93) u109 109),(R u126 Z1546 126),(R u98 (R u82 Z2586 82) 98),Z3832⟩,⟨(R u82 Z912 82),(R u98 Z1841 98),Z2898,Z3947⟩⟩,⟨⟨⟨Z287,(R Z4084 u109 109),Z287,Z287⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2157 98),Z3489⟩,⟨(R u15 Z524 15),(R (R Z1366 u31 31) u59 59),(R (R Z2302 u47 47) u61 61),Z3722⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z1659,Z2652,Z3881⟩,⟨Z951,(R u34 Z1917 34),Z2981,(R Z3987 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4013,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z1007 82),(R u39 Z2018 39),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4117,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1224,(R (R Z2221 u111 111) u123 123),Z3574⟩,⟨Z585,Z1412,Z2453,Z3765⟩,⟨Z794,(R u39 Z1751 39),Z2699,Z3912⟩⟩,⟨⟨⟨Z172,(R Z4035 u96 96),Z172,Z172⟩,(R (R Z1074 u93 93) u117 117),(R Z2059 u103 103),(R u63 Z3272 63)⟩,⟨⟨(R u1 Z411 1),Z4135,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1264,Z2242,Z3616⟩,⟨(R u29 (R u15 Z621 15) 29),(R u29 Z1464 29),Z2511,Z3806⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1802 34),Z2795,Z3932⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4069 u96 96) u109 109),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1126,Z2117,Z3424⟩,⟨⟨Z486,Z4154,Z486,Z486⟩,(R u82 Z1325 82),Z2268,Z3682⟩,⟨Z715,Z1619,Z2604,Z3845⟩,⟨Z922,(R u39 Z1866 39),(R (R Z2909 u119 119) u128 128),Z3952⟩⟩,⟨⟨⟨Z300,Z4088,Z300,Z300⟩,Z1184,(R u98 Z2163 98),Z3496⟩,⟨(R u15 Z530 15),(R (R Z1389 u95 95) u123 123),Z2333,Z3733⟩,⟨Z777,(R u34 (R u1 Z1669 1) 34),Z2656,Z3885⟩,⟨Z962,(R u98 Z1944 98),(R u126 Z3004 126),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4020,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1011 82),Z2025,(R Z3123 u128 128)⟩,⟨⟨Z392,(R Z4121 u121 121),Z392,Z392⟩,(R Z1232 u96 96),Z2226,Z3579⟩,⟨Z595,Z1424,(R Z2460 u47 47),Z3784⟩,⟨Z814,(R u39 Z1764 39),Z2719,Z3916⟩⟩,⟨⟨⟨Z184,(R Z4040 u109 109),Z184,Z184⟩,(R u18 Z1082 18),Z2067,Z3318⟩,⟨⟨(R u1 Z421 1),Z4139,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1293 18),Z2253,Z3620⟩,⟨(R u15 Z631 15),(R (R (R u29 Z1473 29) u31 31) u61 61),(R (R Z2539 u117 117) u121 121),Z3813⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1827 98),Z2871,Z3936⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4073 u96 96),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1135,(R u34 Z2128 34),Z3458⟩,⟨⟨(R Z509 u66 66),(R (R Z4159 u117 117) u121 121),(R Z509 u66 66),(R Z509 u66 66)⟩,Z1337,Z2273,Z3688⟩,⟨Z720,Z1623,(R (R Z2620 u55 55) u59 59),Z3854⟩,⟨Z935,Z1877,Z2922,(R Z3956 u117 117)⟩⟩,⟨⟨⟨(R u39 (R u15 Z309 15) 39),Z4092,(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,Z1192,Z2174,Z3521⟩,⟨Z541,(R (R Z1393 u95 95) u123 123),(R Z2354 u62 62),Z3739⟩,⟨(R u15 Z781 15),(R u98 (R u65 Z1695 65) 98),Z2671,Z3898⟩,⟨Z967,(R u39 Z1959 39),Z3085,(R Z3998 u109 109)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
