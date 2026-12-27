import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s1865073 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 66524279136281) (lf 1612345848116297766) (lf 14631067738)) (node (lf 936828446616682632) (lf 5839052807) (lf 133605831098546) (lf 136354072559706)) (node (lf 120409073868939) (lf 63227757748243) (lf 3260709) (lf 120409073868939)) (node (lf 7315267629) (lf 9150593986187843240088) (lf 3506545) (lf 7315267629))) (node (node (lf 10134610055) (lf 136901614182553) (lf 7047028777) (lf 15369355310)) (node (lf 46731190509587) (lf 14564270217) (lf 9298262528114529304756) (lf 138554169589866)) (node (lf 53328528777233) (lf 102762974726248130400632852) (lf 3490121) (lf 53328528777233)) (node (lf 11745452199) (lf 68725987057755) (lf 3441021) (lf 11745452199))) (node (node (lf 5033287691) (lf 1417373) (lf 8389501035) (lf 133053121708086)) (node (lf 118209782145171) (lf 14027432139) (lf 2072701) (lf 118209782145171)) (node (lf 1026919682631073954) (lf 1540278906820018198) (lf 3391835) (lf 1026919682631073954)) (node (lf 133603213615283) (lf 123709890928797) (lf 136349106503696) (lf 133603213615283))) (node (node (lf 9731956871) (lf 11953940565911115726914) (lf 202317388120112) (lf 14631329882)) (node (lf 972878684850651272) (lf 6510223377) (lf 3547567) (lf 972878684850651272)) (node (lf 12416524455) (lf 66526963769369) (lf 3342691) (lf 12416524455)) (node (lf 1482901) (lf 15101264080) (lf 102265050841116) (lf 1482901)))) (node (node (node (lf 1597575) (lf 12416639157) (lf 15638257863) (lf 15704809578)) (node (lf 5570207763) (lf 963880284776317062) (lf 68727597867093) (lf 128657893703776)) (node (lf 10478164982626875817996) (lf 133605092925651) (lf 3326247) (lf 10478164982626875817996)) (node (lf 1417357) (lf 1794139) (lf 3375481) (lf 1417357))) (node (node (lf 13355901063) (lf 1414162721943142426) (lf 1117020815994978472) (lf 136351119769646)) (node (lf 810733705035423890) (lf 7181279307) (lf 1693419988130267224) (lf 810733705035423890)) (node (lf 1368227) (lf 14295916693) (lf 3408207) (lf 1368227)) (node (lf 1450033) (lf 53332555702301) (lf 3383707) (lf 1450033))) (node (node (lf 11476787339) (lf 483383) (lf 8389500973) (lf 13087752250)) (node (lf 118209782145159) (lf 15906513101) (lf 208915598770268) (lf 118209782145159)) (node (lf 127005875314855) (lf 972895731106496662) (lf 3539291) (lf 127005875314855)) (node (lf 6863008549520194945170) (lf 9298167940976811278492) (lf 95667712540696) (lf 6863008549520194945170))) (node (node (lf 783705509597364358) (lf 1679561) (lf 64329148555347) (lf 15705071722)) (node (lf 50029725442059) (lf 123709085556881) (lf 3490065) (lf 50029725442059)) (node (lf 11879653513) (lf 136904298930391) (lf 3506535) (lf 11879653513)) (node (lf 3825655831) (lf 106994141370980030466244642) (lf 15369207836) (lf 3825655831)))) (node (node (node (lf 1335443) (lf 16711622839) (lf 127008828350631) (lf 100067235512366)) (node (lf 12013707411) (lf 4899528713) (lf 112434676543674628493180980) (lf 15436914790)) (node (lf 10403111055) (lf 133605361344659) (lf 3350935) (lf 10403111055)) (node (lf 3288719375) (lf 1558295504352788506) (lf 3473785) (lf 3288719375))) (node (node (lf 22541666230281) (lf 102816351084699) (lf 1630362445917470762) (lf 13087719478)) (node (lf 47832447000599) (lf 99740291233316286277107722) (lf 136905641238745) (lf 47832447000599)) (node (lf 10773348927599370633250) (lf 16443482325) (lf 3162451) (lf 10773348927599370633250)) (node (lf 11879702697) (lf 123709890978005) (lf 95667175669776) (lf 11879702697))) (node (node (lf 15944059559947) (lf 1507504) (lf 1067481769849749676) (lf 12483076154)) (node (lf 84628054144109948558278664) (lf 15906480269) (lf 3162371) (lf 84628054144109948558278664)) (node (lf 6715398561535624495238) (lf 1777753) (lf 3440993) (lf 6715398561535624495238)) (node (lf 7852171315) (lf 1585320401323098192) (lf 117657945423896) (lf 7852171315))) (node (node (lf 26940249612303) (lf 1876173) (lf 134706483716275) (lf 123159664394326)) (node (lf 12550643867) (lf 123159329702032) (lf 3375385) (lf 12550643867)) (node (lf 129205167038635) (lf 136904298930389) (lf 3539307) (lf 129205167038635)) (node (lf 101717107859607) (lf 893029) (lf 11677319203) (lf 101717107859607)))) (node (node (node (lf 2617434119) (lf 16711622837) (lf 8121032807) (lf 117659421818926)) (node (lf 12013756563) (lf 14564335817) (lf 139104664576213) (lf 16913309820)) (node (lf 1228942) (lf 8929206034056095482002) (lf 3260741) (lf 1228942)) (node (lf 11879702699) (lf 120960977617050) (lf 3219847) (lf 11879702699))) (node (node (lf 900812294115631238) (lf 1532061) (lf 15772442795) (lf 12214640694)) (node (lf 12282175639) (lf 1053954476615417994) (lf 136905574121656) (lf 12282175639)) (node (lf 1876137) (lf 1761367) (lf 3424599) (lf 1876137)) (node (lf 797232803100295312) (lf 139103053766869) (lf 119856431841296) (lf 797232803100295312))) (node (node (lf 1140973579) (lf 1630403) (lf 1892527) (lf 133053390143546)) (node (lf 828746454143238280) (lf 183623408467982) (lf 3326211) (lf 828746454143238280)) (node (lf 3825606697) (lf 66526963769431) (lf 3539297) (lf 3825606697)) (node (lf 12148170901) (lf 12986944727638820388896) (lf 136349643374616) (lf 12148170901))) (node (node (lf 97316511015049) (lf 5839069255) (lf 134156727894194) (lf 138552827412566)) (node (lf 12550627467) (lf 47834460741651) (lf 3391773) (lf 12550627467)) (node (lf 8633859947400709554314) (lf 123709622395033) (lf 3408241) (lf 8633859947400709554314)) (node (lf 101167352135830) (lf 1941733) (lf 12482723875) (lf 101167352135830))))) (node (node (node (node (lf 1138823) (lf 66524279119897) (lf 1612345848116068390) (lf 15033720928)) (node (lf 936845489248256140) (lf 6912794631) (lf 2007157) (lf 138553095848026)) (node (lf 8043618171440365453450) (lf 63228026183699) (lf 3309861) (lf 8043618171440365453450)) (node (lf 7315234829) (lf 9150562459341049888920) (lf 3539313) (lf 7315234829))) (node (node (lf 11208351879) (lf 9150418326558640242840) (lf 136904835915977) (lf 126455514972206)) (node (lf 29139004497941) (lf 8560262142083443769480) (lf 9298276040562678857908) (lf 136355683172466)) (node (lf 53328528744465) (lf 14564368595) (lf 3162443) (lf 53328528744465)) (node (lf 11745452175) (lf 53332555816989) (lf 3473789) (lf 11745452175))) (node (node (lf 9597722763) (lf 2072749) (lf 7315742797) (lf 136351656640566)) (node (lf 12282159239) (lf 14832738507) (lf 1711436585663037532) (lf 12282159239)) (node (lf 88859811120682653817520134) (lf 119311441748119) (lf 3440987) (lf 88859811120682653817520134)) (node (lf 133603213631667) (lf 139103322218701) (lf 138548129792016) (lf 133603213631667))) (node (node (lf 11745239183) (lf 1646787) (lf 202317387923504) (lf 15033983072)) (node (lf 1269787) (lf 663569) (lf 3383707) (lf 1269787)) (node (lf 11342766217) (lf 123709622509781) (lf 3359079) (lf 11342766217)) (node (lf 2007221) (lf 1859683) (lf 13087506460) (lf 2007221)))) (node (node (node (lf 1204363) (lf 136901614297269) (lf 15638257831) (lf 16241680498)) (node (lf 5570224147) (lf 1035937878814244998) (lf 68727597867061) (lf 133055940280416)) (node (lf 10537361557) (lf 133605361361107) (lf 3522863) (lf 10537361557)) (node (lf 1941677) (lf 1558296054712647754) (lf 3408249) (lf 1941677))) (node (node (lf 13356032135) (lf 12550824107) (lf 1925227) (lf 138550143057966)) (node (lf 954862087250813074) (lf 7181393995) (lf 1693419988130267192) (lf 954862087250813074)) (node (lf 1400995) (lf 14832836821) (lf 3440975) (lf 1400995)) (node (lf 3288719401) (lf 68725987057693) (lf 83572547584016) (lf 3288719401))) (node (node (lf 13624270987) (lf 483375) (lf 110016824868412175078228012) (lf 117660227125306)) (node (lf 7896026202252887867526) (lf 14027432077) (lf 16980549869) (lf 7896026202252887867526)) (node (lf 100617059360903) (lf 118761685926038) (lf 3318163) (lf 100617059360903)) (node (lf 8929043885775664726162) (lf 9298154428528259072156) (lf 100065759117336) (lf 8929043885775664726162))) (node (node (lf 1187857) (lf 1745097) (lf 64329148424243) (lf 16241942642)) (node (lf 50031738724379) (lf 123709085524113) (lf 3522833) (lf 50031738724379)) (node (lf 15637815465) (lf 123709622509721) (lf 3359083) (lf 15637815465)) (node (lf 3691405335) (lf 8634112179769926238370) (lf 128653330300956) (lf 3691405335)))) (node (node (node (lf 873787397950750854) (lf 136901614297257) (lf 15503777959) (lf 102266258800686)) (node (lf 10403111059) (lf 99135754527527676485877768) (lf 139104933028083) (lf 15705350250)) (node (lf 10335993998) (lf 8043744303020015894674) (lf 3547567) (lf 10335993998)) (node (lf 3154468903) (lf 121510733439131) (lf 3506553) (lf 3154468903))) (node (node (lf 40133852274697) (lf 102816283967642) (lf 15906726115) (lf 117659958689846)) (node (lf 10256632912558071889926) (lf 129207314784459) (lf 136905641107641) (lf 10256632912558071889926)) (node (lf 1417379) (lf 14832803989) (lf 3424597) (lf 1417379)) (node (lf 11879702673) (lf 123709890977997) (lf 100065222246416) (lf 11879702673))) (node (node (lf 24740957921293) (lf 614467) (lf 1135037413527748780) (lf 15369453626)) (node (lf 84628054252200188107210772) (lf 183623811153990) (lf 3187075) (lf 84628054252200188107210772)) (node (lf 8486285992611741450374) (lf 53332287348821) (lf 3473761) (lf 8486285992611741450374)) (node (lf 3825639445) (lf 1585320401323098144) (lf 119856968712216) (lf 3825639445))) (node (node (lf 82209907429036952849072140) (lf 1876181) (lf 134706483585203) (lf 15369683030)) (node (lf 14698127515) (lf 1728595) (lf 3408153) (lf 14698127515)) (node (lf 102816082649227) (lf 123709622493337) (lf 3178861) (lf 102816082649227)) (node (lf 100617327796375) (lf 958565) (lf 11678277678) (lf 100617327796375)))) (node (node (node (lf 9597689991) (lf 12416524441) (lf 7047274569) (lf 119858445107246)) (node (lf 14161240211) (lf 15638077641) (lf 139104933028021) (lf 138553901154406)) (node (lf 10335993998) (lf 1744981) (lf 3293509) (lf 10335993998)) (node (lf 97318524477583) (lf 120960977551514) (lf 3375485) (lf 97318524477583))) (node (node (lf 900812294652502150) (lf 2072763) (lf 129207851638955) (lf 15369420854)) (node (lf 14429659287) (lf 1679437) (lf 136905573990584) (lf 14429659287)) (node (lf 1482925) (lf 1540279456911474758) (lf 3473751) (lf 1482925)) (node (lf 102816619602099) (lf 139103053766861) (lf 123154966773776) (lf 102816619602099))) (node (node (lf 1140973575) (lf 1663171) (lf 15705358510) (lf 136351925076026)) (node (lf 972861642219094152) (lf 1712209) (lf 3350935) (lf 972861642219094152)) (node (lf 7046897705) (lf 53332287348761) (lf 3162467) (lf 7046897705)) (node (lf 16443154611) (lf 123709823844560) (lf 10940022812) (lf 16443154611))) (node (node (lf 114910844559503) (lf 6912811079) (lf 134156727763122) (lf 123159932829786)) (node (lf 14698111115) (lf 63228026200147) (lf 3522845) (lf 14698111115)) (node (lf 8633913990596238000266) (lf 136904298930329) (lf 3441009) (lf 8633913990596238000266)) (node (lf 101167352037526) (lf 2007269) (lf 12483584058) (lf 101167352037526))))) (node (node (node (node (lf 1204359) (lf 66524279021593) (lf 1612345298024710182) (lf 1876131)) (node (lf 936845489248239752) (lf 56630687883271) (lf 68727597867123) (lf 15369764960)) (node (lf 10477894764999764770828) (lf 102158438020455122562727954) (lf 3326245) (lf 10477894764999764770828)) (node (lf 1417387) (lf 9150593986187843141784) (lf 3359091) (lf 1417387))) (node (node (lf 13355835527) (lf 1531963) (lf 136904835915945) (lf 128654538260526)) (node (lf 46731190542357) (lf 1663051) (lf 2039929) (lf 138554706460786)) (node (lf 319523) (lf 14832804051) (lf 3539277) (lf 319523)) (node (lf 11745419407) (lf 68725718605853) (lf 3506557) (lf 11745419407))) (node (node (lf 10403029131) (lf 2072733) (lf 7315742765) (lf 138550679928886)) (node (lf 14429642887) (lf 15906480331) (lf 208915598835820) (lf 14429642887)) (node (lf 100617059377319) (lf 119311441649815) (lf 3473755) (lf 100617059377319)) (node (lf 133602945163411) (lf 123709890863261) (lf 85772107743256) (lf 133602945163411))) (node (node (lf 11745222795) (lf 1679555) (lf 202317119488048) (lf 1876163)) (node (lf 32437539397651) (lf 6510223433) (lf 3375377) (lf 32437539397651)) (node (lf 15637749927) (lf 136903762043093) (lf 3424615) (lf 15637749927)) (node (lf 1499191) (lf 63229100089443) (lf 119857237147676) (lf 1499191)))) (node (node (node (lf 1335435) (lf 12416639145) (lf 15504007367) (lf 16644333688)) (node (lf 10134659219) (lf 1646665) (lf 66528305913909) (lf 136354475212896)) (node (lf 14832345237) (lf 133605361377491) (lf 3211577) (lf 14832345237)) (node (lf 1433647) (lf 1558296054712647706) (lf 3424633) (lf 1433647))) (node (node (lf 7305658333200028598407) (lf 12550824091) (lf 59930564976683) (lf 102266795671606)) (node (lf 954862087519248530) (lf 6107521035) (lf 1693419988130136120) (lf 954862087519248530)) (node (lf 1466531) (lf 16443449557) (lf 3490127) (lf 1466531)) (node (lf 3288719377) (lf 68725718556701) (lf 85771570872336) (lf 3288719377))) (node (node (lf 11476885643) (lf 450607) (lf 139104127639757) (lf 119859250413626)) (node (lf 1253401) (lf 15906611405) (lf 16980549853) (lf 1253401)) (node (lf 127005875364007) (lf 118761685827734) (lf 3375457) (lf 127005875364007)) (node (lf 8929061900174174208146) (lf 9298167940976408625308) (lf 102264782405656) (lf 8929061900174174208146))) (node (node (lf 9346855575561) (lf 1876169) (lf 1666395641519685682) (lf 16644595832)) (node (lf 10537361555) (lf 114912656949392) (lf 3277077) (lf 10537361555)) (node (lf 15637881001) (lf 136903762043081) (lf 3391851) (lf 15637881001)) (node (lf 3691307031) (lf 8929260084949279064226) (lf 136349911810076) (lf 3691307031)))) (node (node (node (lf 1105927) (lf 136901614297241) (lf 1044962122311188646) (lf 11677491246)) (node (lf 12013723795) (lf 14027399367) (lf 136905641320661) (lf 16242221170)) (node (lf 1261718) (lf 8929188018558074372242) (lf 3178821) (lf 1261718)) (node (lf 11142049619144025096206) (lf 121510733373595) (lf 3539321) (lf 11142049619144025096206))) (node (node (lf 92919001325703) (lf 1532085) (lf 15906726091) (lf 119858981978166)) (node (lf 10268893331) (lf 129206375243915) (lf 136904835801273) (lf 10268893331)) (node (lf 1417385) (lf 16443416725) (lf 3359063) (lf 1417385)) (node (lf 11879686289) (lf 139103322218715) (lf 102264245534736) (lf 11879686289))) (node (node (lf 42333143965709) (lf 680003) (lf 1925351) (lf 126456320278586)) (node (lf 84628054252200188107210760) (lf 183623811153934) (lf 3195139) (lf 84628054252200188107210760)) (node (lf 8486322021408760414342) (lf 48934106603545) (lf 3490145) (lf 8486322021408760414342)) (node (lf 12416622771) (lf 1585320401323032608) (lf 123155503644696) (lf 12416622771))) (node (node (lf 82209907429036952849072136) (lf 1026937276964864194) (lf 133605898215603) (lf 133055269191766)) (node (lf 12550627475) (lf 50033618231379) (lf 3473689) (lf 12550627475)) (node (lf 129205167022219) (lf 136903762026649) (lf 3285391) (lf 129205167022219)) (node (lf 828762948696850582) (lf 1876195) (lf 12214255651) (lf 828762948696850582)))) (node (node (node (lf 10134560903) (lf 16711622825) (lf 8121032777) (lf 123156980039726)) (node (lf 14161436819) (lf 14027399305) (lf 9298276040563618513076) (lf 133056611369066)) (node (lf 18143888220177) (lf 7852433491) (lf 3342661) (lf 18143888220177)) (node (lf 11879702695) (lf 120410617757850) (lf 3391869) (lf 11879702695))) (node (node (lf 1138699) (lf 1482909) (lf 1062978719843958954) (lf 126456051843126)) (node (lf 12282159251) (lf 7315497035) (lf 136904768684216) (lf 12282159251)) (node (lf 1876141) (lf 1540279456911474710) (lf 3490135) (lf 1876141)) (node (lf 100617462112403) (lf 139103053766813) (lf 15369109520) (lf 100617462112403))) (node (node (lf 3154255887) (lf 1728707) (lf 7315726385) (lf 138550948364346)) (node (lf 972878684850667668) (lf 663625) (lf 3449251) (lf 972878684850667668)) (node (lf 7046766601) (lf 66526426882121) (lf 3195235) (lf 7046766601)) (node (lf 1515701) (lf 15101296856) (lf 95667980976156) (lf 1515701))) (node (node (lf 114910844559497) (lf 56630687899719) (lf 1099011914909499570) (lf 15369715802)) (node (lf 14698373275) (lf 63228026216531) (lf 3178789) (lf 14698373275)) (node (lf 1417261) (lf 9150593986187843240136) (lf 3457393) (lf 1417261)) (node (lf 100617260679318) (lf 1892455) (lf 1597603) (lf 100617260679318))))) (node (node (node (node (lf 1335431) (lf 11511308765289750364200) (lf 15638257891) (lf 15436374118)) (node (lf 1204243) (lf 127008023044231) (lf 66528306159669) (lf 126458870415456)) (node (lf 10478164982626875818004) (lf 120410953392339) (lf 3211559) (lf 10478164982626875818004)) (node (lf 1450157) (lf 9150593986187708924056) (lf 3309941) (lf 1450157))) (node (node (lf 11208417415) (lf 3959840795) (lf 1049465172316979368) (lf 133052584837166)) (node (lf 10182981059645284720658) (lf 6107537483) (lf 66528306077785) (lf 138555109113976)) (node (lf 811043) (lf 16443416787) (lf 3359055) (lf 811043)) (node (lf 792729753094504590) (lf 53332555767837) (lf 3539325) (lf 792729753094504590))) (node (node (lf 10403045515) (lf 1135009372759752860) (lf 8389501005) (lf 12482797626)) (node (lf 14429905047) (lf 14832771277) (lf 208915598835804) (lf 14429905047)) (node (lf 100616656707719) (lf 118761685926086) (lf 3490139) (lf 100616656707719)) (node (lf 133603213598867) (lf 9298167940976811344028) (lf 10939990040) (lf 133603213598867))) (node (node (lf 11745222791) (lf 1745091) (lf 1990771) (lf 15436636262)) (node (lf 50029725442067) (lf 6510223377) (lf 3457297) (lf 50029725442067)) (node (lf 12416589993) (lf 123709622509769) (lf 3457383) (lf 12416589993)) (node (lf 3825655847) (lf 106994141352965631956762658) (lf 123155772080156) (lf 3825655847)))) (node (node (node (lf 1597579) (lf 12416639129) (lf 15504007335) (lf 16912769148)) (node (lf 10403094675) (lf 7047028807) (lf 68727329169461) (lf 138553498501216)) (node (lf 990878240020267148) (lf 133605092909203) (lf 3522875) (lf 990878240020267148)) (node (lf 26941189316623) (lf 1558296054712582170) (lf 3449251) (lf 26941189316623))) (node (node (lf 13745036271623) (lf 12550758555) (lf 1630362445917470794) (lf 12214362166)) (node (lf 1237015) (lf 7181262859) (lf 1693419987324829752) (lf 1237015)) (node (lf 1859747) (lf 14564368533) (lf 3539279) (lf 1859747)) (node (lf 11879702701) (lf 68725718491165) (lf 10939924496) (lf 11879702701))) (node (node (lf 13624369291) (lf 1515697) (lf 130307900154029) (lf 123157785346106)) (node (lf 31338296188951) (lf 14832738445) (lf 139104597410012) (lf 31338296188951)) (node (lf 127005875298439) (lf 118211594469526) (lf 3408225) (lf 127005875298439)) (node (lf 1482805) (lf 1843297) (lf 13087473688) (lf 1482805))) (node (node (lf 26939175854093) (lf 1745101) (lf 134706483716307) (lf 16913031292)) (node (lf 10537361547) (lf 123159329734800) (lf 3211543) (lf 10537361547)) (node (lf 96218878664843) (lf 136903762043033) (lf 3506539) (lf 96218878664843)) (node (lf 101717107957911) (lf 827491) (lf 138548935098396) (lf 101717107957911)))) (node (node (node (lf 1543626759) (lf 12416622745) (lf 1908841) (lf 13087653934)) (node (lf 14161207443) (lf 14564270279) (lf 136905641320629) (lf 16644874360)) (node (lf 1261710) (lf 8929206032956583854226) (lf 3195205) (lf 1261710)) (node (lf 97318524510351) (lf 120960977617098) (lf 3187075) (lf 97318524510351))) (node (node (lf 110512261243017) (lf 1532077) (lf 15772442827) (lf 123157516910646)) (node (lf 10268893319) (lf 129207314768011) (lf 136905574121688) (lf 10268893319)) (node (lf 1482921) (lf 9003002018649834406036) (lf 3408215) (lf 1482921)) (node (lf 11879653521) (lf 123709890977949) (lf 13087408144) (lf 11879653521))) (node (node (lf 1171471) (lf 811075) (lf 1925295) (lf 128655343566906)) (node (lf 119309428007063) (lf 183623811121166) (lf 3293443) (lf 119309428007063)) (node (lf 1384489) (lf 53332287348809) (lf 3514795) (lf 1384489)) (node (lf 1482931) (lf 1585320401054597152) (lf 15369175064) (lf 1482931))) (node (node (lf 82209907429036952849055752) (lf 1630279) (lf 134156727894226) (lf 136353804124246)) (node (lf 14698111123) (lf 63227757764691) (lf 3522841) (lf 14698111123)) (node (lf 6862972516324592599178) (lf 136904298930377) (lf 3375473) (lf 6862972516324592599178)) (node (lf 101167352135846) (lf 1908965) (lf 12215148598) (lf 101167352135846)))) (node (node (node (lf 11208302727) (lf 16711622809) (lf 8121032745) (lf 11677769774)) (node (lf 15944596496403) (lf 15638143177) (lf 9150688575524852891828) (lf 136355146301546)) (node (lf 53328528777241) (lf 7852433429) (lf 3375433) (lf 53328528777241)) (node (lf 11879702671) (lf 1810525) (lf 3416479) (lf 11879702671))) (node (node (lf 5033271307) (lf 2072757) (lf 1941613) (lf 128655075131446)) (node (lf 14429642899) (lf 100344827939109294114947084) (lf 1121530463204868280) (lf 14429642899)) (node (lf 1876149) (lf 1540279456911376406) (lf 3359067) (lf 1876149)) (node (lf 133602945179827) (lf 139103322218709) (lf 128652524994576) (lf 133602945179827))) (node (node (lf 9731956875) (lf 1859779) (lf 202317388120144) (lf 14362894422)) (node (lf 972878684850667656) (lf 794705) (lf 3482023) (lf 972878684850667656)) (node (lf 11879653543) (lf 66526426882073) (lf 3309923) (lf 11879653543)) (node (lf 16443187381) (lf 15101296848) (lf 100066027552796) (lf 16443187381))) (node (node (lf 792713258540826760) (lf 6912925767) (lf 1099011914909499570) (lf 133055537627226)) (node (lf 120409073868947) (lf 50033618214931) (lf 3195173) (lf 120409073868947)) (node (lf 7315234859) (lf 8265118743802991411352) (lf 3482023) (lf 7315234859)) (node (lf 1515577) (lf 1612345848116297798) (lf 14362632278) (lf 1515577))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1872354c30d068d 0xb4a355c5bb035a 0xa6413a46ad85be 0x1ac62d485628d5f) (w 0x1ace34384190d19 0x15ea35ac58f0b19 0x154235bc58d0b1e 0x1aee2c686b98b1e)) (q (w 0x106425446bd87ae 0x1b062d485888d7f 0xffc361c6b10b11 0x1aba362c4190d7e) (w 0x16a42bb46c78582 0x13a62ab84e88d93 0x1b2e173812307ad 0x1b3609681c70025))) (q (q (w 0xd32367c1df0945 0x158a368c2950532 0x7540e446d38d92 0xf7c19186c68dab) (w 0x1b5e1cd839907ba 0x153a36cc2170281 0x46236dc59d0b3e 0x2ec08a46dd8176)) (q (w 0x2ec31946df8c32 0x4a370c1150172 0x4a32fc65f0bfe 0x18c42fb86e380ca) (w 0x1b8c31546e58c22 0x166a371c60f0cde 0x155c2aa46e789c6 0x87c1bd84be8dd3)))) (q (q (q (w 0x1bae1fb83fb0d2e 0x14fa296c5570a59 0x1bbe2a686ed8b52 0x180633086010025) (w 0x4a330c6ed0b35 0x4a337c60f0cde 0x4a301c6030cc6 0x91a378c6490bf6)) (q (w 0x1bd612886f3830e 0x141413084db0a39 0xf0c1df82748def 0x1b6610d86d88df3) (w 0x4a302c6050025 0x133a37dc0f701f6 0x14e237ec3f907f6 0x16a429a46ff8b1e))) (q (q (w 0x133a381c5890e03 0x1c1613a849f0592 0x1c1e31885f70025 0x1c2610780b901b1) (w 0x14aa285c4e10a15 0xb5c19f870b8dfe 0xeee1dd82748e1b 0x18dc31983590c85)) (q (w 0x1c46380854c8e1f 0x502389c59f0b39 0x17fc30c82350362 0x1c560c3864b0ce6) (w 0x8ec34c860f0db1 0x6bc0a04717846e 0x1a64307862b0e33 0x17dc11b86d88e37))))) (q (q (q (q (w 0x18aa36cc62d0c76 0x50238dc71b0362 0x9822ffc6730bfe 0x183c0a046738a2a) (w 0x90c0a0460f8d32 0x86c2fd86530cba 0x93438d45fb842e 0x3e4366471d8c8a)) (q (w 0x1c7a390c6170e3f 0x1c7e390824d0c62 0x136e09884db0a09 0x452282c065022d) (w 0x1c8e07a8721816a 0x1c62392c4930975 0x1c8c00947198362 0x17de31686310bee))) (q (q (w 0x1c9e094812d03f9 0x3f407c80f50c01 0x96412e834e8e53 0x3e407a80128e57) (w 0x11c04c80128e5b 0x31c08c811503f2 0xf6636d83d88e5f 0x149a398c49308f1)) (q (w 0x3dc08a46e78dce 0x1cd62d485268e67 0x1ce616b87378a9a 0x14dc2a0c59f0a81) (w 0x1cf617e838c8e77 0x12f40f1816b0281 0x7da39fc1870976 0x1cfc3a0c129025a)))) (q (q (q (w 0x944252837b0dd6 0x43405646eb841e 0x7da086c1e10666 0x1c640ce873f83ae) (w 0x23408647438e82 0x38406f83dd021b 0x53439f87188e8b 0x42c05647198e82)) (q (w 0x45419781e1011e 0x83c05c87090e8a 0x17cc30b80128217 0x1cac39380128e7f) (w 0xfd41fd84768e83 0x1d1e09481528e8b 0x1d261fb83fb0971 0x18a226fc4df0af9))) (q (q (w 0x19ea3a5c61906b2 0x1d362f3868f074a 0x12ba2b5c5a90ad5 0x4ec111474f8d6e) (w 0x16a42c24751826a 0x1d4e0ee82468b0b 0x16823aac589095d 0x13762c684c709ba)) (q (w 0x1d5e06280bf0025 0x13423acc7130b15 0x427e875b8b2e 0xcbc056475d8262) (w 0x36406f8235065f 0x1d8615080388ebf 0x1d8e06c80dd02d2 0x134626984d10001)))))) (q (q (q (q (q (w 0x134e06180bd0025 0x180a3b2c7130af1 0x4dc123476781ee 0x143a3b5c1350ed3) (w 0xfd41f644e189c2 0xeac26143ed825e 0x1b2636485268a1f 0xeea3a7c74f08c9)) (q (w 0x1db61cb83bb8772 0xa8a3b7c0970229 0x3fc1cc42a3882e 0x15b62cf856c8ee3) (w 0x1dce12d825d0739 0x148a298c5970a61 0xa8404245238b2e 0x1dde22084c88eeb))) (q (q (w 0x4623bcc7010aed 0xc341ce477b804e 0x1dfe22084628efb 0x1e06013802b069d) (w 0x149a3c1c32b04e9 0xb0c1cc46c18d82 0x1e1e1bb82748f0b 0x4523c4c59f0a6d)) (q (w 0x5b4213478b8136 0x12f23c6c4b70976 0x171c009478f82d6 0x77412845c78b9e) (w 0x4dc09d81b90f23 0x1e562bd84648f27 0x138e271859b0991 0x20c0db803b0101)))) (q (q (q (w 0x1d6c28a479780be 0xbc3adc2610002 0x354052809f0066 0x7223ccc11d01a6) (w 0x115c1f5479b83ae 0x78c251479d88b2 0x8e41e5479f899a 0xc941ee47a18476)) (q (w 0x104c0d287468f47 0x264106834f03fa 0x1d04393872f0136 0x46408a80470e56) (w 0x1e960c382508e4f 0xf723d3c05f022d 0xe0c3d4c3e1058e 0x133a3d5c26904de))) (q (q (w 0x114613a832d08a2 0x1eb608b80930231 0x1ebe1ef86c707b9 0x4c23d8c1c30465) (w 0xa641ee46f78dee 0x5ac0dc429987be 0x94425c87b38f4a 0x1ede24984ce8f6b)) (q (w 0x32a1f5c3f507d5 0x1ee61ce877d012e 0xf22144c2970511 0xf5a1e3c3c704de) (w 0x155c2c043c985ce 0x1ef619884768f77 0x26402380230e7d 0xe723dfc1150232))))) (q (q (q (q (w 0x70c24047858f0a 0x1f0e0de81f88f83 0x3523e2c2e907bd 0x1d6a3e3c031040a) (w 0xae23e4c2a7055a 0x1f2e1cc8397009e 0xe2c271c4e30a7d 0xe7421d82328a7f)) (q (w 0x110421747cd81fa 0xcfc38883d68f9f 0xbfc17a875a8fa3 0xde41b982748fa7) (w 0x1e1e1b887868fab 0x11dc24084970391 0xd8435e84ae8faf 0x6c01d46bd8832))) (q (q (w 0xf4a042c0850106 0x15523ecc38d0dde 0xb7c23147bb8f76 0x1f7607981168fb7) (w 0xf4a3efc21d0281 0x1ec235cc5390d72 0x6dc12847b182ea 0x1f8e0af87468fc3)) (q (w 0x1f962af83e907fd 0x172228ec51d04c1 0xcfc0ff80cf01ba 0x153c29b84ad07a6) (w 0x130c2ce859f0b16 0x126419a862b0742 0xcfa067c483065a 0x1e26057859d0f12)))) (q (q (q (w 0x18ac1d080cf0986 0xcfa067c4830932 0x15a429a840503da 0x15542a685570b52) (w 0x10162cd84c483db 0x10641ff86c3095d 0x10cc23b47e78c46 0xd1c3f5c32d0fd3)) (q (w 0x1fbe24a87e88fdb 0x1b4e22f86d307fd 0x1fa23f8c41905be 0x1fce21f827f019e) (w 0x1fca3fac1750d99 0x1fde31486190e96 0xcb43fcc33107b9 0x1fdc30e87e90ff7))) (q (q (w 0x185c14587ed0fde 0xd1a3f6c6230c36 0x185c37d47ef8516 0x1fb63f6839d0be6) (w 0x1fce24a87f30c51 0x117a3f6c4350fd9 0x188c20c86bf0d6e 0x92411d86128d6f)) (q (w 0xa41a547f78c22 0x1fae3f587fd868e 0x188c3f987fb0c39 0x1fb43f586190fd2) (w 0x18843c647f38c36 0x1fb43f5874b092a 0xd443fc47eb86a2 0x1fcc3f5861d0fd2))))))) (q (q (q (q (q (q (w 0xe5c19887e88fd7 0xb7c35b47e98fd6 0x10d621a87e88d6f 0x117c3f4c7bb07a1) (w 0x9423f6c2df0fd7 0x5b412847f383fe 0x1fee16d83de8ff3 0x10d23ffc35107b9)) (q (w 0xd4425e443588aa 0xb7c22f83d1082e 0x1ff43f74801843a 0xb7c1e883510fdf) (w 0x20c2d847fd8c2e 0x1c602b80710352 0xb7c16b83d508c6 0x15e43fe861904fe))) (q (q (w 0x16742cf854f0a52 0x18ac23b84830986 0x31c1a747fd8c46 0x201610984bc9007) (w 0xb2421f84330ff9 0x113431583a105a2 0x188430b843504ea 0x12e40ea87de8ffb)) (q (w 0x1e341a887eb082e 0x1e323efc6210be6 0xf7c30e480786d2 0x9d416682c90ffa) (w 0x1ff621a86210c2e 0x7dc0fc80270e8d 0x202e20b86d29013 0xb143fe83970c35)))) (q (q (q (w 0x185c21a8275059a 0x1d2c3f642c58c42 0x115416244358742 0x1f7e23987de858b) (w 0x167c2a785791001 0x125c26181410b3a 0x167631085f30906 0x167421987df08f1)) (q (w 0x10ce162843f05be 0x10ca2cec6ef07a9 0x1134227862b0742 0x1bbe193878c8867) (w 0x188421982750646 0x1b7a219c2c50c2e 0x17242a2838d01c6 0xce42be83610afe))) (q (q (w 0xb7c21a845f0fd6 0x113431583a10c52 0x106416282f3087e 0x188c30e84330c52) (w 0x117c3bc833a886b 0x1d2c226c2df04fe 0x10d413a83090c32 0x188421986290832)) (q (w 0xb14179843f0c2e 0x1132219c61d0c46 0x10d6314874b0832 0xf5c231807105ad) (w 0x163c2a685770a56 0xcec29a85390b52 0xfa4405407185be 0x152c110855f097a))))) (q (q (q (q (w 0x98424b851b0282 0xd6c1a9878d0b92 0x9fc038835106ae 0x17cc2f8861505be) (w 0x10ac23386210c3e 0x188c16282f3087e 0xb2416882bb089e 0x188430b830b04ea)) (q (w 0x10cc30d830d0c32 0x186421a861d058a 0x1874219861b061a 0x188c16282f3087e) (w 0x88607e861280e3 0xb34168c2c907bd 0x9d43c386ee86a7 0xb14038835306af))) (q (q (w 0x1cb2219c6210c2e 0x165c28a443580c2 0x1c2226c2610ab6 0xc941ed435386a6) (w 0x188430b82750646 0x1c6162807106a6 0xa9c1f4835d0899 0x9fc16986d30676)) (q (w 0x15fc2d4853b0a4e 0xb6c22f857d0aee 0xc2430d861900e2 0xd4c13a831b0616) (w 0x187c2f886150832 0x10ac23386170c42 0x18a416282f3087e 0xffa038c6230866)))) (q (q (q (w 0x1bfc19e42c58832 0x8340fb431b8aa2 0xd7616f83d086a7 0xf6e22f87650985) (w 0x7ea038c45500e1 0xac01484338422 0xae30b88030516 0x4c3fa82b50879)) (q (w 0xa94118843c856b 0x9dc01286ad0236 0x1f5c15a80c5069e 0x15342d485270056) (w 0x120403886170be6 0x254145834e8057 0xd441e8802b000a 0x120430b82df0fde))) (q (q (w 0x11dc249862b0742 0xad63cc85b08057 0x12e4226c16b04a1 0x70411b8141043a) (w 0x188430882490c26 0x70623888030be6 0x70423d8483098d 0xf442aa85570b4a)) (q (w 0x200c3fb41c18742 0xac14581c10c56 0x1fbc1a8862104ea 0x462015c2df0c2e) (w 0x1d5c1a781c1804a 0xac00186170be6 0x88612482208057 0x1bec3c080c90865)))))) (q (q (q (q (q (w 0x185c2f982210c22 0x9d4015861b0f0a 0x1fba015c6210c2e 0x185c015861d06d2) (w 0x15c05781188057 0x149c29a82d7067e 0xb7c1e8854d0b52 0x1864311835104fe)) (q (w 0xbfc00b80008867 0xcec19f84d7055a 0x14d42a586ad05ae 0xfa42d4855f0a4e) (w 0x9fc1e881ed0a9a 0x5ac21341ed85be 0x172410f84bd04a2 0x185421981ed06b6))) (q (q (w 0x1884215861f0be2 0xe8430c86110c46 0x186c110878483db 0x188430b827503da) (w 0xd443d441ed8c22 0x45421a81188867 0x20400e872c886b 0x120200ec435022e)) (q (w 0x17c36682330872 0x10d400e80210222 0xb8c1ef85b1059e 0x44630b85f305b6) (w 0x1f4c20d80330525 0x1cb42d8838d002a 0xab408b801d01c6 0x150c16b82d300ae)))) (q (q (q (w 0x16a42c7851f0a56 0x2c419f85350a72 0xb1c1f0837b0b92 0x17c430a839f059e) (w 0xaec30b861f0be6 0x106c201401d84fe 0x1e641c681e70fa6 0x38c07885dd074a)) (q (w 0x15c02c805b022e 0x15a4295854305ae 0x16a42ab858f09e2 0xcfc29a853d0a72) (w 0xdec2d885c90162 0x185400e83dd0f8a 0x9fc15d861f0be2 0x44421982490c26))) (q (q (w 0x9d431182490c26 0x7b430e86110c32 0xac310861708ce 0xacc1d98396803b) (w 0x187400e81118c36 0x185c13a846703da 0x18aa00ec02b0c42 0x1f9200ec01d0fee)) (q (w 0x1f4c26b841b0a96 0xab417f80170002 0x1ab416b833b067e 0x16a42b485270a6a) (w 0xf442aa854d0aae 0x109a00bc2df04fe 0x7b625e816582ca 0x172410a80b903f6))))) (q (q (q (q (w 0x185400b835106b6 0x119c310861f0be2 0x186431182bb0856 0x1efc0fd42158742) (w 0x134c10881f90837 0x9d43c285f301f6 0x85430d86210c2e 0xac310861704ea)) (q (w 0x1ffc19d4215803a 0x3e426981f88867 0x10e423d82330966 0x11ea21ac7c10386) (w 0x1bd226bc497037e 0x17cc1f084350422 0xf1416384d70c2e 0x1e240fd44358982))) (q (q (w 0x6e4241815f098e 0x84412887a50f6a 0xf741ef835105d2 0x2ac0874435886a) (w 0x7ec26980bd01de 0x9443d281b902be 0xdec17482cb0422 0xe942ee83dd07be)) (q (w 0x9d42f98435073e 0x187413f801d09ae 0x18643108617042a 0x187408886230056) (w 0x188430b8275042a 0x186c00b861c803b 0xe7c1dd83c306a2 0x18ac24987b70f1a)))) (q (q (q (w 0x187c2f88615003a 0xaec311842b08ce 0x1864310861704ea 0xf4200ec0710056) (w 0x982015c33f0e22 0x152c13d81118a36 0x4c41f1850307fe 0x1224245815908ee)) (q (w 0x1afc25784650906 0x155c2c985690b02 0x1fac1e884490aaa 0xe5a10ac2df0832) (w 0xe7c1d0861b0566 0x18743f78351042a 0x188c30f85f10c2a 0x188430b82750576))) (q (q (w 0x11da21ac01d0c52 0x135e24184d387c6 0x11dc24081db0945 0x31c3c081fa89e3) (w 0x7fc10086110e5e 0x18a430b85f30fce 0x188426084f107c6 0x8e43cc85dc8a07)) (q (w 0x184c39687a70b62 0x165428984f70492 0xf43088201095e 0x2bc0628757018e) (w 0x18542818277069e 0x185c30f85f30be2 0x172431186290832 0x10d43f7835106d6)))))))) (q (q (q (q (q (q (q (w 0x188430b82750576 0xe8410a4435803a 0x187c2f886150e96 0x140e31186290576) (w 0x14563df81fb0c21 0x120c05781e908f6 0x1f9c362833f03fe 0x15fc29d861906a2)) (q (w 0x18a420c83ff0ace 0x187413f87a90c46 0x188c30b82750a06 0x7426084f107c6) (w 0x140e21a86190c42 0xecc30e874b0429 0x186c1598397073e 0x17c430a84350a06))) (q (q (w 0x9d415d86230c3e 0x7431486210c2e 0x163c0c08794886b 0x1adc2b9858d0896) (w 0x156c24185970952 0x18541f183e908ee 0x10ac233861f0be2 0x60616f86230832)) (q (w 0x15341e8839f099d 0x1b142b184830b52 0xb7c311841907fe 0xd3c0e0828a8897) (w 0x18ac30b87f7018e 0xacc3b641c1886a 0x9fc0c0844a8a07 0xaec31180710e96)))) (q (q (q (w 0x60631586190c52 0xbfc00c80cd0165 0xcfc20187ab09de 0x14d42b185990676) (w 0xfa40f285a90aba 0x12a436287f70b12 0x119c30f85f10c2a 0x186431484190856)) (q (w 0x133c13f84830ffe 0x18640c0861d0df2 0x18ac281861b0382 0x9d43118071086a) (w 0x6600e86210c2e 0x1fba00ec73907ad 0x1ab2059c61706ca 0x153415385a90a4e))) (q (q (w 0x18ac1d083d1002e 0xb7c1a8832b0f6e 0x17c430a878d04fe 0x10ac23386210c3e) (w 0x60624a862300e2 0x18620e0c5570a8d 0x1e320c0c61d0302 0x188405981810f0e)) (q (w 0x6424a826f0c2e 0x1e3419583968167 0x4041ce4181886e 0x2cc0c0861a86cb) (w 0x6424a84770c42 0xe8422380168167 0x1d2c13f80cf002f 0x17c430a87ef0c32))))) (q (q (q (q (w 0x10ac23386170c3e 0xcb431180b30c52 0x33e00c84990c56 0x9fc35686c10d7d) (w 0xa943f786190e96 0x185c067861b072e 0x120c31180b30c52 0x33e00c8331065a)) (q (w 0xcb406783dd0c39 0x1faa067c0190662 0x186c1d08215088e 0x10dc1cb82df0832) (w 0x60630f85f10c2a 0x2cc31483630c3a 0x18ac1a884770c46 0x33c00c832b099e))) (q (q (w 0x2bc20d421580e2 0x80429d8611067e 0xdcc2b385c90afe 0x1f9c30e83ff03fe) (w 0x188c13f81810832 0xd4423b83e308f6 0x18ac10a86190656 0x64038832b099e)) (q (w 0x60606780b30c52 0x18543a580170fe1 0x9fc314861f0be2 0x7a428a40178c32) (w 0x1f9c19f81ff015e 0xffc2b3857f0a76 0x184a0f4c6230832 0x1c7c30882158492)))) (q (q (q (w 0x46408b80b70172 0xf8416d82d700ae 0x18740f4835f0b92 0x163c2958467002e) (w 0x9fc20c83ff0aca 0x5e31486230c32 0xefc30e874b0895 0x10ac00b862b099e)) (q (w 0x11dc1f1847b0c52 0x5e311861904fe 0xec430e874b06b9 0x5c30d8397073e) (w 0xffc2b185a90a9a 0x1fbc30c841904fe 0x188c0388617086e 0xf8c05986290032))) (q (q (w 0x5e0c080cf08ee 0x188a00cc0990229 0xcac1f040b3858a 0x10020c0c3df019f) (w 0x15a42c984af03ce 0x7a637c84ce83cf 0x5da1b9c27f05a5 0x5a0bbc22b030a)) (q (w 0xc8c3d1401788aa 0x25c3c5422b802e 0x10d630b842b8626 0x155c0fe81e70c21) (w 0xe3408c85470046 0x185c009861b01c6 0x79e20c81150be6 0x79a225c0e30229)))))) (q (q (q (q (q (w 0xbcc1f083510686 0xc3c163839f0c46 0x8ac13a83b3086a 0xf8c23a86210c2e) (w 0x11c08c4495802e 0x140e1a184ef822a 0xecc21a849507c2 0x8ac13a8017058e)) (q (w 0x79a24ac6210c2e 0x184c11c85dd074a 0x8c0fe86110492 0x185c009861b0232) (w 0x11d41f182f30be6 0x1c423781e90c56 0xd4418786210c2e 0x188c1ee80170686))) (q (q (w 0x5c1158435092a 0x79c28183dc83cf 0x12541158017086a 0x15fc29d843283cf) (w 0x186413f80b30ace 0xbcc24a81e7061a 0x2ce00b83e30c46 0x8840f3c2110c21)) (q (w 0x12e421a83b30736 0x155c2b483ff082e 0x186413f833b0a7a 0x201c1ab83510646) (w 0x10dc05986290f1a 0x185c31083e308de 0x2ce311801705e6 0xf82161c2c30f5d)))) (q (q (q (w 0x5840a94357858e 0x10aa0a9c1f903fa 0x8ae00b86170456 0x8ca215c7030675) (w 0xb0c21e443381c6 0xc2413a80b300e2 0x188430b80170456 0x45411881028587)) (q (w 0xc3c1ab834309de 0x185c1848275078a 0x1ea413a42318c42 0x8ac31086170612) (w 0xda43cf4357802e 0x2cc118847906ae 0x188400b822b0612 0x13bc0bb42318586))) (q (q (w 0x9d43d483430be6 0xd5e31086170612 0x5040a9814703f9 0x1e4c25181850fee) (w 0x18842f983df05d2 0xf741a183dd06d2 0xb0c118835708f2 0x1884115830904ea)) (q (w 0x54e05980170c2e 0x5de02685f302ed 0x7da115c3b307b9 0x18a425981f9004e) (w 0x14d42d485890d7e 0x184411583510676 0x11e4241827f0442 0xe6c026801302ee))))) (q (q (q (q (w 0x9d415983b3087a 0xc3418583110c32 0x185c31085f302a6 0x188c00b82f300e2) (w 0x84425d40178166 0x2ce12f83ec80e3 0x7320a9c12f07d5 0x4a40a84177825a)) (q (w 0x73612e831282a3 0x1282115c3fb093d 0x4b40e5423187f6 0xb0e12e83168397) (w 0x5e20bdc12b02f5 0x97418a41798256 0xc5612e83188627 0xa2a0aac12902a9))) (q (q (w 0xfec24e428b84b2 0x72609681c8862f 0x128a18cc3fb0d9d 0x96c15c435787f6) (w 0xfae12d86c68573 0x10a21f6c3f7084d 0xfe4229442787ee 0x10a609686d487f3)) (q (w 0xa2221ac12f0f39 0xcc43cf425984b2 0x88612682208513 0xac221bc3f30921) (w 0x95418242b184a6 0x4960928142860b 0xfa20a1c12707cd 0x83c36c43e7824e)))) (q (q (q (w 0x114e096879a87d3 0x1c6212dc25b0f5d 0x94c3e4446f849e 0x124612a87d284a7) (w 0x224ac6fd0e09 0x1354000449d89b2 0x127e27e81308003 0x4c2250c4ff0261)) (q (w 0x145c13041318a02 0x98628c82608947 0xafa149c5210525 0x14cc19042bf8a4a) (w 0x13562cf84f88643 0x139a190c58f0641 0x155c14944d98afe 0x139e28984ea8527))) (q (q (w 0x13ea275c51309ed 0x165c2ad44f78a26 0x62cc800089f3 0x128a250c5990941) (w 0x15d409844a38b32 0x9862ba82608263 0x1422088c54b0221 0x144424e44fb8a22)) (q (w 0x4a60948012893b 0x4a097c12f0025 0x4b4009412b8256 0x4ce0998012825b) (w 0x4a27ec6070025 0x176c00944ff8c16 0x140e30680128a03 0x4a284c6090025))))))) (q (q (q (q (q (q (w 0x1c0a040138b5e 0x360068140800f 0x502008c0110281 0x95c0a141418bfa) (w 0x95e12b83e68287 0x95a0a1c3ef0285 0x1994302425787de 0x54e12f815287cf)) (q (w 0xa221f7c3f50869 0x97c097428987f6 0x5063328140825f 0x13fa21ac66709f9) (w 0x178c28044fd8cd6 0x1406336850289ff 0x4a281c6690a11 0x93c3a140138b6e))) (q (q (w 0x10ae21586be8a13 0xdca00bc455002d 0xc8c1ee43738556 0x144e2a085288a23) (w 0x18420f3c24903cd 0x11e228ac249018e 0x5c22d4517813a 0x34003812c8a33)) (q (w 0x11dc28b81cc8a37 0x185c11086d68a2f 0x1ef228fc6110c42 0xc9c2404521864a) (w 0x38c08b432788f2 0xb541c780570a4b 0x1f3c2b7852d0382 0x18941f082db0556)))) (q (q (q (w 0xf8c315861b073e 0xcac1d883bf0a42 0x7bc11684528a4f 0x45c08c82510132) (w 0xb5423180570352 0x15bc2b6852d0af2 0x1142299c4410f9e 0x14cc31584518486)) (q (w 0x18941ef83dd05b6 0x185c31082750a4e 0xcb41ee4535802e 0xaac29a847b0a73) (w 0x9d429387cb0c36 0x5c31286170c42 0x149c29c453587c6 0x188413a853508ee))) (q (q (w 0x149c28880170c2e 0x5c30b862104ea 0x149e330838e8a23 0x14d61d280eb0992) (w 0x11c076814f0251 0x14e608c811503fa 0x3bc08b8043021d 0x151e12080068a7b)) (q (w 0x1442269c2f309a5 0x25c0e6454b8f52 0x1f3c26b84c28aab 0x135e220856d0e26) (w 0xb6416e82810921 0x15c26b852905aa 0xbcc07180e9022e 0x17c430f838b071e))))) (q (q (q (q (w 0x186427182d98556 0x17741cf84410576 0x13ac15a42dd878a 0x1cfc2b882010f4e) (w 0x31c05f87cf0c22 0x4541f18021015e 0x38c07484f1022e 0x18841c5838f05e6)) (q (w 0x9bc2f886150c3e 0x138c31484c10576 0xad61b4836b0b92 0xe7c1e285dd05ba) (w 0x11042a583510a22 0xb7600b86250556 0x14cc3c9835708f5 0xb6c17484f107c6))) (q (q (w 0xe0c39183df039a 0x9bc00b86250c42 0x18921e2c4c10a22 0x186427183a505b2) (w 0x11041d285110576 0xe9415a80170c4a 0xaac220854b06a2 0xad600b86250a22)) (q (w 0x83c05c841b0a71 0xf1430982490c22 0x144413786170706 0x78405542d98a32) (w 0x43e08a810f011a 0x30c1e2c14f03f5 0x1cfc12486110422 0x3c407780ed0c26)))) (q (q (q (w 0x109a1bdc37b021e 0x11d420a81fb02da 0x184429c834f0f7e 0x1cfc1248287018a) (w 0x3c407780ed0c26 0xdec16c836b021e 0xad42ee83df0596 0x189430b82ab05ba)) (q (w 0xe24288826f0a32 0x5e200bc0170a96 0x45c11982370092 0x5e63b284c482db) (w 0x1c39f42b588c6 0x42a16cc00d0022 0x46427780690036 0xba43fb82dd8172))) (q (q (w 0x152a20dc3c307be 0x144420d826f0706 0x106c16887b68837 0x5c31585110786) (w 0xd3c23981fc85a3 0x13bc0348287029e 0x7a43fb80c70232 0x188430b82e90592)) (q (w 0xb441e183df0a32 0x5e28880170c56 0x7140f4c0bd03f1 0xdec3b481b885a3) (w 0x9bc17482c70596 0xaac29a42cb830e 0x83c1e2437b8882 0x3ec3d5873f0172)))))) (q (q (q (q (q (w 0xc34188839b0a3e 0x1cfa1e1c3b3072e 0x70c08081f7029e 0x1ea416582508203) (w 0xf0c3db82110202 0xb241cb839b0622 0xf7c1d9851f0582 0x5c30d83b30a32)) (q (w 0xa1c1a740178a22 0x94403e80e08203 0xd040f5846c80fb 0x18442c487010b0a) (w 0x1f40ff820f0956 0x9fc215835f0b92 0xbf4311841905da 0x1fbc30c407d890a))) (q (q (w 0xc94199832b00fa 0xec430d83bf0c56 0x189c30b862104ea 0xc0c129407d802e) (w 0x1f603e862883d7 0x185c31080cf04e9 0xa1e330838c819f 0xb061c6873b0679)) (q (w 0xe2a03ec07d019d 0x110415584c30cc2 0xb4a067c4550c4a 0x110415584c30dce) (w 0xb2e22a86248593 0x18641a382770592 0x18ac1cf80cf05fa 0x186c192832b05b6)))) (q (q (q (w 0x189c31484850762 0x9d41df862b002e 0xf8403e86170c42 0x185c31082750656) (w 0xcc4195878c80fb 0x1f430b862104ea 0xe2c0e085808593 0x189422082ab08be)) (q (w 0xbf416d839f08aa 0x10241a341c18c56 0xf8420b81c10c32 0xefc19582c9096e) (w 0xec430d8331064a 0x189c30b862104ea 0xb6203ec07d002e 0x7063108219043a))) (q (q (w 0x131a164c1a90fe5 0x184a181c0eb050e 0x79c30943338a2a 0xec603e83dc83cf) (w 0xefe06180bd0e7d 0x137c267843f08bd 0xcec242853b0c56 0xf0e20c827f0856)) (q (w 0x33e24283a5019d 0x16141c8822708d9 0x8e430984050dda 0x121422080cf0bba) (w 0x189415584510c56 0xd441e1862308aa 0x185c3108275065a 0x189c1ef82db05fa))))) (q (q (q (q (w 0xd8c30c807d002e 0x18a430b862104ea 0x137425640cf8762 0xa0413c8252844f) (w 0xf0e03081188723 0x3dc39f80c305da 0x18441cb804f07be 0xec419183990442)) (q (w 0x1f430b862104ea 0xc0a027c0cf0c36 0x111c37b407d874a 0x61c0dc40cf8892) (w 0x110422f430384a2 0x13c1b883b0878b 0x13e30b862104ea 0x10aa115c1e30455))) (q (q (w 0x8d40e543b184fe 0x106e2758798880b 0x1312215c025069d 0x8ac26744518882) (w 0xb6631082d88457 0x2ec1a5446d847e 0x137622084c289af 0x188a271c485098d)) (q (w 0x85c16c451188aa 0xc2423b45198436 0x22c18244998932 0xac2045c33b067e) (w 0x10616b82d30082 0xf4a064c0c90201 0x1372080c4c70db6 0x8439f42b1890a)))) (q (q (q (w 0xc6e18d83d2860b 0xc4a202c4050465 0x7e226ec39b0136 0xe7c14c451f8132) (w 0x14d613f833e8a67 0x43606f810d01c1 0xae41cd45198a32 0x14ee0e181f68a73)) (q (w 0x37c070808d0159 0x152e0798114811b 0xf542abc6db0991 0x12c182455b8756) (w 0xe641cd8117012e 0x5da182c0f30a96 0x7560fe81fb03aa 0x9422a5c0c3029e))) (q (q (w 0xb1c357455d843e 0x8c425d42c78656 0xe5e26e83968abf 0x137624d820b0971) (w 0x8c22b1c4550165 0x87425e456583c6 0x9ac137804e8acf 0x15b62b587ce8ad3)) (q (w 0x12f20f5c2fb03d5 0xb7c1e242fb8422 0x144613f8510878b 0xfb22b7c1c31011) (w 0x48c2e4457182d6 0xb9c09083d48ae7 0x15f63dd84628aeb 0xf4a2bfc1210b61))))))))) (q (q (q (q (q (q (q (q (w 0x90c23645858d76 0xc3c060834a88db 0xc4407f839c8183 0x71e0e3823281ff) (w 0xc4622f87bb07ad 0x5422c6c3230585 0x1eec232415182be 0x164e17383c90b1f)) (q (w 0xcea2cbc2fd0679 0x2f408a459985fa 0xb7c3f484648b3f 0xb6411e85dd0756) (w 0x9440d4816b030e 0x18ac1a884b5082e 0x5ac3fc45a58c3a 0x109e2d2829f084e))) (q (q (w 0x169625c832d0461 0x15f6173857d0791 0x5da2d4c1e30971 0x16be0fb81fb017a) (w 0x4061d581210201 0x11043e885110c49 0x18642e482b50246 0x7ec28a80af0172)) (q (w 0x8e430982490c22 0x16c417381010bba 0x61c16c815f036e 0x12e424182510352) (w 0xd4430e862b0b52 0x8dc0e04427884e 0x109e213851583ce 0xeac30d83050bb9)))) (q (q (q (w 0xf44182c39f0742 0x106423285810dd2 0xd4422a862305be 0x15f22dbc2510352) (w 0x7ec2d880b90ae6 0x9240af81b70c22 0x8e411e861305b2 0x1f6a2b9c1870352)) (q (w 0xeac26485a309be 0x189422085730bba 0xd4412881a90b6e 0x158412b83fe8ae7) (w 0x187212bc4db04f6 0x11921ffc6290ae6 0x834308457385be 0x90430982d90492))) (q (q (w 0x89a2dbc1dd0472 0x33c3ed45db890a 0x107c20e848b0912 0x137c35a84af095a) (w 0x185430f85530aa2 0x117425745e38be2 0x1c4c35a85e30992 0x11761ae854f0aa2)) (q (w 0x7fc2db85dd0756 0x18ac213862907fe 0x33a1ffc3510c3a 0x138a213c48b0912) (w 0x15ca2dbc54f0e26 0x56620f84af02b2 0x81620f8205095d 0xb96172841d08c9))))) (q (q (q (q (w 0x18a41728159084d 0x131c26484830976 0x154426f87130d6a 0x185430f85530a9e) (w 0xd7412881a90be2 0x78c3c782d882b3 0xb9612881870976 0x4640b480790605)) (q (w 0x172405d835d81be 0xb94314874b06c2 0x566128830502b2 0x18aa172c0eb0719) (w 0x5661ff861d02b2 0x7fc28a845d0c51 0xca40564305860a 0x9400d834901b6))) (q (q (w 0x46407880f90e7e 0x184c05d86df0e46 0x85c10786110492 0x1d2c1b083590b92) (w 0x56418285150c52 0x36e1ff861d0c56 0x56601380970251 0x1c1a182c7cd0901)) (q (w 0xd26023832981da 0xb5a1ffc0bb0b95 0xd841ff445d8e6a 0xffe1e786430e1e) (w 0x33a2b9c2ab071d 0xca22f1c41d083e 0x34383432981de 0x5422f9c63b0022)))) (q (q (q (w 0x1f620a8c0230336 0x1c2f945fd8746 0xcb419184768c0b 0x73619181cc8c0f) (w 0x1552304c6b50951 0x1c043aa45558646 0x3e407a87068c17 0xe0413583848c1b)) (q (w 0xe1631d86048703 0x17ca302c21b04a1 0xe122f9c241047a 0x100a330c241047a) (w 0x1afa201c4af0d86 0x135c2e546658d6a 0xf541e8811f06a2 0x118c0c8861089af))) (q (q (w 0x137c22c82d70323 0x15342a9863d0e6a 0xb7c3f583d10832 0x117c25384c28ccf) (w 0x642334c5770b36 0x18f42d1845909be 0x64625384190986 0x1ba4320830d09ad)) (q (w 0xf141ed8581090a 0xb5c15586350322 0x1c3c334873505a6 0xb7c32183cf0cce) (w 0xffc1a641918882 0x9dc1e783510e1e 0x155c1e841918322 0x64616f84410322)))))) (q (q (q (q (q (w 0x17dc08c80250699 0x184412580bb09de 0xd4438783610b96 0x64431f8457079e) (w 0xb2425740bb8c86 0x154426f86b508ca 0x106405d83d10aa6 0x64431f84550c7a)) (q (w 0x1f3a05dc64305be 0x15ac155853f09a6 0x64622087770b36 0x13242248257084d) (w 0x16242c586b10e26 0x115431e8419095e 0x88c0ab81910c7e 0x17d4317824b07d2))) (q (q (w 0x1214320848b0c72 0x18fa12bc1dd0c86 0x95c30884570322 0x64632184850c82) (w 0x95e11b82350709 0xe12164c2e30b65 0x1dda1e2c2170436 0xd321ecc2e707b2)) (q (w 0x25409643db8b1a 0x11dc0ed81c8894f 0x2fc39944c38902 0xa2e14b828a89a7) (w 0x120226bc34f0696 0x76c240453f861a 0x12022abc30d08ee 0x72618685570392)))) (q (q (q (w 0x1e1436683050571 0x5340fd430581fa 0x163607d87668aaf 0x7e22fbc0bf0229) (w 0x4dc0b0866782ee 0x16d2334c1d50e8e 0x1d2434b466b835a 0x1abe26685648d5b)) (q (w 0xd3c1a580250515 0xe6c166843c8517 0x8c0ea42b38566 0xc4c1ce42cd8cd2) (w 0x3cc1de839a8cd3 0x30c05e865e877b 0xc4c192839a8d6f 0x2c06546bb86ca))) (q (q (w 0x30c25346c18006 0x1312361c1fb03ee 0x1dac3a346c58eb2 0x1b1e0fc81f70186) (w 0x14602880530eb9 0x39e073809f020d 0x1192366c27f05ad 0xb7c18846cf85c6)) (q (w 0x1b4e17185ba8623 0x1b56319824d0c31 0x16761d1859d071d 0x1a54006800709f9) (w 0x6c40d780068daf 0x6c40d7851a8db3 0x1b7e0c2817a8db7 0x1b9e00887230ca5))))) (q (q (q (q (w 0xf741c780d70895 0x9cc2f487a1074a 0x112e11c838904e2 0x13fc1d28433071d) (w 0x3428d80070256 0x1c5c11c844b0282 0x1bc2219c21b042e 0x112e329800d000e)) (q (w 0x115c26484410a05 0x3400384ff074a 0x454116847e8ddf 0xdac0e680d70d2a) (w 0x1e841d283dd09c6 0x9c413986970bd2 0x166c37783f507f6 0x87c1c484330dda))) (q (q (w 0x8e438b824d05b2 0xe1412486e70896 0x35e10b821b041e 0x45c05b806507cd) (w 0x73633e80fd022a 0x4ac30080fd0465 0x734006851b000e 0xb64373844b01ae)) (q (w 0xe140a0824d0492 0x35e10d8217041e 0x1b940e6c2490de1 0x45408b80b700ca) (w 0x19c08c421f831a 0x7343834433816e 0x19341248634839b 0x10cc07d81cc8ddf)))) (q (q (q (w 0x3dc39046fb843e 0x83c382c6fb0e07 0x85612682148e23 0x8541f4824b0c21) (w 0x11640aa4717841e 0x144c16a4155834e 0xdec31f4513871e 0xfa42ef864508ae)) (q (w 0x1c5c10782430482 0xb8c289437b846e 0xfa622b86570556 0x16d408a83a501c6) (w 0x92405a85fb0bc2 0x194031837b039a 0x1bbc219815500ae 0x9040c287170e22))) (q (q (w 0x1c4610d820f046e 0x1a4c219800d0a05 0x5cc03281548e33 0x8cc155872882e7) (w 0x5040b9812b025a 0x115c38c84330e3f 0x92416c86e70896 0x1c441c280d7049a)) (q (w 0x35e10d8217041e 0x1ca438f81210b39 0x140c27f82df01c6 0x115c11c80130466) (w 0x4b4301815500c6 0x10cc0b981410256 0xd643ec41738e46 0x83c11b81728dcf))))))) (q (q (q (q (q (q (w 0x5ce06b821b042e 0x95c11b824d05b1 0x85c10781730e23 0x1c5e38b81738436) (w 0x1bba38cc721043d 0x1c5c1e2837b0df6 0x1bba38fc20f02e6 0x1c6438f80f706f6)) (q (w 0x83c0b98717078a 0x18c1f485b486f7 0x3dc0aa86ef00ae 0xf1607183ab000a) (w 0x10cc0e6804702a9 0x6142f08719078a 0x4422543c58482 0x193c2fd83c507d3))) (q (q (w 0x1c5c1bd82490ca6 0x85c10780d702e6 0xb0a06bc24f0436 0xb520b9c393064a) (w 0xb8c155877f0d92 0xaac2938776842f 0xf16011811886f7 0x149e15582e10b39)) (q (w 0x12b22fdc09903f9 0xbf403e45858b0a 0x1b9e17e86e68e2f 0xae61ce87850571) (w 0x18fa38cc18b099d 0x5840d3471f88ae 0xe8c2f7416182ce 0x3d430145ef8742)))) (q (q (q (w 0xa2a390c64f01f2 0x194c00840c98192 0x19c3a0472d81ea 0x177408f85c88e5f) (w 0x173408f85e08e73 0x1d0e1f784788e77 0x7235ec2e30d79 0x116426b401d85c2)) (q (w 0x7613b801c8eab 0x1af2393c0c70e4d 0x188c30e86bd8246 0x1d5e31485c90b62) (w 0x35c1c3826d0a8d 0x92c120844a8a8f 0x142a38367002e 0xd3418683090206))) (q (q (w 0x45403380250192 0x1400181d50232 0x31c393820d0412 0x84439380c7078a) (w 0x19c03281cc8613 0x151e1848119078b 0x112e22582490709 0x5bc0e680c50a8d)) (q (w 0xf1422581af034e 0x151e1848219043a 0x46c393c09b0ea9 0x194a08dc0bf000a) (w 0x1d5600883850492 0x46c22c878b0515 0x7208dc547017e 0x761a5834f06a2))))) (q (q (q (q (w 0xd2c08e83690c6e 0x4541a4809b0bbe 0x55402b80630b66 0xd261248005017e) (w 0xd241e2877b02a9 0x6bc06b85cb0236 0x86410e8249070a 0x68608d81a10612)) (q (w 0xd2c00e83690e41 0x4542f0809b023a 0x16d405f87550482 0x15c0338063078a) (w 0x6bc0b78154803b 0x2fc013844b039a 0x6842e6801d0232 0x86410e80d70236))) (q (q (w 0x92c316401d8612 0xc2400e821503ce 0x46e1278154803b 0x3140e6804d02c2) (w 0x184408c8117017e 0x68612483090496 0x1b9405f87270229 0x92c30881a100ce)) (q (w 0x50a0d0c2490612 0x88a1a4c4db0ac2 0x5cc0b0874303be 0xf143788117009a) (w 0xd1c05f80c50852 0xf8417682950da2 0x7406b83dd0f52 0x18b410a806b0c92)))) (q (q (q (w 0x5ea035c3090342 0x5ce08b8161009a 0xf1405f830f09ad 0x88c115817300ce) (w 0x110432e81dd0df2 0x164426f845f087e 0xd441b38363095e 0x35c3a881ff00d6)) (q (w 0x115c32b86530c92 0x196c22c86550832 0x18b410a82e3003a 0x193a035c1a10612) (w 0x116432a806b0d7a 0x196c06b85cd03fe 0x6843168215003a 0x5840aa401d8612))) (q (q (w 0x314378804d00d7 0x18c08c8117017e 0x85400e85b50366 0x7618481a10c5a) (w 0x6cc035c22f00d5 0x2fc06280f90026 0x55600e8119022e 0x4a0b9c0f50bed)) (q (w 0x5ee033806300ca 0x5ec08c80c702a9 0x1d020aac01d02e6 0x149c34241a1818e) (w 0x87400341df8bd2 0x1cbc08c42158432 0x8bc08b4223818e 0x46a115c01d0346)))))) (q (q (q (q (q (w 0x4640b080c5018e 0xe94337411b8456 0x15c171823b0a26 0x115c28181618556) (w 0x38c078872909fe 0x46c032806702aa 0x13c20aac01d02e6 0x9741338141043a)) (q (w 0x8cc11b84a70396 0x55408a823b03ba 0x19409783e70446 0x5cc115811b00ce) (w 0x1843a0411b803a 0x322030c0c700be 0x3f43a0802507b6 0x9340e040c981f2))) (q (q (w 0x87410c8211070a 0x70620a845a82ab 0x7408d823702a9 0x186c12686348447) (w 0x1cfc12687068457 0x1874126863686c7 0x17941d5868287b7 0x121434e44298bde)) (q (w 0x6860d0836289af 0x5a293c23b0039 0x89a1b3c0db06ce 0x190c32283a50322) (w 0xb0c1b3824d0bbe 0xd44191822b0632 0x7fc1a7834d03fa 0xc8e1d285da8587)))) (q (q (q (w 0x177431586290c4e 0x3c411682c2869b 0x454012802301fa 0x88c08d80c50232) (w 0xb0e293801d02e6 0x151e1ee87a90795 0xf6a2b0c0db0ad2 0x8ac2ef83a50176)) (q (w 0x1fba05dc24d0c8a 0xc942908347081a 0x2ec1ee854704d6 0x1ee411c800f0ac2) (w 0x45406381170096 0x2ee0b981a101f2 0xe9411384830321 0x7fc2ef86430c8a))) (q (q (w 0x64412683668323 0x1ee411580bb06a2 0x77411982390396 0x12c293822301ae) (w 0x45406381170092 0x46c16181a101f2 0xb0205dc01d02e6 0x17742a383a506a2)) (q (w 0x18ac1c480e301e2 0xd6c1ed81a18ad2 0x18ac1d280e30582 0x1e32161c0f10bba) (w 0x12dc2a3840704d6 0xb8c02e870c8a43 0x1ae42cb452784fe 0x190c1af81908ac3))))) (q (q (q (q (w 0x18d411d8237042a 0x1b5430680f101fa 0x18ec06b85cb0176 0x8ec11c8190842b) (w 0x8dc0aa864306be 0x2ec36a80d70b96 0x176c23f86408323 0x5b41cf82890876)) (q (w 0x8ac3b8839d0466 0x25c321835f0322 0x32c253864502aa 0x1b04010823b046e) (w 0x7fc10a8115022e 0x35c2e580bb0daa 0xa4412941558c62 0x1bb406a833f071e))) (q (q (w 0x15642a684eb0e02 0xb041e982ff05ea 0x187c0ff835b0e72 0x35c2e480b10be2) (w 0x3c407180bb0daa 0x1cfc00a82210456 0x3d40aa824d01f2 0x9a43d082988323)) (q (w 0x9342b48221002e 0x8ec0d0421582aa 0x2c410a862705fa 0x2ec36a80d70b92) (w 0x554110822b049a 0x18aa0c8c19107b6 0x17740c883a50476 0x93411080f10456)))) (q (q (q (w 0x10e423f419182aa 0x89c0e3848302da 0x25c1af83a5069a 0x129c31485dd0c56) (w 0x145411c823b0196 0x45408b86c10042 0x185c05d86d503fe 0x35c0aa824d0b92)) (q (w 0x11fc31341a18322 0x1f341cf82890bb6 0x25c0b6835f0ee2 0x32c25386290c56) (w 0x1b0401085150476 0x68430d8115022e 0x93430b85c90322 0x35c05d86d502aa))) (q (q (w 0x124202415583fe 0x1f84034416d86c6 0x840aa816d0016 0x8dc16c8115022e) (w 0xc1407f4191846a 0x843b9800b012e 0x10f204bc115022e 0x12c02482b307f2)) (q (w 0x1f5401b851881ff 0xde31083cd04ea 0xc6c1a884bb0e95 0xdc1d9861d0242) (w 0xe7c19282f308e6 0x8cc1cd83650b62 0x32c024804b00be 0xb640c8809706c6)))))))) (q (q (q (q (q (q (w 0x8e411b82350bba 0x84057877302aa 0xde19c8115022e 0xd8c0b6804b0ef9) (w 0x45408b802102e6 0x96407f81c0812f 0xe6c1b2810d08ea 0x12c360816d0466)) (q (w 0x8dc010800b0092 0x5ac08b815102d2 0x93412b815504a2 0x8ec04b86d5006e) (w 0x9440db8069022a 0x1b5401b824d04ae 0x45c01080970476 0x1c4201bc155022a))) (q (q (w 0x1a40db8097846a 0x3fe08b815504a2 0x54608a8021022d 0x120c0b6c4b90c85) (w 0x1c4c23284c70832 0x6462a9854f09be 0x190c23883690a41 0x119421f8419087a)) (q (w 0x68622a863d08c6 0x14424e848f0a39 0xb5c02a828304f6 0x1cc07384c70a5a) (w 0x15e427384f70e26 0x18dc0d085830b02 0x1b842e5811d07aa 0x18e42fa862f0daa)))) (q (q (q (w 0x18f417185df074a 0x8ac10b863f08aa 0x1c3a0d0c11700ae 0x43419a83dd097e) (w 0x32c1a8808d01c2 0x6440d083390a4e 0x8cc0e584550c7a 0xe9410b82e30c7e)) (q (w 0x2c30885df0b66 0x4e411c80af007a 0x15c0b5816902ae 0x6dc08b804b0092) (w 0x8d411d871d012e 0x8ac0aa82510352 0x2360a880ff006e 0x5c1b383790195))) (q (q (w 0x15a42a382330396 0x124046824d01b6 0x3fc0058037022e 0x8d411d823902a2) (w 0x11541454037822a 0x17d417984910daa 0x12615382ad0c72 0x109c046c7b50c85)) (q (w 0x166c23184c70906 0xe342a286ed09be 0x18e42fa862f0092 0x9440d482170c7e) (w 0x15c2d982e30a26 0x115431e40498232 0x107404640e184f6 0x15dc26384650906))))) (q (q (q (q (w 0xb5c29487350e26 0xb8c31f804901c2 0x177c2d983a5042e 0x46402b82510352) (w 0xb5c14784648093 0x139427487350b02 0x236171803300ea 0x124431383670da9)) (q (w 0xab42f8861f03d6 0xc7c12940e1854e 0x166c0738107098e 0xe342a486ed09ee) (w 0x172408e808d01c2 0x2b42a3851301b2 0x16c41d2856905c6 0x187c2f885dd01b6))) (q (q (w 0x46402b8049049a 0x1c740d480150456 0x94c289404984a2 0xb0c1d282ff05ea) (w 0x187c2f885dd0b92 0x3f411580f101c6 0x3e407a8363002a 0x4742d940e1806e)) (q (w 0xd5427b825301ce 0x12441c682c10a92 0xe9428982ad054e 0x17d431c85df0b96) (w 0x1c7400a80e1049a 0x31436a80b7015e 0x5a40db822b0092 0x8d404b815704a2)))) (q (q (q (w 0x38c07880fd0476 0x3e407a836302aa 0x1742d940e1806e 0x13dc08440e7849a) (w 0x94c2238055057e 0x47417f82f50922 0x172416183a500b2 0x187c2f885dd0b62)) (q (w 0x1c7400a80e101ce 0x31436a80b7015e 0x5a40db822b0092 0x8d404b815704a2) (w 0x38c07880fd0476 0x3e407a836302aa 0x9342d94015806e 0xb8c00a40e18b62))) (q (q (w 0x55412881b701c2 0x4740464015812e 0x93402e85df0b96 0x5c17e8626811b) (w 0x23406d85c90586 0x2bc0d48015051a 0x12406286d5016e 0x8d40ab81690456)) (q (w 0x38c07880fd0476 0xdc07c80f506c6 0x55412881b701c2 0xcbc06c4015812e) (w 0xd605b803501be 0x1b6201bc22f034d 0x9c01b8049846a 0x10cc08c85d7011b)))))) (q (q (q (q (q (w 0x25e00a8067022e 0x502070c0f9022d 0xdec28140e78362 0x8d438d83a508ae) (w 0x1ca4071818d0476 0x540708251022e 0x3d405a811281e3 0x38407884fe81ff)) (q (w 0x8ca07fc0d701fe 0x8d40a08155825a 0x1940d781b1032e 0x8ec371419184a2) (w 0x6a422b8503042e 0x5ec0c8872904a2 0x19402b80d7031a 0x2443b141a1802a))) (q (q (w 0x2d412881970466 0x3fc03181a101ea 0x8ca07fc01501ae 0x4520cbc0f50346) (w 0x171c07a8197094e 0x3fc2e7801500ca 0x3d408b4197812e 0x3fc07085c68343)) (q (w 0x65c0d08197012e 0x46c0c840978472 0x5403381150196 0x38608b8097019a) (w 0x1260338049034d 0x46207fc199006d 0x140c3498067011a 0x38407c801508ae)))) (q (q (q (w 0x77c3d083de811b 0x16f433e82ed023a 0x9b413882730bd2 0xdc07f81b30092) (w 0x540338119004e 0x3f40718239012e 0x32a01bc08d01c2 0x67c08c80f10176)) (q (w 0x13fc04b80cd002a 0x38407c8239006e 0x38c0b0817a8093 0x25e07c80fd0c02) (w 0x12404b806b01e1 0x3e4046803709fe 0xde00a823901c2 0x1dbc15c40498342))) (q (q (w 0x9ac1e5400b8016 0x10a43a6406b84d2 0x25e0358298811b 0x5600a81a30091) (w 0x5411980950229 0x94200ac03701ea 0x178c2c74037843a 0x4042be86cb0912)) (q (w 0x15f2024c11d05ce 0x9d2070c3610246 0x592078c2e905d6 0x3fe25c84bb053e) (w 0x8c4196826b03d9 0x9a4178411b81fe 0x1064230416185de 0xcec38582d28323))))) (q (q (q (q (w 0x66610881f6832f 0x17320d0c0d701b9 0x172a0d1c65b06be 0x19820e0c64306be) (w 0x9d414d84bd043a 0x71e318863b0782 0x1bc08b80e30211 0x1dfc13f82d700ae)) (q (w 0x1cd426f863f0c7a 0x168c22b845909ee 0x191426385a70b36 0x88c2418633099a) (w 0x16cc25e84b7023a 0xe7c16d82eb0536 0xf841ee81c70bbe 0x11643c6406f8f52))) (q (q (w 0x72e03182ec838f 0x1bc13a8331038d 0x18c431d87a907ba 0x5ac0c3838480df) (w 0x12ec25e825103c6 0x18dc1ad8633003a 0x92c308835100de 0x45a0e3c249044a)) (q (w 0xd1c05f8393078a 0xbb414a86d100d6 0x6cc3308385047e 0xf7412881b1030e) (w 0x18dc00e87a907c2 0x190c0e083610c66 0xd4430885cb038e 0x76124824b044a)))) (q (q (q (w 0x4640fd819b04a1 0x69a035c0c70612 0xbb20e0c25103e2 0x71e02681c10366) (w 0x72c08c81170d6e 0x9420efc22500d6 0x140410881eb8a12 0x71c2e383e706be)) (q (w 0x46408b80bd0186 0x71e1a887a907c2 0x7b62e3835f0a01 0x1ea41f081cb038d) (w 0xf8400e81df06a2 0x7020e3c3510f52 0x9b4284416f82de 0xb20e5c2510383))) (q (q (w 0xb603380c30296 0x3b407b8243012d 0x77e136859f0022 0x3408c81af02dd) (w 0x7b432f416f80ca 0x82401681df02de 0xa7403582fb0396 0x71c136829b052a)) (w 0x74112835107c2 0x5b 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(3,1026919682631073927),(5,128657558552723),(6,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(10,1532086),(11,1094498417932353582),(12,12013715603),(14,100065759404091),(21,29319845722928921377816598),(22,8301823055473266073659),(26,55617229291333586676498567),(27,16711549097),(32,100957481266341228285886534),(36,1393961288191071239502697397607375611996872721),(39,1013422079767593006),(40,16616688715103144019930474951534026758),(48,968374534997680271),(53,118209983733935),(55,75263934278721422238335001),(56,136905573990583),(62,4612208486017445355549),(66,62871522110316104501043340),(69,846853145309220565352855535686),(70,1135030266030686301),(75,1135030815786868892),(89,16242229475),(93,1761465),(96,1094493471136735379),(100,599227965676834866890716364943),(103,2535571101611267883558907536539682),(107,1515673),(109,138553498910766),(112,4464598507927002882065),(115,878300895263449260),(120,8412728724089973784721),(127,9187577553475574628519),(128,4612208489316382646289),(133,123707340300424),(134,995414277253963912),(135,8117522241875204046988),(136,14942313105852063088706),(141,623997044361362754161677336743),(146,10847144912192706764806),(148,873790146729820294),(149,873792345753075846),(150,873796743799586950),(151,124804368777350),(152,14794739135668052885538),(153,873793445264703622),(160,107214464712872),(161,194621209362531),(168,1261703),(169,15705358563),(170,58639802099289691192901766),(172,950366185211486346),(176,15034097808),(178,1049465172316979367),(182,9003056044251095695414),(183,8412539555311156265099),(185,14429937811),(187,1089973376486105234),(188,202868284883052),(189,96217066496016),(192,15101239504),(200,1657391190574424112),(203,3247018815225808371782),(204,136901480038566),(208,118757524684948),(209,9150422813659485626426),(224,110513200963759),(228,73450582456316567458594962),(230,837769596048064646),(234,8929061901822569136274),(243,1121498574213201966),(244,101167352135827),(245,125356675096751),(258,1693419986250702873),(267,4612167953618516975630),(271,6863008546769738080402),(275,4612231017760148881464),(300,119311374540934),(301,1026944424864284875),(304,14794739153262386675778),(323,1715922041670615066),(324,16645005533),(329,129661131472797063147208712),(332,15101296841),(337,7969930299079226622057),(344,14020088512500852416604),(346,563013732344135728),(348,1053962723422060682),(352,27808651554922487624187926),(354,1612355193965133894),(355,1026942225639678146),(356,100065222467638),(357,127005270818862),(358,599232499111764944048062873743),(360,133603012305043),(364,810743601982406702),(366,1013410533150498960),(370,12765561280206010277917),(381,136904768684215),(385,101166748074128),(392,486445940870938656),(393,1089988771796639890),(394,1089990970954113170),(395,1135043461982863540),(396,1135043461982617785),(400,127243722573444371188432916),(401,37783396492986990253768733),(403,133605831123122),(404,819741454247182390),(409,968376186144219182),(420,282281160255261575416230772770),(425,100617260703910),(427,1135043461982617780),(430,7969822199492419723414),(441,12322906983029065572432),(445,563008783468159002),(448,1117015867454570648),(450,819754099772031030),(456,247615514129584100224161562642),(459,8929215044004330766538),(472,4464634540025241591890),(477,9335079443522806939842),(478,139102919409821),(479,824254399454986286),(481,10067517575),(482,837769597994287247),(483,1135030266232520860),(484,1585320401054203921),(492,37782879903088682849271825),(499,125903880405126),(500,8412553066109837049914),(501,1026940026280878283),(502,128108541313192),(503,15235301551),(511,9150404798711757217846),(513,36573843430029008950460454),(525,4828247463051697865716831886419456869456289802),(531,2535600817311067929355453626384418),(533,968389378673074311),(537,11745304711),(538,1035908187906162790),(539,13724936101522781667380),(549,6863008549519725232274),(550,15637872809),(552,208915598835819),(553,102266796662930),(558,227054520418318),(566,139099899232302),(567,1040456870530523311),(584,2028466291749516060052333485178886),(586,5132063721131487774830535204421812),(588,1139544311555875029),(591,14315123789751604543522),(592,14499591230488700059682),(593,14499591248083033849922),(609,8966135548799832473746),(616,14351864145614343323654),(617,14698602643),(618,3416349),(619,8929278042715825545322),(620,3481873),(621,15089887040847405711394),(622,1139547610493149365),(623,3481969),(624,3547451),(625,1711436585998639196),(627,3547409),(629,3547417),(631,1228939),(632,76171477315282266889027794),(635,3547421),(636,3187043),(637,3350823),(638,1089951383434608754),(639,702641815480746012),(640,1116972981198831736),(641,1053922586415644778),(642,11745312907),(644,125356607938735),(645,3547439),(647,14020088509751603503133),(648,1058441575782735918),(649,3394610781114079592462),(651,9003105606939157643476),(653,68915929865480813025755282),(654,15052993570294320398402),(655,828762947153215635),(657,3187019),(658,1163291),(659,3800425643783286341649),(664,3187027),(665,15101141085),(666,1540287703315832854),(668,8634067138824306376842),(669,1094477526137757862),(670,120956816359563),(671,1094498968963571890),(672,3416411),(675,9298172442927037055132),(677,8929264565456209068167),(682,981904030141407383),(683,1040432681274695830),(685,4612172460518826835997),(686,16711549081),(687,76171514204260216671240372),(688,284755528881373903497283764246),(689,16242270435),(690,138554908754132),(691,136904768684201),(692,123709353738286),(693,3383659),(694,1860055372762202186),(695,73450729886136926427529384),(696,128108541313201),(697,1558304301117038618),(698,1585320401322614801),(702,3984933617466851196945),(703,6420115509326666539037),(706,36574286124867380446691360),(710,1008926723457204320),(713,3837359664877174784017),(715,12618090910408166268950),(716,12618090910408166268998),(718,29319808793404826892607514),(719,12282183827),(722,76171514204269013099806900),(724,136904768422069),(727,8929061902373466046630),(731,1589839396059635804),(739,684627416971264024),(749,4612231017210393067576),(761,819747501695352886),(765,824250001677009043),(766,29319808829438021958082586),(767,963869287847886934),(768,981864992377716826),(769,1008886590141939808),(770,11812544665),(771,133605831155925),(772,1896081971361939544),(773,1544801199621603384),(775,1135006073687965820),(815,963850593868234838),(816,100066833702966),(818,1896081971361931352),(819,73146875104243433853862034),(820,73148092724476231900414098),(821,837748699420827695),(823,1134987379708313724),(825,14315123807345938333762),(852,1094495120471548102),(853,1008901983707070513),(854,15369437304),(855,134706416558292),(856,3383655),(857,1117019166458323040),(858,3449209),(859,963870935705796694),(861,599229175598864247485581377675),(862,4464575989929402900497),(863,1693419988130259032),(864,963870386017198219),(865,873799495061913738),(866,207266331394156),(867,623991299897477058095354331292),(868,3023183),(869,1585320401054146577),(870,1504258906229702670),(871,202317119225873),(872,118211527385238),(873,123154966773841),(875,8929034874177625145458),(876,1026919682966675591),(877,68915929865480813361356946),(878,14429659278),(879,128655344099466),(883,299616249703458678613349761050),(884,3514721),(885,136904298651801),(886,3383643),(887,119859251167322),(888,837749804301860922),(889,1135009372759793820),(890,1135009373028253852),(891,2028448957264014187371642338213922),(893,8080511673882777952402),(894,16980418780),(895,3449175),(896,3383639),(897,14698094739),(898,986390585190768793),(900,100615582810248),(902,3247018814125625229326),(905,3416445),(906,963867632808181806),(907,37783212025546253091168285),(908,139104597278893),(909,1135006074023149614),(911,100067303047222),(912,1008891537675518010),(913,12550611091),(914,1139547611231617208),(916,102814740168794),(917,14430003350),(918,6641602578040726118458),(920,1139547611231699122),(921,14698070163),(922,3383631),(923,2892111),(924,6420169582762187407393),(925,6862891440531216744481),(926,12765664863547799822362),(927,783706608773414958),(928,7932924192900087103622),(930,16309330130),(931,1035923583082487942),(932,16711983288),(935,4464580488582838812720),(937,1135009373095297180),(938,6863008549519725232275),(939,614087780985101512457100656686),(941,2028448957264014187361744988487686),(942,2028404384168011861222355525255174),(943,56524071171448703609356424),(944,977373487780929670),(946,3121521),(953,14698438810),(954,8006823787225169404044),(955,208915598762076),(957,11208343687),(959,1657393389530382384),(961,8412710712439907877058),(962,120410617782426),(963,9187505493132019597506),(966,9187577553475574890696),(967,1121515066820534441),(968,1482928),(971,62871522002217068255076486),(972,3122240455364105195389349438561857214248787978),(978,1507501),(979,10335953035),(980,15101264077),(981,1117016417008984216),(982,1204366),(984,8966176068551893532811),(985,1049439880126775440),(993,828762948898046099),(995,693282995252667918627511648273),(997,8634067138824709439682),(999,1630371791766306890),(1000,29319698144468883111936022),(1004,29319845736440270149648410),(1006,14698127502),(1009,1035925232752582790),(1017,1441849),(1021,15101296721),(1026,1121523865061089449),(1028,8486331036855090659496)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1865073,get4 s1865073 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1865073 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x440e3c1290d85 0x61c36c8141001a 0x1d2425d825103c6 0xd6435641cb8422) (w 0xd7c2ea41df8d0a 0xd6c34641ed86b2 0x19da0f6c1ed0bb2 0xd842e8421580d6)) (q (w 0x85403582218ce2 0xd4401681cb03da 0x942016c01d044a 0x88e0d88215841a) (w 0x167a016c01d005a 0x5da115c0bd0bf6 0x2760ed8473013a 0x19da117c4df0d9d))) (q (q (w 0x7da0f6c1ed0442 0x2740fc422183b6 0x1d0432f409d8696 0x186406386d08463) (w 0xa6c17d862906be 0x15a43d483e104ea 0x8ce310861706a2 0x79c03880c70139)) (q (w 0xd841ad86290c32 0xb42e482330c3a 0x92c1128351003a 0x7840b482d8803b) (w 0x68406f8251030e 0x35c1a886110172 0x17fc0ef86da805b 0x7e40ec80910282)))) (q (q (q (w 0xd4405c806b0342 0x35c12881af0362 0x68425d83fe8123 0x18dc1c281e103c6) (w 0x6bc0d883510122 0x89401680d704a2 0xb600e82490496 0x6c40d9829d0071)) (q (w 0xf841ee8251021a 0xf82048c0d70866 0x1ea40858275053a 0x185c31086110ad2) (w 0x92c1a8802d0122 0x7b200ec01d0492 0x6e2016c351097a 0x97c1f7409d81e2))) (q (q (w 0x56612e8158821b 0x1aba0d0c3430aa9 0xfdc0b241df8662 0x8ce06386b682cb) (w 0xf0a129c0110a35 0x1d5422540b7816e 0x9a63a284f084af 0x3fa136c0050a95)) (q (w 0x4dc01a40ff8e92 0x2e07b800a806b 0x1e5a138c4570f95 0xfc4067427b8006) (w 0xa0e1f88426819f 0xd2129c14104a5 0x14d431e4035800a 0x194c1f4428b88b2))))) (q (q (q (q (w 0xc9c1ab84788523 0xa6e010842a852b 0xcfc37780af0e65 0xb5c29586ff0b32) (w 0x138c1d680ce854f 0xab611f85df0c8a 0xace13f84590c79 0x15c00e82a7854e)) (q (w 0x9241258611078a 0x1bc2e542bf844a 0xafc31983690122 0xafe124824b0c22) (w 0x8fc32283a509c5 0x6c419480110bbe 0x94431a8115035e 0x18ec05d84d3017e))) (q (q (w 0x2fc1538632817f 0x166c00e82bf0c86 0x89403383c500ae 0x2fe124824b0c22) (w 0x35c12881b10be5 0x48c09085cb0bbe 0x16cc033801d07ae 0x924125861100c6)) (q (w 0x12040578018854f 0x65c37f82f3067e 0x18d416b82ab0a56 0x18f431f800b04fe) (w 0x7422c8457021a 0x18cc124824b0c22 0x19040cf82510176 0xf141538637017e)))) (q (q (q (w 0x924125861100ae 0x191200cc2250a9a 0x1afc321849308a2 0x18f431f84790906) (w 0x116422b810d08a6 0x9241258611003a 0x45c049859b0b12 0x2fe00c82250232)) (q (w 0x17d4317823d0559 0x92420e841f039e 0xab636f81a6832f 0x32c360802708ae) (w 0x24c12880d70176 0x1912049c119022e 0x1dfc10c84b90936 0x115c0cb863f0c86))) (q (q (w 0x118c05f86410b36 0x105c0d781b104ae 0x6404981a908ca 0x924112824b0c22) (w 0x108409840198aee 0xc7405384ed04c2 0x3ac2fe81070112 0x18e42fa862f003a)) (q (w 0x6bc0d88257039e 0x8940d985b30242 0x226124824b0c22 0x119404487050ddd) (w 0x15642a984f709be 0xeac224844707ae 0x191408081210ab6 0x334330823f0bbe)))))) (q (q (q (q (q (w 0x6cc2d981a9003a 0x18440d781b104ae 0x22611282490496 0x177c322804902d9) (w 0x93c33081e3047e 0x73c31c85f50c5e 0x172c0d781b104ae 0x6cc2d9801d0352)) (q (w 0x924112824b0c22 0x154c26f8465082e 0x16cc04485cb0d96 0x184400e81a90366) (w 0x184404982490496 0x12612482250496 0x94405d82b30c65 0x1cd402b861105ae))) (q (q (w 0x18dc024824b0032 0x60c3ae40a78492 0xbc01fc15d007e 0x73c091807500e6) (w 0x95c2e5846308ca 0x6a40d781b10112 0x154c27384df014e 0xb5404385b30ab2)) (q (w 0x15c1e28063054e 0x184411286370092 0x18e42fa862f0496 0x12600c87350492) (w 0xfe03a803f00e5 0x924125819f0c21 0xaec17640878f5a 0x29414c83df0ce6)))) (q (q (q (w 0x4240828033073e 0x47427384f700ee 0x112411f86448113 0x144044858308c6) (w 0x18e42fa862f093e 0x73c0d985b30352 0x38c0d781b104ae 0x184404383c5022e)) (q (w 0x89402482490496 0x29e10c85a88113 0x119410284170c86 0x6a400e85830b2a) (w 0x18440d781b104ae 0x2fe11282490496 0x9e4319836900dd 0x1b3c33985810526))) (q (q (w 0x1540ad8643014a 0x1dc06a87c701a2 0xc405f84e709d6 0x18bc00e84d10112) (w 0x2bc0d486390bea 0x12404383c50232 0x16cc08e805900b6 0x92c30882250366)) (q (w 0x13ac06840598492 0x16cc00e8031017e 0x92412586110366 0x34403681048063) (w 0x1be08e84eb09ee 0x14342638283040d 0x112406784a1075a 0x17d4317823f0c8a))))) (q (q (q (q (w 0x6c412b81cf0c72 0x9241258611035e 0x13540824089844a 0x1b404480d309e6) (w 0x1bc2d3811d0066 0x92c30881b30b66 0x1472019c01d0492 0xe941d68041051e)) (q (w 0x8fc08386450efe 0x14c24f84db0a46 0x136426a807700aa 0xcc06884f509e6) (w 0x1bc2c1846308ca 0x47402c809f0062 0x18e42fa862f003a 0x16cc0d480190e6a))) (q (q (w 0x6c412b81cf0366 0x38c08c80af035e 0x184404383c5022e 0xc611282490496) (w 0xca4062828b0c65 0x9241258611003a 0xce08c80af022e 0x464057801d0515)) (q (w 0x643808087078a 0x924112824b0c22 0x18d4155871e8083 0x18cc06281cd01f6) (w 0xb5408b81190082 0xf1401985df0062 0x1c042e580870e6a 0x89412586110032)))) (q (q (q (w 0xe441c740318492 0x38c17a82ff074a 0xcfc37d821f0c6a 0x191405780b5067a) (w 0x8fc31985df01b2 0xde401c823d03c2 0x35c048843306d6 0x6bc0d882570062)) (q (w 0x92c308801d0366 0x1c0412486390bea 0x89402480190dda 0x15c15982d68063) (w 0x18cc04980190e6a 0x89401882510176 0x66124824b0c22 0xc602d828105ad))) (q (q (w 0xb22019c0510211 0x184400c80930366 0x10612482250496 0x6402080630591) (w 0x66124824b0c22 0x7e2020c0bd0f85 0x12bc314404983ae 0xb62028c1ff0422)) (q (w 0x904029c20d0412 0x10b4114405984a2 0x5dc002874680c7 0x1de108825080db) (w 0x167a043c02103f5 0x53407f408981da 0x24e04d84808123 0x4a203bc0770031))))))) (q (q (q (q (q (q (w 0x4aa04fc00d0282 0x1340d340b5817a 0xcfa026c065022e 0x2fe13f84190c16) (w 0x30c1198501086a 0x31600c801d015e 0x99c121831908ed 0xf9c096825304ba)) (q (w 0x7f40ea811900ce 0x7fc106804d018a 0x89412887910456 0x43422c80770032) (w 0x3161cf87fa809b 0x1a9a020c0410021 0x167a065c69b0832 0x462066c0bd0a3e))) (q (q (w 0x13412881f1034a 0x9fc045404d8032 0x122422386730a62 0xe7c27182270992) (w 0xa3404b82990712 0x2ec30c87ab009e 0x64128805901ae 0x1c0426086150c3e)) (q (w 0x12bc2c587130b12 0x1dc02686290832 0x13406d801d0496 0x36a02cc4c10496) (w 0x22e026824b0982 0x14740a182a9085d 0x81424f84db09f2 0x166c2d0856b0d6a)))) (q (q (q (w 0x115431284410eee 0x89c2ed848b0912 0x13c1468299073e 0x2ec2e4817d0f56) (w 0x22c12880d700a6 0x6400e80590c46 0x18a430a861f0be2 0x1661258077009a)) (q (w 0x18ac128824300a5 0x92c026801900b2 0x1dfc165404d8fe6 0x16602681a90496) (w 0x17240e980a50ded 0x7ec09080b9020e 0x17740db815f0b62 0x187c2f8824508da))) (q (q (w 0xfa03bc1ff0c2a 0x3942d880310406 0x18642e4873905aa 0x2e402b85dd036e) (w 0x45c122846d0666 0x1340d48019022a 0x185430f85f1044a 0x1d201fc0e30496)) (q (w 0x1da045c02f00b6 0x642218445007e 0x18ac2ac84f709ce 0x107c20e80590496) (w 0x6a42a984df08c6 0xf442a68735009a 0xfe12582cb003a 0x11540e880630c49))))) (q (q (q (q (w 0x8a202cc24b086e 0x121c23584db02fe 0x1474088858700b2 0xb941c7831d057a) (w 0x92c30a861f0be2 0x172401e879880b3 0x7ec38480af077e 0x5a40af80ad0b62)) (q (w 0xee422180cd036e 0x133c312823f08da 0x185430f85f108aa 0x162031c5dd087e) (w 0x93c031405981d6 0x642ee80590c36 0x1bb42ac84e109d6 0xa0c31584830a9a))) (q (q (w 0x118c2a886b5095a 0x741e8855309be 0x18542f8804d0352 0xa0c31582450496) (w 0x107c20e803f095a 0x1ad412586150be2 0x154c26f84630aa2 0x1340d4801d07a2)) (q (w 0x16bc0a4846c807f 0x12e406d84dd0926 0x89401f862903ce 0xf3c20b80190496) (w 0x1660db846c807f 0xb9c2d8806381b6 0xf3c0314077879e 0x11c426780da80c7)))) (q (q (q (w 0x1f4421f8277082a 0x18642e481230afa 0x7dc05783330172 0x4dc0af85af03f6) (w 0x6a400e80530372 0x1341128077079e 0x61c12585b10032 0x1dc01f839f00c6)) (q (w 0xfe20b824b009a 0xca052c1870099 0x1bc02d84f70146 0xbfc1c785130a92) (w 0x3ac16082e30556 0x18641cf83b50c36 0xccc08e82990c4a 0x172400b8455015e))) (q (q (w 0x16c408585af03f6 0x6dc0b4815f0bba 0x11b411f824502ae 0x187c2f8804d003a) (w 0x92c11280190c2a 0x16e20784788067 0x6dc16c81d703ee 0xa2402982e30b62)) (q (w 0xf7c1f0801706ee 0x114040406f85b6 0x16c4150805f0f4e 0xccc05c82e30706) (w 0x159439f84b909de 0xb6c1f0806f04da 0x1ddc2d184df08c6 0x1340d486250882)))))) (q (q (q (q (q (w 0x18ac11280cd0ad2 0x92c00c80530066 0x57c2d7406f88aa 0x99404e81370103) (w 0xf7c14c8017009e 0x294029806f073e 0x13401f861d0ad2 0x641258621044a)) (q (w 0x11413d403f882e 0x28e03787a7053e 0x1340c38033048d 0x1dc2324033844a) (w 0xfc125804d0352 0x6400e8050814b 0x18c2bf40518496 0x2942c086e907ae))) (q (q (w 0x92c026801d00ee 0x177401980638c3a 0x18c2ee40338496 0x28c0dc40638496) (w 0x2741f083df073e 0x7e41df80b9001e 0x4ec031856903ae 0x18840268033026e)) (q (w 0x16c2007c0190496 0x1440da8591045e 0x6a4007803380a6 0x92c01f8019009a) (w 0x3c12280da801f 0x14f41df40638496 0x1bc0fd80ab073e 0x5a40b5815f0216)))) (q (q (q (w 0x8f4066818705b2 0x15a40078019009a 0x64019824b00c6 0x92c01f804d0352) (w 0x11b40eb86c6801f 0xce09b8209047a 0x14442bb86b10589 0x54c31484190d9e)) (q (w 0x133428b84b907c6 0x6a42b480170532 0x6dc2d8816b0c46 0x16bc0fd83330c32) (w 0x134007803302be 0xfe112824b0032 0xaf4142827d0921 0x1f642be859d0056))) (q (q (w 0x6a400e82e70746 0x188c30f85f1009a 0xae075824b001e 0x187400b803f012d) (w 0x18642e4811d0056 0x2bc19980b9007a 0x16c42d781fb0d86 0x186c30b81b702be)) (q (w 0x64026800f0066 0xae12585dd044a 0xcc015818705b1 0x92c00c804d001e) (w 0x9fc386402b844a 0x186408b805705c6 0x1b0c057833301de 0x6dc0af85b103f6))))) (q (q (q (q (w 0x74015818705b2 0x3c01986170c46 0x8941258019009a 0xfe11785908057) (w 0x6d420c85b100a2 0x14610880530c52 0x1340d480190056 0xae125800f0c46)) (q (w 0x7fc06b82110ead 0x18e007824b0032 0x1d1c00280c30ccd 0x12e424985af02be) (w 0x105c20c862909ba 0xf242a984df08ca 0x18c12285dd0242 0x36c02c85b105ce))) (q (q (w 0x6a400c801d0c3a 0x3c3118225009a 0xda41cb40598496 0xf741f58017092a) (w 0xed411f83df0532 0x1a200bc6170c42 0x42c08780870086 0x57c1db80f30fba)) (q (w 0xb6412381b702d2 0x14400b8033030e 0x6401580590ad2 0x188c112804d0352) (w 0x4a2007c24b001e 0x4a00bc6c30296 0xae08c87ad0186 0xac0bd819b0455)))) (q (q (q (w 0x3c026801905c6 0xae007804d0366 0x7041f685a90705 0xce19581b10412) (w 0xcc0b782e30b79 0xf7c03580b908b2 0x64112811907c2 0x6c40d9806505b6)) (q (w 0x1b4c026800f0056 0xb7c007804d0366 0x12e40ed81f88057 0x125c04881f68067) (w 0x18242bd4043837e 0x1340d4801d08ca 0x4421a40518056 0x6c40d786d9001a))) (q (q (w 0x6a400e874e80b3 0x162015c02b009a 0x1402031c6910412 0x1a5c003800d0022) (w 0x6bc104821100d7 0x3c026801902ce 0x1de05e851e80df 0x194051c0fb022d)) (q (w 0x242804065801e 0x29634b8041002e 0x19405287490a11 0x6c40d7806f0032) (w 0x1caa032c04d001e 0x2ae004865f0466 0xce2ab83ed0065 0xe7c1d183df0c05)))))))) (q (q (q (q (q (q (q (w 0xbf401980af0582 0x13f427f80eb0156 0x18041768043047a 0x2413182650282) (w 0x2943a48041002e 0x6cc0378019003a 0x13400781b1035e 0x11bc1f6403380ca)) (q (w 0x6bc3a4800d0b52 0x1bc02681b10066 0x16a2021c019001e 0x3402181cb053e) (w 0x6bc03780190e92 0xcc026800f0362 0xbf423d86a28087 0x1a9c1d282c105e6))) (q (q (w 0x78c0eb823f01d6 0x2bc00e823d0bda 0x31c33b80650d02 0x10c34b800d0032) (w 0x3c0d88033035e 0x75c006401d809a 0x1340d881af0d2e 0x740fc800f0066)) (q (w 0x32021c06f0032 0x10c3a4809103b6 0xcc00e81fb03f2 0x6403781af0362) (w 0x7ea00ec00f009a 0x11640314033833a 0x640ff802b0832 0x10e026800f003a)))) (q (q (q (w 0x5c0cd80770225 0x640a0804303f6 0x13400781b1035e 0x5c1048032802f) (w 0x3c026801909de 0x3c0ce804c802f 0x19d424286788067 0xf9c07d85168087)) (q (w 0x75c284817704e6 0x7dc0cf810d022e 0x144015848303fe 0x74007804d044a) (w 0x5c06380c3017a 0x142200bc0330032 0x3c00c84590d22 0x7400b8419009a))) (q (q (w 0x5e1b08584801f 0x6614a814902a5 0x761b083ab0b09 0x14ea015c0c508c9) (w 0x1a62019c56f02be 0x13634b8695090a 0x140433784850dad 0x134003800d0022)) (q (w 0x34008812e809b 0x94a028c3f5000e 0xe9434040638376 0xc3423b40658bda) (w 0x1ddc3b2877e80df 0x2962b1843c80ef 0x70c29d802703f1 0x1cac14b8782804f))))) (q (q (q (q (w 0x165a055c34b069e 0x8c04340ad86be 0xe9414384e28047 0xb8c03b408785fa) (w 0x2b638080ac819f 0x7e40fd814900c5 0x3462d282fa80c7 0x34e05e80c30b8d)) (q (w 0x175c00680110b8d 0x140a06ac5d7000e 0x1a4c008800d000e 0x44003812a81cb) (w 0x834028829481db 0x3c30940f38422 0x41624984b88203 0x41e007824d0c59))) (q (q (w 0x3400880070c05 0x13fc09080128213 0x48408f85aa8027 0x4263428108821f) (w 0x3400880070869 0x4436b41118d22 0x1e1405583988227 0x10942b340ab861a)) (q (w 0xfec1fb84b68243 0x97413382688257 0x122c1a4412d84be 0x3bc3d3412f890a) (w 0x50e22083108263 0x52e24b82190975 0x1d820abc00f0c95 0x78406e80d9003e)))) (q (q (q (w 0x12cc1ee401f83ba 0x56e0df880881b3 0x57607f81db0235 0x1c94082829f0ae1) (w 0x75c0ee81f682db 0x5ee0a285ae82df 0x75c09b801f03e9 0xeac2db8574803f)) (q (w 0x50400680ec82ff 0x44e34a811281db 0x1c006812903ed 0x170c1d085b88307) (w 0xea41d3851c832f 0x67e0a485ae8337 0x7ea0c1c2530305 0x4427f416382c6))) (q (q (w 0x60a0d2c00d000e 0x58c06f41838082 0x70624b84b882c7 0x12e20e5c2f70eb5) (w 0x8fc02841cd88e2 0x2e40fd41cf8486 0x5040c141d182be 0x4dc09d81b88307)) (q (w 0x41e08381008373 0x1c30041d3802a 0x16ba0f0c011001a 0x79e0a48425020a) (w 0x16b20f0c67d03c1 0x43e08785c50246 0x7c606a811f0349 0x57c0b5853b01a1)))))) (q (q (q (q (q (w 0x1a7a0fec20d026e 0x16e2101c5c107b2 0x7f401b420580ba 0x35408f85e8840f) (w 0x81416a41f183e2 0x16dc33f4205871e 0x131a10fc6810d06 0x10e33c86770086)) (q (w 0x1cc2114c6ad04a5 0x1c6411f81cf04a6 0x73c303422f8926 0x414392829f06fe) (w 0x92e20784808493 0x101c0e6425f8332 0xbec20486a8839b 0x996209834e84c3))) (q (q (w 0x12c40f983450829 0x97c0e6806f04c2 0x92c0fb406f861a 0x82412980f2839b) (w 0x7de196847c83e7 0xf5c1e982e7032d 0x90411e809e832f 0x4dc00c8352813f)) (q (w 0x3ce10480f28033 0x8c2125c00f0cb5 0x67a0eac1d5029e 0xa7c2af419f826e) (w 0x6ec06883ed04d6 0x682118c2111012 0x9240fd847700de 0x1c94212840b080e)))) (q (q (q (w 0xe1a037c493020a 0xd3c14b840d0932 0xa5c1c341a18696 0x5da124c34b069e) (w 0x4a40cc425f847e 0x94c00381298022 0x8f4120800d0282 0xa41a2825884c3)) (q (w 0x12e423884150053 0x48421281fb0332 0x1d2413041218292 0x9640b5855c84b3) (w 0x16ba130c23d01a2 0x94213bc7490236 0xa06181827d8102 0x1e940db815b048d))) (q (q (w 0x1b42d7415b84a2 0x3c2da406d9012 0xa1622084d68507 0xa2e107816d0ab9) (w 0x145c12e83bb045d 0x101c1ba836f08ee 0x124c14584250846 0x41610781050e4a)) (q (w 0x692117c1ad0b25 0x340ac425d836e 0x1ab411b8235039a 0x14ec0a481c303f2) (w 0x8d4207829482b3 0x1420e6c1c30a76 0x6411a8295046e 0xac2028c1c308aa))))) (q (q (q (q (w 0x13f427f85030756 0x17a40d2428b8cde 0x8d411b825c834b 0x38212ec5e904a2) (w 0x195c32d80e18882 0x3c2e6865d0b6a 0x94418181a90242 0x192a090c18d08aa)) (q (w 0x3c2da86550a4e 0xb40578121051f 0xf3c0af81fb018e 0x634181825102d6) (w 0x17341ad864a805b 0x196c0d680e08243 0x3862e685b50cae 0xb40c6823d0501))) (q (q (w 0xa4e2d480d08503 0xa4c007817f0cb5 0x154c26f8465082e 0xeac17381ad0aea) (w 0x19742da85e10cb2 0x8bc2e14297801e 0xb414082968543 0x3bc01181c6805b)) (q (w 0xa82140c1150232 0x1cac14040cb8196 0x71a14bc089018e 0xa0616882810186) (w 0x94411e81b70281 0xa0612081310502 0x5bc0f1805b0d8d 0x9440da8247037e)))) (q (q (q (w 0xa860168281031a 0x1b0a051c05f0145 0xf0a153c1c7029e 0x3c37842a98186) (w 0x22415481310563 0x102c25c42b3805a 0x75c0b781e30d8e 0xaf612881b5048e)) (q (w 0x192c2f080870c99 0x3c32e86590cb6 0x17c051811701c6 0x91c02480c70562) (w 0x3341548251036a 0xb415082b3057a 0x31c08c402d831a 0x57c2ae404980c2))) (q (q (w 0x58c01c406184b2 0x184379403981be 0x99c01c837d0aba 0x71c0df874104c6) (w 0xb440fc81fb0046 0x2e408a8119008e 0x99c1be80dc8073 0xa5c0bb81d904c6)) (q (w 0x11c0fc8023038e 0x22405c81150232 0x7c379406184c2 0x2e401c806104a2) (w 0x11c06682b08073 0xe405b81150232 0xb61e7802d0172 0x38435e84550ca9))))))) (q (q (q (q (q (q (w 0x173432e85b50cb6 0x84410781ff001e 0x10440fb4039805a 0x1a2030c34f0492) (w 0x1d1c11540b7808e 0x4cc0f940dd800a 0xf9c1068211025a 0xaa4044813101c3)) (q (w 0x5de07b859e82c7 0x76615480a301c2 0x196c2f0811f0b09 0x11ec241800f0b9a) (w 0x3840e2859f0136 0x76404682a903fe 0xf3c0f6803902c6 0x3860168211041e))) (q (q (w 0x1fc041829d0075 0x11407981b50077 0x17c08c811703de 0xb4106820f01c2) (w 0x8aa03fc0390552 0x71418780c100c2 0xf3c03f80c70092 0xe40168211041e)) (q (w 0x1fe007829080c3 0x45c022803b036a 0x18406e82b100be 0x8240c680390552) (w 0xe6016820d041e 0x196c2f084850039 0x3c2e6865d0cb2 0x45405b8118808b)))) (q (q (q (w 0x90403f4061818e 0x37416681188107 0x1cec02240c1818e 0x8340418045801e) (w 0x83c10880390412 0x1802016c02d03fe 0x2bc27e82330ac2 0x13400b4039817a)) (q (w 0x34a00bc0d500d6 0x1a4402c40bd8172 0x7608f801c80b3 0x7a069c127025d) (w 0x84c0f3401f83ba 0x34610880d081c3 0x57208dc7490235 0xfcc06941278e92))) (q (q (w 0x38609b80e081a7 0x1aea097c2e105a9 0x32408c415d8096 0x143a064c173022a) (w 0x183c02681a50882 0x30c05a416381ca 0x131c14284c8816b 0x9bc29c41738406)) (q (w 0x57415c8313064a 0x71611681f8836b 0x32c2a7871302e5 0xf3c04681ed07a6) (w 0x1a840bf869c83bb 0x15cc2df869f0bd6 0x65c2a6821f0dda 0x7b407180fd011a))))) (q (q (q (q (w 0x165c35241e7879e 0x1c0438981730086 0x65c2a6854f043e 0x45405780b903da) (w 0x19b20f9c3cf011a 0xa9c00481f78516 0x65c2a7871303ba 0x32a0eec3cf03da)) (q (w 0x8c0fb40cb82e6 0x153c38980cb054e 0x4641e7808d032e 0x14041ac865e8197) (w 0x32c1a880df0036 0x3d40ee80b90232 0x32e01681f301f2 0x3f408b859f0369))) (q (q (w 0x4c00d875e81bf 0x1c8c08a811901f2 0x37c065810f0172 0x942065c02d0472) (w 0x32c0b9c2930f66 0x7b401c40cb831a 0x45c08a805f0172 0x13f20cbc2a9079e)) (q (w 0x1ca4280865f0dce 0x6d607180f901ea 0x13fa0cbc2a9032e 0x167c02f80bd023e) (w 0x7761548117022a 0x13f414582fd050d 0x3d439485010cbe 0x65c0ee80e301f2)))) (q (q (q (w 0xf3c11c80df011a 0x3415340df8552 0x7f4118814103ef 0x1d240668251046a) (w 0x634065823701be 0x132435240cb805a 0x10c10f843f0ac2 0x5d40258713014a)) (q (w 0x7b41e980390a9e 0x45401080af0172 0xe61e7808d022e 0x2340da80c30389) (w 0xb40658039079e 0xd601a83028087 0x840ae80b502a9 0x1dcc08b81150b3e))) (q (q (w 0xd400940b581fa 0x2e4391811501f2 0x5cc0214013821e 0x2d411c818d0026) (w 0x1afc21a4013805a 0x2f42a180630d6a 0x121417e811f071a 0x13f427f83e706b2)) (q (w 0x1ca4280865f0cde 0x77407180f901ea 0xaa41e7808d032e 0x9440fe8230806b) (w 0x4c11b803508aa 0x6340658239016a 0x1ec400c4013805a 0x1440e3856f01f2)))))) (q (q (q (q (q (w 0xb4401381c3025a 0x56401982508033 0x6340098019094a 0x79c0f94013805a) (w 0x83c1088239021e 0x9e01680b50026 0x3d427f811f0b8d 0x2340cb81dd01f2)) (q (w 0x8e415480b5079e 0x83c108802d004e 0xa8c13a40278026 0x29421f844f08be) (w 0x5c152813d02e2 0x58400d8025040a 0x137c19b811905be 0x2406187350dda))) (q (q (w 0x15342a983150152 0xf4c07180f5036a 0x43c04683c70072 0xe0410681ff0472) (w 0xc5c1e7820f03da 0x2d400982110412 0x7c2004c02d004e 0xf3c0468197046e)) (q (w 0x83c1088209041a 0x2401680b50026 0x3ca004c02d0472 0x6e0e18017846e) (w 0x2601680130012 0x2406380c90059 0x70c00b81f88027 0xb400480c70026)))) (q (q (q (w 0x16d2009c23b0013 0x6e404040178afa 0x6b420c8592804b 0x3c32a865b0b6a) (w 0x9c0cf807e804f 0x8fc1288013036e 0x4c03f80090486 0xb60048243047e)) (q (w 0xd440f680b906b9 0x23c12f403584a2 0x1c2405c811503ea 0x6dc0af8169021e) (w 0xb403f8251048a 0xf3c11f8243006a 0xb60c680130012 0x173201cc24300fd))) (q (q (w 0x43a021c5b50246 0x82401c4051848a 0x240168063841a 0x1040fb402d8026) (w 0x16bc0af806d0282 0x1d24128823f0486 0x634009802d0422 0x63422d40138012)) (q (w 0x16d402e812e805b 0x16d40d680168083 0x2411d8026802f 0xbe424683208103) (w 0x4250819b0142 0x141c27d85e10946 0x6543268125077a 0x17415282ab055e))))) (q (q (q (q (w 0x107c2218445085a 0xc411781ad083a 0x196c32b80170082 0x191c2fc86510b6a) (w 0x142c2a8800f0c96 0xf5c2a687350ab2 0x79404083fd05be 0xd2000c0090476)) (q (w 0x85200bc1ed041e 0x7440874031836e 0xd612282510606 0xd601a820f00a1) (w 0x241e780170002 0xc403f4001831a 0x8ec00080418486 0x9a000c009047e))) (q (q (w 0x5c22a823b006a 0x6341e780090002 0x2411f823b0082 0x414037816c8003) (w 0x4108874904a2 0x600483cf0026 0x304166820d0199 0x42009c0c70232)) (q (w 0xc4107824904e6 0x2dc066809b0486 0x8ec009826d03aa 0x464023823f0672) (w 0x1d02013c0c7022a 0x46402380cd0046 0x40a01ac0c7022a 0x1d0414d830d048a)))) (q (q (q (w 0x31c08a8119008e 0xc3c0d080dc8083 0x31c013823b0082 0x84401a820f041a) (w 0xf3c0048001006a 0xfc2544001831a 0xad2004c68d0d66 0x12140c686ab0da6)) (q (w 0x2422a86890882 0x12140c686ab0b76 0x1b32004c68d0d1e 0x1c5c2e940278d92) (w 0x11e1da8516807f 0x1002013c0270d9d 0x1461f284310326 0x142037c00f0c9d))) (q (q (w 0x6442bb86b10ad6 0xbf41d840518882 0x5c34586710cf6 0x1214037868d016a) (w 0x5e346868b0d1e 0xa9a004c0010011 0x7b40044081819a 0x45407c80808013)) (q (w 0x198c00480b9041e 0x63400b86870d16 0x67c18140098002 0x4004806e802f) (w 0x167c02f86028013 0x180a046c2a9022e 0x1f42f380890262 0x1c842c6867b05fa))))))))) (q (q (q (q (q (q (q (w 0x121400482a9011a 0x1a34338868b0d1e 0x106402840098002 0x7841af832280a3) (w 0x8dc06a81a500d6 0xf840c0838280fb 0x25c046c2ed0113 0xb743d580b50472)) (q (w 0x232047c009031a 0x2b4326408d8f56 0x138c007859b0b9a 0x286007865c8137) (w 0x94181409b8136 0x960c6808f04a2 0x19aa052c0970119 0xb7405240a9801e))) (q (q (w 0x63404780090106 0x2960128209041a 0x3c32a80510cad 0x14612580a90142) (w 0x192a010c0210265 0x8408a40a98346 0xe5415b80dd022e 0x1d4c0c2818b087a)) (q (w 0x2341318299076e 0x2416e80a500a2 0x834059808f031a 0x3c32c4021804a) (w 0x860478021004b 0x1a4135804b0cd1 0x12e16e8117011a 0x9b402580fb0561)))) (q (q (q (w 0x25a025c177031a 0xb74025808d0106 0x63400b8209041a 0x68c01f85c4802f) (w 0xe9439e403f86be 0x16242f0864d0dda 0x12e24284ad001e 0x92c0258485007d)) (q (w 0x23c00b8020807f 0x38c04340178012 0x17fc044807b022e 0x44c307806b03c2) (w 0x8e411a809704ba 0x17fa010c23704a2 0x8dc11c860f00fa 0x840ff82090226))) (q (q (w 0x5c11b80b50062 0x1e412840218012 0x2e4107810b0232 0x1d1c0b7806c8097) (w 0x8401882a9031a 0x14600480170096 0x91c0a081310101 0x19341d285e080d3)) (q (w 0x1e604d800f00db 0x1e403280770d3d 0x940ab84550142 0x7e404480af05b6) (w 0x1a411e81d7012e 0x12c010803100a2 0x9440c381a9002e 0x5dc15840518012))))) (q (q (q (q (w 0xaa402880658146 0x2400b804b0042 0x38c01f80a080a3 0xec02f82b10b3e) (w 0xaa403f82410312 0x7fc1048157049e 0x12c010803100a2 0x19201dc009002e)) (q (w 0xec012403f8552 0x5c0258021007e 0x83403f40098012 0x8dc11a806a802f) (w 0x1c00681288043 0x8d40fe81410452 0x61c1088749094a 0x4dc0b580d0801b))) (q (q (w 0x1c008809e804b 0x5ba003c2470b5e 0x20240f184b90816 0x61c006800703ae) (w 0x84412880250e92 0x9f2003c009031a 0x1fc003823f0476 0x1c11f823b0486)) (q (w 0xe611d80388013 0x1c11f8009041a 0x260e68032800f 0xce32e80cf0cad) (w 0x23414c839f001e 0x1bc01882830352 0x634003824f0012 0xc403782dd0002)))) (q (q (q (w 0x1c12780090002 0xb6c044403b831a 0x1974036809700ee 0x5bc02d8808807f) (w 0x61c14881bf03c6 0x634003824f0012 0x9a01dc03b001e 0x195420c805d05c6)) (q (w 0x3c325865b0b6a 0xec22a8031004f 0x634003824f0012 0xa040ad404b8352) (w 0xec22a804b0606 0x1c0c6824f0012 0x23429980328013 0x193c01f81d90b6a))) (q (q (w 0x90410786570002 0x6c3c8820d0522 0xce003800904a2 0x764389806d0eed) (w 0x19740ff84af0b16 0x34c155856c8077 0x1b43bb82270b36 0x19740ff81d90c9a)) (q (w 0x19ac0d5803b0832 0x68c0be82410066 0x192c32d82910cae 0x6c107820d0f22) (w 0x3c003800904a2 0x9a430383e08067 0x119417983e305b6 0x1ac426f833b058a)))))) (q (q (q (q (q (w 0x12bc2c485910e02 0x68c32a841904fe 0xee325864f0cb6 0xfe1f087750109) (w 0x7fc000800f0075 0x24128801b041e 0xee003803308aa 0xb6c2c4818f08b9)) (q (w 0x9fc01f84af0806 0x195433581890832 0x193c32d82910346 0x401d800f0c96) (w 0x83c10681ff0f22 0x115400482510036 0x1242004c0070066 0x1cc1c5802f00aa))) (q (q (w 0xf4273854100ea 0xb54040852f0a52 0xe7c1da864d0556 0x23408e828d0532) (w 0x1924328864b0b9a 0x16d402e86570bf2 0x16d42f082e305ba 0x6a41228031031a)) (q (w 0x411d806f005a 0x3c004820d04a2 0xb6004823f0072 0xc412881a9004d) (w 0xb422a823b041a 0x11c37e40278012 0x10f2017c3fb04e6 0x11e4265828904b6)))) (q (q (q (w 0xbc0768253064e 0x9c12181cf0212 0x8fc0038001005a 0x1b1435f40078012) (w 0x35400e81a48013 0x178200ec04d0c1e 0x196432785b502fe 0x442013c00f0cba)) (q (w 0x13142d086b50d7e 0x183c06a844106be 0x8dc07285ff009a 0x1214004402d846a) (w 0x196432a84410346 0x2632b864b0cba 0x40411a823705b1 0x3c022864e805f))) (q (q (w 0x115c01680208067 0x7403540398362 0x8dc0ff820d0212 0x7601c879104a2) (w 0x1642d083590cc9 0x4240b1806b009a 0x6c411a84570e2a 0x741078251046e)) (q (w 0x116411c822501b6 0x92a00ec00701b6 0x7a013c1b3004e 0xca00fc2470172) (w 0x9c12881ff041e 0xce11e807e804f 0xee0d781b1004e 0x1e441288241002d))))) (q (q (q (q (w 0x36c00e80270076 0x2d404b4017800e 0x1eac003801d809e 0x72013c039002e) (w 0x1c3d5802708b2 0xc416e401d802e 0x9e00b8007005e 0x39422081790321)) (q (w 0x6c40d4805908ae 0x13422c8187046a 0x1c6c01381b10042 0x1c00e8187046a) (w 0x115c016401d8472 0x834029806b08b2 0x1e441288237041e 0x138a00ec007003a))) (q (q (w 0x164438984df0056 0x121420c86bf0b16 0x197432c86550346 0x6a400b800f0c96) (w 0x1c00e810108b2 0x7a00bc01d0496 0x6c401981af0366 0x1c00e8101035e)) (q (w 0x115c0044017802e 0x74080824b001e 0x5c128820f000e 0x1c00e810108b2) (w 0x5e00d80188013 0x5c08682350529 0x50c32b40178386 0x194c0f5401988ae)))) (q (q (q (w 0x1ddc062845e8037 0x162c2c8871309be 0x7620c8441095e 0x196c00e81ff0035) (w 0x115c32b80a90cba 0xa4200dc00f0caa 0xc42f087910482 0x64021811f0366)) (q (w 0x195420c801b0c9e 0x173432e865b0202 0x2400b800f0152 0x5c0808459000e) (w 0x142200cc0070012 0x1fc1078251027e 0x83c12881b1035e 0x1c00b81010032))) (q (q (w 0x5e01a80098012 0x2600b80bb0011 0x67a00bc13702f5 0x9b40304019841a) (w 0x5e10680168037 0x1a00ec23b0011 0x4e00e81010026 0x1a00fc0dd0081)) (q (w 0x8600e8101006a 0x4c010820d003d 0x740048101000e 0x9440d8807e8027) (w 0x74010c23f003f 0x18c00980090486 0x942009c01d0012 0x3c396401d8362))))))) (q (q (q (q (q (q (w 0x6c08a80490486 0x404003823f018e 0x8ec00980190012 0x99411540198012) (w 0x640638041061e 0x4c11d8101000e 0x1e00984590012 0x72a004c0990125)) (q (w 0x4ac3c640138602 0x8743c780368033 0x7610d801c8037 0x5b200cc3310031) (w 0x6fc114402782ce 0x82c11084ba8057 0x3c00a8658805b 0xce07883de805f))) (q (q (w 0x70201ac01502ad 0x1cdc1e840398432 0x34128403b86e6 0xa7c1f6400d8422) (w 0x6ec11b8252807b 0x10411d82068083 0x942020c1ef0e92 0x1ab40c140438366)) (q (w 0x16ba022c4a50422 0x32013c15f004e 0xa7c0b2400d8476 0x6fc0a580390332) (w 0x66402081fa8073 0x95400940418422 0x105401488048027 0x10940a4821303f6)))) (q (q (q (w 0x1c10880268053 0x3840034027826e 0x1160228006808f 0x8fc0228047004d) (w 0x90c003821104a2 0x1e1c167827a804f 0x19240198081013a 0x1bac25286ad001e)) (q (w 0xdc4053829f001a 0x61c02281e300e2 0xc0c003821104a2 0x5bc0f180ff0122) (w 0x8441288187008a 0xa41474047800e 0x7ec25c80af08e2 0x4041a883690332))) (q (q (w 0x6c0af802502d6 0x94402380310446 0x6e0038211001a 0x9c012c00d000d) (w 0x1ba00dc01b004f 0x4ec09a811b0ade 0x6c01380db0002 0x49a014c0070422)) (q (w 0x84425288090056 0x180a015c027000e 0x4dc0a3811b05a2 0x1c10880290056) (w 0x6c01380db0002 0x198c00382110d86 0x9c00d80db0002 0x1c10886c28053))))) (q (q (q (q (w 0x6c06d80010cc6 0x1e94008402b804e 0x84425286ad037a 0x53c30181e9000e) (w 0x4014802b0292 0x6c003821101b6 0xa622b8011804e 0x76c016803d0971)) (q (w 0x9c1088277002e 0x1040cc801108b2 0x1b641564017800e 0x129435680230052) (w 0x5c01c80410422 0x8e003801108b2 0x71c12881af01cd 0x25400b80390046))) (q (q (w 0x1c108819903f6 0x1bd200bc01108b2 0xe40228241046e 0x51401380070422) (w 0x8e0088459002e 0x9c01181e30235 0x1c22c821101fe 0x1ba008c011002e)) (q (w 0x1414000c0db0002 0x44013801b01de 0xc0ce87e2802f 0x5bc00b82468007) (w 0x3412881870006 0x4401380070422 0x9c00d80008007 0xc22c80070082)))) (q (q (q (w 0x1c0a68000800f 0x94013801b0006 0xe19580188003 0xdea003c0010029) (w 0xe9400385b501d6 0x141403386f0801b 0x40e94011822e 0x12da00cc457002f)) (q (w 0x6e1ee85470662 0x1ddc074841b0b4d 0xfc011c00d06f6 0x191c32885f9058e) (w 0x2c40ff80190cae 0x35c2e680bb006a 0x62403685e10c5a 0x6c3c382bb06a2))) (q (q (w 0x86412b8241035e 0xe2400b8001043a 0x3c32486530982 0x940198022804b) (w 0xd441b887870576 0x191c32885f90036 0x6432b86490ca6 0x2ec01a80b103fe)) (q (w 0x178431680d70b9a 0xe24007824100da 0x87410c82570982 0x1164001401b8002) (w 0x6c25a83dd0a8e 0x13041c48241012e 0x410e821904ae 0x116432a4003802e)))))) (q (q (q (q (q (w 0x48416f803b0037 0xd4001864f0742 0x400b80bb01ae 0xe00780190cae) (w 0x130409d82410de9 0x6a406740238006 0x195c0218251001a 0x7c11e85e10032)) (q (w 0x3c00b80030046 0x8c00f823d00da 0xc00b800f0712 0x1b4292838e8007) (w 0x15c2bb86ed047a 0x16d417182170efe 0x6c40d781b30522 0x5c1c482510352))) (q (q (w 0x3c00c86570556 0x6605f801a801b 0xd405485cd0162 0x340ff80bb01ae) (w 0x3c31680030cb6 0xba001c0170002 0x6e29f800d8002 0x197200fc4790019)) (q (w 0xe00786ef0006 0x32011c30b0019 0x119c2b240258392 0xa623381de804f) (w 0x32015c4c30019 0x24006402d8156 0x8ec007862c8013 0x3c11d8654801b)))) (q (q (q (w 0x4126800c805f 0x40400e8256801b 0x411f8243001a 0x2404a802c801b) (w 0x42004c0250036 0x3ec378401b8e06 0x78c37a401d81ee 0x4fc0038256804b)) (q (w 0x24000813d0272 0xb60d882568013 0x5c010c2430041 0x9c2018c0070176) (w 0x9e013826f060e 0xdb425c844d07d9 0xce22c80bb0976 0x436e87030789))) (q (q (w 0x6cc36785b48073 0x137c128800f0352 0x106410084ab0b22 0x4316865b090a) (w 0xee00786550b9a 0xec0198029004d 0x197405d864908b2 0x1c01c800f0062)) (q (w 0x840014017802e 0x5c00081070176 0xb200bc001002a 0x9e0008107035e) (w 0x401b824304ad 0xba014c23b004e 0x80405880bf08b2 0x95c30285cd0152))))) (q (q (q (q (w 0x9c014865b0486 0x8ec3168107006a 0xa6000800f002e 0xa2016c459020d) (w 0xabc0094029847e 0xcfc23482790f9e 0x22c1ee8351067a 0x139c380856b0c9e)) (q (w 0x15dc1cf83af0756 0x1dfc03b82b50b06 0x197432885f90882 0x5c01a80b10052) (w 0x3c17180010c5a 0x115c32b4013823a 0x16d411e85e10026 0x9440d481b3004e))) (q (q (w 0x400785cd020e 0x196c05480188027 0xd42e680b1020e 0x7fc000862d002e) (w 0x69a00bc00f0026 0x441e2801d0ef6 0x9c12b81850016 0x41c00b8219043a)) (q (w 0xa40008003001e 0x408384570026 0x6c219801c8027 0x3c08380030026) (w 0x400a80290002 0x4003802c8027 0xc6406c864e802b 0x7c24180250a1e)))) (q (q (q (w 0xd0429b871308a6 0x110417980230726 0x195413f865d0cae 0x19c3ee85e1000a) (w 0x17340588151020e 0x2401a800f0c5a 0x1c001801502a6 0x54c01580010026)) (q (w 0x40028013002a 0x1c0838433000e 0x2c00840058002 0x40038107001e) (w 0x40018005003a 0x41c22b800f000e 0x2fa001c0070002 0x2c40ff865b0152))) (q (w 0x18b401080bb006a 0xbc007800d0b9a 0x4003810708b2 0x87412b40058006) (w 0x90c01080050432 0x400381070006 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h39 h55 h56 h59 h61 h79 h80 h94 h95 h96 h111 h123 h125 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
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
  have u103 := (R u39 Z1958 39)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1865073 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1404,(R (R Z2616 u55 55) u59 59),Z3998⟩,⟨(R Z401 u80 80),(R u39 Z1764 39),(R (R Z2964 u123 123) u125 125),Z4131⟩,⟨Z664,Z2080,Z3493,Z664⟩,⟨(R u18 Z1089 18),Z2272,Z3831,(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z125 65),Z1440,(R u56 Z2666 56),Z4027⟩,⟨Z466,(R u98 Z1840 98),Z3016,Z4161⟩,⟨Z792,Z2140,Z3658,Z792⟩,⟨(R u119 Z1168 119),Z2332,Z3876,(R u119 Z1168 119)⟩⟩,⟨⟨(R u1 Z207 1),(R u96 (R u94 Z1540 94) 96),(R u56 Z2755 56),Z4047⟩,⟨Z554,(R u98 Z1932 98),Z3177,Z554⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2196 u47 47) u59 59),Z3735,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1268,Z2368,Z3916,Z1268⟩⟩,⟨⟨(R u79 Z331 79),(R u34 (R Z1729 u2 2) 34),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z4084⟩,⟨(R Z617 u80 80),(R u39 Z2020 39),Z3339,(R Z617 u80 80)⟩,⟨(R u82 Z998 82),Z2242,Z3774,(R u82 Z998 82)⟩,⟨(R u94 (R u82 Z1331 82) 94),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3945,(R u94 (R u82 Z1331 82) 94)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u96 Z1421 96),(R u119 Z2626 119),Z4008⟩,⟨(R u1 Z415 1),(R Z1794 u103 103),Z2977,Z4136⟩,⟨(R Z695 u30 30),Z2093,Z3506,(R Z695 u30 30)⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2276,Z3858,(R u94 (R u82 Z1119 82) 94)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1472 u30 30) u61 61),(R Z2699 u120 120),Z4032⟩,⟨(R Z506 u66 66),(R u39 Z1855 39),(R (R Z3092 u59 59) u64 64),(R Z506 u66 66)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z2152 98),Z3682,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1182,Z2344,Z3881,Z1182⟩⟩,⟨⟨(R u65 Z232 65),(R u63 (R u31 Z1566 31) 63),(R u56 Z2768 56),Z4052⟩,⟨Z558,(R u98 Z1943 98),(R (R (R Z3201 u30 30) u61 61) u64 64),Z558⟩,⟨Z952,(R Z2218 u111 111),Z3741,Z952⟩,⟨Z1282,Z2379,Z3922,Z1282⟩⟩,⟨⟨(R Z349 u103 103),(R u98 Z1735 98),Z2920,Z4094⟩,⟨Z627,Z2052,Z3397,Z627⟩,⟨(R u82 Z1008 82),Z2255,Z3791,(R u82 Z1008 82)⟩,⟨(R u31 Z1347 31),Z2513,Z3954,(R u31 Z1347 31)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u96 Z1427 96),Z2636,Z4017⟩,⟨(R u65 Z440 65),(R u34 Z1803 34),Z2990,Z4142⟩,⟨(R u79 Z761 79),Z2109,Z3613,(R u79 Z761 79)⟩,⟨(R u31 Z1137 31),(R (R Z2302 u47 47) u61 61),Z3862,(R u31 Z1137 31)⟩⟩,⟨⟨Z158,Z1490,(R (R Z2722 u55 55) u61 61),Z4037⟩,⟨Z522,Z1877,Z3111,Z522⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z2160 98),Z3697,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u96 Z1213 96),Z2356,Z3900,(R u96 Z1213 96)⟩⟩,⟨⟨Z249,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R Z2802 u120 120),Z4057⟩,⟨Z587,(R u98 Z1950 98),Z3317,Z587⟩,⟨Z964,Z2223,Z3760,Z964⟩,⟨(R u18 Z1297 18),(R (R Z2456 u47 47) u64 64),Z3929,(R u18 Z1297 18)⟩⟩,⟨⟨Z361,(R u98 Z1740 98),Z2947,Z4115⟩,⟨(R u79 Z647 79),(R (R Z2062 u103 103) u120 120),Z3432,(R u79 Z647 79)⟩,⟨Z1058,Z2261,Z3809,Z1058⟩,⟨Z1375,(R u34 (R u18 Z2560 18) 34),Z3981,Z1375⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u96 Z1433 96),(R u56 Z2652 56),Z4023⟩,⟨(R u65 Z449 65),(R u98 Z1836 98),Z2997,Z4152⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z2116,Z3637,(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨(R u119 Z1159 119),(R (R Z2325 u111 111) u125 125),Z3868,(R u119 Z1159 119)⟩⟩,⟨⟨(R Z190 u66 66),(R u96 (R u94 Z1529 94) 96),(R u119 Z2739 119),Z4042⟩,⟨(R u79 Z544 79),(R Z1901 u103 103),(R (R Z3119 u123 123) u128 128),(R u79 Z544 79)⟩,⟨(R u82 Z909 82),Z2170,Z3719,(R u82 Z909 82)⟩,⟨(R Z1231 u120 120),Z2361,Z3908,(R Z1231 u120 120)⟩⟩,⟨⟨(R u39 Z304 39),(R u98 (R u65 Z1689 65) 98),(R u127 (R u119 Z2850 119) 127),Z4062⟩,⟨(R Z612 u80 80),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3327,(R Z612 u80 80)⟩,⟨(R u18 Z981 18),Z2229,Z3764,(R u18 Z981 18)⟩,⟨(R u82 Z1322 82),(R Z2461 u64 64),Z3938,(R u82 Z1322 82)⟩⟩,⟨⟨Z385,(R u39 Z1751 39),(R (R Z2960 u123 123) u125 125),Z4123⟩,⟨(R u79 Z658 79),Z2068,Z3452,(R u79 Z658 79)⟩,⟨Z1072,Z2267,Z3827,Z1072⟩,⟨(R (R Z1390 u95 95) u123 123),(R u98 (R u82 Z2586 82) 98),Z3985,(R (R Z1390 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1410,(R (R Z2619 u55 55) u59 59),Z4000⟩,⟨(R Z403 u80 80),(R u39 Z1765 39),Z2965,Z4132⟩,⟨Z669,Z2083,Z3495,Z669⟩,⟨(R u18 Z1095 18),Z2273,Z3832,(R u18 Z1095 18)⟩⟩,⟨⟨(R u65 Z126 65),Z1444,Z2681,Z4028⟩,⟨Z471,Z1850,Z3017,Z4165⟩,⟨Z795,(R u98 Z2145 98),Z3661,Z795⟩,⟨(R u119 Z1171 119),Z2333,Z3877,(R u119 Z1171 119)⟩⟩,⟨⟨(R u65 Z221 65),(R u96 (R u94 Z1541 94) 96),(R u56 Z2756 56),Z4048⟩,⟨(R u79 Z555 79),(R u98 Z1936 98),(R (R Z3198 u61 61) u64 64),(R u79 Z555 79)⟩,⟨Z941,Z2200,Z3737,Z941⟩,⟨Z1274,Z2369,Z3917,Z1274⟩⟩,⟨⟨(R u79 Z334 79),(R u98 Z1730 98),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z4086⟩,⟨Z618,(R u56 (R u39 Z2021 39) 56),Z3341,Z618⟩,⟨(R u82 Z999 82),Z2250,Z3784,(R u82 Z999 82)⟩,⟨(R u94 (R u82 Z1332 82) 94),Z2488,Z3948,(R u94 (R u82 Z1332 82) 94)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1424,(R u119 Z2627 119),Z4012⟩,⟨(R u1 Z421 1),(R Z1795 u103 103),Z2978,Z4138⟩,⟨(R u94 Z703 94),Z2096,Z3543,(R u94 Z703 94)⟩,⟨(R u94 (R u82 Z1120 82) 94),(R (R Z2297 u47 47) u61 61),Z3859,(R u94 (R u82 Z1120 82) 94)⟩⟩,⟨⟨(R u65 Z130 65),(R u94 Z1478 94),Z2700,Z4033⟩,⟨(R Z509 u66 66),(R u39 Z1866 39),(R (R Z3093 u59 59) u64 64),(R Z509 u66 66)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z2154 98),Z3683,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u56 Z1189 56),Z2345,Z3895,(R u56 Z1189 56)⟩⟩,⟨⟨(R u65 Z233 65),(R u63 (R u31 Z1568 31) 63),Z2778,Z4054⟩,⟨Z562,(R u98 Z1944 98),(R u94 Z3221 94),Z562⟩,⟨Z960,(R (R Z2219 u111 111) u123 123),Z3756,Z960⟩,⟨Z1285,Z2380,Z3923,Z1285⟩⟩,⟨⟨Z353,(R u98 Z1736 98),Z2922,Z4098⟩,⟨Z628,Z2055,Z3399,Z628⟩,⟨(R u82 Z1009 82),Z2256,Z3801,(R u82 Z1009 82)⟩,⟨(R u31 Z1353 31),Z2537,Z3956,(R u31 Z1353 31)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1429,(R u119 Z2639 119),Z4018⟩,⟨(R u65 Z443 65),Z1824,Z2992,Z4144⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z2112,Z3620,(R (R (R u79 Z771 79) u80 80) u95 95)⟩,⟨(R u31 Z1140 31),Z2309,Z3863,(R u31 Z1140 31)⟩⟩,⟨⟨Z159,(R (R Z1499 u95 95) u125 125),(R u119 Z2727 119),Z4039⟩,⟨(R Z533 u15 15),Z1886,Z3113,(R Z533 u15 15)⟩,⟨(R u82 Z902 82),(R u98 Z2161 98),Z3710,(R u82 Z902 82)⟩,⟨(R u96 Z1216 96),Z2357,Z3901,(R u96 Z1216 96)⟩⟩,⟨⟨Z261,(R u34 (R u1 Z1666 1) 34),(R Z2805 u120 120),Z4058⟩,⟨Z588,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3318,Z588⟩,⟨Z966,Z2224,Z3761,Z966⟩,⟨(R u18 Z1302 18),(R (R Z2458 u47 47) u64 64),Z3930,(R u18 Z1302 18)⟩⟩,⟨⟨Z377,(R u98 Z1742 98),Z2948,Z4117⟩,⟨(R u79 Z648 79),Z2064,Z3433,(R u79 Z648 79)⟩,⟨Z1063,Z2262,Z3810,Z1063⟩,⟨Z1381,(R u34 (R u18 Z2561 18) 34),Z3982,Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u96 Z1437 96),(R u56 Z2653 56),Z4024⟩,⟨(R u65 Z450 65),(R u98 Z1837 98),Z3004,Z4157⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2117,Z3639,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨Z1161,(R (R Z2326 u111 111) u125 125),Z3873,Z1161⟩⟩,⟨⟨(R Z191 u66 66),(R u96 (R u94 Z1530 94) 96),Z2745,Z4043⟩,⟨(R u79 Z545 79),Z1905,(R (R Z3120 u123 123) u128 128),(R u79 Z545 79)⟩,⟨(R u82 Z910 82),(R (R Z2191 u47 47) u59 59),Z3721,(R u82 Z910 82)⟩,⟨Z1262,Z2363,Z3909,Z1262⟩⟩,⟨⟨(R u39 Z307 39),(R u98 (R u65 Z1692 65) 98),(R (R u119 (R Z2855 u103 103) 119) u120 120),Z4063⟩,⟨(R Z613 u80 80),Z2011,Z3328,(R Z613 u80 80)⟩,⟨(R u18 Z985 18),Z2230,Z3765,(R u18 Z985 18)⟩,⟨(R u82 Z1323 82),(R (R Z2482 u111 111) u128 128),Z3942,(R u82 Z1323 82)⟩⟩,⟨⟨Z389,(R u39 Z1752 39),(R (R Z2961 u123 123) u125 125),Z4124⟩,⟨(R u79 Z659 79),Z2070,Z3458,(R u79 Z659 79)⟩,⟨Z1074,Z2268,Z3828,Z1074⟩,⟨(R (R Z1392 u95 95) u123 123),(R u98 (R u82 Z2587 82) 98),Z3986,(R (R Z1392 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1414,(R (R Z2620 u55 55) u59 59),Z4004⟩,⟨(R Z405 u80 80),Z1766,Z2966,Z4134⟩,⟨(R Z692 u30 30),Z2089,Z3496,(R Z692 u30 30)⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2274,Z3833,(R u94 (R u82 Z1107 82) 94)⟩⟩,⟨⟨(R u65 Z127 65),Z1447,Z2682,Z4029⟩,⟨Z472,Z1852,Z3071,Z4166⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z2148 98),Z3679,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u119 Z1174 119),Z2339,Z3878,(R u119 Z1174 119)⟩⟩,⟨⟨(R u65 Z225 65),(R u96 (R u94 Z1542 94) 96),(R u56 Z2757 56),Z4049⟩,⟨(R u79 Z556 79),(R u98 Z1937 98),(R (R (R Z3199 u30 30) u61 61) u64 64),(R u79 Z556 79)⟩,⟨Z948,Z2205,Z3738,Z948⟩,⟨Z1277,Z2370,Z3918,Z1277⟩⟩,⟨⟨(R u79 Z340 79),(R u98 Z1731 98),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z4090⟩,⟨Z624,(R u56 Z2028 56),Z3392,Z624⟩,⟨(R u82 Z1000 82),Z2252,Z3787,(R u82 Z1000 82)⟩,⟨Z1341,Z2499,Z3951,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u96 Z1425 96),(R u119 Z2632 119),Z4014⟩,⟨(R u65 Z434 65),Z1799,Z2981,Z4139⟩,⟨(R u94 Z716 94),Z2102,Z3582,(R u94 Z716 94)⟩,⟨Z1129,(R (R Z2299 u47 47) u61 61),Z3860,Z1129⟩⟩,⟨⟨Z139,(R u94 Z1479 94),Z2710,Z4034⟩,⟨(R Z510 u66 66),(R u39 Z1867 39),(R (R Z3094 u59 59) u64 64),(R Z510 u66 66)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z2157 98),Z3686,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u56 Z1192 56),Z2348,Z3896,(R u56 Z1192 56)⟩⟩,⟨⟨(R u65 Z237 65),(R u63 (R u31 Z1571 31) 63),Z2787,Z4055⟩,⟨Z565,(R u98 Z1948 98),(R u94 Z3222 94),Z565⟩,⟨Z961,(R (R Z2221 u111 111) u123 123),Z3758,Z961⟩,⟨Z1286,Z2381,Z3924,Z1286⟩⟩,⟨⟨Z354,(R u98 Z1737 98),(R (R Z2935 u59 59) u61 61),Z4100⟩,⟨(R u79 Z645 79),(R (R Z2060 u103 103) u120 120),Z3417,(R u79 Z645 79)⟩,⟨(R u82 Z1011 82),Z2257,Z3803,(R u82 Z1011 82)⟩,⟨(R u31 Z1358 31),Z2538,Z3959,(R u31 Z1358 31)⟩⟩⟩,⟨⟨⟨Z88,Z1430,(R Z2644 u123 123),Z4020⟩,⟨(R u65 Z446 65),(R u98 Z1826 98),Z2994,Z4148⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z2114,Z3632,(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨(R Z1152 u55 55),Z2311,Z3864,(R Z1152 u55 55)⟩⟩,⟨⟨Z175,(R u96 (R u94 Z1527 94) 96),(R u119 Z2729 119),Z4040⟩,⟨(R u79 Z539 79),Z1888,Z3117,(R u79 Z539 79)⟩,⟨(R u82 Z906 82),(R u98 Z2163 98),Z3716,(R u82 Z906 82)⟩,⟨(R u96 Z1222 96),Z2358,Z3902,(R u96 Z1222 96)⟩⟩,⟨⟨Z262,(R u34 (R u1 Z1668 1) 34),(R u127 (R u119 Z2843 119) 127),Z4059⟩,⟨Z590,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3319,Z590⟩,⟨Z967,Z2227,Z3762,Z967⟩,⟨(R u82 Z1316 82),(R (R Z2459 u47 47) u64 64),Z3931,(R u82 Z1316 82)⟩⟩,⟨⟨Z378,(R u98 (R Z1745 u66 66) 98),Z2958,Z4121⟩,⟨(R u79 Z656 79),Z2065,Z3436,(R u79 Z656 79)⟩,⟨Z1069,Z2265,Z3823,Z1069⟩,⟨(R Z1388 u95 95),(R u98 (R u82 Z2577 82) 98),Z3983,(R Z1388 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u96 Z1438 96),(R u56 Z2664 56),Z4025⟩,⟨(R u65 Z452 65),(R u98 Z1838 98),Z3013,Z4159⟩,⟨Z788,(R u34 Z2125 34),Z3641,Z788⟩,⟨(R u119 Z1162 119),(R (R Z2328 u111 111) u125 125),Z3874,(R u119 Z1162 119)⟩⟩,⟨⟨Z194,(R u96 (R u94 Z1538 94) 96),(R Z2751 u125 125),Z4044⟩,⟨(R u79 Z550 79),(R u34 Z1911 34),(R (R Z3122 u123 123) u128 128),(R u79 Z550 79)⟩,⟨(R u82 Z912 82),(R (R Z2193 u47 47) u59 59),Z3722,(R u82 Z912 82)⟩,⟨Z1264,Z2365,Z3911,Z1264⟩⟩,⟨⟨(R u39 Z310 39),(R u98 (R u65 Z1694 65) 98),(R u56 Z2872 56),Z4064⟩,⟨(R Z614 u80 80),(R u56 (R u39 Z2017 39) 56),Z3333,(R Z614 u80 80)⟩,⟨(R u18 Z986 18),Z2231,Z3767,(R u18 Z986 18)⟩,⟨(R u94 (R u82 Z1325 82) 94),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3943,(R u94 (R u82 Z1325 82) 94)⟩⟩,⟨⟨Z398,Z1754,(R Z2962 u123 123),Z4126⟩,⟨(R u79 Z660 79),Z2076,Z3488,(R u79 Z660 79)⟩,⟨Z1076,Z2270,Z3829,Z1076⟩,⟨(R (R Z1393 u95 95) u123 123),Z2594,Z3992,(R (R Z1393 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1416 u32 32),(R u119 Z2621 119),Z4006⟩,⟨Z406,Z1792,Z2969,Z4135⟩,⟨(R Z694 u30 30),Z2091,Z3500,(R Z694 u30 30)⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2275,Z3848,(R u94 (R u82 Z1113 82) 94)⟩⟩,⟨⟨(R u65 Z128 65),(R u31 Z1459 31),(R Z2696 u120 120),Z4031⟩,⟨(R Z483 u2 2),(R u39 Z1854 39),Z3085,Z4167⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2151 98),Z3680,(R u18 (R u1 Z840 1) 18)⟩,⟨(R Z1176 u95 95),Z2342,Z3879,(R Z1176 u95 95)⟩⟩,⟨⟨(R u65 Z231 65),(R u94 Z1551 94),(R u56 Z2767 56),Z4051⟩,⟨(R u79 Z557 79),(R u98 Z1942 98),(R (R (R Z3200 u30 30) u61 61) u64 64),(R u79 Z557 79)⟩,⟨Z951,(R (R Z2217 u111 111) u123 123),Z3739,Z951⟩,⟨Z1280,Z2378,Z3921,Z1280⟩⟩,⟨⟨(R u79 Z343 79),(R u98 Z1732 98),Z2912,Z4092⟩,⟨Z625,(R u56 Z2031 56),Z3395,Z625⟩,⟨(R u82 Z1007 82),Z2254,Z3789,(R u82 Z1007 82)⟩,⟨(R u31 Z1346 31),Z2512,Z3952,(R u31 Z1346 31)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u96 Z1426 96),(R u119 Z2633 119),Z4016⟩,⟨(R u65 Z437 65),(R u34 Z1802 34),Z2984,Z4140⟩,⟨(R Z719 u80 80),Z2106,Z3596,(R Z719 u80 80)⟩,⟨Z1135,(R (R Z2300 u47 47) u61 61),Z3861,Z1135⟩⟩,⟨⟨Z146,(R u94 Z1481 94),(R (R Z2721 u55 55) u61 61),Z4036⟩,⟨Z512,(R u39 Z1868 39),(R (R Z3096 u59 59) u64 64),Z512⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z2158 98),Z3688,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u96 Z1210 96),Z2349,Z3899,(R u96 Z1210 96)⟩⟩,⟨⟨(R u65 Z238 65),(R u96 (R u94 Z1643 94) 96),Z2789,Z4056⟩,⟨Z571,(R u98 Z1949 98),(R (R Z3224 u125 125) u128 128),Z571⟩,⟨Z963,(R (R Z2222 u111 111) u123 123),Z3759,Z963⟩,⟨Z1288,Z2435,Z3927,Z1288⟩⟩,⟨⟨Z356,(R u98 Z1739 98),Z2946,Z4102⟩,⟨(R u79 Z646 79),(R (R Z2061 u103 103) u120 120),Z3424,(R u79 Z646 79)⟩,⟨Z1052,Z2259,Z3808,Z1052⟩,⟨Z1370,(R u34 (R u18 Z2551 18) 34),Z3960,Z1370⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u96 Z1432 96),Z2647,Z4021⟩,⟨(R u65 Z447 65),(R u98 Z1827 98),Z2995,Z4150⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z2115,Z3633,(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨Z1158,(R (R Z2323 u111 111) u125 125),Z3866,Z1158⟩⟩,⟨⟨Z187,(R u96 (R u94 Z1528 94) 96),(R u119 Z2738 119),Z4041⟩,⟨(R u79 Z543 79),Z1898,(R (R Z3118 u123 123) u128 128),(R u79 Z543 79)⟩,⟨(R u82 Z907 82),Z2166,Z3718,(R u82 Z907 82)⟩,⟨(R u96 Z1225 96),Z2359,Z3905,(R u96 Z1225 96)⟩⟩,⟨⟨Z300,(R u34 (R u1 Z1669 1) 34),(R u127 (R u119 Z2847 119) 127),Z4060⟩,⟨Z601,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3325,Z601⟩,⟨Z970,Z2228,Z3763,Z970⟩,⟨(R u94 (R u82 Z1319 82) 94),(R (R Z2460 u47 47) u64 64),Z3933,(R u94 (R u82 Z1319 82) 94)⟩⟩,⟨⟨Z379,Z1746,(R (R Z2959 u123 123) u125 125),Z4122⟩,⟨(R u79 Z657 79),Z2067,Z3439,(R u79 Z657 79)⟩,⟨Z1070,Z2266,Z3826,Z1070⟩,⟨(R (R Z1389 u95 95) u123 123),(R u98 (R u82 Z2583 82) 98),Z3984,(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u96 Z1439 96),(R u56 Z2665 56),Z4026⟩,⟨Z460,(R u98 Z1839 98),Z3015,Z4160⟩,⟨Z790,(R u34 Z2137 34),Z3652,Z790⟩,⟨(R u119 Z1165 119),Z2329,Z3875,(R u119 Z1165 119)⟩⟩,⟨⟨(R u1 Z201 1),(R u96 (R u94 Z1539 94) 96),Z2753,Z4045⟩,⟨(R u79 Z551 79),Z1929,(R Z3123 u128 128),(R u79 Z551 79)⟩,⟨(R u82 Z914 82),(R (R Z2195 u47 47) u59 59),Z3733,(R u82 Z914 82)⟩,⟨Z1265,Z2367,Z3913,Z1265⟩⟩,⟨⟨(R u79 Z328 79),(R u98 (R u65 Z1695 65) 98),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z4082⟩,⟨(R Z616 u80 80),(R u56 (R u39 Z2019 39) 56),Z3335,(R Z616 u80 80)⟩,⟨(R u82 Z997 82),Z2233,Z3773,(R u82 Z997 82)⟩,⟨(R u82 Z1329 82),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3944,(R u82 Z1329 82)⟩⟩,⟨⟨(R Z400 u80 80),(R u39 Z1763 39),(R Z2963 u125 125),Z4130⟩,⟨Z663,Z2077,Z3489,Z663⟩,⟨(R u18 Z1083 18),Z2271,Z3830,(R u18 Z1083 18)⟩,⟨Z1394,(R (R Z2615 u55 55) u59 59),Z3996,Z1394⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
