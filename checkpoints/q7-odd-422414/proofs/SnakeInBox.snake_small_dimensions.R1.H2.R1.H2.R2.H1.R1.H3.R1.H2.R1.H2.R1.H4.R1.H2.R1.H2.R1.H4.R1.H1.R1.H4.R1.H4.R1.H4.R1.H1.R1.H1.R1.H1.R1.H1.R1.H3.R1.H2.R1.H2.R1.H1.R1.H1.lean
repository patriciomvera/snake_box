import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s2577049 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 12483584058) (lf 90119) (lf 90119)) (lf 15637749927) (lf 1504253957554880526) (lf 112434676543674628493180980)) (node (node (lf 2080514063) (lf 14630469699) (lf 2080514063) (lf 2080514063)) (lf 1450033) (lf 53332287234073) (lf 3260709)) (node (lf 118208171548823) (lf 12416639143) (lf 12986944728738600517664) (lf 3375457)) (node (lf 87421510402190) (lf 1876173) (lf 129207784521898) (lf 15369109520))) (node (node (node (lf 2617368583) (lf 15704809578) (lf 2617368583) (lf 2617368583)) (lf 90067113590792198824411146) (lf 132505178579089) (lf 25233883240)) (node (node (lf 711647915559436422) (lf 14631485530) (lf 711647915559436422) (lf 711647915559436422)) (lf 132503030849681) (lf 12765570287955625000986) (lf 3211569)) (node (lf 119309428007049) (lf 103916399583387) (lf 8929278099347788546210) (lf 3391851)) (node (lf 2214797329) (lf 7047159881) (lf 139104127639757) (lf 123155503644696))) (node (node (node (lf 110511187370119) (lf 126455514972206) (lf 110511187370119) (lf 110511187370119)) (lf 4094009387) (lf 133605361377491) (lf 139104060407996)) (node (node (lf 3422773267) (lf 138553095848026) (lf 3422773267) (lf 3422773267)) (lf 92487031319405306755432466) (lf 53332555816989) (lf 3277117)) (node (lf 50029859659795) (lf 8389107765) (lf 1612345848116068390) (lf 3252619)) (node (lf 1417379) (lf 6107521035) (lf 1657386792527724592) (lf 1753116))) (node (node (node (lf 11476787339) (lf 133053121708086) (lf 11476787339) (lf 11476787339)) (lf 26941189349391) (lf 14295916693) (lf 3383707)) (node (node (lf 117108257235091) (lf 16912449637) (lf 117108257235091) (lf 117108257235091)) (lf 12148170901) (lf 139103322218709) (lf 3293511)) (node (lf 18143888236565) (lf 614467) (lf 1049465172316979368) (lf 3441023)) (node (lf 56628540137479) (lf 14832738507) (lf 1666395641519685682) (lf 13087522846)))) (node (node (node (node (lf 1204359) (lf 1753123) (lf 1204359) (lf 1204359)) (lf 12416524425) (lf 6510223433) (lf 1135041812513980596)) (node (node (lf 3154239499) (lf 1597541) (lf 3154239499) (lf 3154239499)) (lf 7583703087) (lf 119311441764505) (lf 3211559)) (node (lf 100615985488019) (lf 828762948696850582) (lf 123709823844560) (lf 3539297)) (node (lf 53328528793629) (lf 6912811079) (lf 62129722712109) (lf 133050571571216))) (node (node (node (lf 4765048839) (lf 16241680498) (lf 4765048839) (lf 4765048839)) (lf 129204361732267) (lf 132506252353681) (lf 68726792364093)) (node (node (lf 82209907429036952849072140) (lf 15436791910) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1080961229026328744) (lf 121510733439131) (lf 3326259)) (node (lf 7969822186296669536392) (lf 103366643826842) (lf 893029) (lf 3309933)) (node (lf 1335331) (lf 15638012103) (lf 139104127393965) (lf 128653061865496))) (node (node (node (lf 900812294115631238) (lf 138550143057966) (lf 900812294115631238) (lf 900812294115631238)) (lf 7315267629) (lf 8929188018558074372242) (lf 3187075)) (node (node (lf 10403094675) (lf 128657893703776) (lf 10403094675) (lf 10403094675)) (lf 102816619585683) (lf 68725718605853) (lf 3440961)) (node (lf 50031738707987) (lf 95509714816837451367415836) (lf 15504007335) (lf 3449251)) (node (lf 1876137) (lf 129207314768011) (lf 132507057660081) (lf 1875996))) (node (node (node (lf 13624500363) (lf 14362820666) (lf 13624500363) (lf 13624500363)) (lf 1360113478899417102) (lf 14832803989) (lf 3457297)) (node (node (lf 17044108140551) (lf 133056342933606) (lf 17044108140551) (lf 17044108140551)) (lf 16443187381) (lf 1135030266232471756) (lf 3490127)) (node (lf 1302559) (lf 1663171) (lf 59930564976683) (lf 83572547584016)) (node (lf 100617059377319) (lf 15906513101) (lf 134706483585203) (lf 10604027934)))) (node (node (node (node (lf 1335435) (lf 15033172003) (lf 1335435) (lf 1335435)) (lf 1400875) (lf 6510223377) (lf 1990871)) (node (node (lf 3154370575) (lf 15704342595) (lf 3154370575) (lf 3154370575)) (lf 3288670225) (lf 123709622493337) (lf 3260715)) (node (lf 118209782210711) (lf 33539064487979) (lf 1859683) (lf 3359079)) (node (lf 2214846481) (lf 963880284776317062) (lf 68727060930637) (lf 10200834072))) (node (node (node (lf 10134610055) (lf 102266258800686) (lf 10134610055) (lf 10134610055)) (lf 129205167055019) (lf 63228026200147) (lf 1711436585126035516)) (node (node (lf 936828446616682632) (lf 16913186940) (lf 936828446616682632) (lf 936828446616682632)) (lf 63225610018867) (lf 120960977617050) (lf 3408183)) (node (lf 17044376608787) (lf 1548349) (lf 1941733) (lf 3408241)) (node (lf 811043) (lf 14027399305) (lf 9298240007367613317292) (lf 10603446300))) (node (node (node (lf 2885804043) (lf 14362787894) (lf 2885804043) (lf 2885804043)) (lf 15906218155) (lf 6241820755) (lf 3293443)) (node (node (lf 14161207443) (lf 15435874405) (lf 14161207443) (lf 14161207443)) (lf 8929061901273753084066) (lf 53332555702301) (lf 3547567)) (node (lf 102815008776331) (lf 138551150149804) (lf 7047274569) (lf 3375485)) (node (lf 1026919682631073954) (lf 8634058123378647646346) (lf 132506722107568) (lf 16241279004))) (node (node (node (lf 95117487743115) (lf 15369453626) (lf 95117487743115) (lf 95117487743115)) (lf 97318524510351) (lf 14430134471) (lf 3293463)) (node (node (lf 30238650327047) (lf 138554169589866) (lf 30238650327047) (lf 30238650327047)) (lf 9002857885867424759956) (lf 778331) (lf 3293523)) (node (lf 10551960966121102983190) (lf 11953940565911115726914) (lf 1630362445917274154) (lf 95667175669776)) (node (lf 127005875364007) (lf 5436432455) (lf 2007157) (lf 131951999451166)))) (node (node (node (node (lf 873787397950750854) (lf 1876131) (lf 873787397950750854) (lf 873787397950750854)) (lf 32438747488267) (lf 62128917192777) (lf 1761463)) (node (node (lf 96216999387271) (lf 16241279043) (lf 96216999387271) (lf 96216999387271)) (lf 97318524526737) (lf 52233044189267) (lf 3440943)) (node (lf 101715094462601) (lf 1414163272302936090) (lf 106994141370980030466244642) (lf 3211625)) (node (lf 53328528777241) (lf 5973286983) (lf 110016824881924623227781164) (lf 102264782405656))) (node (node (node (lf 7305658333200028598407) (lf 119858445107246) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8633859947400709554314) (lf 12470512450370236071954) (lf 139104127525053)) (node (node (lf 1204243) (lf 126458467762266) (lf 1204243) (lf 1204243)) (lf 32439284424723) (lf 1810525) (lf 3359035)) (node (lf 50029725442067) (lf 8389107771) (lf 57731273482279) (lf 3359091)) (node (lf 1859747) (lf 1663051) (lf 62129722499121) (lf 12214255644))) (node (node (node (lf 5033517067) (lf 15369420854) (lf 5033517067) (lf 5033517067)) (lf 15906349229) (lf 7852499029) (lf 3449251)) (node (node (lf 46732801122323) (lf 16107044965) (lf 46732801122323) (lf 46732801122323)) (lf 7852236853) (lf 123709890977997) (lf 3260741)) (node (lf 120409073868939) (lf 175925887369248) (lf 108807456308923179341512744) (lf 3539325)) (node (lf 56628540153895) (lf 7315497035) (lf 64329148555315) (lf 95668115193886))) (node (node (node (lf 1171471) (lf 133053390143546) (lf 1171471) (lf 1171471)) (lf 792729753094504590) (lf 6510288981) (lf 3522847)) (node (lf 100615582834835) (lf 170427993702422) (lf 53332555800657) (lf 3391835)) (node (lf 87421510402190) (lf 1679561) (lf 129758144512202) (lf 13087408144)) (node (lf 3288670247) (lf 5033746447) (lf 68727329415221) (lf 11678277678))))) (node (node (node (node (node (lf 155659) (lf 1597475) (lf 155659) (lf 155659)) (lf 12416589993) (lf 1712209) (lf 139104664576213)) (node (node (lf 3154255887) (lf 14631329882) (lf 3154255887) (lf 3154255887)) (lf 3288719405) (lf 6510288921) (lf 3309861)) (node (lf 100615582834823) (lf 100617327796375) (lf 12986944728738600452128) (lf 3440993)) (node (lf 18144022470681) (lf 1876181) (lf 1941613) (lf 126453501706256))) (node (node (node (lf 4764852231) (lf 16107044899) (lf 4764852231) (lf 4764852231)) (lf 90068884478223274941366282) (lf 132506252353737) (lf 25233883224)) (node (node (lf 783705509597364358) (lf 15034138720) (lf 783705509597364358) (lf 783705509597364358)) (lf 132503030833297) (lf 12765570287955624935450) (lf 3162419)) (node (lf 828746454143238280) (lf 102816351084699) (lf 1876069) (lf 3457387)) (node (lf 53328528744465) (lf 5973286921) (lf 139104127639725) (lf 10201374744))) (node (node (node (lf 92919001391241) (lf 128654538260526) (lf 92919001391241) (lf 92919001391241)) (lf 7315234859) (lf 120410953375891) (lf 1139544861982818492)) (node (node (lf 5570256915) (lf 15033213024) (lf 5570256915) (lf 5570256915)) (lf 102816619602099) (lf 68725718605909) (lf 3350935)) (node (lf 32437673615371) (lf 4094009373) (lf 1612345298024710182) (lf 3375481)) (node (lf 1482915) (lf 7181262859) (lf 1657386792259289136) (lf 14630469660))) (node (node (node (lf 13624270987) (lf 138550679928886) (lf 13624270987) (lf 13624270987)) (lf 26941189316623) (lf 14832836821) (lf 3326217)) (node (node (lf 116560313360530) (lf 16913309820) (lf 116560313360530) (lf 116560313360530)) (lf 16443154611) (lf 139103322218701) (lf 3244363)) (node (lf 51129505521691) (lf 680003) (lf 1925227) (lf 3473791)) (node (lf 88858040197222780681601030) (lf 15906480331) (lf 1666395090623021106) (lf 14362591262)))) (node (node (node (node (lf 1335431) (lf 1753251) (lf 1335431) (lf 1335431)) (lf 15637881001) (lf 7583965257) (lf 1103514964915290292)) (node (node (lf 25840603750407) (lf 1876163) (lf 25840603750407) (lf 25840603750407)) (lf 62125695688721) (lf 123709622509769) (lf 3309863)) (node (lf 118208171532435) (lf 101717107875993) (lf 15101296856) (lf 3162467)) (node (lf 18144022437905) (lf 6912794631) (lf 68726792478797) (lf 138548129792016))) (node (node (node (lf 9597689991) (lf 16912449571) (lf 9597689991) (lf 9597689991)) (lf 102815948431499) (lf 1008921229187940496) (lf 1711436585663037532)) (node (node (lf 82209907429036952849072136) (lf 15705227370) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1080961228892078224) (lf 121510733373595) (lf 3391797)) (node (lf 972878684850667656) (lf 103366643761306) (lf 958565) (lf 3342701)) (node (lf 319523) (lf 13490512009) (lf 9298240007368016167116) (lf 131951596797976))) (node (node (node (lf 900812294652502150) (lf 102266795671606) (lf 900812294652502150) (lf 900812294652502150)) (lf 7315365933) (lf 8929206032956583854226) (lf 3195139)) (node (node (lf 12013707411) (lf 131956428636256) (lf 12013707411) (lf 12013707411)) (lf 133603213631667) (lf 68725987057749) (lf 3473729)) (node (lf 50031738707979) (lf 139100906021045) (lf 1044962122311188646) (lf 3539321)) (node (lf 1482925) (lf 1053962173263995074) (lf 132506990739664) (lf 15435874332))) (node (node (node (lf 15944059559947) (lf 119859250413626) (lf 15944059559947) (lf 15944059559947)) (lf 1360113478899384334) (lf 16443416725) (lf 3277077)) (node (node (lf 30238650343447) (lf 138553901154406) (lf 30238650343447) (lf 30238650343447)) (lf 12685058197) (lf 6510338139) (lf 3539279)) (node (lf 18144022454295) (lf 1728707) (lf 58830516477995) (lf 9663905808)) (node (lf 96218610196615) (lf 14027432077) (lf 16309313747) (lf 15369224222)))) (node (node (node (node (lf 1597579) (lf 15033720928) (lf 1597579) (lf 1597579)) (lf 32438747504683) (lf 7583965201) (lf 1990839)) (node (node (lf 87420906365067) (lf 15705071722) (lf 87420906365067) (lf 87420906365067)) (lf 7583703081) (lf 123709622395033) (lf 3309867)) (node (lf 7896026202252887867526) (lf 33539064487963) (lf 63229100089443) (lf 3424615)) (node (lf 6509830175) (lf 1035937878814244998) (lf 68727060930605) (lf 10939990040))) (node (node (node (lf 11208351879) (lf 11677491246) (lf 11208351879) (lf 11208351879)) (lf 129204361715851) (lf 63227623530515) (lf 139104664527069)) (node (node (lf 936845489248256140) (lf 123159932829786) (lf 936845489248256140) (lf 936845489248256140)) (lf 32439150206995) (lf 120960977551514) (lf 3424567)) (node (lf 17044376608779) (lf 4094124085) (lf 2007269) (lf 3441009)) (node (lf 1368227) (lf 15638143177) (lf 1974385) (lf 286748))) (node (node (node (lf 5033287691) (lf 119858981978166) (lf 5033287691) (lf 5033287691)) (lf 12685025453) (lf 7852433491) (lf 3326211)) (node (node (lf 12013756563) (lf 15436914790) (lf 12013756563) (lf 12013756563)) (lf 8929043885775664726162) (lf 68725987057693) (lf 3178821)) (node (lf 120407194820747) (lf 175925887369248) (lf 7047274537) (lf 3391869)) (node (lf 1368103) (lf 1053962173196812426) (lf 1085497268139327664) (lf 16912449564))) (node (node (node (lf 112709673787531) (lf 126456320278586) (lf 112709673787531) (lf 112709673787531)) (lf 96218744414351) (lf 14430134423) (lf 3490077)) (node (node (lf 10256524826167014998022) (lf 133057014022256) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1499191) (lf 6376087583) (lf 3342675)) (node (lf 10551960966121102983182) (lf 1646787) (lf 1630361895557480490) (lf 100065222246416)) (node (lf 6715398561535624495238) (lf 5436432399) (lf 8389566579) (lf 133051511095326)))) (node (node (node (node (lf 1105927) (lf 15435874339) (lf 1105927) (lf 1105927)) (lf 58827831894059) (lf 62128917192721) (lf 133056343752886)) (node (node (lf 96217938927759) (lf 16241942642) (lf 96217938927759) (lf 96217938927759)) (lf 132503030849709) (lf 51133398278171) (lf 3457327)) (node (lf 119307280507017) (lf 1414162721943142426) (lf 133606435250403) (lf 3309929)) (node (lf 2214830097) (lf 7047028807) (lf 139104396091627) (lf 13087473688))) (node (node (node (lf 9740205152083657170950) (lf 123156980039726) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 8633913990596238000266) (lf 120410953392339) (lf 139104597410012)) (node (node (lf 1812127763) (lf 128657491050586) (lf 1812127763) (lf 1812127763)) (lf 63225878470707) (lf 53332555817045) (lf 3391803)) (node (lf 50029725442059) (lf 68723570860085) (lf 56631493189671) (lf 3391859)) (node (lf 368681) (lf 6107537483) (lf 62129454063665) (lf 12482723868))) (node (node (node (lf 10403029131) (lf 126456051843126) (lf 10403029131) (lf 10403029131)) (lf 15906218125) (lf 14564368595) (lf 3482023)) (node (node (lf 46732801187861) (lf 16108003440) (lf 46732801187861) (lf 46732801187861)) (lf 11363716799950764785684) (lf 139103322218715) (lf 3293509)) (node (lf 837756402512576650) (lf 21475229728) (lf 132506789404873) (lf 3359103)) (node (lf 30239724199943) (lf 7315529805) (lf 63228563054643) (lf 100066161770526))) (node (node (node (lf 17043571204107) (lf 138550948364346) (lf 17043571204107) (lf 17043571204107)) (lf 96768768688270) (lf 53332287332377) (lf 3178789)) (node (lf 118207768879251) (lf 170427993604118) (lf 53332555800609) (lf 3490139)) (node (lf 10671571094) (lf 1745097) (lf 129758144512170) (lf 14362476560)) (node (lf 7046832169) (lf 1504253957957566534) (lf 8389566549) (lf 12214255651))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 1335363) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11879653513) (lf 6510223437) (lf 139104664576181)) (node (node (lf 25840603750411) (lf 15033983072) (lf 25840603750411) (lf 25840603750411)) (lf 3288719401) (lf 12691792317210304249880) (lf 3326245)) (node (lf 118207768879239) (lf 12282388647) (lf 12986944728738332016672) (lf 3490145)) (node (lf 18144022470673) (lf 1026937276964864194) (lf 68727060930667) (lf 128652524994576))) (node (node (node (lf 2617434119) (lf 16107462768) (lf 2617434119) (lf 2617434119)) (lf 90068884532266470469812234) (lf 123709085524113) (lf 25233784920)) (node (node (lf 1187857) (lf 1753189) (lf 1187857) (lf 1187857)) (lf 132503030800529) (lf 12765570287405265141786) (lf 3277107)) (node (lf 972861642219094152) (lf 846779546229620890) (lf 827491) (lf 3178861)) (node (lf 6509830169) (lf 14027399367) (lf 139104396091597) (lf 15369175064))) (node (node (node (lf 110511187435657) (lf 131953073193006) (lf 110511187435657) (lf 110511187435657)) (lf 4094042157) (lf 133605361344659) (lf 3129438)) (node (node (lf 5570453523) (lf 15369764960) (lf 5570453523) (lf 5570453523)) (lf 102816485367955) (lf 51133398294557) (lf 3375425)) (node (lf 50029859659787) (lf 8389107757) (lf 128108608643239) (lf 3408249)) (node (lf 1417385) (lf 99740291233316286277107722) (lf 132507057856721) (lf 15033171996))) (node (node (node (lf 11476885643) (lf 12482797626) (lf 11476885643) (lf 11476885643)) (lf 25841409253391) (lf 16443449557) (lf 3178765)) (node (node (lf 1237015) (lf 128658296356966) (lf 1237015) (lf 1237015)) (lf 12685090997) (lf 1008927827197329612) (lf 3359055)) (node (lf 51129505521685) (lf 811075) (lf 59930565173323) (lf 3506559)) (node (lf 88859811084653856798556166) (lf 13758980237) (lf 16443662547) (lf 119857371365406)))) (node (node (node (node (lf 1597575) (lf 14630469667) (lf 1597575) (lf 1597575)) (lf 15637749897) (lf 5436416017) (lf 1135041811574325428)) (node (node (lf 2080497671) (lf 15435874371) (lf 2080497671) (lf 2080497671)) (lf 3288702993) (lf 123709622509721) (lf 3162411)) (node (lf 100615985488007) (lf 101717040857256) (lf 15101296848) (lf 3309923)) (node (lf 2214846489) (lf 12027736542807803314182) (lf 68726792478765) (lf 10200776728))) (node (node (node (lf 11208302727) (lf 16912769148) (lf 11208302727) (lf 11208302727)) (lf 129205167038635) (lf 1080978823225868432) (lf 1711436585663037500)) (node (node (lf 114908697059465) (lf 16107880560) (lf 114908697059465) (lf 114908697059465)) (lf 1466419) (lf 120410684874907) (lf 3424565)) (node (lf 972878684850651272) (lf 846779546229620890) (lf 1876195) (lf 3285391)) (node (lf 352291) (lf 14564335817) (lf 8855504637150434525356) (lf 133051108442136))) (node (node (node (lf 1138699) (lf 12214362166) (lf 1138699) (lf 1138699)) (lf 11879686315) (lf 1744981) (lf 3260675)) (node (node (lf 10403111059) (lf 133055940280416) (lf 10403111059) (lf 10403111059)) (lf 133603213598867) (lf 53332555767837) (lf 3506497)) (node (lf 102815008776339) (lf 139100906021037) (lf 1908841) (lf 3187075)) (node (lf 1876141) (lf 981896882577490058) (lf 132506990739632) (lf 15704342556))) (node (node (node (lf 24740957921293) (lf 123157785346106) (lf 24740957921293) (lf 24740957921293)) (lf 1360112928808026126) (lf 14564384979) (lf 3162391)) (node (node (lf 30238247673863) (lf 131957099724906) (lf 30238247673863) (lf 30238247673863)) (lf 16443220149) (lf 794719) (lf 3162451)) (node (lf 18144022454287) (lf 1859779) (lf 1630362445917470794) (lf 86871082516496)) (node (lf 127005338443943) (lf 15906611405) (lf 16309182643) (lf 126454441230366)))) (node (node (node (node (lf 1335443) (lf 1876003) (lf 1335443) (lf 1335443)) (lf 58827026571307) (lf 62128917192781) (lf 1892567)) (node (node (lf 96216999387275) (lf 16107044931) (lf 96216999387275) (lf 96216999387275)) (lf 7583703057) (lf 977398781112287384) (lf 3359023)) (node (lf 7896026205551422750854) (lf 1414163272303001642) (lf 106993846205060452603936802) (lf 3457383)) (node (lf 18143888220177) (lf 1646665) (lf 110016382146554406048989228) (lf 95667712540696))) (node (node (node (lf 13355835527) (lf 13087653934) (lf 13355835527) (lf 13355835527)) (lf 129205167022219) (lf 63228026183699) (lf 139104664527037)) (node (node (lf 936845489248256136) (lf 14630559834) (lf 936845489248256136) (lf 936845489248256136)) (lf 63225878454323) (lf 990912328639266970) (lf 3473719)) (node (lf 32437673631771) (lf 4094124077) (lf 1892455) (lf 3457393)) (node (lf 1400995) (lf 14564270217) (lf 62129722695761) (lf 1335324))) (node (node (node (lf 2885902347) (lf 123157516910646) (lf 2885902347) (lf 2885902347)) (lf 15906250925) (lf 6241853525) (lf 3350935)) (node (node (lf 14161240211) (lf 15704342629) (lf 14161240211) (lf 14161240211)) (lf 1482805) (lf 105181121517887267174711324) (lf 3195205)) (node (lf 120409073901723) (lf 21475328048) (lf 7584161865) (lf 3416479)) (node (lf 30239724216359) (lf 5436448843) (lf 1990771) (lf 10603487262))) (node (node (node (lf 112711552868493) (lf 128655343566906) (lf 112711552868493) (lf 112711552868493)) (lf 792729753094504590) (lf 972895731106496662) (lf 3359007)) (node (node (lf 10256632912558071889926) (lf 138554572243056) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 30239992635415) (lf 778271) (lf 3342681)) (node (lf 10551960966121102950414) (lf 1679555) (lf 130307900137643) (lf 102264245534736)) (node (lf 8486322021408760414342) (lf 6376005703) (lf 7852679253) (lf 138549069316126)))) (node (node (node (node (lf 4764803079) (lf 15436374118) (lf 4764803079) (lf 4764803079)) (lf 58827026554891) (lf 132506252353741) (lf 7852597337)) (node (node (lf 96217938911371) (lf 16912449603) (lf 96217938911371) (lf 96217938911371)) (lf 97318524493969) (lf 51133398212635) (lf 3506479)) (node (lf 119309428007063) (lf 103916399648939) (lf 8634112179769926238370) (lf 3342697)) (node (lf 53328528777233) (lf 5973352521) (lf 132507057873101) (lf 14362542104))) (node (node (node (lf 84122371432583) (lf 11677769774) (lf 84122371432583) (lf 84122371432583)) (lf 8633913991695749628042) (lf 118211795902611) (lf 139104597409980)) (node (node (lf 3422740499) (lf 131956025983066) (lf 3422740499) (lf 3422740499)) (lf 63225610002451) (lf 53332555817037) (lf 3440955)) (node (lf 50031738724379) (lf 68723570860061) (lf 1612345848116297798) (lf 3424627)) (node (lf 10773348927599370633250) (lf 7181279307) (lf 1657386792527921232) (lf 548892))) (node (node (node (lf 13624254603) (lf 128655075131446) (lf 13624254603) (lf 13624254603)) (lf 1433647) (lf 14832804051) (lf 3514795)) (node (node (lf 10182981059645284720658) (lf 16241279077) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 12416622771) (lf 139103053766869) (lf 3342661)) (node (lf 981871590588432522) (lf 1597507) (lf 132506789404841) (lf 3383707)) (node (lf 56628540203047) (lf 7315628109) (lf 1666395641519816786) (lf 102265185058846))) (node (node (node (lf 17043571204103) (lf 1753155) (lf 17043571204103) (lf 17043571204103)) (lf 96768768655502) (lf 5973385241) (lf 3195173)) (node (lf 87421443301511) (lf 1396146124410372118) (lf 53332287299617) (lf 3244381)) (node (lf 10671571086) (lf 1876169) (lf 1062978719843958954) (lf 119856431841296)) (node (lf 11879653543) (lf 1504253957957566478) (lf 8389566517) (lf 12215148598))))) (node (node (node (node (node (lf 1138823) (lf 1597603) (lf 1138823) (lf 1138823)) (lf 15637815465) (lf 7583965261) (lf 139104664330421)) (node (node (lf 2080497675) (lf 1876035) (lf 2080497675) (lf 2080497675)) (lf 3288719377) (lf 123709622509781) (lf 3162407)) (node (lf 118209782161559) (lf 12282388631) (lf 123709890961617) (lf 3514795)) (node (lf 2214846493) (lf 1630279) (lf 62129722712141) (lf 131951059927056))) (node (node (node (lf 4764917767) (lf 16241279011) (lf 4764917767) (lf 4764917767)) (lf 102816082665643) (lf 132505178546321) (lf 2072701)) (node (node (lf 44532435656719) (lf 1876182) (lf 44532435656719) (lf 44532435656719)) (lf 797232803100295312) (lf 121510733439179) (lf 3309875)) (node (lf 972878684850667668) (lf 103366643826858) (lf 860261) (lf 3244397)) (node (lf 6509830161) (lf 14564270279) (lf 139104396091565) (lf 126454038577176))) (node (node (node (lf 110512261243017) (lf 133052584837166) (lf 110512261243017) (lf 110512261243017)) (lf 3288702989) (lf 8043744303020015894674) (lf 3162371)) (node (node (lf 10134659219) (lf 126458870415456) (lf 10134659219) (lf 10134659219)) (lf 133603213615283) (lf 51133398229021) (lf 3408193)) (node (lf 50031738740763) (lf 8389107741) (lf 15638257831) (lf 3424633)) (node (lf 1482921) (lf 129207314784459) (lf 132507057856689) (lf 827420))) (node (node (node (lf 13624369291) (lf 13087752250) (lf 13624369291) (lf 13624369291)) (lf 1360113478899417126) (lf 16443482325) (lf 3375377)) (node (node (lf 17044108140563) (lf 131956831289446) (lf 17044108140563) (lf 17044108140563)) (lf 12416622741) (lf 1135028616763703500) (lf 3457359)) (node (lf 85837127663781805736230924) (lf 1630403) (lf 59930565173291) (lf 3539327)) (node (lf 88859811120682653817520134) (lf 14832771277) (lf 16443662515) (lf 123155906297886)))) (node (node (node (node (lf 1204363) (lf 14631067738) (lf 1204363) (lf 1204363)) (lf 8560118009301034123400) (lf 7584096337) (lf 1990887)) (node (node (lf 3154239495) (lf 15436636262) (lf 3154239495) (lf 3154239495)) (lf 7583703085) (lf 119311441666201) (lf 3244331)) (node (lf 118208171532423) (lf 1531963) (lf 15101264080) (lf 3342691)) (node (lf 53328528793625) (lf 118210990497927) (lf 59930564993069) (lf 86871619387416))) (node (node (node (lf 13355786375) (lf 100067235512366) (lf 13355786375) (lf 13355786375)) (lf 102816082649227) (lf 1728595) (lf 1711436585662906428)) (node (node (lf 792713258540826760) (lf 16242098290) (lf 792713258540826760) (lf 792713258540826760)) (lf 32439284441139) (lf 120960977617098) (lf 3359031)) (node (lf 1269787) (lf 102816283967642) (lf 1908965) (lf 3375473)) (node (lf 417827) (lf 15638077641) (lf 9298226494919463764140) (lf 138548666662936))) (node (node (node (lf 1812062219) (lf 13087719478) (lf 1812062219) (lf 1812062219)) (lf 12684992683) (lf 5973385299) (lf 3285391)) (node (node (lf 12013723795) (lf 138553498501216) (lf 12013723795) (lf 12013723795)) (lf 6863008549520194945170) (lf 68725987057741) (lf 3522881)) (node (lf 120407194820755) (lf 103916332548268) (lf 7584161895) (lf 3219847)) (node (lf 1876149) (lf 1053954476615417994) (lf 132506990543024) (lf 16107044892))) (node (node (node (lf 9887797121270329483274) (lf 12483076154) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 97318524510375) (lf 119311441748119) (lf 3211543)) (node (node (lf 30238650327059) (lf 133056611369066) (lf 30238650327059) (lf 30238650327059)) (lf 16443154581) (lf 6510338079) (lf 3277139)) (node (lf 17044242358287) (lf 696397) (lf 1630362445917470762) (lf 10939924496)) (node (lf 100617059360903) (lf 14832738445) (lf 1099011914909499570) (lf 128653464518686)))) (node (node (node (node (lf 1597587) (lf 1335397) (lf 1597587) (lf 1597587)) (lf 58827831877675) (lf 53331750395921) (lf 1892535)) (node (node (lf 87420906365063) (lf 16107724912) (lf 87420906365063) (lf 87420906365063)) (lf 91882494582086001678942224) (lf 1794139) (lf 3408175)) (node (lf 1253401) (lf 1414163272303001626) (lf 106994141352965631956762658) (lf 3178857)) (node (lf 2214830105) (lf 5436416071) (lf 110016824868412175078228012) (lf 100065759117336))) (node (node (node (lf 11208417415) (lf 14362722350) (lf 11208417415) (lf 11208417415)) (lf 6862972516324592599178) (lf 12470404363979179180050) (lf 139104664395965)) (node (node (lf 936845489248239752) (lf 15369715802) (lf 936845489248239752) (lf 936845489248239752)) (lf 63225475784723) (lf 120410617757850) (lf 3522871)) (node (lf 50029859676187) (lf 4094124061) (lf 57731273482311) (lf 3482023)) (node (lf 1466531) (lf 15638012041) (lf 62129722695729) (lf 11677319196))) (node (node (node (lf 5033385995) (lf 12214640694) (lf 5033385995) (lf 5033385995)) (lf 12684992653) (lf 7852466261) (lf 3416479)) (node (node (lf 14161436819) (lf 15705350250) (lf 14161436819) (lf 14161436819)) (lf 4094074931) (lf 123709890978005) (lf 3227973)) (node (lf 120409073868947) (lf 21475328032) (lf 7584161833) (lf 3473789)) (node (lf 56628003282983) (lf 6241755211) (lf 64329148555347) (lf 10940039198))) (node (node (node (lf 112161729912970) (lf 131953878499386) (lf 112161729912970) (lf 112161729912970)) (lf 96768768688294) (lf 1777753) (lf 3490079)) (node (node (lf 87421443301523) (lf 138554706460786) (lf 87421443301523) (lf 87421443301523)) (lf 170427993702438) (lf 1843297) (lf 3359067)) (node (lf 87421510402190) (lf 1745091) (lf 129207851638955) (lf 9664225296)) (node (lf 1384489) (lf 5436399631) (lf 7852679221) (lf 11677319203)))) (node (node (node (node (lf 1543626759) (lf 15704342563) (lf 1543626759) (lf 1543626759)) (lf 58827831861259) (lf 123709085556881) (lf 206715971502168)) (node (node (lf 96217938911367) (lf 16913031292) (lf 96217938911367) (lf 96217938911367)) (lf 132503030849705) (lf 12765570287955625001034) (lf 3522863)) (node (lf 119309428007061) (lf 103916399648923) (lf 8929260084949279064226) (lf 3359083)) (node (lf 6509830173) (lf 7047094345) (lf 132507057873069) (lf 119856968712216))) (node (node (node (lf 110510650499207) (lf 15369355310) (lf 110510650499207) (lf 110510650499207)) (lf 3288703019) (lf 133605361361107) (lf 139104597278908)) (node (node (lf 5570224147) (lf 133055537627226) (lf 5570224147) (lf 5570224147)) (lf 92484965266054652776169490) (lf 68725987057755) (lf 3522875)) (node (lf 32437673615379) (lf 4094074909) (lf 1612345848116297766) (lf 3342709)) (node (lf 1384611) (lf 7181393995) (lf 1657386792527921200) (lf 1597468))) (node (node (node (lf 10403045515) (lf 131953610063926) (lf 10403045515) (lf 10403045515)) (lf 26941189349415) (lf 16443416787) (lf 3547567)) (node (node (lf 99516071190675) (lf 16242221170) (lf 99516071190675) (lf 99516071190675)) (lf 12685058227) (lf 139103053766861) (lf 3162439)) (node (lf 981886983751221386) (lf 581699) (lf 132506789159081) (lf 3408255)) (node (lf 56628003266567) (lf 14027432139) (lf 1666395641519816754) (lf 10603749406))) (node (node (node (lf 25840603766799) (lf 1753283) (lf 25840603766799) (lf 25840603766799)) (lf 96218677297294) (lf 6510288969) (lf 3227941)) (node (lf 100615985504407) (lf 12416639155) (lf 12986944728738600517712) (lf 3318163)) (node (lf 10671538318) (lf 1745101) (lf 129758144315562) (lf 123154966773776)) (node (lf 12416524455) (lf 1504253957957533710) (lf 7852433461) (lf 12482723875))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23e63bf828b1075 0x23ee14a82890ee1 0x23f61af83650a79 0x23fe0d581b10a7d) (w 0x1c42480c3ad0709 0x1d7433a49038eba 0x1a62482c6c50ceb 0x153c46349078e92)) (q (w 0x242e3ae86c49213 0x243646584830f55 0xd6c367c65f0d9d 0xd6c32e86cc921f) (w 0x1d243a349118cee 0x188448ac6c91227 0x1d24399491786b6 0xa541ad47338e8e))) (q (q (w 0x246e0a3886c9233 0x1a52247c48f0709 0x1d24381491d8eba 0x1c0e31185050e8e) (w 0x19123a3c54f0c3d 0x1c0248fc6610eb6 0x1d743ad49218eba 0x249632287011247)) (q (w 0x1d7435c49278a0a 0x24ae32d87149253 0x248c3a1492d8a86 0x1882497c6451247) (w 0x242c34a49318e86 0x24ce1ef89008d2b 0x1d6c49ac75d0e5d 0x19e632f8678926f)))) (q (q (q (w 0x165c36b87410e4d 0x8c413f459786e2 0x24ee0ee82669273 0xd6a49ec91d0e5d) (w 0x13043e7493f8512 0x1d943224941917a 0x250e33b865d0ecb 0x2516322865f0ecd)) (q (w 0x1f724a3c3370f9d 0x15e24a4c7d90462 0x22824a5c36906da 0x5ca4a6c8a309d6) (w 0x86c134494f828e 0x64c0c8877e92a3 0x2556362835a92a7 0x255e0db82cd0031))) (q (q (w 0x602351c74d0d45 0xce41aa49598222 0x2576174860c92b7 0x257e133869512b5) (w 0x24d438849618512 0x9ec031857e8e23 0x63c0758174926b 0x93c128863c831f)) (q (w 0x259649486c492c7 0x24ca4b3c59b0b95 0x12c4285850d08b6 0x166c2bc49698966) (w 0xd64482817492d7 0x25be249850e92db 0x5ea4b8c10102fd 0x1f6441b89738202))))) (q (q (q (q (w 0x3fc080885092eb 0x202c00c497782f6 0x25ee04e897990fe 0x25f624681010249) (w 0x213c3fe809d0031 0x19843a8497f905e 0x1c1638387049303 0x261628189838d9a)) (q (w 0x143a4c3c7370dcd 0x1c1c37449898846 0x1aca34ec69d0dd3 0x1d54363498b8cb2) (w 0x1d7437b498d8ea6 0x263e3aa86ba8def 0x2646441880f0031 0xd6237bc6f70ea1))) (q (q (w 0x227c00c4985930a 0x221400c4993905a 0x200400c49959026 0x195436e499790ce) (w 0x19124ccc68506e2 0x251435b47618ec2 0x138c2708384928b 0x1226244848e9337)) (q (w 0x1a6a247c4f11141 0x1b2c135899d8cb6 0x268627688a2933f 0x268e009801702b5) (w 0x624d2c4f50fc5 0x54c00c48199032 0x202c450814f134f 0x12ba4d4c4f110fe)))) (q (q (q (w 0x22da4d5c36906d6 0x1aba4d6c8c509d6 0x245431149af8eba 0x14c4299863a9363) (w 0x45606681149367 0x1ff642787fd0031 0x191434d87370ec5 0x1a7a4dac26b0d37)) (q (w 0x137c1c2469f8cbe 0x26e63aa8752936f 0x6232ec65d0ced 0x193c352467782a2) (w 0x742327c6810582 0xdc24ddc8a71016 0x14cc31e49bd8da6 0x20b40e849bf8a62))) (q (q (w 0x1954342482d91c6 0x2740be4655837a 0x270607b817a8d0b 0x21fc33b49c3829a) (w 0x5344c846779016 0x9da405c15502a2 0x2740c049c58462 0x53400c49c782a2)) (q (w 0x8c42bf49c982a2 0x27364c786b09397 0x53c0bd49cf862e 0x1b963ae86e493a3) (w 0x1d5437c49d38e02 0x241e48386b28df3 0x38a4eac55b1335 0xcdc3e949d788d2)))))) (q (q (q (q (q (w 0x242c3ad49d98672 0xd1c485c64506b2 0x21cc19b87ca93b7 0x1f4419b887893bb) (w 0x1edc1a3884893bf 0x1f341a388f093c3 0x27962a7854093c7 0x62388c7110b85)) (q (w 0x275a3fcc7f9106a 0x144c3f749e78192 0x23224f5c7f313d3 0x4dc45949ed8a26) (w 0x8bc13d49ef8f8a 0x17341d7856093e3 0x250c0ba49f38b9e 0xeb41d985d093eb))) (q (q (w 0x27e632d873493ef 0x1f1446784c91165 0x14c41f485b093f7 0x1c7e3ae871e93fb) (w 0x1ccc31249ff8e86 0x86c18c47338b7a 0xd6a501c33d1403 0x159c3164a05850e)) (q (w 0xe1c2178474940f 0x282e27a87e69413 0x16ba506c7490e79 0x173413b83e904a2) (w 0x774465883b0ba2 0xbdc2a6890903a6 0x195c3a186b10c42 0x177c39c873b0cc2)))) (q (q (q (w 0x23244638513118a 0x22ca507c8cf0be6 0x284e0aa8a1189e2 0x1b143aec75d0e71) (w 0x17341f485ae942b 0x285e0e4820b0ba2 0x28660e281cb0619 0x12c425b83e1079d)) (q (w 0x2876030817c9437 0x287e1b3836b08e9 0x1ac24c6c98d06ad 0x1ce2510c73b0eaa) (w 0x177c39cc62f1302 0x26aa4c0c2bb067a 0x13a61ba837709d2 0x62511c7430c49))) (q (q (w 0x23ca512c10f0216 0x18444794a278b9e 0x14c42d74a29915a 0x185430888e89457) (w 0x22a430788ae945b 0x153c3994a2f945a 0x43c4d347338b0a 0x269e0bf817d019a)) (q (w 0x28c616e82e50651 0x18ac519c9b90e89 0x259418b4a358c42 0x241c17b4a3786ae) (w 0x241e15d821b04da 0xcbc030824f0471 0x204c5098a398652 0x28ee3a686469427))))) (q (q (q (q (w 0x28f60de80050cf6 0x188251fc215043a 0x284c5054a418a9a 0x1e4466890710da) (w 0x188a483c2ad04ba 0x25c3be4a138bea 0x241a521c1551016 0x13b4464490789da)) (q (w 0x188a483c907148b 0x18444d04a478906 0x283a483c9071493 0x29244664a0f8a6a) (w 0x9ac1408a0f1493 0xbdc35986590d32 0x241e2768079120e 0x282a39dc7550e75))) (q (q (w 0x110c50d4a0f89da 0x27c4598995029e 0x20ec27889a1013a 0x283c50dc4ed110a) (w 0xbe2483c9071497 0x292a510c5df1442 0x2682483c90703ba 0x13b448388c70c2a)) (q (w 0x292e2f988b0920f 0x18644d04a4d945e 0x241c2768855149f 0x29462f987f4920f) (w 0x2144529c613115d 0x1864308886094ab 0x1a541ac4a5594aa 0x191c0024a5784d2)))) (q (q (q (w 0x26e439846478c92 0x1cc62f985e08c93 0x8ea52cc14f1329 0x296e13f827d049a) (w 0x9fa52ec33106ad 0x296c52fc1b3036a 0x25964b2831894b7 0x2332530c33906ae)) (q (w 0x13b442a4a6389da 0x299e40989a694cb 0x268448384e909da 0x241e2768a1089d3) (w 0x11dc31144e989d2 0x13b42748a0a9423 0x29a615d831a89d3 0x1afa535c1dd04d9))) (q (q (w 0x1864429465f8cbe 0x184445f46bf929a 0x7742a1494d929a 0x6e4296851e94db) (w 0xaec197886c94df 0x19c2c04a71855a 0xd44d34a7380ca 0x10bc4d08a1108ea)) (q (w 0x19643a1873d0bc2 0xc5c35c86bd0cc2 0x13b440988850576 0x84418c46b9920e) (w 0x13b435c8a488e7b 0x265408789a08d73 0x13b4483814f02a6 0x18442f988cc9493))))))) (q (q (q (q (q (q (w 0x215452486b91342 0x1f144ca833d149e 0x5540a7815310da 0x4bc48384ed119e) (w 0x215235cc4ed1416 0x1844466861914e2 0x204c512817a9417 0x1ae427a87e71493)) (q (w 0x1602527c4ed110a 0x293c538c06100c6 0x13a430a861114de 0x293e4d084ed110a) (w 0x293c0c084731341 0x283c48386b9096e 0xf2451289a094eb 0x293c507818114ea))) (q (q (w 0x221440989070d72 0x15ea274c4e909da 0x84446586b98b36 0x1a64135826d11f2) (w 0x77417b86b30cb2 0x1b2a47cc4e91076 0x13b45244a4f8cb6 0x241c4d083690792)) (q (w 0x25c04f88f89493 0x18544638a6f00f2 0x19c0a7899506d2 0x29240aa886d0576) (w 0x233430c8855141e 0x28da47cc9a10c22 0x23e44d34a37866e 0x283c1b489a11026)))) (q (q (q (w 0x2926118827a91f3 0xd6c39aca4f0e69 0x23e647c8906949f 0x29d62f883310c7d) (w 0x28da53bc59b0c75 0x13b447c4a378576 0x8dc04f801891f3 0x28940bd8155029e)) (q (w 0x6d42d189a700c2 0x185453785810af2 0xaec2f14a258c22 0x184c30b851e94f3) (w 0x26de26e89b694f7 0x13b44424a7d895e 0x29fc51289a094ff 0x241c47c84e9141e))) (q (q (w 0x2896068817a91f3 0x2a060e5860b12c5 0x11d2541c4650c15 0x2a1600b848901f6) (w 0xb4a543ca810471 0x28e41958a898696 0x12e42f8863e9517 0x2a3e0ab84b0951b)) (q (w 0x1c8a4e6c9cd0629 0x95413d47238e6e 0x94c13d4a9184a2 0x7f413d4a93849e) (w 0x7f401b81f4952b 0x203a54bc27b04fe 0x9fa407c81309d6 0x182a409ca5b00ca))))) (q (q (q (q (w 0xf8c320863b05da 0x26b41e8837f07c2 0xf4630888f909d2 0xc5a4d6ca67141d) (w 0x13b44d64a5b8576 0x1afa1e8c06707a2 0x186453246bf89d6 0x21b4544832e935b)) (q (w 0x15cc2c1821b0c7a 0x17c432b87210ada 0x144c17c8a210d62 0x231c4668a0b1076) (w 0x1a454b84ed1192 0x186447c84e90032 0x3941dc86110c2a 0x283c0c0810f0216))) (q (q (w 0x1c82505c3d1135a 0x15cc35887218eaa 0x20040ee821b05f6 0x297c19785130ff2) (w 0x6dc410881d1052 0x26b45058011036a 0x604072810b021e 0x283c47c83b907a2)) (q (w 0x12da1e8c6110c2a 0x2652358c18108e6 0x2c4d349ad89da 0x1ac40a9814f135a) (w 0x29fc50783d1120e 0x1ac622f844887a3 0x26824d3c5830c81 0x197c18a43d187a2)))) (q (q (q (w 0x28862ad85ca9417 0x152a49ec93d04d1 0x13b44634a6783a6 0x21b44e4817a94ff) (w 0x5c00a800909da 0x27264d08a0f0216 0x2a2630886191515 0xcba545c4ed10d9)) (q (w 0x6dc407880102aa 0x5545444801941e 0x23e427489071516 0x200640083d1141e) (w 0x203e4d0825d1392 0x23e452282110436 0x231c27588b89393 0x1afe35f8854948b))) (q (q (w 0x283c544c10b02f5 0x13ac4a64a8b9342 0x195c35d8a69119a 0x291435f8a6b0d2e) (w 0x283c545812f029e 0x185430c83d100f2 0x203c4e489a10c22 0x1afe233864089d7)) (q (w 0x93c4b182511502 0x542758239039a 0x184447c84e9001e 0xb4a274c25d1342) (w 0x8e40aa8a390396 0x18640da8061047a 0xdac25b44eb8c22 0x29ac53f480f86d2)))))) (q (q (q (q (q (w 0x29a435d86570d2e 0x4bc0bd465794c6 0x1e44d6810f0cae 0x186453286110c2a) (w 0xf4448384eb1002 0x13ae12e88f9141e 0x12dc32bc47302f5 0xf44507805f00c6)) (q (w 0x2724274890709d6 0x1d3437644e99342 0x10dc376c6d309d7 0x13a450d480186e2) (w 0xf461e88a0f11f2 0x1e1a274c3b5016d 0xa2447cc845050e 0x23ec47c490784ba))) (q (q (w 0x23ee2c2863091f3 0x1c4a4a6c5850b81 0x13641c247138e92 0x2686231838492c7) (w 0xaaa4d6c14f0301 0x159c2df49c98396 0x15822b3c2670a7e 0x283e2e585cf040e)) (q (w 0x286e243848b0709 0x135c4b14a3988ea 0x1a6438a8566948b 0x198432c865b0e5e) (w 0xbec35786b30d6a 0x159e14581dd0a9e 0x15c232cc23304fd 0x2674134465b8e46)))) (q (q (q (w 0x1e6c3c980188cc3 0x1ace27889908d5f 0x1b4a35ac4f1116d 0x1b4e1b880051476) (w 0x1c5615782b91479 0x153c0ee87110a7d 0x18dc176860c8e23 0x18de22e850a8c1b)) (q (w 0xe120dfc1bf0031 0x24c0be47938846 0x298e27888529477 0x142a532c4f10f3d) (w 0x5fa53fc50f07ce 0xcba540c17d019a 0x26640de4a8b8596 0x14341d6850a9333))) (q (q (w 0x18ea54dc4db1533 0x7744544a9d88ca 0x228409e87c0953f 0x1476296851c9543) (w 0x18fa551c0d10225 0x193c0de4aa589b6 0x2a9e36283568c9f 0x2aa625b83e10961)) (q (w 0x188a555c41f0a19 0x17cc491c6451246 0x2abe4928500955b 0x127c558c6f90ebd) (w 0x185428f4ab38c8a 0xf04369451f8c22 0xd1c55343c18776 0x19c1e74aa7830e))))) (q (q (q (q (w 0xd5a55ac4b1095e 0x17a43054ab7868e 0x26c41ab4ab985c6 0x16be1f685ae9363) (w 0x15b255dc1550651 0x12441c24abd8b0a 0x15342e84abf8926 0x1e4e20e87929583)) (q (w 0x2b0e1df81370945 0x17442e582550b5d 0xe141f4857c958b 0xc9a563c3ad1266) (w 0x1e32564c2e305da 0x12a565c769030a 0x2b3605b80b30056 0x140a54aca9504fd))) (q (q (w 0x251417c4acf881e 0x2b460498176928b 0x1cdc3b1c7630c89 0x5c2373c4010dce) (w 0x2044fa4ad39286 0x2b5e20785bc95ab 0x191256cc4090a09 0x13043db4adb8ebe)) (q (w 0x1d4c3aa875e95bb 0x1d7e31587538c8a 0x18b236ec6dd06e1 0x248427f4adf8ea2) (w 0x197c3b3475b8eb6 0x20da490c6450636 0x247c5114ae18c22 0x1ada571c54f1447)))) (q (q (q (w 0x18c0be46b78da2 0x2b960d28aae8da3 0x142a573c75515b5 0x24bc3a34ae988ee) (w 0xfb41f48508925f 0x24de49b864495d7 0xdc2576c54f0a79 0x192431546d78dae)) (q (w 0x2b9c35d4aef8b7a 0x15fa573c3190d77 0xc6a578c2110772 0x1364257431b828e) (w 0x3940bf4af3878e 0x1b6e36d837095eb 0x19122cbc2490b2d 0x67c3db475b8eb6))) (q (q (w 0x1bb6376837095ef 0x12da37dc7070df5 0x1a41e64af982b2 0xc5a57dc57b0af2) (w 0x18ec4244afd8d76 0x2c06492850295ff 0x2ac63228ab10941 0x2c0e28684630a1d)) (q (w 0x29ba582c08102e5 0x6e428e4a6f86da 0x7ce0d981f28a3b 0x182a223c36b088d) (w 0x6e4290460b8a66 0xe461b383908a43 0x112a169c1b705a5 0x6d411b444b86d6)))))))) (q (q (q (q (q (q (q (w 0x8ee0da823a846f 0xf3211cc1b50471 0xdac22443cd86d2 0x7d60d981f48893) (w 0x18221b3c3670725 0x6dc16843938a66 0xb3e0db82ce85a3 0x8f2304c53312b9)) (q (w 0x14c42d6423d836a 0xf3e1b483ce8b5b 0xf4a1e5c3690795 0xda449943d386d2) (w 0x16c629885b09267 0x15822d5c5310b55 0xdac35845618a5e 0x25762998a828d63))) (q (q (w 0x2ae253dc1b914f5 0x119c3064a838a66 0x147e0dc851e8c1b 0x1562111c1ad0445) (w 0x14ac30045598a4e 0xe361af838c8c03 0x8921e2c3610789 0x6bc1604225835a)) (q (w 0xafe0d782be8583 0x16620f1c1ab03c5 0x14a42ca45998a52 0x10de1b184368b2b) (w 0x88221cc3630871 0x6ac0f34221835a 0x7960d581e483cf 0x145228bc1b10a2d)))) (q (q (q (w 0x6c428c45158362 0x63e277818e8a33 0x2a5a32cc09d0cb1 0x6b451f4a5f94be) (w 0xf061b083c0947f 0x12543c1b5150d 0x194c00246518ca2 0x192e32580048ca7)) (q (w 0x6f2002c64d0009 0x19f40de464d8cf6 0x19f633f81bc8cf7 0x6f233fc6810379) (w 0x1aac16d41bd8d06 0xb6e35682da8d03 0xdc2341c6d506e1 0x1d9c32243718db2))) (q (q (w 0x1a063aa86808c8b 0x19a216dc74905b5 0x1c1c33946698e6e 0x1aae3a6870a8ce7) (w 0x19b2356c74d0dbd 0x1d34343466d8e9a 0x1a363a6868c8d0f 0x19ea325c74f0c95)) (q (w 0x1d3c341467b8e9e 0x19f63a0867c8d07 0x1a4236ac7410dad 0x1cb400246918e5a) (w 0x19fe396867e800b 0x19c21b8c72d06e1 0x1bfc37046718dfe 0x1b6637f86f08daf))))) (q (q (q (q (w 0x1b6a328c6ff0ca1 0x1b0c33146db8dfe 0x1aa636186a88cc7 0x62329c6c30ca5) (w 0x70c00c41b38366 0x6e60dc80188387 0x620d4c1a90031 0x6dc00c41b5836a)) (q (w 0x7060e08018836f 0x62361c8050031 0x1f5c00c46df902e 0x1bc640e80188dc3) (w 0x6237fc8290031 0x1ed400c4707904a 0x1cb641080188e17 0x74200cc76f0031))) (q (q (w 0x440e8400b8016 0x5600a81d08023 0x145a0e8c80703a1 0xd9428a451786ca) (w 0x14661b285188a2b 0x145228bc5250a2d 0x149428c45158a4a 0x1cde44588188a33)) (q (w 0x14823a0c36d0a39 0xdb453d45218a5a 0x1d3622f8a828e93 0x147a306c5330c19) (w 0xdb40dc451f86da 0x6a640181a88373 0x1b7a1aec35d0d85 0x222c0e846c39112)))) (q (q (q (w 0x1b7e3f086e083a3 0x1bfa370c88f0de1 0x225c38346f19136 0x1c1e3df870a8dff) (w 0x62385c8930e59 0x15842e840198ef2 0x1cb65158255038a 0x6da3a7c91f1261)) (q (w 0x20e23aac0110016 0xefc252476789e2 0x1ed619b83568edf 0x2aca3ebc6f915b5) (w 0x154c4cc4805877e 0x19411c48078aa2 0xca41278238902f 0x3c06a8819865e))) (q (q (w 0x208648f86c4903b 0x5f2353c6510d4d 0x20a603c8825825e 0x128c03c88250fb1) (w 0x261c37d83fd1586 0x20961df87630eca 0x172c2e882551455 0x29ee12c85ac9263)) (q (w 0x16f2541c3450ca9 0x13245614937926e 0x104c4fc85c0952f 0x2ae603082389567) (w 0x1892583c82106b5 0xa042a6835b122a 0x1fe2584c5cf0b96 0x2c2e00880150016)))))) (q (q (q (q (q (w 0x5fa586c4130b81 0x10bc2584b0f80f2 0xf7c2574b11825e 0x2c561c583fe9627) (w 0x128c1e0c4350781 0x18ba58bc4f10942 0x13c44f0c9e10ea6 0x17cc26b88390972)) (q (w 0x13844248ae1108e 0x2c6641a883f070a 0xd5a58dc6cf06ad 0x15943154b1d9042) (w 0x15964dc849f0bba 0x18fa482c90506ad 0x9442d84b1f88be 0x2c6658c850a9643))) (q (q (w 0x6ca591c5830b79 0x121c41b4b258066 0x20d441f83851632 0x2c9e1988b1c9633) (w 0x2ca62ca86db0e51 0x18544204b2b8496 0x19ec38c8558965b 0x2cbe21685088e33)) (q (w 0x2af2598c09702fd 0x17cc289874713fe 0x2cce0aa84b293ff 0x2a1654281050ff1) (w 0x2cd62c985911331 0x2cde0a9814f0ff1 0x8da59cc3b9095d 0x167c2e64b3b8642)))) (q (q (q (w 0xd6c39a85c2967b 0x17c42f98afe8e6b 0x2cfe176864095ff 0x2c625a0c2ed0c15) (w 0xab41944b4394fe 0x2ab44234b45825e 0x17cc23b8922968f 0x2d2e57088471693)) (q (w 0x2d0631d8b410c81 0x2124271850d07d2 0x2c641bf8ae11696 0xf842bc4b439686) (w 0x15b412185989697 0x2c2a5a7c573169b 0x1bb421c4b0b907e 0x2d4e570884696a3))) (q (q (w 0x1d6a1c6c0230719 0x175c491475b881e 0x10c436a8727169e 0x2b6c39083bf100a) (w 0xefc289856c96ab 0x160c2cd884316af 0x2d6e56e883a96b3 0x166c2e5854d0c49)) (q (w 0x10242028b551086 0x244c38284ff0806 0x20cc41e87610eca 0x2d6c3ad88451092) (w 0x2d5641c883b16a6 0x173c5adc28106b5 0x140a5aec5030806 0x2d862078b5f95ee))))) (q (q (q (q (w 0x4bc03c8b15162d 0x13f43ec897512e2 0x21145ac8b5d0326 0x1c1430a884116c2) (w 0x1b3c37c87210dd2 0x20f43228adb0eca 0x1e5423c847f0fee 0x20dc41c8add0906)) (q (w 0x211a27ec84916a6 0x13f45aa4add8c22 0x195439544fd9076 0x2c5e57b8aae962b) (w 0x2c2a54ec4631539 0x2d02151c2a50546 0x6941ab4b0b953a 0x2d662ab862096ab))) (q (q (w 0x177c310854f0a29 0x1c345ac81bd05ae 0x18bc2c985910db6 0x26e423f84790c56) (w 0x2b6c3ad8a0d1226 0x18aa3adc5f30ec2 0x17cc3ad8b638b0a 0x1d6e56d89b9097e)) (q (w 0x13f624b84f709f9 0x20f441987f70eb6 0x1d943828b608eb7 0x2d960fc81bc96c3) (w 0x16525aec59b16b9 0x92e315862f0496 0x1c9c5ae88490be6 0x2bdc28184050daa)))) (q (q (q (w 0x1b3c4228833107a 0x11fc56d89b90c8a 0x165257bc84308f2 0x5b44ba45958e4e) (w 0x4bc1df850307fa 0x21042898b4e92eb 0x2d3e56d87210c2a 0x18ac2c18a410b95)) (q (w 0x244c4228b4f0be6 0xefc56d89b90ec2 0x100c20286d50e4e 0x2bdc1df84a312ea) (w 0x11fc23c84830f2a 0x1d6c419883d106e 0x1d9438286fb0dd2 0x12fc27e475b962e))) (q (q (w 0x172a27ecb530eb6 0x17323adc3a9074a 0xfea1d7c5cf075e 0x10aa1c6c3fd071a) (w 0xdfc2e585cd0546 0x187c2a68b4106f6 0x190431d85f105da 0x25d61f183ce8547)) (q (w 0x135636a86fd09a9 0x177c2ee80c5086d 0xfec02983c48dfb 0x18445a343c587fe) (w 0xfc01c4af7906e 0x2cdc0878097071e 0x150c0b981d30fb2 0x10441f883f30ee2))))))) (q (q (q (q (q (q (w 0x1354097819f0a0a 0x17d41dc83bd0966 0x210428985dd0ada 0x10ec1c283950c2a) (w 0x16944218ab5085e 0x20d415185830b36 0x13dc419883d107e 0x191433c88370972)) (q (w 0x1d844898a0d0e26 0x1d943828adb0e42 0x13f441c8af71092 0x1b5c1c6403f8baa) (w 0xf5c14781bd0a9e 0x155c2aa819f09aa 0x2bfc2c185bd0b82 0x20cc41e89230bee))) (q (q (w 0x27e437484b90fee 0x1c1420785050ec6 0xfc4228a130eca 0x13f457b87611226) (w 0x188201fc83715ba 0x2cb428983c50a6e 0x20f436a86e309f2 0x133c23f84791066)) (q (w 0x244c37486fd0be6 0x13ac3b08765141a 0x20f426785f3137a 0xa8e23c847f1066) (w 0x165a1e2cb2d106d 0x153c2de85c307ba 0xf2459d84b08a6f 0x15e42bd845f049e)))) (q (q (q (w 0x166c53b8b410c82 0x20f42b18537108a 0x29bc42484b91066 0x297431f45978a6a) (w 0x13ac37e86d78be2 0x144c419883d137a 0xf741eb856c8dc7 0x191436786e28ee3)) (q (w 0x1dc44218761141a 0xf142cb88430a26 0x2b6c3b1872113f2 0x12e42ea82a31092) (w 0x11fc27e8839106e 0xfc27c84fb08f2 0xfe41b8611108e 0x1ca412542a3962e))) (q (q (w 0x10145af424b8db6 0x20cc41e85630496 0x17cc2d9847908fe 0x162c37686fc8497) (w 0x18ac12588430a26 0x1d9450689b90e0a 0x1854420876115b6 0x20cc41e88470be6)) (q (w 0xfc308847908fe 0x92e15184fd106e 0x1904190824f046d 0x2a1423a43c58962) (w 0x20d41e289b70eb6 0x129c5a043c5907e 0xf1c1e483c50876 0x185453785790af6))))) (q (q (q (q (w 0x163c2b643c58b36 0x8822cbc64d077a 0x15b42b9858f00a2 0xdc420283bd07fa) (w 0x1bf415d86ef0d22 0xef6419883d0bbe 0x191a2c7c5971379 0x25143fc82bd009a)) (q (w 0x20cc07280fb020a 0x12a45a045978fee 0x2a1c2b6832f0b06 0x191c418804d0786) (w 0x178c15682bd0576 0x165c23a842f0876 0xe1c1c581d90b1e 0x18742fb853d0a7e))) (q (q (w 0x144c30c882f077a 0x1c8437486151082 0x2b6c3b28713141a 0x211c1e288430ec2) (w 0x1fdc419883d107e 0x20dc23c847f08ee 0x20e415184830f2a 0x1844125884909fa)) (q (w 0xfc5b0424b906e 0x2d8a01fc24b108a 0x5540bd424b8be6 0xcbc1a682388547) (w 0x18fc2f48328877b 0x13f616f82d2878b 0x165e197858f8656 0x17a61d683b312cd)))) (q (q (q (w 0x1a4625980d50891 0x242a371c7930a19 0x12e44f046ed8672 0x1d6e06b881c8ddf) (w 0x8b42d847d98892 0x142a3fbc5810af2 0x142a3fcc6e3090e 0x211c01f883b1692)) (q (w 0x211c2f986ef1092 0x122c4c446ef9092 0x1844377481d9686 0x156c49846ef906e) (w 0x10bc2f0483186f2 0xfa41bf8b40907b 0x278654c850d1632 0x27e44218b2315f5))) (q (q (w 0x100c2a78763104a 0x143c422884114de 0x20dc245881d0c2a 0x138c26d87b71072) (w 0x20d44f084b91336 0xfc41d86ef107e 0x1bbe2d28b40807f 0x3543dbc3cf0965)) (q (w 0x207655a8449001e 0x20962f883311549 0x38a01fcae1007d 0x31e095812d018e) (w 0x2c8236bc6d71245 0x20d62bc858107da 0x20e633e868f0445 0x240241dc28106b1)))))) (q (q (q (q (q (w 0x12ba41fc46307ce 0xce41ab46918d22 0x210e19c83589083 0xc9c19580d305a5) (w 0x193434682209203 0x1d8450685dc93c3 0x1a44499850c9427 0xf0621883c0950b)) (q (w 0x18fa4c6c98d0c5d 0x3ac0b84a8784b2 0xfb41f184ae95bb 0x2bde165832895c3) (w 0x193257dc5a70c79 0xe1257fc5190d56 0x94411b4b178b3a 0xa5c33d86a09633))) (q (q (w 0x17e415885de852f 0xe142d08b408d43 0x2c862f9862e8b43 0x2c8e14782930ca9) (w 0x2cb62a981d90a7d 0x172a59bc3e11341 0x2a741c24b3b87c6 0x5f22f4c59b0bd2)) (q (w 0xf8c3964a9d80ce 0x2cee59d89308e5b 0xcba396c72d141d 0xc7c2584b43859a) (w 0x2d2635282be968f 0x187a5a7c39f0a79 0xdfc3774b538e86 0x18ec1f48a7a8ddf)))) (q (q (q (w 0xdfc2d64a7b8c7e 0x18942dd835a96bb 0x1c1448986c50a0a 0x2d7e3b28761123e) (w 0x5ea5b0c5f31361 0x266c2d04b638212 0xafc35486dc8b43 0x2da64cd850a96cf)) (q (w 0x170a5b5c4db0a19 0xcaa5b6c9f9081e 0x9740514b6f845e 0x2dce118832e96e3) (w 0x256a28dc51b0b01 0xcf43184b759042 0x2de6108827a96ef 0x2cd25bdc3bf0945))) (q (q (w 0xcba59ac5550aae 0x120c5574b7d846a 0x4fc0a1865296ff 0x2e0e1a083569703) (w 0x2e1614182850c99 0x2e1e19c89651085 0x2e260a081450ca1 0xd5a5c5c3db0b31)) (q (w 0xa140de4b8d8666 0x55425b4b8f8506 0x2e4e16f832e9723 0x17cc2ee4b958656) (w 0x2e662088772972f 0x9ea5cdc09904f9 0x8c41954b9d8542 0x2e8616f863e973f))))) (q (q (q (q (w 0x9da4b1c46312c5 0xa8413e4ba38476 0x2e9e1df8572974b 0x2ea628e85ef0c35) (w 0x2eae0a8814d0ff9 0x16042bd83e30799 0x2ebe1668328975b 0x9da5d8c20103e9)) (q (w 0x34c1934bb383da 0x94c2e74bb58656 0x20bc04d8b98976f 0x4dc27981729733) (w 0x2eee4db84b09773 0xb4a5dec2bb0bbd 0x160c2e04bbf85c6 0x33c01881b69783))) (q (q (w 0x71414d89f29787 0x14fc12f856e978b 0x27e449587230b7e 0x253410d893c978f) (w 0x2f2655e88ce927b 0x26b23abcbc70ead 0xb7c1a849ad8216 0x29a61088a68978f)) (q (w 0x27425e5c0cf036d 0x8bc2cb49d18216 0x6d40d9827e979b 0x2f46087817e979f) (w 0x2f4e19b819b06b1 0x29625eac1a11231 0xfb42d84a5982a6 0x160458c857897af)))) (q (q (q (w 0x1e7408586ae9633 0x2f6e19b87c097b3 0x75e0ef81d71479 0x15fa5eec5130bb9) (w 0x1cec2f04bdf8b06 0x1c4614587108bc3 0xbda5f0c69f04cd 0x1a541334be38576)) (q (w 0xd942928a3c8d2b 0x1b144d782f697cb 0x2fa612c85b097cf 0x25e25f5c2871085) (w 0xca25f6c10d0212 0x117425943bd877a 0x44a5f7caf90892 0x18b25f8c007001e))) (q (q (w 0x11742244a339466 0x137458f8bba97e7 0x99a26ec80f06f6 0x100c5604b1f83a6) (w 0xabc19d83149583 0x2fde064817a97eb 0x23025fcc5a90c81 0x2c5a5fdc8bf0be6)) (q (w 0x28f258bc5cf13ee 0x177a035c06b00da 0xf8c2c0406d8a26 0x104c2e14a3d8af6) (w 0x1a6e34d826c97fb 0x26d25ffc09113e9 0x104c3bf49b583ba 0x300e1a387c49803))))))))) (q (q (q (q (q (q (q (q (w 0xf1e1e384d90965 0x15ea602c1350f89 0x103c1fe4c078b3e 0x15ec5f4832a9813) (w 0x282c3224be9947a 0x19443494a0b8672 0x2c3784c0b8442 0x5fa606c8df0022)) (q (w 0x304607e8c0f813e 0x2c92609c14f1381 0x2c9613d827700be 0x12e4264864110c5) (w 0x305e0a8832a982b 0x30661958bb51649 0x11742254c1b844e 0x4436f4c1d8952))) (q (q (w 0x1fac00a87eb0016 0x18f4233860a983f 0x28cc3104c218c82 0x17441f48a2a9467) (w 0x5340c04c238b9a 0x27c0e14c2581ee 0xb241944c27813a 0x30ae07f817a9853)) (q (w 0xc9a616c0d7096d 0x7fc13b4c2f85ca 0xd3448042038406 0x111e22e84469863) (w 0x30ce25b8aa9079d 0x1afc3054c3581ae 0x2a1e543863a8d7f 0x15ea5e2c5a71789)))) (q (q (q (w 0x60261bc2290b46 0x2a4c1954c39813e 0xb746174a93844e 0xe4e35f8392985f) (w 0x1afe25f84c10fa5 0x21b40a8814d1329 0x7342cf89f29877 0x10ae1bf842a987b)) (q (w 0x1e7a61fc4830f19 0x1e4c2e84c418906 0x31162cd85cc9887 0x5f2623c3bf07f5) (w 0x19452f48139026 0x142c23b86249893 0x2a260a68a889897 0x27c04d809d0031))) (q (q (w 0x30e60878c38989b 0x6d4627c4431865 0x8bc0aa880f1872 0x10442824c398462) (w 0x314e0aa832a98a3 0x315651882d30651 0x230262bc0690369 0x316635f87c309a6)) (q (w 0x316e3c585f30f11 0x5440be80610655 0x142c53f84e698bb 0x5f45e1832898bf) (w 0x3186289885a9787 0x2bc05a83eb00ed 0x2f0e62e8bc287d7 0xcba631c3ed0b59))))) (q (q (q (q (w 0x2f2c0bd4c65836e 0x31a61188bac98cf 0x30ca5d4c60f1751 0x139a635c00f144a) (w 0x27ea636c37906f6 0x31b454c49fb98b2 0x8c4307851c98b3 0x2ebc06a8bb50bde)) (q (w 0x16143f7451d802e 0x18f4631863e98db 0x2ba2637c2e918c7 0x12a42234c718972) (w 0x2e6e0f58b9a888f 0x89c11781b5183e 0x2540d94c738fc2 0x31cc13d82770132))) (q (q (w 0x25a43f24c738fc2 0x1fac3f084b90992 0x2f9e5f3835498eb 0x31de20f84250709) (w 0x31e6018803704f9 0xf9c4cd89b709c9 0x8a460344e588ce 0x10ae1bd842a8453)) (q (w 0xa2463dc54f0b7d 0xdcc3c9883098fb 0x7401d483186f6 0x2ac28283ff0746) (w 0x2cfc53b401d8822 0x1394320403b8b36 0x1e413d40ab8c7a 0x13963c985088747)))) (q (q (q (w 0x2cfe56d86f916f5 0x24da63fc4270709 0x13c18c49378b0a 0x86c48e892904d2) (w 0x320e10d856e9903 0x2c1a642c4bf0fc9 0x24b43b14c87834a 0x18643ce492d8a26)) (q (w 0x9644f94c898f2e 0x120c3ce4c8b839a 0xdfc2164c8d9146 0x32462848c8f86f6) (w 0x23c2649c37b06cd 0x18644bc4c95877e 0x32660308276992f 0x9d6108807904e9))) (q (q (w 0x1f8a64dc3b10091 0x8cc49a4c9d8c32 0x326664c827c926b 0x327e1bc8abf1311) (w 0x3286103820104f9 0x27c256ec18315b9 0x8bc5e54ca3813a 0x1f9a652c3290656)) (q (w 0x254e4a9876d034e 0x1da653c40f10bd 0x8442bf405d80ba 0x32ae50d850e9953) (w 0x32b636e80850ca5 0x2612657c6070709 0x258a4c2c337033e 0x3f43fe4cb18916)))))) (q (q (q (q (q (w 0xdb42904cb381ee 0x1d2629687488a43 0x307228fc52d0a3d 0x14c42d74c1d81aa) (w 0x2fb60888bec8b5f 0x32ca59bc369166d 0x543aa4cb381fe 0x32d607e8b308eab)) (q (w 0x2b0a5e2c1cd1789 0x13d45824ac389e2 0x2a5e2788a96960b 0x2f92279c4f3129d) (w 0x26ac55a494f8362 0x2d461b18b5097cb 0x1372605c1ad1815 0x71461e44dd8706))) (q (q (w 0x31ae0a78c6a987b 0x75a59ac5271669 0x149c40341d78356 0x20764d5881c900f) (w 0xf3200ec4ed0039 0x32de2bc857b00d2 0x30223aac1d10ea9 0x13b45674c0989da)) (q (w 0x1476166851c959f 0x20125e6c00f1799 0xcdc485480589e2 0x32ee12885ac9973) (w 0x56e003800902b5 0x21ec65ec3471319 0x3306289853e997f 0x1daa661c4110f15)))) (q (q (q (w 0x94411d4cc58822 0x28aa663c2771932 0x1c3c28c4a2b86f2 0x332e1ef83cc9993) (w 0x1732666c14f16c5 0x27ca667c52f0a62 0x1582668c1f103d2 0x153c4754a2b9456)) (q (w 0x3356260877c99a7 0x228a66bc6191159 0x11745974cd98c32 0x8da597c37b06fe) (w 0x8de2bd857900d2 0x16c266dc09b02fd 0x23a22d8c57b147a 0x153c4724cdd8a9e))) (q (q (w 0x338600a8bce99bf 0xca2671ca4b115d 0xe4c57d4ce5819a 0x136c32043938b4e) (w 0x237c2f988e299cf 0x264c2f98c0c99d3 0x33a40058011002a 0x33ae118857a981b)) (q (w 0x2c00880150371 0xb0c3aa4ced8a5a 0x33c600a81b299df 0x23ca679c4130f11) (w 0x278267ac8f50be6 0x19fc3604cf78482 0x1b0606b83288cff 0x57267cc157151e))))) (q (q (q (q (w 0x19e5da832b00ce 0xca267dc54f0c41 0x3062616c157185a 0xdd43fb4cfd8462) (w 0x194a3fbc36d06d2 0x2b3a098c1330262 0xf2457c4cff8e0a 0x23ec324894c9a03)) (q (w 0x25364fc894c8c93 0xc9a037c06f02cd 0x185c53742cb8596 0x31be0e58c6e9a07) (w 0x1d363a68c1d0c7d 0x318c6108b5d0c15 0x19e255806696bb 0x177a682c5830b7d))) (q (q (w 0x9542bd4d078e76 0x28ac6114d098b62 0x342e1dc84b69457 0x2c923a9c7531641) (w 0x1d5c3164d0d82ae 0x1d5e2c285f30a9e 0xca2687c2bb05f1 0x143c1e84d118696)) (q (w 0x54c36884b69a27 0x1e9451c810f17b2 0x195a368c79d0f36 0x13d43c786d10952) (w 0x136426b8385074a 0x29943cd83d10f4a 0x1e7450d8d130f3a 0x1e941e88a6509b2)))) (q (q (q (w 0x43c5ec46578f36 0x267e4cf83548da3 0x1e9400880150d5d 0x1c2a51cc7a50016) (w 0x235c00a80110016 0x5400581b494cb 0x345609a87c297b3 0x22e268bc17309e6)) (q (w 0xefc4594d198a26 0x34560a38d149a37 0x34760e9821104ed 0x1eb268fc0eb0f39) (w 0x2dfe1e888cd16fe 0x1c1c4ca84c11321 0x6740cc87689a43 0xcc11d827a9a47))) (q (q (w 0x51c3d84d25800e 0x13c46234d27827a 0x1dbe278876e988f 0x62694cd1f10a1) (w 0x2c3704d2b8022 0x34b64698011002a 0x1a76134869d07f9 0x31f25f0cbe10c89)) (q (w 0xd5263ec289149e 0xa0468246958d2a 0xc5c02a82229a0b 0x4140da4223862a) (w 0xe842ac4d2f81f6 0xec405680489a63 0x21740ee88e49a67 0x2e724a8c26b12a2))))))) (q (q (q (q (q (q (w 0x7ac13e4d358136 0x1fe03f87e29a6f 0x2bfa69cc40f1159 0x18c412485f30bfa) (w 0x13ec1ab4aff8c5e 0x2b6c36789b915fe 0x132c36d44fb8c8a 0x2a0e1a08a8295ff)) (q (w 0x5ea5b6cb6d0ec5 0x96460c4bc39786 0x34f6591873e9a77 0x34fe26784cb0db9) (w 0x2b626a0c3c90b01 0x133c57f4ad988fe 0x88c0dd81e495ff 0x343c15d8be3004a))) (q (q (w 0x7920ddc929135e 0x338c5de4223804a 0x11444004bbd915e 0x26c0be44998932) (w 0x350e04d89a49003 0x796326868703c9 0x27c26a2c23304f5 0x1c8c2b749f1812a)) (q (w 0x17bc2bb84b69a8f 0x50c3234577888a 0x165633e85948287 0x26ea33ec4290b9d) (w 0x2c726a4c29f0536 0x6ea277c4ef0326 0x154328868b0d26 0x1a2e0c387c08377)))) (q (q (q (w 0x269448f86c506ae 0x21a46a5c7e30672 0x2ec01281ba9a9b 0x343c5f18317062a) (w 0xd5c36289af1252 0x1ac05441bb8576 0x2cb429e83f50716 0x173c288861d0502)) (q (w 0x17f42c185ef1612 0x18c43e087930be2 0x12c425c84d7131a 0x25e44d480b9088a) (w 0x350c04f809d0ef6 0x229c452887d00f2 0x26e4481887f1012 0xf4436586690d8e))) (q (q (w 0x1ae1ab86c5123e 0x5f452f812f0e79 0x24a403580a982fe 0xd5c362891f091e) (w 0x22a44348d4d0672 0xa545fe406b90a2 0x1dec04d80a887eb 0x1ac456854f07ea)) (q (w 0x1b14365892913f2 0x22a4434833906ae 0x66c3e0406b9a9a 0x26c39ec77b0bfb) (w 0x256c1408c789613 0x334362823312f2 0x5fc0be892914be 0xce40358b090152))))) (q (q (q (q (w 0x25e2054cd4d10d2 0x297c01b8bfd80ca 0x5fc0be80cd1026 0x3534054806b1612) (w 0x10443bd406b8c1e 0xc545038bbc8153 0x1b1c494875d1372 0x21f40dd83570d8a)) (q (w 0x22bc15d83391012 0x343a0ddc627149a 0x5f4072812f139e 0x9740dd8b0902fe) (w 0x14d445782bb0672 0x21a4428806b0c36 0x123c48f406b9a9a 0x9ec63c8bfc8377))) (q (q (w 0x1e45bc4813819a 0x9f24e7c1730632 0x1aec4e74a0780f2 0x323449346bb9286) (w 0x22824a1c8a307a2 0x3c432349cf8992 0x9e61088278949b 0x5ec0be809d1795)) (q (w 0x20ec13d4b799822 0x24a461380650d8a 0x34c18b82cf12f2 0x21fc5bc8c11025e) (w 0x21a419c806b055a 0x27c08942cf9a9a 0x4bc0bd817d019e 0xd5c3628929062e)))) (q (q (q (w 0xce403582ad059e 0xbe2167cd4d10d2 0x39418b86bd1316 0x2c240be817f025e) (w 0x1ac1568851059e 0x1ae6a688690672 0x2902167c55d1889 0x1af631d85cd0be2)) (q (w 0xa743658ab30ef5 0x160c12a89bb06b6 0xa0431f86410c0a 0xa044d28b069567) (w 0x4d419b86ba9613 0x1f8c4d288690f82 0xf4458e46bb9612 0x2de61d789b69613))) (q (q (w 0x19325fec0331761 0x17c441e4d4d8d0e 0x1aea41ecaa50962 0x25ea345c7e30d16) (w 0x1aee0bd817d01ee 0x204e0bf881302f9 0x1f024bdc14b1241 0x32e614088691972)) (q (w 0x32e46a7c50d07a1 0x160c63d88ad0b92 0x22c4307863b1152 0xd6436589f900d6) (w 0xa0443487c1066e 0x22bc129834f05da 0xd64362892914b6 0x21443e083370502)))))) (q (q (q (q (q (w 0xa7c45642ed90d2 0x95455989bb1973 0xbb431f86410c0a 0x1aec0978a5b115e) (w 0x1ac45888511822 0xd6436289290d16 0xa0443487c1066e 0x14342488c769567)) (q (w 0x354e4518d518a16 0x2acc2fe819f0ef6 0x2ace3e0887f114e 0x9544dd8c7b1971) (w 0x190445486050b06 0x32e6140860f0c7e 0x5f425880311545 0x2a860978aa102f6))) (q (q (w 0x296c1768cb9115d 0x1a2c03588b11542 0x1b2c4fc86c51252 0x1e740cb885106a6) (w 0x21a43e083371566 0x71c0fa42ed8502 0x9646638d25069e 0x1ac45886bd0b36)) (q (w 0xf4432242ed85da 0xbb458d874a86a7 0x183c43487c1066e 0x244c625835285db) (w 0x153c1ab86c90d9e 0x183c45482ed115a 0xbb643487c1066e 0x1aec09789a915f9)))) (q (q (q (w 0x2a8451b43539822 0xbb445782bb06a6 0x1f0419b868b10a2 0x139458442ed90d2) (w 0x244c310854f115a 0x26c41ab84770d92 0x18fc45485f10c06 0x22c443f88a70c1e)) (q (w 0x21a43e0833700d6 0x4bc41e435385da 0x247c52d83d1091e 0xd5c36289290eba) (w 0xbb41a988af0576 0xcdc03588b110a2 0x1e72176c8690f82 0x65c0cf877b1aa6))) (q (q (w 0x21fc45382ed0bfa 0xaec57e42ed8f82 0x25bc5f8815e86a7 0x336c212817d019a) (w 0x21fc453899b09b6 0x26c176806b1162 0x2c6c384468b8d16 0xf44451819f0a06)) (q (w 0x173c1d784031336 0x1f0425c887f114e 0xd5c67f86cc8d77 0x261415080a88d7b) (w 0x228c17684b907a2 0x34e414088690f82 0x12e41e888a3130a 0xa0443487c105da))))) (q (q (q (q (w 0x6ee0dd86c4907b 0x136c345877b17a6 0x1ac4588281107a 0x20f643487c105da) (w 0x174469285471761 0x100c2cd85a7198e 0x1b3438285030d76 0x67c35e8357115a)) (q (w 0x1ac45883d11146 0x1f0419b82ed0972 0xd5a35dc83d10d2 0x1a2c3bd819b0376) (w 0x1ac45886bb09b6 0x21a43e0833705da 0x6ee2608b0080d7 0xbb64348d4b1161))) (q (q (w 0x9b42a1821b0a31 0x19b4079801f004e 0xabc15c8b850d56 0x77417b82fb17c6) (w 0x2ef427d8aac8d17 0x22942b1860f115e 0x283445183391012 0xf444588b750ec2)) (q (w 0xaec51744fb9152 0x22ac10d8a0b0d77 0x2d54345828509f6 0x1c4c19c88a30d9e) (w 0x191434f86b70ec2 0x2dd4452880902d2 0x20dc17683d11162 0xbb6434885100d6)))) (q (q (q (w 0x193438685191659 0x84c00f86470ca2 0x240c13382fb0432 0xabc15c891d135e) (w 0x2f9c4cf86c50576 0x13ee0ee833912b6 0x10a45818b170a1d 0xa2414388ad0ef6)) (q (w 0x146643f88a70502 0x2ec38782190ca5 0x296c28a831503b6 0x2ef415d8be31a1e) (w 0x1af6404887d115e 0x1af441ec60f1151 0x1b144d789290eba 0xbb428c84fb12b6))) (q (q (w 0x158c43e88a51012 0x1ac41b88b10672 0x201a27dc86910a2 0x17ec31286310b16) (w 0x248c3a18751055e 0xabe19c891f1416 0x27dc2c5c3ed0709 0x96c2d745fb8b9e)) (q (w 0xecc1da85d3016e 0x11dc157848f12c6 0x2c0c371850f0972 0xa1c141877b0852) (w 0x2584456895f0502 0x2024453887d03ba 0x22ac10d88b110fe 0x163428b8c8284b7)))))))) (q (q (q (q (q (q (q (w 0x191c328864d0e1a 0xc545fa82bb0572 0x754494871f1902 0x256c4af86c503b6) (w 0x1b8a157c21b0672 0x10a42e78b030b16 0xa1c456877b1062 0x22a415782810512)) (q (w 0x21f427d88ab04b6 0x21fc40488a7114a 0x22c4176883710a2 0xbda12dc86900d6) (w 0x75417b42af939a 0xece10d88aa85db 0x193409fc13f0285 0x13ee0778a4c8287))) (q (q (w 0x2cb228bc47f09fd 0xae438a86531992 0x162e0cf87c08573 0x311445645d386ae) (w 0x191436785d28d7b 0x1f8a2e9c8a307a2 0x116430048318326 0x1a2c2418a4715ca)) (q (w 0x1c5432a80850e7e 0x9b4133801f050a 0xbdc17d8be30622 0x1a7c35b89130e26) (w 0xcd40ee86450ec2 0x174c41e868b8666 0x96c31383d11146 0x21a4428806b106e)))) (q (q (q (w 0x1cfe43e88a51012 0x10dc328821912f5 0x177c2f185f5017e 0x20f636c8adb0e76) (w 0x250c49f8b8b0ae1 0x194408b81a500ae 0x248409f80bb01e6 0x1cac41e85150436)) (q (w 0x193432a86710d56 0x2f8c17681db037a 0x251439086cf0d6e 0x22bc15d8adb0c8a) (w 0x229443e868b0e7e 0x1ac41b88511012 0x228c1e8825b0c4e 0x21a42e98333066a))) (q (q (w 0x15342a786bc8ba7 0x9c13585410502 0x17dc2ef468b803e 0x1af638681bd0a2a) (w 0x1cfe04580850ca1 0x10a441ec59b0b9d 0xa2414388ad0ef6 0x1a2c17d49438502)) (q (w 0x24744d789030572 0x1a5436282190426 0x21f4455894306aa 0xae60ee8809114a) (w 0x143405a83b51335 0x21fc45380790a1e 0x3940bd87e28d17 0xbec1ab812f02d6))))) (q (q (q (q (w 0x263c4c586c50632 0x29ac34b8699123a 0x22b43bd84290d16 0x1a541408289050e) (w 0xae60ee82b90436 0x2f9c15789430765 0xabc15d82b8855f 0x10a428642b983ba)) (q (w 0xae65ed82b88633 0x20dc12d85d30d76 0xece434885100d6 0x84c32886bd145d) (w 0xc5c18a80bb0432 0x26bc494875d05f2 0x22ac4a183550d8a 0xae440488a510fa))) (q (q (w 0x84e15781d503b6 0x10a42e889d50a19 0xa2414388ad0ef6 0x24a436283550502) (w 0xecc109821b062a 0xae4454887f114e 0x1ac41b825b0ba6 0x1f8a035c86910a2)) (q (w 0x2f6c03542139a52 0x118c2fd406b90d2 0x96e309806a8433 0x5dc568809712f1) (w 0xae615085ce855f 0xece12682550afd 0x25e22e9c42118fd 0x32645d1468b98f2)))) (q (q (q (w 0x173c1d780aa8d2b 0x1b143da87c08d2f 0xf4434cc869123e 0x250e07c89788d77) (w 0x188431284570c01 0x189658a85988c03 0x256e2ad84270ba1 0x19541ec872b0b31)) (q (w 0x2b3a4afcc830ae6 0x162c35d49618972 0xce458e458b9146 0x173235dc8691162) (w 0x9c418489f30416 0x4bc156818104e6 0x26945c3831517da 0x229c2bd82110466))) (q (q (w 0x184c53788690672 0x29042e6497b80d6 0x18b42c1897b0502 0x1b2449489b91226) (w 0x21a419c86c50d8e 0x24a6434833906ae 0x244c5908c710e8d 0x1d1e36386c91372)) (q (w 0x338c49488ad06ae 0xce42c58613115e 0x1aec03588691162 0xe6430f49299152) (w 0x201c24c861f8a7a 0x31415a87710b1a 0x1b4590862d08a2 0x1d744dc891317ba)))))) (q (q (q (q (q (w 0x1b1c36489030e3e 0xd5c15ac5130d8a 0x21f430988af19c6 0x22c419c8809114a) (w 0x22a435d806b10d2 0x185c41b89291156 0x93461e449980d6 0x210a11bc2370af6)) (q (w 0x18b43ac86cf0a32 0xce42c582370b06 0x8de537825d10d2 0x22b414487471085) (w 0xce42c588a9046e 0x22bc24c88691162 0x1ac30b825b19c6 0x2c0c2fd850e846f))) (q (q (w 0xa043bd84290a1a 0x1d5c4218beb115a 0x229443e8513056a 0xce443f8809114e) (w 0xad430b88a8856b 0x22bc67182371156 0x22c424c86bb04b6 0x8de03588690b16)) (q (w 0xe1212dc09109e5 0x123c34c42b58abe 0x136c585850a8933 0x162c03586130932) (w 0x116c2854519846e 0x166c2d28ab5103a 0x162c26d851910fe 0x1ac11b84990c26)))) (q (q (q (w 0x1dec6a18812846f 0x31ea24cc281052a 0x22b44d28499149e 0x1ac30b88a9046e) (w 0x126628c85830d32 0x22b430b8c7d1151 0x160c24c8837046e 0x294a11bc06b0a32)) (q (w 0x1ac43483390ea6 0x65c3e044998972 0x17f43bd8d510f3a 0x162c28cc87f114e) (w 0x31dc4b745fb846e 0x65c0cd879d0ef6 0x135c26c87c1070a 0x17ea2fec87f114e))) (q (q (w 0x1b2a24cc8b10932 0x18c1d94699929a 0x1aee212896e8767 0x65c0cd879d0ef6) (w 0x12642fd899b0f82 0x8dc2c5887f114e 0x14642fe848e8933 0x8de11b858b0932)) (q (w 0xbe2160c6a70581 0x93c1a84499968a 0xb0228cc329065e 0xd6a160c1af0182) (w 0x19fc1a4458b8522 0x104420787868693 0x247c3628a048bf7 0x89c14c827a8bfb))))) (q (q (q (q (w 0x1a9e04887da8cff 0x2f623a3c2891215 0x32b23abc1d10022 0x10d422783d50116) (w 0x19e425084a31772 0x191455786f9073a 0x4dc2608adb1602 0x1d6604187888117)) (q (w 0x204e143808314ad 0x210e034857512e9 0x240e064846b01c5 0x24a63c584bf0ef9) (w 0x23d24a6cc850fe9 0x22f24bac7cf068e 0x24fa4bdc7cf026e 0x133436e49859306))) (q (q (w 0x34bc09444d189a2 0x267e19f8654931f 0x2ee24d4c14715a5 0xf6c59549af8cba) (w 0x128a315c62b0c5e 0x2b6c58086f907aa 0x240ae49cd897a 0x22c45749d5800e)) (q (w 0x229440488a10f82 0x24fc4ba408b90fa 0x33bc6884a0b86ae 0x2a0c69f4a418022) (w 0x2c00a8d2a949b 0x19be33780f4949f 0x2c1a529c3370ed5 0x69c3b54a5b8512)))) (q (q (q (w 0x3e436f4a6b833e 0x145e204851681f3 0x2a8625183c10941 0x2a8e23184690249) (w 0x2ace00980170dc1 0x1c1a0bbc09702ed 0x2b46008800b002a 0x208c46c88951331)) (q (w 0x23c425f88ba95cb 0x5240a5865095fb 0x52e25c84b48293 0x2b0a18dc21b0635) (w 0x9343ab4b098982 0x2c243dd424d840e 0x7746604b1590ea 0x21cc67d8876962f))) (q (q (w 0x2c8604887dc9637 0x2cae26886630039 0x1e3a5a2c1a50f55 0x1da25aac193034a) (w 0x140428184110906 0x104466a8cc496eb 0x293e3c08a4e970f 0x348c3c681a30ed5)) (q (w 0x2ec624187ae9747 0x2ef627b89fb155d 0x330a5e9c4830f31 0x2f662828501097e) (w 0x2ec25edc40f11b5 0x2f665ec8b75097e 0x1404281840f1219 0x338c317490d89ee))))))) (q (q (q (q (q (q (w 0x31046284be79162 0x24a65ba8bd91252 0x23ca5ecc4110f11 0x33c25f5c8f5155a) (w 0x2fb600881d10016 0x182c2d4845f17c9 0x1fc22d4c63f0c82 0x4dc4354bf5881e)) (q (w 0x33d40364c3d8f76 0x1d7a620c8f311da 0x134c1254c4b8b0a 0x2b463e48ad08497) (w 0x314666184d31989 0x31c6049815302f9 0x2cc254ec0931539 0xac6994c7d821a))) (q (q (w 0x240e177890298ff 0x31ba368c1010da1 0x33c6724c6f85ca 0x320e1b98c9e9903) (w 0x27ca56cc4ed15b1 0x72c1c949f3999e 0x2cbe22d8b2e8727 0x33da4f0c1ad13c1)) (q (w 0x14a45944c85835a 0x165629485949653 0x1c52312c5290c49 0x13d45ff4715835e) (w 0x19e033832a97ff 0x320a373c4f10dcd 0x13b428b4c8386fa 0x145e2788b7a89db)))) (q (q (q (w 0x2a8210ccccf0431 0x10441fe4aa189e2 0x327e0318bee96f7 0x32b608681090369) (w 0x1eda620cc4111cd 0x30cc224845d06fe 0x327c6568c648f6f 0x5f40bd8b630062)) (q (w 0x22f2632c155101e 0x9443ab4c7b98f6 0x331e28986e09973 0x26dc31f86ef195d) (w 0x17c46314caf839e 0x33562c288c89993 0x159264fc00f193d 0x182a2b2c6f90e76))) (q (q (w 0x136c552895d1922 0x143c58184949923 0x2c0e1e6857e892b 0x1d4a0c5c18b0ed5) (w 0x339646688cf13f6 0x1f3a565cacb0f1d 0x143a678c7f10306 0x135c26c8c77157e)) (q (w 0x60c0c54cf79aa2 0x15f453241839596 0x15f64d1880e8317 0x13a628784e91599) (w 0x22e24d1c2590b61 0x2712532c7cb027a 0xb240db4acd83d2 0x8c43fb8c1899ff))))) (q (q (q (q (w 0x2d260028b488fef 0x4b2515ca2b13e5 0x28aa64dc50f1936 0x33c43d54c8b9916) (w 0x348e16b880699e3 0x2782692c51311e1 0x30fc3e24d2980b2 0x1fd4040878a987f)) (q (w 0x34ce37d85169a57 0x1db263dcc7b1171 0x60c56587b1032a 0x349c68a87e48307) (w 0x96e12d87e69597 0x2d8a69cc1511475 0x26142824d43829a 0x69e0d38c4c930b))) (q (q (w 0x5f40a881a50d5d 0x2d546a18b55034e 0x3fc0d3817e96ab 0x352e0cf87ce9a87) (w 0xfa6a1c9c31a85 0x153c3a74d5394b6 0x335c30c88a919c6 0x186411b4d558c26)) (q (w 0x2db62a78b6c9aaf 0x3566195834d1481 0x29025aacd4316a9 0x2612520cd590456) (w 0x32224c2c03f081e 0x261617989850906 0x350e0cf81a50f19 0xb0c5ae4985930a)))) (q (q (q (w 0xcac19482350456 0xfc144890b0662 0xcba115cd550c26 0xb240da4d599796) (w 0x325a6adc32b0652 0x41c4a14d5d82ae 0xc2448e8b1e820f 0x1d5c1ac830b0d8a)) (q (w 0x229c198834d0422 0x18646ad832f1a22 0x41c64b80170592 0xfc1448d550456) (w 0x22c3f14107930a 0x56430986190457 0x8aa48ec03f02a2 0x325c30c8157029a))) (q (q (w 0xfc083891d0c26 0x261461587b0820f 0x8ae0838193033e 0x3e248ec1510f61) (w 0x53438340f981fe 0x8ac48e87b11287 0x335c083819f0326 0x1b7c07c817a820f)) (q (w 0xa245b6422b8d5e 0x354c01f819f0f96 0x1b143da87ce930b 0x41c4c28877123e) (w 0x2b3a083c9851a96 0x261645087c10982 0x2c7e1178b270655 0x355a300cd3d0c01)))))) (q (q (q (q (q (w 0x8cc6a04b1f963e 0x2c7e58f810696db 0x247c38086191309 0x261658f8d5702b2) (w 0x2c7e43f8a5d1ab5 0x355c48f86c50c32 0xb241974d3d930a 0x19b407a4d418462)) (q (w 0x2ee456989bd003e 0x22943e087e3139a 0x3d63b2865d1142 0x120c23c847f0c32) (w 0x1d8438988fd15c6 0x22a247ec2f30a9e 0x55c0a688fd0c32 0x261464b80b9025e))) (q (q (w 0x1ec205ccd571a7a 0x1fb247ec19f0326 0x69411549858326 0x2e45aa8d568457) (w 0x335c05c88fd020e 0x242c1408c988173 0xcac520833103d2 0x2744ac4107845e)) (q (w 0x3fc15780a8939b 0x13dc5808aaf191a 0x13043e042af801e 0x18643f182af1142) (w 0x22e045803e855f 0x1f0455381071161 0x184c045891f114e 0x6bc0d885e28117)))) (q (q (q (w 0x10d41ed8b66820f 0xd042b2875f0bbe 0x2b6c5f388b119c6 0x247c3a88761141a) (w 0x159645788a510fa 0x22e30c808b055d 0x22a445585130ac9 0x2abc580847908fe)) (q (w 0x2c02157c4f713f6 0x6da2b2c4bf0c56 0x8c4197858106d2 0x208458f462b9a82) (w 0x2282045c6190116 0x22c11b48218c32 0xf841e6408b8c32 0x247c3a88564954f))) (q (q (w 0xa7c0f482768acb 0x247c36286d6963f 0x1a40078bee8daf 0x203c6298d5b16ab) (w 0x2dbe5b78d5a96cf 0x203c6ad8b550655 0x22e30c808b164e 0x1b5a593c1b70779)) (q (w 0x2de25aacaaf0972 0x2de666786398c72 0x355a5f3c31106ad 0xb8c5d0408b8116) (w 0xe9c1d5812885c7 0x22e309808a874f 0x186445082af115d 0xabe6ab830f05e6))))) (q (q (q (q (w 0x264c1a384d30ea5 0x55c0ac87070de2 0xabe04582af1aae 0x338c43e88a50ac9) (w 0x22c423c847f1142 0x158c2d98619177a 0x29cc6ae82af0172 0x355c1578a6f0116)) (q (w 0x2fc25042af96aa 0x3d42608ad30df6 0x21f43e087e30eca 0x54407ac6191142) (w 0x22c09782f3192e 0xabc23f84790906 0x12840a680f48943 0x120c045812f05e6))) (q (q (w 0x3d6157847f08f2 0x3d40ab8159192d 0x184c30c82370116 0x3fc51d8ba28117) (w 0x5a45b1817b0456 0x3d630c808b1062 0x8ae0a8819f1285 0x23f407a808b1aae)) (q (w 0x67c383408b8116 0xabe2898ba681eb 0x2d9c629806112b1 0x13c427a87e48943) (w 0x184c63282368acb 0x256617283089063 0x1faa418c8311349 0x13d43f64b5589ea)))) (q (q (q (w 0x2e8627a87f096cf 0x20c624786191061 0xfd25dec4f11171 0x13c445e43f58a9e) (w 0x314e278877c97df 0x20c25fdc4f117f5 0x32fc3dd48318c32 0x326627a86de98cb)) (q (w 0x263265fc4f50fe9 0x1cd2632cc6513b2 0x294c3ba4d3d8a9e 0xef2529c3571232) (w 0x9642d44d418592 0x10ec5a085ad0396 0x16a61e884db156a 0x1c7c55e84f513d5))) (q (q (w 0x1c7e2c285bd0e5e 0x1fca6a5c4f50fdd 0x10bc5ee4d5389ea 0x1cbc257875d1aab) (w 0x17cc38f85bd0772 0x354c6a585850a9e 0xdfc1f186908e3f 0x1cb42978b3a87c7)) (q (w 0x14bc29885ca8d23 0x2cee1a389b08e5b 0x1b26adc307065d 0xcac15683310e72) (w 0x13c44354739865e 0x357e27888c09abb 0x32626b0c443151d 0x16fa64cc013002e)))))))))) (q (q (q (q (q (w 0x13c43e145bf8512 0x13d627a876c9ac7 0x359650d83e91615 0x3464c4d678a16) (w 0x10bc34884ae9933 0x188c3a1875d17ba 0x11dc3778cbf0be6 0x2d5464c8a1b0916)) (q (w 0x352c4d283d10a12 0x2ad2348cb671aa6 0x2bac2d44b139626 0x27fa2d4c3d11682) (w 0x11dc2368ba11672 0x354c1e885090d22 0x352c4d2861516ce 0x10ec3c98ba08d23))) (q (q (w 0x1a442018b130e3e 0x2d9c64c8b5507a2 0x2b82348c9a50c2a 0xf4450d8b0b08da) (w 0x16a63c985a88e3f 0x1c7c2848b130876 0x2d541e88691197e 0x2bca348c9a51932)) (q (w 0x142c38fca1b08da 0x26945aa8c990d22 0x2694308856507a2 0x32645aa8caa8d23) (w 0x27fe1e8869109b2 0x18843a586cf1231 0xf2423a8d2f0306 0x352c41a857b094e)))) (q (q (q (w 0x153c57785830b0a 0x147c30a8b670be6 0x31dc5d083a509ea 0x326465f8793070a) (w 0x136c25c8b551aa6 0x141c20184d709b2 0x184434883d113fe 0x34f20c1c565134a)) (q (w 0x2cea253c2950826 0x1aca26ccd5f17f6 0x13d60068013002e 0x2f0a2b2c1dd05ed) (w 0xd1c43d869182aa 0x24660c1833113b2 0x2cc24d2c19b0ed1 0x2b860c189ff821e))) (q (q (w 0x26c226cc19709b1 0x1f24577c347032e 0x2bba579c8e319d2 0x226c44f87070be6) (w 0x258c0068013002e 0xf4426d847715e6 0xf4424686570c22 0x2bbe27888ba92c7)) (q (w 0x266c6b1861109b1 0x195c4b186b509ea 0xf4423b848d1a9e 0x258e15882f689b3) (w 0xa545ea84130d31 0x1cde4e887368d33 0x336a26cc4d91a25 0x30740bd4b318202))))) (q (q (q (w 0x2cee522850c9673 0x1364453848f10fe 0x55403544d987a2 0x65c0d0876a96ab) (w 0x217c2b288e696cf 0x26964d2878c8acb 0x316c3c58cbd0ed5 0xe3c08784749743)) (q (w 0xdec0c1844b0d66 0x2f561e8848f0916 0x143a278c4f1117d 0x13642478c5b8916) (w 0xa543244c9987a2 0x136462d83d08c93 0x29c42f584b698b7 0x15dc5a14cbf8792))) (q (q (w 0x44c5e58c6b0aef 0x5ec3068bf10062 0x20c40aa8bc302fa 0xdcc418806b0306) (w 0xf4426c8a9912de 0x60a5e1cc5b1932 0xcc403586918d22 0x28443a289b90c5e)) (q (w 0x12e45e188af0be6 0x20c41e88d131532 0x22c464c84d906e6 0x13641e88a9b18b6) (w 0x4d99932 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(14,479173073410974450646344410554907928698894),(29,1139543212648267957),(31,11677712430),(46,112163810541709),(51,8154375214670621786270),(53,14362820790),(54,13651113095330943262770),(55,386605299826214757733571640212996262854666),(63,963857184830136335),(69,1035928528602538078),(84,117657408643153),(85,76473265980763713637466300),(92,8855473083909187313758),(99,7969948304130679447688),(122,657601420891791393),(124,6752197464743073595422),(131,203417369329699),(138,7896026205551691227270),(152,123615100178952994481725446),(159,117570471193471488694116358),(161,16616688732437931716369072554770653190),(164,122407096840672632358789126),(165,986403780672307293),(173,102265185853575),(187,716157013214765191),(193,1294431),(197,584376010304803064581752946794),(199,10551974489564368805902),(211,6457076578413041164321),(212,80273610948643),(217,873790146729820294),(218,873792345753075846),(219,873796743799586950),(220,124804368777350),(221,3579091738697773875229),(222,14905419600110310195234),(223,873791246241448070),(224,873793445264703622),(225,873797843311214726),(232,107214464712872),(235,2089335797133173826439968242941962),(241,10846928735012546469894),(242,2069053383298060412922936460328966),(243,10847144912192706764806),(249,819750800968704134),(250,1035927981128999046),(257,101716571013289),(265,963870386419859479),(268,8892326058356624605360),(272,10994520702001000833034),(273,10847144907794660253719),(274,10994736881380184383498),(276,1085496717980590253),(277,6899798441129268748321),(283,1753274),(284,1053937981860438154),(285,1053944578930204810),(286,1053944579064422538),(293,114852565067384285721010205),(294,1049464069583937707),(301,708169408146739459364267352096),(314,792729752825061391),(316,792729752825872427),(331,2271877479334687806636249575604240),(337,120409073901718),(343,13355960682153648021546),(346,72846377841457033391915177),(348,1085497266528444561),(351,11289668611578937106450),(352,282270278373146871828672757766),(357,1094478076094898346),(359,9335137998015349260457),(360,1089973376620331187),(361,1089971177462849682),(365,15532680960609123450900),(369,139102986346675),(374,1396146124410445865),(396,132506252443793),(397,94904624852840169098043423),(420,2515266397298923014271456770277404),(425,4243174508307478405146),(430,80273610948675),(435,126457260597382),(440,14794739153262386675778),(454,100957333674376439123230792),(456,117661167575174),(457,1139543762806472877),(465,96768768688143),(467,7416487435122425118868),(471,132506990485680),(473,1058443230822129803),(478,76473192009122789901680778),(480,284756435538809090376894529542),(482,76473524199153047258488986),(483,1058469622188712090),(485,128657491853515),(486,119860459298954),(487,128656552321162),(488,1835103),(489,128657491845258),(497,8929291605748087439565),(501,6494028612805793497224),(506,202317723656209),(533,123159598211216),(539,1522266157712302098),(540,1522279351851835410),(547,995413179554291858),(548,1089988771796639890),(549,1089990970819895442),(580,8412692696941886718105),(583,14631485535),(586,1013427577862815896),(588,11437828105237896060950),(592,4908885398647324667572932530233478),(595,62129319444497),(616,123314123386407213708361757),(618,2515266406971510306941989988876316),(620,1704031),(622,1139531116543705242),(626,72846193360509896266252482),(628,68009751991583457846370444),(629,3187027),(630,193520556802121),(631,6510051359),(632,133055537627231),(633,10551947470165694996494),(634,14631329887),(637,117570471175457090184601610),(638,1089975025887764626),(650,194620672491619),(651,1558304301117038618),(652,1135009922515615898),(653,1094503917571096746),(654,9003105586046356021395),(655,1859799),(656,16242262243),(667,500916249433730844048614312445708524388418),(684,13282160193960348811304),(688,128108541313192),(690,93700606493217118994448431),(691,34156102471246049372717073),(699,604188190085763268651303256211),(702,120409610993822),(709,175924612169745),(711,73146911988722182323912850),(714,277331515939561726010775109666),(715,8929066404872709161106),(716,13429788193594314162220),(720,626470808561485763231843156162),(724,23112693349006107599461084778903605197763832725599),(725,1135039063399416012),(726,1080994218401956012),(727,1135037413930541228),(728,9298240006267967209642),(735,1657386792527921199),(745,8892357580805304238225),(752,1878064824006098994),(756,76473450479740094625972418),(765,131951059804241),(766,51680200884241),(768,7626493054561326145319271622123554),(772,138554908508345),(773,134706416484532),(774,16443482301),(783,113652235435006656753975369),(786,307042983687456028022492430370),(789,581900129672843494267743715462),(795,123709555384531),(796,626470506071744914045481230512),(802,3539038),(803,14351864145614343323654),(804,37783101309053563100954641),(805,14499438098204019736582),(806,14315123789751604543522),(807,2312442300355490579888528234397714),(808,14942159955973048975366),(809,15089733908562725388294),(810,15089887040847405711394),(811,121506236194840),(812,1058442130840871051),(813,1914089222441615402),(814,3514655),(815,3547451),(816,1914056233065988110),(817,3350793),(820,3481873),(822,3186967),(823,14462490561363849658374),(824,3318039),(825,3514653),(826,3383583),(827,7896048724099583852678),(828,3547423),(829,14499591230488700059682),(830,1085497267669303441),(831,842269349196734606),(832,15385107008019447037972),(833,14499591248083033849922),(834,96217939001483),(835,3186983),(837,7895999193299507363978),(838,3186987),(840,986394983640031327),(842,8633913992795529773222),(843,76473450484243692709707952),(844,563012083009134609),(845,423364206314962958),(846,28412708573288342992797710),(847,3547439),(848,13651153627726985224245),(849,3186995),(851,819741997224288271),(852,3350835),(853,3187043),(854,3187015),(855,684627416971264024),(856,1103514963975757970),(857,981864992377716831),(858,15369715807),(859,3547447),(860,1139543212648317098),(861,123708548259985),(862,67133518563449852033142546417290903586),(863,138544975421531),(864,950362888018804883),(865,80273610948709),(871,3547457),(872,968361341193633816),(873,2028448957264014187361744988487686),(874,14647165200672710262850),(875,1139531658312744992),(876,3318099),(877,14942313105852063088706),(878,15052993570294320398402),(879,711649014735487006),(880,1035908187906162790),(881,8892357587952868163778),(882,3383631),(883,50032745693198),(884,3514703),(886,563001634427633696),(887,1139543762806735053),(888,1089951383434608754),(891,3121499),(892,3416411),(893,3514715),(894,111838108835827811588194388),(895,1080944184179867760),(897,4280081525947423653920),(898,3514721),(899,80273610948636),(901,1053922586415644778),(904,34155954874789205991874577),(905,3449191),(906,2028404386284037923462673126735878),(908,2271889873848535090615370251567138),(911,71032804631087402815512770),(912,3416427),(913,3481963),(918,16175112400),(920,1666400589322010674),(921,4612194984016065790032),(922,508963937866612768),(923,8449595192285540204678),(924,3793231542044475662234038181879900),(925,3416435),(926,14362476577),(927,122406174417886809864421391),(928,15705358563),(931,508958438966288416),(932,1859767),(934,9335142488417951441051),(935,7785480286),(937,563013181648896060),(938,1026919683100868776),(939,1026919682631098536),(940,1089950282311655439),(941,1053958323832209555),(942,3383667),(943,563013732344250460),(944,3440734),(945,3473502),(946,3506270),(947,119858445148206),(951,1558304301049856026),(952,1630361895557636173),(969,8892357587952331268290),(986,175925820129309),(987,73148646149317537614151818),(1003,2842718),(1004,73148646126798443791212718),(1019,76171182131326297667141807),(1020,8892357587952868188354),(1022,819735405792378934),(1024,96217939001489),(1026,58830046847058),(1027,259998541189180248672323338274),(1029,842260551895662682),(1031,14698438810),(1033,270241818984316945),(1035,1053937981860438171),(1036,8633918497494601515146),(1038,73148646153823890047664332),(1040,14631231578),(1042,1139534415480660029),(1044,10670530575),(1046,1135006073687965820),(1048,1499231),(1050,9298240006267967611082),(1052,2150183021712667094620374800023562),(1053,175933739204640),(1054,1139543212648169648),(1055,1026942225639678146),(1056,175930249535520),(1057,15906463915),(1148,131953073455153),(1149,14020088508102268911676),(1150,10603995169),(1151,196819561537571),(1152,8929070911221921120426),(1153,16442941589),(1154,19260735520),(1155,131951059410991),(1156,1035951067181686880),(1157,51681073430560),(1158,106394327247843223942168608),(1159,29058531360),(1160,19260637216),(1161,3449209),(1162,3088705),(1163,63778654126112),(1164,9298145408127011889181),(1165,8264979067335235330075),(1166,842258351797813276),(1167,3383390),(1168,423370803921633306),(1169,7785398360),(1170,2891870),(1171,436900846807679008),(1172,871585958027008477619062292512),(1173,3481959),(1174,4243233078744483151910),(1175,522479686094930008),(1176,9298244509318241714380),(1177,1026940026280878283),(1178,1062978716488294539),(1179,4612194984016132948048),(1180,1058448728514674830),(1181,11142297321521979711530),(1182,309519165923712734181814820878),(1183,175929444130848),(1184,1080983764853334109),(1185,6899798441129537486876),(1186,51680737902614),(1187,131948912025659),(1188,8670739917045080899614),(1189,15839617219),(1190,9298140884736309698590),(1191,29922832695026112912244742),(1192,747786514375139103323181146126),(1193,123155906691105),(1194,27649245216),(1195,8965991420966902775942),(1196,6973693518111768363158),(1197,1085494517279621265),(1198,134706416525492),(1199,33067857343278268256500813882572209388418291269666),(1200,1585388572453380128),(1201,1396179110094872614),(1202,1445688469694529562),(1203,1139543212648366288),(1204,8412728728488691384474),(1205,1139543212648317130),(1206,28411970586423007132172302),(1207,123709018415257),(1208,118208171548814),(1209,118208171557017),(1210,138554572144701),(1211,87421510426678),(1212,117657543196806),(1213,1080983764852793371),(1214,8302003194510626160776),(1215,55011991514685236757053486),(1216,309520072913306433269021466653),(1217,2892097),(1218,1035914782559707169),(1219,3481935),(1220,132506252411081),(1221,3449143),(1222,563013731270230048),(1223,4381532847245344948419111842562184),(1224,981864992377716826),(1225,1134987379708313724),(1226,1008886590141939808),(1227,837749804301860922),(1228,2028448957264014187371642338213922),(1229,9335079445721964413122),(1230,3481903),(1231,123616354679154344234074141),(1232,8412710712439907877058),(1233,76171182140359338062487722),(1234,83572547657752),(1235,139102986403949),(1236,3468397745861227175958),(1237,14765744323),(1238,986406526565638286),(1239,15827716260403152658446),(1240,63777580482592),(1241,16980418780),(1242,3800452647788931833870),(1243,9335079443522806939842),(1244,3416445),(1245,117659825176744),(1246,14315123807345938333762),(1247,16980418748),(1248,87421510426771),(1249,102815008759955),(1250,1058448728581857446),(1251,842269348257251467),(1252,1080963428250878096),(1253,1062978718233223343),(1254,7932924206644854997131),(1255,981902374900310045),(1256,120410952949907),(1257,2892111),(1258,119857371897991),(1259,121508115685522),(1260,16911933499),(1261,563001633689305117),(1262,126456320278589),(1263,133053390143549),(1264,247605539200129040543652315146),(1265,138554169442365),(1266,1612350795918393382),(1267,121508115734677),(1268,8633787858466026315806),(1269,8929278060856559296542),(1270,8634085096041432768608),(1271,1008926169741123611),(1272,842269899086766219),(1273,1085497268004847784),(1274,423355959239426062),(1275,132505715417264),(1276,3481969),(1277,138553499271261),(1278,1135039063399211180),(1279,118208171483271),(1280,11585037196439035699226),(1281,94905289007684416478355482),(1282,175925014822929),(1283,96768768655375),(1284,972895727079022663),(1285,1441290435330170912),(1286,3449203),(1287,8892393619499203035336),(1289,522480785271013458),(1290,3039553),(1291,76171219020309195453202601),(1292,12416630957),(1293,8412728726839155589314),(1294,94018915745931),(1295,118761685803158),(1296,1085497268072218825),(1297,6980091992),(1298,116009148301459),(1299,8929287095548503801968),(1300,16107061360),(1301,76171219020333934464827560),(1302,14429339750),(1303,933990),(1304,102816753819802),(1305,563013732344332348),(1306,563013732344332380),(1307,4243016879569929216026),(1308,810742502202212376),(1309,87421510361227),(1310,129207784546474),(1311,2170465435547780508135207559380998),(1312,76472970648196653763477643),(1313,6899798441129872670736),(1314,8412728729038447247554),(1315,206715971444761),(1316,1058448728581857422),(1317,138552827355251),(1318,2535548817784198423396314847182882),(1319,810742502202146832),(1320,1134993975368638494),(1321,1441254145004544032),(1322,933942),(1323,2213825487468602064910),(1324,8265127720761850642528),(1325,62128715587616),(1326,21476384800),(1327,8486322025257252348046),(1328,562982391833165850),(1329,119858982019126),(1330,1035947767908229147),(1331,1044962122311188519),(1332,11585325457051757240346),(1333,9664471073),(1334,13208332681418425950255),(1335,16242229475),(1336,129207784038539),(1337,129207784136843),(1338,139102985822269),(1339,1139544862318485724),(1340,13651108582383788974135),(1341,9335151511563212128465),(1342,76472970792326687528386754),(1343,15101264077),(1344,10671513742),(1345,15089999657227509891106),(1346,599231896087867832412541731028),(1347,139104597278893),(1348,118210050646163),(1349,1094477526070542490),(1350,139100838338653),(1351,990912328639144083),(1352,130303873360014),(1353,842269349196808334),(1354,96218677321870),(1355,12765709907790410276893),(1356,15101296841),(1358,111611101716619),(1359,1035945565730758695),(1360,7017998479299053705291418459914246),(1361,995412625906122888),(1362,1139544861244612796),(1363,121510666264714),(1364,120410617782426),(1365,123709823754385),(1366,68727195025496),(1367,436900847076180000),(1368,423388948615282714),(1369,126456924520550),(1370,8634067138824709439682),(1371,175930249314333),(1372,1053937981860438159),(1373,986391685037965471),(1374,13356005721448725102666),(1375,8412728726838417309849),(1376,132502963167313),(1377,12765628834750780399645),(1378,76171219020335037466517712),(1379,581900735574752482063663251626),(1380,134702725243050),(1381,119857371111451),(1382,8670811988390934077609),(1383,1585329197751697440),(1384,98967590600732),(1385,423355959239458838),(1386,423355959239426065),(1387,1657386792527921249),(1388,193520556646432),(1389,3407966),(1390,86441664338046867269173273),(1391,1855551773738893372),(1392,118207231877215),(1393,62129319952472),(1394,594245071879327059109264850984),(1395,423371354281426970),(1396,15101296729),(1397,130307229155533),(1398,1612350795918622790),(1399,128657491050591),(1400,129758143275051),(1401,1135040162372976665),(1402,10671472663),(1403,1094478076094898330),(1404,986403780672577675),(1405,1139544862318100653),(1406,9298212975316300472413),(1407,122408351372412926619615298),(1408,436900847076114464),(1409,8707921668563799457930),(1410,1288047087694594065),(1411,6308626464),(1412,12765628837499559469085),(1413,1139543762471190745),(1414,1657386792527462417),(1415,10671538191),(1416,120960976576539),(1417,8634067138824709480642),(1418,104580717310614782794481695),(1419,108203104088588605979025455),(1420,8670987639222433071242),(1421,13873032533796472127546),(1422,6308724768),(1423,1085468127255675049),(1424,837756396002205711),(1425,15089945614031377539106),(1426,7158129430352400441490),(1427,5132029044302060292531397067882630),(1428,277331515939597768003812868140),(1429,2158003674857811199545077031855264946255767951643041210382),(1430,1612345298024587305),(1431,1080987619922960528),(1432,968370137823649937),(1433,990912328102273183),(1434,309519165997612314212440637474),(1435,1026942225639629000),(1436,1089992620019802262),(1437,8412728727938197422274),(1438,1085496718383251629),(1439,481936843349909530),(1440,1139543762471190740),(1441,1094477525197996179),(1442,1080947480969617441),(1443,8117553796212002873523),(1444,1338782651207984607975840436797446),(1445,1062978719844114637),(1446,7383693401798483610300883088785451),(1447,13208332681419164295238),(1448,34458075586179676921987090),(1449,226507180802136),(1450,986405978353426587),(1451,13355960682703672369243),(1452,206715971575849),(1453,21476286496),(1454,76473487395749536770457772),(1455,508960090515767328),(1456,563013181245980704),(1457,100615985512595),(1458,122105197364106410166902818),(1459,9663946777),(1460,9335079445721628868802),(1461,139103322202320),(1462,1058470171944280203),(1463,58639839069354977142194310),(1464,648596970684858415),(1465,1058448728716075162),(1466,106391080584857454042120224),(1467,14020088505352482938909),(1468,76473450416684750496833712),(1469,12322861942083848118286),(1470,1058448728715903115),(1471,8929233021562488848416),(1472,123615100291544634567647238),(1473,175930249486368),(1474,14315123789751940145186),(1475,981863890114289745),(1476,122407096840658888262115334),(1477,13429788193594314203180),(1478,175925820301344),(1479,14905419600110645796898),(1480,986403780672577695),(1481,851283146058317978),(1482,102816485294234),(1483,1666400589322141778),(1484,55011991501149145550733358),(1485,792729753027223687),(1486,1085463728873414798),(1487,1058449279075868826),(1488,9298248963430449152016),(1489,83572548182049),(1490,1085463728604979342),(1491,1630361895557619754),(1492,604188190048847275151204991154),(1493,6899902026121131114550),(1494,1058470171877130378),(1495,1094478076094660755),(1496,1134990677303369817),(1497,1040428282691272873),(1498,103366643761299),(1499,1085497266528559277),(1500,10551947455322220896270),(1501,76472970792326687394119834),(1502,126458467762271),(1503,1103514961828012178),(1504,1657454962584191024),(1506,1139543212312354989),(1507,138551150141612),(1508,896344759033901351275193958474),(1509,873796744135131270),(1510,8929066404873044705419),(1511,7158124910807975280774),(1512,118208171458695),(1513,837753100084912186),(1514,8929206026904907366495),(1515,1135039063399309484),(1516,1089950282312065105),(1517,131956764057681),(1518,13651113095330943262802),(1519,129206173646957),(1520,423364756406353958),(1521,1396179110363324454),(1522,1053963273782313164),(1523,1441184319774482464),(1524,76171182131347188388020378),(1525,9298249016208349970520),(1526,1026919682631073959),(1527,131956025983071),(1528,963870386017198219),(1529,1089992620221554834),(1530,1080950778497736734),(1531,87421241958547),(1532,1139531665762648237),(1533,1135040161635016799),(1534,1049465169229701263),(1535,25840670990358),(1536,1008885488952279121),(1537,123153691705405),(1538,1008859097048801307),(1539,1085496717980573866),(1540,1504264404458881038),(1541,163425616307353245215308726278),(1542,9298248983227028275317),(1543,96217938968711),(1544,96217938993287),(1545,120407194804371),(1546,71333560152741101678542877),(1547,846779545692659851),(1548,7158183480145401471146),(1549,7158183480145401471149),(1550,133055739748507),(1551,810742502202261534),(1552,1139543762470928564),(1553,9298244509318241452204),(1554,842260551761551502),(1555,7158151948349799022735),(1556,846779546565034131),(1557,100615985512601),(1558,986399381686542483),(1559,102816753819818),(1560,76473487157030168680571050),(1561,1053962723422060682),(1562,8634062613231090950282),(1563,1139539913509036205),(1564,8080642281020750913695),(1565,8264857502583775559738),(1566,981886977240719387),(1567,123155503587356),(1568,916151800327122249307646722098),(1569,72846340947976033335263408),(1570,1139543212648366256),(1571,1504261105521393734),(1572,69519950030899164897984651),(1573,4612208498113751269468),(1574,788217355763310608),(1575,8634062633022300250250),(1576,1134986277444886609),(1577,119856431882256),(1578,73146948904731627220058258),(1579,914337388460916870),(1580,138553566380233),(1582,103366643671179),(1583,1135030815786991828),(1584,8486321992267675230262),(1585,9335151511563211866284),(1586,9297996751407567044640),(1587,7158142932354115649670),(1588,8670987648018593210506),(1589,128657558593683),(1590,8633787863964255625246),(1591,1139542662825058485),(1592,120407194738827),(1593,463043982848657011876903919646),(1594,68007907218073251628695581),(1595,8412728724089973784721),(1596,96768768532615),(1597,111230030877649032968880176),(1598,100615985438855),(1599,114910240563337),(1600,103366643605651),(1601,132506252288153),(1602,247606446115881703097323814922),(1603,53332622573593),(1604,10200989720),(1605,76171219020333935337275560),(1606,123159664853081),(1607,131955691233424),(1608,626470808745939689869910900880),(1609,126458133012614),(1610,1135035757280059467),(1611,100615112966278),(1613,557138306461838821665126088838),(1614,12282216478),(1615,73148092724462484783751307),(1616,128104850071694),(1617,842269899086880907),(1618,58639839069350577686372486),(1619,1080963972637270070),(1620,129758144315435),(1621,8412728725739174199490),(1622,7158160953350030549130),(1623,626470808782806145974608036021),(1624,68917073748282960992985282),(1625,716156463526002742),(1626,87421443252359),(1627,1062978719844090060),(1628,1067478468093370536),(1629,1080994218401956011),(1630,563013731270000669),(1631,8966176086142133330059),(1632,13208386729564038815782),(1633,1134986279256858705),(1634,79171347423260),(1635,69518621698681124309262435),(1636,9335133493863080362101),(1637,119860794843274),(1638,120408805466259),(1639,16175112368),(1640,72846488521905530851418279),(1641,1135033558256984169),(1642,8634085101539662078048),(1643,16107626608),(1644,15033884768),(1645,96217938968721),(1646,1089997561312190569),(1647,1053968764226060393),(1648,4624869764775942602002249773301894),(1649,138554707198069),(1650,76171255868779483171110972),(1651,1139540463198101692),(1652,138554707320949),(1653,1062978719843836079),(1654,124806650757288),(1655,8412557571359201657000),(1656,1080950782188978209),(1657,1089950282312196177),(1658,1135040163111411824),(1659,8412728727937257513105),(1660,990912327162749075),(1661,206715971575911),(1662,8670843516337842946223),(1663,7158178974346951868550),(1664,1058466323049701515),(1665,16242204855),(1666,1657454966879428712),(1667,1878064824006230066),(1668,9298240006267967250602),(1669,120410617364555),(1670,66195846802871445708161179),(1671,1396179110363324438),(1672,1139513522210095258),(1674,119850727104539),(1675,86446239306232926069579790),(1676,8486484121854260568154),(1677,1008926170479853643),(1678,96768767647783),(1679,963853886832238615),(1680,8265123210014256840797),(1681,2129908049421764597128621059309602),(1682,9298212923639857995875),(1683,86867525984283),(1684,247610677356250354299502420008),(1685,1134993977180651535),(1686,1035926881885814886),(1687,7932973744041330139274),(1688,13282160193960348950568),(1689,1932103070188789786),(1690,1085463728873529489),(1691,792729753027199111),(1692,102815008694411),(1693,71636012991137276994363562),(1695,123315045737123898500644930),(1696,626468388938756412872705859722),(1697,10201341985),(1698,1058442681200525451),(1699,1914089222441812010),(1700,1085485170021507247),(1702,10884029392041627942946),(1704,8412728728487013326993),(1706,13651540937845836177511),(1707,1523895),(1708,58639802099289691528446086),(1709,842273747041992855),(1710,119859250454586),(1711,138553095848031),(1712,990912328974688403),(1713,14630510620),(1714,5132048861619960485089967471206594),(1715,626470808303217832652449652930)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577049,get4 s2577049 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577049 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23ea3a2c2951619 0x15944224a11868e 0x1ee4501884a8acb 0x2844458484590ba) (w 0x280e3e088ab115a 0x31fa54dc6850305 0x25c44be81270412 0xf4428381830202)) (q (w 0xd423a420989b2 0x2c360c1810f02fe 0x5440be80610e71 0x35745448b0d0d66) (w 0x2fec6b1845d1302 0x60c4cd83851abe 0x20c453184f50d6a 0xf9c1e885070972))) (q (q (w 0x1844278851309b2 0x123c30a8bbd15de 0x60c59c84748e73 0x2ce626c83d10a0e) (w 0x20c404e8c491535 0x159c3b34a9b8306 0x3940858bd51536 0xe945f78c531672)) (q (w 0x2ef439c8423084a 0x123c0c186110c2a 0xf444188a6315de 0x1234285456789b2) (w 0x2fbc23b87328e73 0x100c1e887f90a16 0x13d435a848f09b2 0x1ce41e847339abe)))) (q (q (q (w 0x42c08786b28e73 0x1cca5e1c48f0306 0x184430a8bbd1ace 0x2bbc24784d907a2) (w 0x159e2b384f50d6a 0x334c34c84a711c9 0x136420182950e6a 0x142c1e844a78342)) (q (w 0x5340a886fe8d33 0x136420187108e67 0x108c52287f88e23 0x32f239ac4d907a2) (w 0x1f3c3c38aef8336 0xf4425c84d718ee 0x2bbc3e44bd589b2 0x26043834aef8972))) (q (q (w 0x17cc25c851310ce 0x26ac55987fd02aa 0x4c449880f1136 0x159c0c18831001a) (w 0x2ace2368b129303 0x33d45ea8c5b8a16 0xf444e889810e6a 0x18442b384d90306)) (q (w 0x10ec58947358c2a 0x227c47a879309ae 0x159c26c83d10e6a 0x2f7450a835a8e6b) (w 0x2c4c3d2842f0342 0xa043c08aef0e72 0x237c67488d30852 0x235c47188db199e))))) (q (q (q (q (w 0x184430a87351116 0x1cd62b384d907a2 0x2e823c0cab30d31 0x40432b84a716ce) (w 0x291463b83a51672 0x60c1e884b909ae 0x260462d856709b2 0x13640c183d113a2)) (q (w 0x185430887350ace 0x212454d8992894f 0x1e2c59c8711021e 0x135c5228c77074a) (w 0x227c30884d907a2 0x1854475883110c6 0x144c3c0818313a2 0x227c47888f711d6))) (q (q (w 0x13643088615094e 0x1cda253c7350ace 0x10b40c18c7115c2 0x16cc253837d0702) (w 0x129e2b384d90e6a 0x110421d8d650b51 0x136c4d589b31626 0x159c26c83d1094e)) (q (w 0x1dec1a38648894f 0x22c43c98c77115a 0x21fc3e088ab114e 0x136425c84a70806) (w 0x159c1e884d709b6 0x236c44b83848b53 0x1c465aa89688c93 0x20c41e8887f114e)))) (q (q (q (w 0x16a425385670306 0x159e308848e894f 0x2fec4c681971ac5 0x357c25c83390ace) (w 0x184403545a99aba 0x33d45ea47359062 0xf4426b879311ea 0x43c62b473789b2)) (q (w 0x274459c857b0af2 0xe9425381830a3e 0x2f0426c83d1148a 0x2e84365829513f2) (w 0x31dc39b8b6714a6 0x195c25c84d90806 0x319239bc3d109ae 0x238c67487c9032e))) (q (q (w 0x17cc0cb8cbc8f03 0x5c44f889b0e0e 0x1e0439b800d0026 0x16a425c8735046e) (w 0x4bc53445a98cae 0x394288817b158e 0x197c3ae8d0f0bbe 0x188c3a587430d6e)) (q (w 0xaec34c8477090e 0xf442b384f117f6 0x16a425384d90306 0x298c27a86b5091e) (w 0x2d82278cd5d1062 0x29843dd88791232 0x21ec51b88f68caf 0x84432b88630fa6)))))) (q (q (q (q (q (w 0x31dc1f4857f16ce 0x11dc2438a1b1266 0xf444b4850b025e 0x13c425389ab09b2) (w 0x20c439a82370b52 0x142c23b8af28caf 0x16a439a83d10cae 0x1e9438f86988caf)) (q (w 0x26ac1e886570f3a 0x13c62d484f1094e 0x2fc408989570aed 0x5f430680310c22) (w 0x203c418869102f6 0x15de253818302aa 0x229c21f89330d31 0x15dc30884b10966))) (q (q (w 0x13640c1856702aa 0x29c40be443f89e2 0x2c34359857794e6 0x153c5f7879308ba) (w 0x2ef465b8583146a 0xf9c54486150a3e 0x13641e884b90a0e 0x1ad424784a70306)) (q (w 0x2f0c58743e789ea 0x8d434f828b04d2 0x2fbc62987670422 0xfa44e5857f0e96) (w 0x24cc311879318ee 0xf4423b84871436 0x123c253818309b2 0x1a645fd84f50d6a)))) (q (q (q (w 0x13c46af8bfb07ce 0x8d40da428b887e 0x129c41884fd065e 0x31dc11880a287cf) (w 0x42c06788a7065e 0x5f401883e7001e 0xf4426b869102f6 0x60c0aa880f09b2)) (q (w 0x11bc0bd45a9894e 0x55425883d10a16 0x229c4b4446f8306 0x55440785a908de) (w 0x60c1e8843f0516 0x11a4104428b89e2 0xf4426c87930ff2 0x29fc1e68834887f))) (q (q (w 0x5ec02f851f0e72 0xf4424684a702fe 0x13d421f81830202 0x10fe145848f0d6a) (w 0x70a237c7390515 0x82423a89e7006a 0x5fc0bd805f0952 0x60c0808a1f1826)) (q (w 0xa2c23783d1091a 0x54c65f817c8413 0x38a237c4a70306 0x12a6092812b05ce) (w 0x13c621f8209046d 0x3f41f3846f12f1 0x55434889c302f6 0x10fc104887f09e2))))) (q (q (q (q (w 0x32da104c1830516 0x359c26c428b8b36 0x2f0a1f3c20907a2 0x147c1d28b390aee) (w 0xf442b383e71336 0x129c10484d90306 0x10fe27a86b5091e 0x60c41886110e21)) (q (w 0x10fc26d89b31356 0xf9a237c3d10412 0x82426d89b31356 0x1c4421f846f07a2) (w 0x26cc4d581831062 0xf44104843f09b6 0x8265b389a48307 0x23021e8c183123d))) (q (q (w 0x2c721f3c8f10a2e 0x61c3b5443f8306 0x64c3f2446f8322 0x123e41485168327) (w 0x1f5a253c1830dd9 0x13c628b84d98306 0x1dfa0c6c18d0f19 0x13d65d187a10342)) (q (w 0x159e0c181dd0d35 0x23220c9c1931165 0x143a2bbc183167e 0x76417d45a9884a) (w 0x23ec37b85168caf 0x1a6663687f08d23 0x63234dc1831601 0x3354465418d830e)))) (q (q (q (w 0x1ad604180188d67 0x22ca376c3bf1579 0x61c3f3425b84b6 0xeba37bc8fd0f8a) (w 0x67c3e147118b36 0x1cd6245899a8e3f 0x140427f840f1689 0x60c48547378306)) (q (w 0x1abc69c87688e73 0x2d9a3a5c1970336 0x1e34383891d1476 0x1ec23a5c1690e96) (w 0x8223aec78f032e 0x1d2c087817f012e 0x6343ae474b9512 0x1d760488566831b))) (q (q (w 0x1d9e3c181dd0ee5 0xca416382270ea9 0xa7c69b47818656 0x20a6246850e8faf) (w 0x6d2359c6b3119d 0xcc460c4831845e 0x272a424c3570502 0x217a445c3ed07c2)) (q (w 0x1d82469c8e703ba 0x60c58347618306 0x1ec40cd876c91c7 0x2126424835a8edb) (w 0x242e3e7819f1195 0x24360c189251219 0xb2a48cc1831561 0x1db2165caf700ca))))))) (q (q (q (q (q (q (w 0x143c214876d88de 0x5c60c18170923b 0x14120bac18302e9 0x60c28045058306) (w 0x5ce0c181728a03 0x127a251c1830945 0x60c281449f8306 0x13fe0c184fe8a07)) (q (w 0xff2252c1830949 0x60c1ff43fd8306 0xfee0c183fa87ff 0x25b2200c1830801) (w 0x60c4fa491f8306 0x24ce0c189da924b 0x2ab24b4c183155d 0x60c4a2496d8306))) (q (q (w 0x248e0c18922928b 0x19123a7c1830e9d 0x60c56d46458306 0x1d960c187649303) (w 0xe323b1c1830ec5 0x60c490438d8306 0x26960c18ad29243 0x249a01fc183007d)) (q (w 0x60c49b49278306 0x24b60c1892c926f 0x1c0a4edc1831425 0x60c64347038306) (w 0x24be0c1892e93eb 0x1a72509c18315b9 0x60c3af469d8306 0x28560c18d168ebf)))) (q (q (q (w 0x6ea3a9c1830ea5 0x60c5f041bb8306 0x26d60c189b4946b 0x2b52529c18315cd) (w 0x60c5ba4a618306 0x296e0c18a5a94c7 0xd4a3a3c1830e8d 0x60c57143538306)) (q (w 0x2a6e0c18bea94d3 0x3392556c1831895 0x60c5bd4aaf8306 0x24a60c189289563) (w 0x22a511c1831445 0x60c2fe408b8306 0x2e60c180b88bfb 0x26a2559c18316bd))) (q (q (w 0x60c36b49a98306 0x1b5e4d787648307 0xfa26cc4d9152d 0x1e404189af84f6) (w 0xdb42968792952f 0x9ec01981f4958f 0x10742e28cb695a7 0x9dc5fe827a95ab)) (q (w 0x2b761df88aa95b7 0x5d203fc07f0ef5 0x120436e4ae18102 0x42c0bf447b88f6) (w 0x2b8e10c850e8903 0x2b9e20284bd0a05 0x23dc577c3470fa1 0x4d609a817295e7))))) (q (q (q (q (w 0x141257bc0e70ca5 0x30c3694b01881e 0x169c5db4b0788a2 0x274e4e98502961b) (w 0x1bc2589c4d31979 0x1f4258ec0970126 0x3dc3784b39833e 0x20fc05b4b3f81fa)) (q (w 0x19e43224b45824a 0x142c4f3812496ab 0x2d7e0a88b7c93cf 0x18c45b0c3d10ea1) (w 0x2dd61f4857e96cf 0x124c0cd85a90f11 0x226c46f899b0fa2 0x1f425bdcb39119a))) (q (q (w 0x2dda5bec7890336 0x23bc1e8875117be 0x54445f869110f2 0x31c454e812f00ca) (w 0x1f441a384b91476 0x2a765bd88f716fa 0x2dde32286cf06a9 0x336c4238ba18512)) (q (w 0x1f441a38a9d167e 0x2a765bd88f716fa 0x2a743f981870fa1 0x2cfe1e886c4953b) (w 0x173c5d1c28116ed 0x1f4455f834707da 0x2a7447984290a1e 0x237c5bd88f716fa)))) (q (q (q (w 0x2a7659c88cd1136 0x233444d88df1aa1 0x2a765be8a9d1672 0x2a743d681970fa1) (w 0x2ce61188a94953b 0xd9a5bdc21b1241 0x15fa5bec4750c2a 0x344619406780ce)) (q (w 0xecc13f4bbd82ae 0x8bc1818cef04ee 0x2a4c54a80108767 0x167c5f44bc1845e) (w 0xb9431f459f8af6 0x94c12b80b69787 0x1bac33c817284af 0x440058ce08dd7))) (q (q (w 0x2f56522850a8023 0x9da5efcc2f1201 0x9fc01f4ad395a6 0x2fa621a84a497c3) (w 0x2ea25f5c7250b31 0x20725d4c5ef0e92 0x138c377481d89b6 0x2fee63b850c97df)) (q (w 0xfa2d4c5a916d1 0x38c0924bfd9272 0x26264c48b6881c7 0xff25b4c94b1125) (w 0x5c00c46eb8dd6 0x100c1fe4c4b8026 0x5445204c538a12 0x21cc4da884a9483)))))) (q (q (q (q (q (w 0x260c281495192a2 0x21b43da87c49307 0x166c4a580aa98af 0x15e41ef8cb698b7) (w 0x280609e8a0098cb 0x140a60dc29b1835 0x8c44244c6d8972 0x32664fc8762990f)) (q (w 0x238a65ec3310e71 0x145c4554cbf852a 0xff266ac9810df2 0x17844c04add95ba) (w 0x61c4828bb88bc3 0x26c3f180790662 0x29ba482c23104f6 0x261c3b145498a92))) (q (q (w 0x188438e8d309773 0xff238eca8312da 0x1f8c37486fb091e 0x123e1df84d90eca) (w 0xff226cc2870e71 0x18c454b85950776 0xa04148828d1706 0x1ce437486cf0ea2)) (q (w 0x8c43b2864507a2 0x123c45584d9007e 0x100c404819b068e 0x22c445085b30972) (w 0x21fc52287c11336 0xa36214877b114e 0xa2401f89050fed 0xd1c5bb88ad0502)))) (q (q (q (w 0x2d8450143bb9162 0x22843e084b90776 0x229c43f899b148a 0x123e5b088fa8777) (w 0xa34647837b0775 0x1fc0b943bb86f6 0x2cf44dd407f8fc6 0x352413b8bb30a8a)) (q (w 0xf405a45458462 0x34e44bc40b58132 0x61c3f189c3196a 0x23ee0cb879d046e) (w 0x1d8a482c33116ed 0x23ec3e0465b8cb6 0xcc421f873d8e7a 0x280e04384fa91f7))) (q (q (w 0x238a54bc55d0ba1 0xeb40714b3d8502 0x72c15440e386f6 0xd41c842a9838e) (w 0xeb604881728723 0x2b7a5bbc7230ec5 0x10fa56fc58507a2 0xcc46644ce18662)) (q (w 0x32d433b817c9993 0x40794677984a 0x1cf452d40038006 0x1cf44714c25906e) (w 0x33a606b82d299cb 0x344e6a886bb1335 0x193a68bc0831369 0xbdc17d82d7017a))))) (q (q (q (q (w 0xa3c36786b706ae 0x34c647186450526 0x34c2327c2d70c9d 0xc3c39e8809114a) (w 0x5ca69cc06b10a2 0x20240aa87e31406 0x280e097873d10fa 0xefc5d385db0949)) (q (w 0x84450188a11a7b 0xab41948327025e 0x1be432e82f705f6 0x26043b2898b0e46) (w 0x22ac32687610ec6 0xcc4122833f0526 0x1b141ab835b190e 0x1cf443f8809114a))) (q (q (w 0x21446128d390f82 0x1f02501c3d100d6 0x1cf452e4d39956e 0x105434d4d4b8d8a) (w 0x6f432a86db09a2 0xa3c23c847f067e 0x238c55983570526 0x1cf443e8809114a)) (q (w 0x34e220ac7c10d8a 0x34e645886c50e7a 0x344a65fc73d197d 0x9f26a7c8a710fe) (w 0x280c0e98c250136 0x84c24c8a129407 0x1ac4288a030fc6 0x1f046a7879d0502)))) (q (q (q (w 0x34e465f877b11c6 0x1adc6a584151146 0x1cf43b286450cba 0x12662f88cfa882b) (w 0x1f8a20ac3d10829 0x2b2431e4a03813e 0x8c435c4a138696 0x13842ad8c429593)) (q (w 0x181c2724c259336 0x30940c1863f08ee 0xf4436283570662 0x1c660fd8718997f) (w 0x176436d8b6505ed 0x160c34d856f080a 0x17c431f863d0972 0x1c64511862108f2))) (q (q (w 0xb5465f88a315b2 0x21f443f8809114a 0x14d414088ad114e 0x191435b87430e02) (w 0x91419887630e46 0x1cf41e886c506ae 0x152c1d2839096cb 0x15740f68a9704fa)) (q (w 0x7b45b289ba83db 0x1b144248211044e 0x214439e887f07a2 0x22b456488ab115e) (w 0x3394140806b082a 0x15bc2c1869683db 0xd5c42483310422 0xf443b186c50e46)))))))) (q (q (q (q (q (q (q (w 0xa040f688a90a26 0x229c39e887f19ca 0x22b456488ab115e 0x28ca0f6c06b082a) (w 0x15342e38c190662 0x1054456887f00d6 0x12ac54743918b06 0x25e41e68b7301aa)) (q (w 0x30640198a7105be 0x21fc2e48a49138a 0x8c42bd8a3d0b02 0x18b41a387c0874b) (w 0xa041ad86c71372 0x8c42bd85830e7a 0xe942e843cd80d6 0xf345d989bb0722))) (q (q (w 0x1ac11482310af6 0x308a114c415115a 0x2cf21c8c5cd1a76 0x245442443a58e7a) (w 0xe941c8854d0c42 0x22b4035873d10fe 0xe464588229082a 0x308c1e6c54d0e9d)) (q (w 0x8a41c88227074a 0x1054456806b19c6 0x7b630d81ed1162 0x2dcc4c68d0d139d) (w 0x306419882df0f82 0x21fc4588ce3074a 0x22b453785450e7a 0x7b42908231082a)))) (q (q (q (w 0x166c509422980d6 0x29bc2a282310452 0x22b403581ed0a42 0x1ab41c641ed882a) (w 0xe842ac87170453 0xb7e1dc86230c42 0x140c45183bb158d 0xb7c2f88a770972)) (q (w 0x1b3437289130e0a 0x100c1ac86c50d92 0xb3c19889670502 0x26ec48081f70aba) (w 0x14d439e8a131862 0x166c035857f14de 0xb7e20a88ad0a42 0x2ac2e982a70e21))) (q (q (w 0xa042a68916871b 0xe341c8c5cf0b96 0x17c4453873d10fe 0x166c31e864108ce) (w 0x30821c6c415115a 0xeee29081c70b36 0x1dec1dd83311025 0xe32152c73d054a)) (q (w 0xe3603589bb0696 0x20dc1c682a5059d 0x29bc20a88ad03da 0x1ac16f822d0422) (w 0x4bc03f42a58a42 0xb3e2fe877a80ff 0x1f0216fc73d0852 0x1cf416f88a31626))))) (q (q (q (q (w 0x7b441b8415115a 0xb7e1528ce31162 0xb7c1e683a50ba1 0xa9420a88ad19c6) (w 0x1f044cf84d0854b 0xa141418ad906ae 0x1cf443e8809114a 0x22b421488a3106e)) (q (w 0x1c0436288e3082a 0x10a4451869b07a2 0x100c39e8415115a 0x2ccc03f42df83da) (w 0x22a203fc73d0966 0x8442b3826d14ce 0xefc455858115aa 0x108c146807f1142))) (q (q (w 0x1fe1dc877b0106 0xa1c2c589f50039 0xf5c1cc86dd0cc6 0x228c34d892708aa) (w 0xff41ff838700fe 0x1ba416f877b0106 0x199c380869f0cf2 0xf4432287650d8a)) (q (w 0x1cf443e88a500d6 0x20dc20a88ad10a2 0x7620182a503da 0x259c11682070719) (w 0x22b403586b9107a 0x1fe0f682a5082a 0xa362a68ce30e9d 0xa361468b3d0ba1)))) (q (q (q (w 0x22b400e807f0e7a 0x175c2b6407f882a 0x228425c83bf100a 0xd2c3038caf0c7e) (w 0x156c4dd83850e9e 0x169c58b88a9152e 0x173c2a685830b4a 0x21fc03583a50ba2)) (q (w 0x105445688a710a2 0x24ac455801d115e 0x20dc03f87630e46 0x22b439e828d03da) (w 0x128a00ec01d082a 0x63c501407f825e 0x1c2428e867912f2 0x323438185050be2))) (q (q (w 0x1e43ce873d1146 0x1e042238ba8831f 0x7b628e81c7058e 0x63a146c3bf0cb5) (w 0x275c4fb8411024a 0x228455289b71146 0x264015877b051a 0x8bc4bc8c791a6e)) (q (w 0x26ec6a48c190422 0x160c2cd88ab03da 0x21fc31f863d0a3a 0xec4071418f914e) (w 0x7b61e284b481c7 0x7b40ab868b01c5 0xf3c646828d1142 0x174445184030e06)))))) (q (q (q (q (q (w 0xe144fb855f09ca 0x1cf42c185a50c66 0x84430185f1114e 0x306411888ab045e) (w 0x1a5c43f86051a92 0x63c30289bb1a92 0x74453885110fe 0x63e20a88ad00d6)) (q (w 0x5cc0ba80f10261 0x63e47d818e83db 0xa1c2818a471655 0x1dec451808315b2) (w 0x1b9448986690e0a 0x1b3420185d30f26 0xe4436286c90d96 0xcc431a83570f82))) (q (q (w 0x1cf443e887f114a 0x2812041c5f1114e 0x1e4c3bd88a31306 0xe4425c84030ba6) (w 0x229c39e887f0c82 0xa042e985d0854b 0xb7e502835b0ef6 0x16941c2855f167e)) (q (w 0x17c43018083054a 0x22b4453873d10fe 0x63c41b801d082a 0x21fc16f408383ee) (w 0x157c59f88a70e7a 0xfb4453887f070a 0xb7e41b863d0c7e 0xa0417b8a97153d)))) (q (q (q (w 0x1a6c47186b70806 0x228c5d482ad0c8a 0x21fc16f84e108ba 0x166c31f84b90e7a) (w 0x7467088370c7a 0x1cf44288415115a 0x20e0c789bb0106 0x344416fc817064d)) (q (w 0x71c163834b071a 0x63c035801d0106 0x63e16f83288107 0x17c430182a5106d) (w 0xd342d38afb1836 0x1054456887f0106 0x2ada00ec06b003a 0x22c439e806b967e))) (q (q (w 0x1a6a00ec7c1003a 0x101c36e4083897e 0x183c52f42a58816 0x1a6a16fc22f179a) (w 0x2a540fa438d89a6 0x185400e41f584fe 0x5fc0328a5f0723 0x19654087fd02fa)) (q (w 0x212c19b896506b1 0x34ca1d2c12f0f72 0xa342c18765182a 0x554190885d10a6) (w 0x4bc0cb83a51272 0xa0407e879702fa 0xdc13f821118f2 0x1960bf87b900ca))))) (q (q (q (q (w 0xe960cd83370e71 0x212c04d87730f72 0x27c04e87fd029a 0x2fbc50d43bb80ca) (w 0xa5442f43c59312 0x213c42c861b078a 0xf142ea8a54878b 0x160c578885c878b)) (q (w 0x18c428b84a314a6 0xf1443184c9067a 0x1d941e886fb0ea2 0xeec1c88853025e) (w 0x1ee40a6814f1096 0x1dcc04f809d0ffa 0x7219ec0650136 0x1ff419e817b0216))) (q (q (w 0x196032809f013a 0x129a19ecba710a5 0x2acc42f43bb852a 0x66463c84830542) (w 0x32cc3dc87fd0f2e 0x2004638817f019a 0xf1603288550136 0x6740a781bb10a5)) (q (w 0x1ee45cc897f0ee6 0x404608817f19b6 0x19442a825d12ee 0xf143b9419d803a) (w 0x1414260841110a6 0x1e5c241819912d2 0x1c040328855033a 0x2f42032c7b907a2)))) (q (q (q (w 0xce45b34199813e 0xf162f9875e833b 0xcba1e6c1870f69 0x31bc5ae4407860a) (w 0x108e0c387ce882b 0x21da223cb770ae5 0x163a233c8bd028e 0x12c225acb5f046a)) (q (w 0x179c2f283290c1a 0x15162f985de8a43 0x99a2a5c2bb1241 0x15b444842678512) (w 0x19322adc36106ca 0x5bc27d83170666 0x191432f8715128a 0x7e45f382f6862f))) (q (q (w 0x55c3ad8c328abb 0x104094458f801e 0x20f410389668b93 0x49c1da89a0840f) (w 0x124c2d043b58246 0x8d460b45a18922 0x179604884008baf 0x862301c091007d)) (q (w 0xa6c3aa4219907e 0xb0c58f82770c0b 0x183e4f688c68c1b 0x2fe202ec3e500b9) (w 0x2dd21f2c4e3069a 0x32642e1462387be 0x1b603688ba8c6b 0x19a32dc45f0895))))))) (q (q (q (q (q (q (w 0x25343f34067846a 0x17ec60088ca8cc7 0x27ac68389808bf7 0x1daa333c7f30fda) (w 0x2d542794669868e 0x1a2e1908d0c89e7 0x310a34bc1cb1861 0x27dc27242b5856a)) (q (w 0x286c27246ad870a 0x1a5c2d646c789b6 0x10ec5dd46c99976 0x359454246cb86f6) (w 0x11962858b6b08ca 0xfa372c5311971 0x40c07c4703927e 0x1c260a8894281f3))) (q (q (w 0x1bba3adc22d180d 0xfb41f146ef89be 0x1e060078bbc87c7 0x19da3cec00f1a81) (w 0x333c10c467792e2 0xe0e1c186ca8433 0x283a365c72d1589 0x26fc05548138e5a)) (q (w 0x460e880108157 0x1c620e8c1ad1071 0x1b242d547198a4e 0x12860a884a08b57) (w 0x2c1a364c10116f9 0x5445e0481786c6 0x12d600784b4906f 0x20da41cc159193d)))) (q (q (q (w 0x141c6b24837813a 0x167e118859e8a0f 0x17ba033c5d700cd 0x1c1458045218a42) (w 0x33b22f7c93f0d9a 0x1c62366c34d0696 0x8416048518506 0xa04503404f809e)) (q (w 0x1b1e21d86c69153 0xf8a47dc25113e5 0xf8e2d686130c32 0x107422d85e91569) (w 0x2dac4d589b30dc6 0x131c26286da8dc7 0x131e56e88a0898b 0x24565278081183d))) (q (q (w 0xf2a48bcbb9098d 0x31444b443cb87be 0xb8c3aa43df924e 0x173c12685ca9243) (w 0x93651e859d18ca 0x5ca2cec1470edd 0xf4a3b7ca15187a 0x3c05043d380c6)) (q (w 0x325446049438012 0x30c2278b50929b 0x232c484862092cb 0x936126828a92cf) (w 0xeb63b2865d0759 0x27643dd834710f5 0x1c66403871892ef 0x12da302c29f0c09))))) (q (q (q (q (w 0x16024bfc4b317e6 0x340a372c5790dca 0x66c3bf49838baa 0x10024c6ca6b0f8a) (w 0x103c43b499f80f2 0x3f4015817e9343 0x271647c8738937f 0x140428284091a7d)) (q (w 0x37412381668a03 0xdc436e866b0caa 0xa6414e8c1e81bb 0x1f843f58d1282cf) (w 0x4b2123c18d0dee 0x12e43a9412d88d2 0x1f843f587f31aa2 0x124430443718fea))) (q (q (w 0x320406481250246 0xd1c1b88baf0a3a 0x31cc02187f50f62 0x1bdc0e2835102ce) (w 0x222c6a84247848e 0x132455f86910fde 0x33406487e5024e 0x1f843f5812f02ae)) (q (w 0xdc63f88c730fea 0x31d45a187530fe5 0x31cc3fa822706e2 0x4842874371983e) (w 0x33c197425784ae 0x49407c80fb022a 0x31dc056849101c2 0x2433e837104ae)))) (q (q (q (w 0x1fac4f88c730cfe 0x96411383310fc2 0x1bdc3d88c1f069a 0x272c34c40ad831a) (w 0x26e431885830cfa 0x12e45228aa71302 0x1f843f58d510d76 0xd2c3fa833113e2)) (q (w 0x2b60c686f7015a 0x17403a8071079d 0x291467c86de80bb 0x2cc022809507a6) (w 0x33f43f580b5016e 0x124428540718fc2 0x109463b83cb148a 0x33f43f5805d00e2))) (q (q (w 0x10945ea405d8fc2 0x123a038c7e10fd6 0x1c43f280758992 0x1fc468987f5068e) (w 0x1fac63b84290922 0x2563f08cfd0fde 0x1fc433e858316cd 0x1fbc1a384c9091e)) (q (w 0x2de3f08cfd0fca 0x1fac05b8d130fe9 0x27c436f40b78fc2 0x25405a80b7185a) (w 0x1bdc3d880ad00ba 0x71c123405d831a 0x1aec59d4095831a 0x1c2056c7e10fd6)))))) (q (q (q (q (q (w 0x1f940568c770922 0x1f843f587ef00ea 0x1c63fa83470fe2 0x260439d8a510bbd) (w 0x144415682c70fe6 0x1c44a485b1064e 0xa84689830f04ba 0x1fac3f081670532)) (q (w 0x1bdc02e8281120a 0x17604a818d0f62 0x2842038c4771245 0xd1c3a9407596c2) (w 0x266c3d887f50972 0x1fcc04ac7eb0fc2 0x2b430887e2815b 0x1fac0c387c8815b))) (q (q (w 0x2de1df83fc816b 0x492070c5850b79 0x1eea07cc12b05ce 0x266a08ac1371a4e) (w 0x21aa0b3c7c90f7e 0x1c0a08acd15022a 0x91e3cd87ab190e 0x294a12bc1870f7d)) (q (w 0x61c36b42e78436 0x22f43e783718122 0x108c3f843cb8fe2 0x108e14485c087a7) (w 0x72c543895d0a15 0x8b40338b02891f 0x136c1a683e50b46 0x72c6104067891e)))) (q (q (q (w 0x77c1e043e5869a 0x23bc46a881f11ca 0x246428b84a304d6 0x104c2058a430512) (w 0xfc48b86fb0d3e 0x1e409787650c8a 0x9dc456861902fe 0x57430c8307060a)) (q (w 0xcac1938bb50972 0xa2466a8c7a82bb 0x1d8c01f89f90796 0x4bc25c86191522) (w 0x574520832b00be 0xf942c1825504a2 0xd3424784db00ce 0xe4c30b81c5039a))) (q (q (w 0x2f0a033c613069a 0xcdc529415d85d2 0x2e1c4934251827a 0xda42c0425592d2) (w 0x321c183c23106da 0xf541ed856c8797 0x1e340cf87a087b7 0x6940cb87c487cb)) (q (w 0x144c43943e587ca 0x318442e440b90ea 0x20f410382a6891f 0x12463498224854f) (w 0xa2a282c95716e5 0x1b4a145c59b1696 0x10c45d380550716 0x10041ed8397086a))))) (q (q (q (q (w 0x2dc40285130a2e 0x1d8c3918987077e 0x13fa28ec7650df6 0x1c140b683ff0732) (w 0x1d8c3b2869b130e 0x68c493416d8812 0x161447541a38822 0x104622d812487ff)) (q (w 0x232c464860f1791 0x23ac1a387ca8b47 0x18264d989208b63 0x1dfa335c8f911c5) (w 0x1184208467d8bfa 0x19fe64689b08823 0x7bc113829b04ed 0x1a4e0c387068d23))) (q (q (w 0x143c6a883ef157d 0x1a6635d8bd487df 0x1b4e5b98bc7173d 0x2722381c3f10ae1) (w 0x16d41e247a1838e 0x13fe1e8870109fe 0x1bf428a8a8315bd 0x33ec2ab8761141a)) (q (w 0x13ac1e887430c42 0x34fc57f89bd0e1a 0x132c267896d08fe 0x1ef43d987c70d7e) (w 0x1afe3e285f30c4e 0x155c59a82d70d79 0x164c2f9862119f6 0xf1450685910db6)))) (q (q (q (w 0x1ecc3e387610ea6 0x155e2f98aad0f7a 0x11e423f83d10e86 0x2d4a2c8c6bf0f8a) (w 0x1afc2c883d109fe 0x188227fc5f30f8a 0xfd428a45558aaa 0x1dac5ac864d0d56)) (q (w 0x1efc3e48c5f0d32 0x276c16b87b30f8e 0x11f4227878d0bc2 0x164c2aa8557089a) (w 0x1d4c1e2872f0e86 0x2ab44b6847707a2 0xfd627f85f30c4e 0x1136285847712d9))) (q (q (w 0xfd627f83f50972 0x1b8a23ec9a30af5 0x8bc5c944ff89b6 0x207a2aacca5106e) (w 0x6c60d681b1174e 0x4fa2abc8fb15b5 0x1f60ba817100fa 0x50a2c8c1510de1)) (q (w 0x34243fb4143971a 0x5ea23ec23108fa 0x16440be4593995a 0x16464e18b1d196a) (w 0x262234cc4830f59 0x304c37846bd8bd2 0x6942f788468d7f 0x101438c45ef8906))))))))) (q (q (q (q (q (q (q (q (w 0xb641228459073e 0x238c4918a23124e 0x2264413843f16fe 0x1eb424181a509ee) (w 0x1b720d2c7ad0bde 0x25a449384bb0812 0x1d943828ae708f6 0x116614288e2873f)) (q (w 0x226c2f7cae30a19 0xa0421481a5119a 0x296c471878911e6 0x19143678a9d140a) (w 0x6960d288cd108e 0x10fc3c48d1315e5 0x211c44d88df140a 0x2a741e886c5034a))) (q (q (w 0x269405f84a48dc7 0x2a7452d88468e1b 0x1bec0a0870c8e33 0xcfc037470d8eca) (w 0x13445c7866501b6 0x4c432886470dba 0xff41cb8027080a 0x2ec14180910bca)) (q (w 0x115c06e406f8266 0x36e5c183470c5e 0x376136856b0a85 0x77443086190fb1) (w 0x256c47788e901ba 0x36c47b89b70e22 0x1a6c0b6840507e2 0x12dc25c845d12d2)))) (q (q (q (w 0x21e403783b90966 0x1f4409b8135117e 0xa04142812f0176 0x2445ff890f02e6) (w 0x1c4c4ce89b90d8a 0x1914339865d0dd2 0x1d843b1898107a2 0x237444c88270eca)) (q (w 0x45c423889b11be 0x6943718a9d119a 0x1be38c88f3014a 0xee425c89d307f9) (w 0x12ba052c4b70962 0x19d41dc870118da 0x29409781730dd6 0x2a742fe884681b7))) (q (q (w 0xe4a037c06f0f12 0x1f4206ec2a7161a 0x1b8c54e88cd0376 0x31c435f41178806) (w 0x1bc3f981a5196a 0x29408084488263 0x1f42052cc1302f6 0x2940aa8879074a)) (q (w 0x2a7446687590856 0x1bc3f981a50dc6 0x4c43c482870806 0x2964238117117e) (w 0x10fa08bc4d90f11 0x5b654e813595de 0x16443e88a0110f1 0x1e2447786450cbe))))) (q (q (q (q (w 0x6941408287107a 0x23dc052806f0fe6 0x1d1c47988bf02da 0x2a7439c8847153a) (w 0xa9c0988116854f 0x23da08bca9d108e 0x45c198816d134e 0x17f43c442a78972)) (q (w 0x4c64238a9d0262 0x1fcc0d2859113bd 0x2da037c11700de 0x1b8c4668bd90eb2) (w 0x1d94374806f117e 0x45e4778131108e 0x1a6c39782a70845 0x374479841b07a2))) (q (q (w 0x23dc0378789022e 0x233454e80a502da 0x31e2037c8470dc6 0x321c4ef40a5967a) (w 0x1b1454e806f1136 0x209c30040dd87a2 0x45e199835b11ba 0x21e467e8d0519d5)) (q (w 0x1bc44d854f022e 0x237c2aa41178662 0x247a098c06f1136 0x2ce456680790502) (w 0x2dcc2cb83310766 0x3c07288df173e 0x1ce20b6c06f045e 0xc449c41a58c52)))) (q (q (q (w 0x3345b942a7806e 0xa9c44d86f11796 0x5b43f9439780de 0xa9c44d88df0aaa) (w 0x24e20b6c39700de 0x5b402f8a730a92 0x5b654e806f072e 0x4bc0728a9d1349)) (q (w 0x1fca1cbc1510fe6 0x27c4651878915c2 0xbf443043b380de 0x74c07282ad0606) (w 0x106c65e83248837 0x1fcc492807904fe 0x1adc1d982810262 0x3943b286450cba))) (q (q (w 0x2a741cb806f045e 0x33444d8d588263 0x289a13fc1310de2 0x160c05b840319e6) (w 0x23bc3b2828d0dd2 0x22fc10880cd1002 0x4c4378816d0f02 0x9fc037827100f2)) (q (w 0x2a7403c89250fe6 0x3340be427f81ca 0x5c409b87d0819b 0x33209bc7650cba) (w 0x22fc09b87f304fe 0x5b40728a9d0f02 0x5c2066c1310de2 0x13e44c8175009e)))))) (q (q (q (q (q (w 0x2a7406680a500dd 0x33619c843e814b 0xe32098c5830571 0x18e453b4137881e) (w 0x9fe3888c5a82db 0x2ae1d780ab0b9d 0xae611380670d2d 0x244c30b8cfb11d1)) (q (w 0x16cc63185f10ec2 0x3ac02782f8864b 0xae419288611a62 0xcfc0528cdb0fe6) (w 0x1eb43e889df066e 0x262c32e87891a26 0x238c3b08765052a 0x237c46e882701ba))) (q (q (w 0x13e198806f1136 0x11ea06ec19f0375 0x126431d41bb95ee 0x244c66e85bd0b06) (w 0x12e41e8872f0ec2 0xc964748a9d0d36 0xc941cbc535145d 0x24dc1cb8cdc864b)) (q (w 0xc96477832511ee 0x33f40de833b10f1 0x16dc3168331048a 0x226c46e882703f6) (w 0x6942e0433b80de 0x23dc1e8872f153a 0x69430e833a834b 0xc9449383d10ea2)))) (q (q (q (w 0x2a7434d889915fe 0x10fa0d2c8f711ba 0x6942de8629153a 0x2a7434d83d10e5e) (w 0x2a74493847f11ee 0x226429b8a2e834b 0x158c1e8872f11ba 0x1a6c22a847f0c4e)) (q (w 0xc940d28a9d124e 0x321c4208878834b 0xc9654e806f1136 0x1ae219dc3d10d8a) (w 0x147c105846b131e 0x158410689351682 0x1c4453b86990c2a 0xcec47b8c450b36))) (q (q (w 0x11dc037889b115e 0x2a7434d84b9124e 0x1882105c1a511e6 0x2a742a6835714ea) (w 0xf5c69182f6841b 0xcee2b785710a72 0x74c43c831105ed 0xcec10882771832)) (q (w 0x91431f85f10c42 0x209c47183570662 0x2a74037889b1132 0x1b143b0898b1226) (w 0x12e43b1872307a2 0x244c10685cd0b06 0x12e41e886c50ec2 0x82c477869b08aa))))) (q (q (q (q (w 0x2a7449381a511e6 0x6964578a2d14aa 0x1f42105ca83087d 0x2a740d288f7071a) (w 0x238a0d2ca9d167a 0x185c045420d953a 0xcc0458ad28677 0x844381427384e6)) (q (w 0x23a42a0827304f6 0x1c8c03782010a8e 0x15342e785830ec6 0x1c4c20788f30ba2) (w 0x9ce0d284030ec2 0x15c41f88541145d 0x1bc13982770422 0x173c2c187630e46))) (q (q (w 0x17442a6883d11de 0x1d84389840f11e6 0x83414081a50806 0x11e416c899884e7) (w 0x288c3108245073a 0x1b143b0891306ae 0x15c41ea83b387a2 0x74c0fc82770422)) (q (w 0x160c477854d04e6 0x23cc2e7883d0ba2 0x237444c8827081e 0x1d8c3918a9d00de) (w 0x83414081a50806 0x7bc0f8808a834b 0x83655b87d083e3 0x2a740d2813511ed)))) (q (q (q (w 0x69613f883c826b 0x2512139cbef0d79 0x9fe4d2843f0626 0x226c46f899b15e5) (w 0x10fc189c135119a 0x4d44668a9d0a16 0xe5c66e80e087ab 0x1fe445740e18806)) (q (w 0x20fc07088f307e3 0x233444d88df07aa 0xf4439788ef026a 0x226c46f83f081c3) (w 0x288a1eac135119a 0x23cc23b839719ba 0x23dc4cd850b07aa 0x233444d88df01c2))) (q (q (w 0xc4c41d40e1826a 0x226c287850d0432 0x1b1409a88cd153a 0x1f4210cc0e107a2) (w 0x12e44cd88f700ea 0x4d4466889b11be 0x143410c88f311de 0x1d60708135119a)) (q (w 0x10fc027820d11ed 0x1b1409a88cd153a 0x1b04225404f87a2 0x186c23a84db183a) (w 0x27dc05283a909ca 0xa0419889df0ba2 0xe5c54e88e3087e 0x13c479879305e6))))))) (q (q (q (q (q (q (w 0x4d4466807506f6 0x28aa052c8df1136 0x157c47182810aae 0x23cc3c980a51262) (w 0x1bc44d88df009e 0xe5c09a88cd153a 0x1d41bd837905e6 0xc9408b843e809f)) (q (w 0xf44362872f0e86 0xe5c53788e9153a 0x69447b406f809e 0x1b141408331064a) (w 0x237c1e888e3087e 0x1bc479804f153a 0x1be2e38ada809f 0x204a027c04f14a9))) (q (q (w 0x12ca03ac3790b4a 0x10cc2f140a589b6 0x1c9c32386d5056e 0x16dc2cc86250e4a) (w 0x14c011824903f6 0x33041368a350736 0x1d8c49586450d3e 0x111c1ec89810e76)) (q (w 0x141c28640e18a26 0x24bc2f987af1336 0x1e943cd848b08ee 0x1e9c308804f0f56) (w 0x1d450d41178c2a 0x121c08b87930c2a 0x13a03ac7a50f36 0x4d62f981178c22)))) (q (q (q (w 0x1d603a87af00e2 0x12e431783470f19 0xf443a8850b0f5e 0x4d63d7813500ea) (w 0x2622106cbb9188d 0x4d43cd87a500ea 0x20040a886d0826b 0x1b440bd421999b6)) (q (w 0xa543a588e2856f 0x4d43d582190ed2 0x1e5c1448d168433 0x18543d381350f56) (w 0xc4e10c87950c32 0x1da44ff8a890d5d 0x26d43d343138626 0x146c3d443258f2e))) (q (q (w 0xff43a285970ad2 0x1a7c374872f04d2 0xc94322876507a2 0x18c03081110826) (w 0xa240be817b00f2 0x4d43d582190f2a 0x54451d8769001e 0xd4c08b42198626)) (q (w 0x4bc3c68313866e 0x8643cc879702fa 0x18543d343258c32 0x23e430c8797136a) (w 0x1e4049809d0f2a 0xc9615b8135064a 0x184402783531911 0x16a43d78339025e))))) (q (q (q (q (w 0x1e6403a879b0f4a 0x13a03ac3250432 0xc963088c890576 0x1da414a83a50f19) (w 0x1eac10c879900ea 0xcdc3c64075826a 0x2c8c1ac421986a6 0x318c37a8331031a)) (q (w 0xfc1cc82b9090a 0x1ea42898b170a7a 0x1d427b87a30f22 0x1d8c4958a690a9e) (w 0x17dc2f886450d9e 0x33ec2f987af0bea 0x1e9c64487611226 0x13c09a87ab0c2a))) (q (q (w 0x63412342b98c22 0x1d432286cf0572 0x20943d74247826a 0x210467d879f087e) (w 0x1b143a1814702d6 0xc941e88219128a 0x13c3d382470f32 0x1eac30886151912)) (q (w 0x1d603a878f026a 0xc5209ac5130dd9 0x1adc32f8be31a3a 0x12f44de416b8576) (w 0x97c18a42198976 0x1782123c2bb17c6 0xae615d854b1622 0x38a18ac9270fcd)))) (q (q (q (w 0x179c5df432581fa 0x1cd43fc40d381a6 0x13fc4c443799312 0xaf41588a3e8737) (w 0xea60758074874b 0xbc02442138426 0xbe23a8129074e 0x72024c4db0961)) (q (w 0x123c19e43d58c22 0xf54027433d90ba 0xfc626d89aa87ab 0x15ca1d4c3a91a3d) (w 0x1a1210fc21f0786 0x2d3c106441b82a6 0x302c347838b0daa 0x1c4c1df84470442))) (q (q (w 0x2d0c02742218ec2 0x1db405a8cf68847 0x184439e40b5831a 0x10ce66f88ec8857) (w 0x276a22ac6130039 0x2443f044578be6 0x248c546896888d7 0x1104027447b8906)) (q (w 0x1216309804e8883 0x182a163c2c7009d 0x255c02744998baa 0x13662f5804e895f) (w 0x112a169c5d505a5 0x1754224444b8baa 0x1116222804e8893 0x186a27bc5ed009d)))))) (q (q (q (q (q (w 0x175416844ff8baa 0xb36166804e85a3 0x29ba283c5d50d61 0x17544ae451b8baa) (w 0x151e2ea8b408a83 0x2f322a4c5d51615 0x175460e45558baa 0x157e2ea8c548aaf)) (q (w 0x33d21c9c5d50725 0x175460645618baa 0x16462ea8c208ad3 0x1d322ccc5d516b9) (w 0x175454d45a58baa 0x17362ea8aae8b8f 0x32ba2f3c5d51921 0x175462045eb8baa))) (q (q (w 0x18062ea88388bdb 0x1282305c5d50ddd 0xb2c02744a18baa 0x13f62ea84fc8597) (w 0x13a308c5d517dd 0x17543db46139516 0x18a62ea881c8c37 0x240231cc5d517bd)) (q (w 0x17545df463b8baa 0x12d62ea84b48ccb 0x165a2d5c5d50b55 0x175423245978baa) (w 0x16862ea85a088cb 0x13a333c5d50ccd 0x175432d45218a42 0x19ce2ea86968cb7)))) (q (q (q (w 0x13a33ac5d512fd 0x175467445058a0a 0x9ce2ea82728d0b 0x13a20ac5d50829) (w 0x1154027442b8856 0x11564a38876809f 0x233a2eac1c5142d 0x346c2d1468f9762)) (q (w 0x13c626484f08d2f 0x10fa34cc197087d 0x7d2358cc4d0336 0x1c2435886bd8c2a) (w 0xcc4358c199029a 0x1af235fc619064e 0x147235ec1990c32 0x34c370863f0972))) (q (q (w 0x1af403c8615022e 0xc7c35883471326 0x6a440587090d7e 0x31a438586c306ba) (w 0x54430c81b902aa 0x111a069c199029a 0x84430a8117198e 0x202c1df80d306bb)) (q (w 0x6e40aa8c690e16 0x34e0cc814d02a2 0x34c1df835d0b2d 0x165a358c19905e6) (w 0x66435889911872 0x1ac608b82f301a6 0x8c418385970a09 0x34c0cc86b10e16))))) (q (q (q (q (w 0x18820ccca8905e6 0x18643fe46b18be6 0x66430c80648d7b 0x271c04e82de80cb) (w 0x1960698065139a 0x1c04e823303e9 0x66615d894481a7 0x7d63b185131a8d)) (q (w 0x1c8c1468d190add 0x153c66042338ec6 0x21cc58b884a85bf 0x2acc43646bf90ea) (w 0x2acc42a46c190ee 0x66442f46e390be 0x1bb615d8b7a8dd7 0x1bbe23a8557022d))) (q (q (w 0x1bec38284ed1541 0xcdc21f44ed8eca 0x1bd668987728de3 0x15e2381c09f007d) (w 0x65c3dc451f8a3e 0x66c37a88548e33 0x1ee44278859033e 0x1bd438c87968deb)) (q (w 0x21146548a528deb 0xd5238cc8631096 0xf445a286c50502 0x47408f812107de) (w 0x213c42c8d51107e 0x218c1a38ba2823b 0x28ea08fc7b90dea 0x32cc04980af00b6)))) (q (q (q (w 0x47462f8d511546 0x1e5c42c884f19ee 0x1bd44318347032e 0x66c3b981870fb6) (w 0x47c3dc819f10aa 0x31fc08c817e80b7 0x474287805b0086 0x65c3cb8863068e)) (q (w 0x1dcc37a81870fb6 0x1ee40cf88550336 0xdfc23483b480b7 0x1174364801c815f) (w 0x213c6a886bb08c6 0x67c42a81870fb6 0x66c3b9803d10b2 0x4663dc81970f2e))) (q (q (w 0x20bc0978bab0e31 0x191466d817b0cbe 0x317c1f083ed0236 0xd1c01e811909ce) (w 0x67c42a8cf71aa2 0x21640cd8773109e 0x61c3ed81970f2e 0x46637a88630f72)) (q (w 0x32cc3fe8bf70245 0x65c3cb8093012e 0x61c3ed819b0ee6 0x46e08c805b0f72) (w 0x47641f812d18ed 0x46c08e83ef0161 0x1dcc6a8805b0232 0x65c0cd88550f2e)))))))) (q (q (q (q (q (q (q (w 0x213c42c87b9033e 0x466172830c80b7 0x20d208dc3a3007d 0x47608b86150a36) (w 0xf5208fc92b0ec5 0xe6c436412185e6 0x219c3dd843f033e 0xfc12383548247)) (q (w 0x4b632f86b70d9e 0xe4c198825302d5 0x191409681210c8a 0x4b609083930662) (w 0x1efc442819f0a05 0x5ae25c84db136e 0xcc40e6812d0245 0x48e0908393069a))) (q (q (w 0x312a096c2f30039 0xe140b3800d0336 0x26fc364424789c6 0x1224093812b08c2) (w 0xb9a095c10106ee 0x2da43df8867027a 0xf9409585d31106 0x2edc01f8421084e)) (q (w 0x7344c686f71a6a 0x93c1a683310b4e 0x4ae0e281cb061a 0x1efc214819b0031) (w 0x173c0068013002e 0xbcc129812b06f2 0x48e09185a7039a 0x4b40918393022d)))) (q (q (q (w 0x1eec0cf886c8247 0x1efc0cb879a8257 0x21d409e8a36825b 0xd4a127c8bb0f9a) (w 0x89c56942e5866e 0xb943e541c5838a 0x33841c942e794ca 0x28fa091c1210246)) (q (w 0xac415e834d8716 0x2e9c59682f7125a 0x1fb44f487df03ba 0x1c4c32286b70fd2) (w 0xdfe3b187230ec2 0x153414085d10f9d 0x2c5c0ee89b505be 0xdc405b87cb0806))) (q (q (w 0x1d84389837f0122 0x1fba1bfc763130e 0xdfe1bf87cd06e2 0x89419886990005) (w 0x844338868d064e 0x159c1418b8f170a 0x39443a8b0f136a 0xbec5f182ad0562)) (q (w 0x235447281dd05ee 0xbda001c6450d6e 0x7742898b2d074a 0xd521c9cb170a4e) (w 0xc9c51f8331050a 0x84415682b1057a 0xd7c1c5839286ab 0x144c0ee8ba70a86))))) (q (q (q (q (w 0x1d8438986450d6e 0x15921c9c7630e46 0xa242c184030b9e 0x9a411980b70502) (w 0x1a7c1798a3f161e 0xbb424b8763130e 0x191435b82f703b6 0x2fa2176c94501ca)) (q (w 0x59428b41398272 0xcfc16d843f02c2 0x4e43b082ed0bee 0x4e64c086f9077e) (w 0x6c0a8814d0dc1 0x22341088355065e 0x10fa0b0c2ad11a2 0xca424f833102c6))) (q (q (w 0x34f45d3812f0bb6 0x4e443982ad02c2 0xe4c44688d105ce 0xdc41bf8003077e) (w 0x1be432286cf092e 0x1d8c39181b11302 0x2cb41a6892c8007 0x4e628981dd174e)) (q (w 0x58617c822305ed 0x58e4ca81890e0d 0x16a0b2c6150dc1 0x65c3e442238c32) (w 0x286c39e42db8f4a 0x138c10482db0b52 0x5f216dc12d07ca 0x15545af85971572)))) (q (q (q (w 0xc940df42e782a2 0x724123837312de 0x66c56842ed89c2 0xb4c173419b949e) (w 0x270c17681511856 0xb9e0cd898d05b6 0x1cbc15d85c110ed 0xfc48383d1128a)) (q (w 0x318c31e86590b06 0xd3407280e2869b 0xd3e1a78403001e 0xd5607b89e702f5) (w 0x1bd424c834f05da 0x31c173830b03fe 0x124c4b78c83008e 0xb6c0cd81c9048e))) (q (q (w 0x3512023c98d09c2 0xd340cdc1f3184e 0x71c155811918c6 0x71c0cd41198386) (w 0xbac631834d0386 0x71c15581191936 0xbbc64d41198386 0x4620cdc1c705d2)) (q (w 0x3941b984031906 0x66c07f86f501ee 0x25bc1d880f901fa 0x13840e782470926) (w 0x46616d898d008e 0x70c08c834b18b9 0xec407c80fd01ee 0x91c1b9849312de)))))) (q (q (q (q (q (w 0x138416d8047039e 0xd540e04047931a 0x2419241198396 0x38c07f8a188337) (w 0x31c0cd8119001e 0xdcc249896f0762 0x11c0e581cd048e 0x1db44c684e105b6)) (q (w 0x59c0c380ac808f 0x1bdc02382db0d76 0x27c0d38994815b 0x16c37140c7813a) (w 0x466506876081c7 0x265a0cdc3470f91 0x26ca0d3c14f02a6 0x66c3a941f389b6))) (q (q (w 0x72441688a7022e 0x66e25c81cf039a 0x73c0cd844d1059 0x29a20ffc1cd0392) (w 0x7fc1cb8d2d15d2 0x66c0e781cd0392 0x91e032803e83ff 0xae449d891510e2)) (q (w 0x32dc1dc821107fa 0xe0429686e50af6 0x186442c81170a62 0x7240e686151a5a) (w 0x261c322869f039e 0x91c48a42ab8ec6 0x21c445b80b70272 0x31415882bb17ca)))) (q (q (q (w 0x144c4ed85df085e 0x1c844c382ab11ae 0x26043b18713141a 0x216469685690ec2) (w 0x229c30c8615022e 0x333c21484030502 0x66c0ff88db0b96 0xe040e681c9039e)) (q (w 0x221c298852f0a46 0x194001803e8273 0x1fac09e885910e2 0x2b0c28b86190c2a) (w 0x59c4c086f9114e 0x22dc4d984b906fa 0x32dc46b813903e6 0x7cc29883810a5a))) (q (q (w 0x45c4dd41398272 0x4f60e481cf039a 0x67c67041398272 0x14c4299863d0f92) (w 0x7d20b3c139118a 0x2f6c462419b8b0a 0x7ce201872d0272 0x7240e786151375)) (q (w 0x154c31041ff839a 0x11fc36e82ab8416 0x249c26584cf1226 0x4f42b4869b0ec2) (w 0x205429181ff1a5a 0x20b409c88c5110e 0x7340e781c902ce 0x67c3e4413d83e6))))) (q (q (q (q (w 0x4e609e8139118a 0x24b209ec4b90c85 0x1ff4370870b03ba 0x726525862082cf) (w 0x266a0e6c1390709 0x4e424441cf8272 0x7fe09c8a1a83e7 0x2afa16dc1390f25)) (q (w 0x4e400a42e78272 0x2e09c800a802b 0x1fe2174c1390bd1 0x4e43aa42eb8272) (w 0xc2e09c8a7c85db 0x31da192c1391775 0x4e4272434d8272 0xd5609c8b36869f))) (q (q (w 0x33421bec13919dd 0x4e46a8437f8272 0xe1609c87568703 0x29121d1c1390e69) (w 0x4e400843a58272 0xec609c85a88023 0x26221dac13917f5 0x4e465543e18272)) (q (w 0x108609c8c2487df 0xad2213c1391a25 0x4e45f642b58272 0x117609c860c889b) (w 0x1682231c13908c9 0x4e436344658272 0x122609c860488d3 0x5b2126c1390499)))) (q (q (q (w 0x4e41bc416d8272 0x124e09c8cf686f3 0xe6a24cc1390d59 0x4e4139439b8272) (w 0x69609c81a484e7 0x5aa057c139015d 0x4e4658416b8272 0x13962ea8a2a8273)) (q (w 0x115e1b1836508ad 0x1ba4108899f04f5 0xd841af8765088e 0x29c471427b86ca) (w 0x1d94374840107f6 0xa843bb836106be 0x9ee13d80a78502 0x1e41328af505f5))) (q (q (w 0x1adc2f284010fbe 0x1d9432284470dd2 0xfc1b2836106be 0xcc40d2426584f6) (w 0x9ee1ad83570502 0x4641b1836514f1 0x148e30a887c8233 0x21f2296cbb907f5)) (q (w 0x14c608c852f822e 0x33ac03780a70ba1 0xbcc29888650462 0x1be291852f0a36) (w 0x100c1b0835f0a59 0x47c2a1406f80de 0xd7c037883303ba 0x1be291888d06ca))))))) (q (q (w 0x1be03782651121 0x29e26d84f70961 0xd7c1cb8aed1119 0x2b2132c11f06ca) (w 0x12e424f88811576 0x1bec2f182ad0c7e 0x1d9452d85f1141a 0xd941b089db0ec2)) (w 0x2414037889506c6 0x22541448457113a 0x1b1c83300de 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,579425458040170711469877747741),(2,14794586003383372562438),(5,98967590600839),(8,810744151738220686),(10,98967590600851),(12,657604719695413264),(14,1753270),(23,4381532852081048213366829793575056),(29,1139543212648267957),(31,1425454),(35,1139532211424223265),(36,1139534415481421978),(39,1753202),(45,12214255649),(46,6899870500373311791134),(50,118210050777247),(51,1139534413333717165),(53,8388870173),(54,916146359274931756155043266610),(55,16173785143),(56,1777780),(58,123709487775768),(62,7890565457472423925014783756255249),(63,1558330689396105290),(65,563003285842821152),(69,126456119214177),(74,8302030238648714027038),(82,1139534415481356442),(83,9335065931621728469106),(84,117657408643153),(85,9335137998562622144688),(86,1139532212363747361),(87,8154420253965228908694),(90,1013430325702017057),(91,1504261105521393678),(92,1080990366688133217),(99,8264929562377642434593),(102,8389091360),(105,8671005642625087955083),(109,66196436693305051794628622),(110,53332421509149),(112,1382802750310584181911351040286974821047517218),(113,1080987068085764150),(122,657601420891791393),(124,972877035583225992),(131,203417369329699),(138,981886983951605787),(139,1761394),(140,63226415374391),(141,96768432128015),(142,9298240006267632017610),(143,359),(144,933943),(145,139104395567159),(149,123157785034785),(150,13087473697),(152,1085481871150817389),(154,109412398879118454434881627),(155,563012082338103325),(156,8302030249098034733250),(158,1139544861982556253),(159,117570471193471488694116358),(161,435578046347533668746836626380672779640838),(164,122407096840672632358789126),(165,986403780672307293),(173,102265185853575),(174,139102986379445),(176,93702598165046504173453352),(177,8264798946442770391071),(178,968354193495605350),(179,4746653354684074017435684610555951),(181,12987647360107982422096),(182,626471413245788021328593789104),(184,1288047087694594070),(185,1288047087694594062),(186,1288047087694561294),(187,716157013214765191),(193,139102985584672),(197,584376010304803064581752946794),(198,10604445729),(199,8633923006042299809964),(201,1008926173902356513),(204,63225878470678),(205,4612203994514123972650),(206,68726725247035),(209,53332219731985),(210,1139543212648005808),(211,8080511661237051899962),(212,80273610948643),(216,199027308847139),(217,873790146729820294),(218,873792345753075846),(219,873796743799586950),(220,124804368777350),(221,136129065463146919049809389030130734678022),(222,14905419600110310195234),(223,873791246241448070),(224,873793445264703622),(225,873797843311214726),(226,8486344547104082747565),(228,1693492012718645352),(230,116561924391106),(231,1139534415615557826),(232,262473513392659557448776220682),(235,2089335797133173826439968242941962),(241,10846928735012546469894),(242,2069053383298060412922936460328966),(243,10847144912192706764806),(246,8296213649545309759541139105619982),(248,100617059360865),(249,977399330331181209),(250,517973337956999210),(255,1013429227600052418),(257,101716571013289),(259,1139543212648169641),(260,10201727009),(261,15089999657226100555808),(262,58829979648070),(265,68008792679818029053501463),(268,117269494288334069109948482),(271,1630361895557357579),(272,9774940824157369249809952844001855288899333668874),(273,14428848161),(274,10994736881380184383498),(276,14353071147702035234888),(277,6899798441129268748321),(281,8486484121854327742506),(283,1753274),(284,1053937981860438154),(285,1053944578930204810),(286,1053944579064422538),(291,118210050646062),(293,114852565067384285721010205),(294,9335137998015014060212),(295,70730204065604703808315424),(296,50031738830877),(298,981863890114248736),(299,13086498847),(301,708169410360627974135089586208),(306,7651336259),(307,1360149213027319846),(313,9335137998014946754675),(314,792729752825061391),(316,792729752825872427),(317,1441290985154633760),(319,265742616732360726),(325,9335137998015014084826),(326,59380809293866),(331,2271877479334687806636249575604240),(337,120409073901718),(338,15053052125886106181698),(339,1058448728514551943),(340,131953543487662),(341,1012748595774693332625628872736),(343,13355960682153648021546),(346,72846082621489861283414185),(347,968361341394960408),(348,66499000275189672045895722),(351,11289668611578937106450),(352,282270278373146871828672757766),(355,102816485367922),(357,846779546564911218),(358,102816350888050),(359,117657408233504),(360,837769598330101875),(361,819754100241612915),(365,1085491219483205826),(367,13208386732862775025702),(369,139102986346675),(370,517946396431851546),(371,1013429226861772953),(372,9335137998014409965762),(373,1085491220020125890),(374,98968060395688),(387,129205704024239),(389,9335038905077705801922),(393,968306359168901146),(394,8264852962146884255774),(395,136123914096138964260731154650329780404230),(396,132506252443793),(397,94904624852840169098043423),(402,9335038905077571535002),(413,12282019937),(414,896339319089546933522122850346),(420,2515266397298923014271456770277404),(422,1013426478418247825),(423,8892344074404938547394),(425,517946946456313882),(426,121510599155912),(430,64986072248360947698982986),(433,842268795547967543),(435,126457260597382),(440,50030933434397),(444,1139543211977138370),(446,842273747646120104),(447,8892393593657189851303),(448,1013430875457790097),(449,9335038907827223019674),(450,98967590625448),(454,563003285104230429),(456,1892534),(457,4243233078744281702447),(459,1892466),(461,1139543211977171138),(463,123314123386406113793802265),(465,9335065932723790733506),(466,1013431426891710658),(467,7416487435122425118868),(468,1013393482733314071),(470,25840670990362),(471,132506990485680),(472,1139534415279964305),(473,17281992426349122688205219799968792608),(474,1013430876666085521),(477,563012079787966481),(478,76473192009122789901680778),(480,284756435538809090376894529542),(482,68727195140188),(483,1058469622188712090),(485,1441281085925613600),(486,175925820121117),(487,128656552321162),(488,413),(489,131951999451169),(490,1491058),(493,1630361895557537869),(495,1134986277444845600),(496,1139543211977146562),(497,8855504637149830373548),(498,15033630753),(499,104581381609640741120475162),(501,6494028612805793497224),(503,1013428127618662594),(504,139103322202307),(506,68727195181084),(509,183623811153990),(510,183623811153934),(511,9298194903193631940710),(512,183623408467982),(515,842273747042099354),(517,8634112156672665083962),(520,959382729375531144),(522,76473413581726355199197299),(525,120408268595339),(528,76473450461724047117402288),(529,842266599142613106),(531,1139534413803233425),(533,933921),(537,1080992568865276009),(539,1522266157712302098),(540,1522279351851835410),(543,491552),(544,120410953375858),(546,120410684416114),(547,58830449360938),(548,963886882650996851),(549,981901281160478835),(550,98967590600871),(554,131953878499389),(556,3154452512),(558,72844680538322124993282214),(561,76473598008652290116305011),(562,76473229073769164979773555),(563,8855419042361449373723),(564,626470505961055440206086897858),(565,107212987293711),(567,9663946783),(573,1139514066327568409),(574,9298240006267967332527),(576,118208171499662),(578,1499250),(580,1085466478256726191),(583,8634112154473641828406),(584,14905446625006609326090),(585,1013430325701976209),(586,1013427577862815896),(588,72846082657523057020125360),(592,542274563620424977696712343667),(593,1558296054712582170),(594,1558295504352788506),(595,68723436552224),(596,7969948287086235893896),(599,7158178972145177116786),(602,71031291804385585078034547),(610,122407429003680743806222365),(611,12323479003411914555406),(616,123314123386407213708361757),(618,2515266406971510306941989988876316),(620,15235440754),(622,1139531116543705242),(626,76171219020333935068840108),(628,68009751991583457846370444),(629,3187027),(630,284756435760210560451598303238),(631,6510051359),(632,563008783400542234),(633,409860003831472142),(634,123155504037921),(635,14161436786),(637,117570471175457090184601610),(638,851280397144834163),(639,126458199982195),(640,1010265462141132823407404531744),(641,1585320401323032608),(642,581890458266250536891381235826),(643,1103499570611110003),(650,194620672491619),(651,1558304301117038618),(652,1135009922515615898),(653,15436898419),(654,2332742054721878788405403396096014),(655,129758144422090),(656,68312389427989571186147442),(657,1892419),(664,4496777271),(667,500916249433730844048614312445708524388418),(672,134704738500723),(674,1666400589322141746),(675,1139540462862499955),(676,1139540462862540915),(677,517946396431958042),(682,6899902034917157068915),(683,121510196109427),(684,13282160193960348811304),(685,199027308986435),(686,792375319070627035314632597536),(687,56826413437437135541125235),(688,1135039055345377392),(691,463901001343385614),(699,8634085085595334041626),(702,120409610993822),(709,175924612169745),(711,1053962721878720659),(712,1139540460714754163),(713,7158160953350030573706),(714,277331515939561726010775109666),(715,6899902032168378056819),(716,76473413581726354863652979),(718,12765628834200420835359),(719,76170997623352613364146330),(721,7342856270845887814182767992504394),(722,9335002864184515059827),(725,72544293987523164351414387),(726,1080994218401956012),(727,1135037413930541228),(728,138553900974141),(735,1657386792527921199),(739,1135039055211135064),(740,65289410679054060817121415),(742,9298167939320630739004),(747,1058449279075737739),(752,63779392602162),(754,1504242962169978911),(755,626470203729600521703305379955),(757,626470505739608931382236455027),(758,916151800253308249208303517746),(759,1085491219214647472),(765,131956428898385),(766,3154378769),(768,8080637777418975797363),(769,11677196303),(772,1139531664017686696),(773,1139543211574403187),(775,8634112177563386011744),(776,1139543211977056371),(777,842273747041992818),(781,70730241085215083955568755),(783,113652235435006656753975369),(785,129206643695786),(786,307042983687456028022492430370),(788,626468390340871114055342456947),(789,581900129672843494267743715462),(794,62129386946608),(795,123709555384531),(796,6936818046562150465651),(797,6936818044912748806259),(802,432),(803,14351864145614343323654),(804,1080980472493310064),(805,14499438098204019736582),(806,14315123789751604543522),(807,2312442301262406305528384630046738),(808,14942159955973048975366),(809,15089733908562725388294),(810,15089887040847405711394),(811,1396172513025007638),(813,1103501769634365555),(814,3514655),(815,3547451),(816,1914056233065988110),(817,9298167939323516395550),(818,1103481976277581939),(819,70730646661362233630933022),(820,79173226307600),(821,131953073455136),(822,3186967),(823,14462490561363849658374),(825,9334894774494520754291),(826,8080637785666051260531),(827,842260551761535118),(828,3547423),(829,14499591230488700059682),(830,1008885487811026976),(831,8265105198912805240864),(832,15385107008019447037972),(833,14499591248083033849922),(834,950359589014364275),(835,3186983),(837,66195846811884692344004763),(838,3186987),(839,1135030261601239129),(840,8892172917275381571719),(841,657601420891267103),(842,8633913992795529773222),(843,60152678570769512973785292020720164960),(845,53332488618016),(846,2951812344557387202574),(847,3547439),(848,13651153627726985224245),(849,3186995),(851,819741997224288271),(852,3350835),(853,3187043),(855,684627416971264024),(856,206716575572072),(857,9298240005718076661856),(858,5387097863744825712655),(859,3547447),(860,1139543212648317098),(861,123708548259985),(862,968354193495605302),(863,7261682063565781206096727329161263),(864,8855446063957603205152),(865,80273610948709),(868,65289927305007554123473030),(869,9298244509318241820880),(870,1139535512979595432),(871,3547457),(872,968361341193633816),(873,9298217461878128738458),(874,14647165200672710262850),(875,409845160357371918),(876,3318099),(877,14942313105852063088706),(878,15052993570294320398402),(879,711649014735487006),(880,1035908187906162790),(883,50032745693198),(884,3514703),(885,8855256873742201479190),(886,4243233054552609906714),(887,8154433776309922652310),(888,3959685149),(891,15033679905),(893,3514715),(894,111838108835827811588194388),(895,1080944184179867760),(897,87420772081710),(898,3514721),(899,80273610948636),(900,842260551895662620),(901,1053922586415644778),(902,409868250168680467),(904,1139543212648112304),(905,3449191),(906,2028404386284037923462673126735878),(910,62476251390328352349334164257563279394),(911,119853277724705),(912,3416427),(913,3481963),(920,1666400589322010674),(921,8855279415932480438384),(923,12987588775371487281240),(924,4026925088),(925,3416435),(926,1753121),(927,122406174417886809864421391),(928,15705358563),(932,1859767),(933,968376734893408289),(935,950376),(937,68727195009084),(941,1085496717980688557),(942,463901001343385631),(943,68727262249052),(944,420),(945,424),(946,428),(947,8486322008206566809616),(950,10604380193),(951,10552519497137359413262),(952,1630361895557636173),(960,1053962721878532243),(974,76473192009125538680750227),(976,131953543487632),(986,175925820129309),(1003,1085463728806281351),(1022,819735405792378934),(1024,96217939001489),(1026,58830046847058),(1027,259998541189180248672323338274),(1029,842260551895662682),(1031,14698438810),(1035,2028471242300489109506482273075206),(1036,8633918497494601515146),(1040,14631231578),(1044,123709488234649),(1048,7158178969948368552070),(1056,175930249535520),(1057,15906463915),(1060,11806790008317905551392),(1064,277330306866150144393750110242),(1108,96218407903247),(1129,8855473083357954695207),(1137,393248),(1150,10603995169),(1151,196819561537571),(1153,16442941589),(1155,131951059410991),(1156,1035951067181686880),(1157,131956428636193),(1158,1080947479962943520),(1159,29058531360),(1160,19260637216),(1163,1053962173934075918),(1164,50583642456090),(1165,8264979067335235330075),(1166,1085491219751223329),(1170,17594266599438),(1171,53332220182560),(1172,106394770266968808303108128),(1173,3481959),(1174,517972787932479526),(1175,63779258556504),(1177,68722698223645),(1180,1058448728514674830),(1182,309519165923712734181814820878),(1183,175929444130848),(1184,1080983764853334109),(1185,86871284777103),(1186,3691397142),(1189,15839617219),(1190,1135035763588563019),(1191,29922832695026112912244742),(1192,747786514375157185341655736334),(1193,123155906691105),(1194,27649245216),(1196,6973693518111768363158),(1199,33067857343278268256500813882572209388418291269666),(1200,1585388572453380128),(1201,1396179110094872614),(1202,34458075608697675058839579),(1203,13873032533799022264416),(1204,53332488683552),(1205,1139543212648317130),(1206,8389550168),(1208,118208171548814),(1209,118208171557017),(1210,138554572144701),(1211,16912957501),(1212,117657543196806),(1213,1080983764852793371),(1214,8302003194510626160776),(1216,416),(1217,15235211379),(1218,1035914782559707169),(1219,3481935),(1221,3449143),(1222,15033565217),(1224,981864992377716826),(1225,1134987379708313724),(1226,1008886590141939808),(1227,837749804301860922),(1230,3481903),(1232,1080966171660525626),(1234,17594266632214),(1236,409860003831472150),(1237,14765744323),(1238,986406526565638286),(1239,96768432914478),(1242,463901001410535438),(1244,3416445),(1246,14315123807345938333762),(1248,87421510426771),(1249,102815008759955),(1250,1080959577744703520),(1256,120410952949907),(1258,119857371897991),(1259,121508115685522),(1261,63779392733266),(1262,126456320278589),(1264,247605539200129040543652315146),(1265,138554169442365),(1266,1612350795918393382),(1267,68010047157495888950247560),(1268,8633787858466026315806),(1271,1008926169741123611),(1272,842269899086766219),(1275,132505715417264),(1277,138553499271261),(1278,1135039063399211180),(1279,118208171483271),(1282,175925014822929),(1284,972895727079022663),(1285,1441290435330170912),(1286,3449203),(1288,14020088508102268911645),(1289,1139540460647653546),(1294,94018915745931),(1295,118761685803158),(1296,1085497268072218825),(1297,852056),(1298,116009148301459),(1300,16107061360),(1301,76171219020333934464827560),(1304,102816753819802),(1306,26391433527334),(1308,810742502202212376),(1309,87421510361227),(1310,129207784546474),(1311,2170465435547780508135207559380998),(1318,2535548817784198423396314847182882),(1320,1134993975368638494),(1321,32989308600346),(1323,2213825487468602064910),(1324,8265127720761850642528),(1325,7583686688),(1326,21476384800),(1328,17594266599441),(1329,12987192454206232166432),(1332,7584145496),(1334,13208332681418425950255),(1336,129207784038539),(1337,129207784136843),(1341,9335151511563212128465),(1343,15101264077),(1345,15089999657227509891106),(1348,118210050646163),(1353,842269349196808334),(1356,15101296841),(1361,995412625906122888),(1362,1139544861244612796),(1363,121510666264714),(1364,120410617782426),(1365,123709823754385),(1368,1504255606821888014),(1369,62128917250080),(1371,175930249314333),(1374,13356005721448725102666),(1376,132502963167313),(1380,9335137998015013806255),(1381,119857371111451),(1383,1585329197751697440),(1384,98967590600732),(1387,1657386792527921249),(1388,193520556646432),(1394,594245071879327059109264850984),(1395,1585320401255899168),(1397,130307229155533),(1398,1612350795918622790),(1404,986403780672577675),(1406,9298212975316300472413),(1410,1288047087694594065),(1412,12765628837499559469085),(1418,104580717310614782794481695),(1419,108203104088588605979025455),(1420,8670987639222433071242),(1421,13873032533796472127546),(1423,1085468127255675049),(1424,837756396002205711),(1425,15089945614031377539106),(1426,7158129430352400441490),(1427,5132029044302060292531397067882630),(1428,277331515939597768003812868140),(1430,1612345298024587305),(1431,1080987619922960528),(1432,968370137823649937),(1436,1058448728514699406),(1438,1450016),(1439,321),(1443,8117553796212002873523),(1444,1338782651207984607975840436797446),(1446,7383693401798483610300883088785451),(1451,13355960682703672369243),(1453,21476286496),(1455,1058448728715944075),(1457,100615985512595),(1461,139103322202320),(1462,1058470171944280203),(1463,58639839069354977142194310),(1464,648596970684858415),(1465,1058448728716075162),(1468,76473450416684750496833712),(1470,7969961829224554872966),(1472,123615100291544634567647238),(1473,175930249486368),(1474,14315123789751940145186),(1476,122407096840658888262115334),(1477,13429788193594314203180),(1479,14905419600110645796898),(1480,986403780672577695),(1482,102816485294234),(1483,1666400589322141778),(1485,792729753027223687),(1486,1085463728873414798),(1487,1058449279075868826),(1488,7583793199),(1490,1085463728604979342),(1491,1630361895557619754),(1494,1058470171877130378),(1496,1134990677303369817),(1498,103366643761299),(1506,1139543212312354989),(1507,138551150141612),(1509,873796744135131270),(1511,7158124910807975280774),(1513,837753100084912186),(1515,1135039063399309484),(1518,13651113095330943262802),(1520,93469629595694),(1521,1396179110363324454),(1522,1053963273782313164),(1525,14315231909132372639788),(1528,963870386017198219),(1530,1080950778497736734),(1534,1058448727910498350),(1535,25840670990358),(1537,123153691705405),(1538,1008859097048801307),(1540,1504264404458881038),(1541,163425616307353245215308726278),(1543,96217938968711),(1551,810742502202261534),(1553,9298244509318241452204),(1556,846779546565034131),(1557,100615985512601),(1558,986399381686542483),(1559,102816753819818),(1561,1053962723422060682),(1562,8634062613231090950282),(1563,1139539913509036205),(1565,8264857502583775559738),(1567,123155503587356),(1572,69519950030899164897984651),(1573,107212048482320),(1575,8634062633022300250250),(1577,12323438472114914017294),(1579,1441275038543904800),(1580,138553566380233),(1585,9335151511563211866284),(1587,7158142932354115649670),(1588,8670987648018593210506),(1589,128657558593683),(1592,120407194738827),(1596,96768768532615),(1598,100615985438855),(1600,103366643605651),(1602,247606446115881703097323814922),(1603,11806974659751723786272),(1605,76171219020333935337275560),(1606,123159664853081),(1607,131955691233424),(1609,126458133012614),(1611,100615112966278),(1614,12282216478),(1616,128104850071694),(1619,1080963972637270070),(1626,87421443252359),(1630,12683968544),(1632,13208386729564038815782),(1633,1134986279256858705),(1634,79171347423260),(1636,9335133493862006169661),(1637,119860794843274),(1638,120408805466259),(1641,1135033558256984169),(1643,16107626608),(1644,15033884768),(1645,96217938968721),(1648,1548320),(1651,1139540463198101692),(1653,1062978719843836079),(1656,1080950782188978209),(1661,206715971575911),(1663,7158178974346951868550),(1664,1058466323049701515),(1669,120410617364555),(1670,66195846802871445708161179),(1671,1396179110363324438),(1677,1008926170479853643),(1680,8265123210014256840797),(1682,9298212923639857995875),(1684,247610677356250354299502420008),(1685,1134993977180651535),(1686,1035926881885814886),(1687,7932973744041330139274),(1691,792729753027199111),(1697,10201341985),(1702,10884029392041627942946),(1706,13651540937845836177511),(1707,1523895),(1709,842273747041992855),(1712,990912328974688403)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577049 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd8c03782651129 0x219408c811684cb 0x219208cc87d04ca 0x24e42ad42658a62) (w 0xfec0e980790b6a 0x1c8c29e85430802 0x1d843b18713130e 0x4641b2836106be)) (q (w 0x9940378895111a 0x1864426406f8a46 0x5d2037c87d00de 0x1b3c33c835b1152) (w 0x18ac0ab81b28233 0x6ce0f78b6d060e 0x5ca132c6330a11 0x238a1afc087028a))) (q (q (w 0x178a0c8c2950322 0x5ca1b0c53d1412 0x256419343639222 0x115e202850286cb) (w 0x180a24fc10f02ed 0x142603c86df179e 0x42171c2e305a5 0x8c459c8a93172a)) (q (w 0x12ae25586408a47 0x1ed2296caab03fd 0x684502452f832e 0x23d442088768a63) (w 0x23c04486468a67 0xc9c43b455b80de 0x156c13682110622 0xab405e82d7170a)))) (q (q (q (w 0x234c17d82f711c6 0x296c46c882310be 0x1d8c4ce87611316 0x1952188c43f0662) (w 0x1166037839f08b2 0xea2a8c5510c3d 0x210c2a3403b8516 0xd7c27d82188517)) (q (w 0x249c4b4865d0812 0x8322b2c06f0eca 0x1bc27c82190732 0xee01d824c841b) (w 0xf4c126c455087d 0x53e0ab814f09f3 0x61446584930f0d 0x1f3c3f88cf10312))) (q (q (w 0x7fc39b88ca8313 0x1fc22b4c47703e6 0x1e43d589ad01d6 0xe1c1b38401074e) (w 0x12e417c856908ea 0x2aa425b84b10772 0x53c00b80090c2a 0x1c04374898b10be)) (q (w 0xb741e887650ec2 0xab4456861905a2 0x3c00b8bcb0196 0x32e51480d70012) (w 0xfa168c17b0311 0xc4436282dd8796 0x30cc00b82d107a2 0x2f2c0a7800f0c2a))))) (q (q (q (q (w 0x3c1648009002e 0x18ea065c0cb01ae 0x32c45642d199c2 0x32e670814f0652) (w 0xe9e3d581970f9d 0x32c1d389c30311 0x144c47640cb802e 0xe9e06584f88313)) (q (w 0xe9a1e5c6170171 0x39437544f9999a 0x21dc27c814f02f6 0x32e1d38a290196) (w 0x25f436483ab08e9 0x3dc456814f891a 0x270400480d50192 0x3dc485824c81ef))) (q (q (w 0x3de00489c10e66 0xf44362852f0f9d 0xca21d3c0f70f56 0xe9c43b814d19c2) (w 0x3c00b800918ce 0x65c1d38877029a 0x3de3e780f70f56 0x3dc3f8897b1349)) (q (w 0xe9e07b83d30196 0x3c1c08aa70239 0x13c44768017084e 0x22f400b842711ea) (w 0xea4065897b0f9e 0x3dc3f883a7115a 0x61404086d6823b 0x1f3c45e811d0f0e)))) (q (q (q (w 0x32e07b87f10196 0x4761f784e30a19 0x32e0658cd710bd 0x6161df8b4d174d) (w 0x121d3c06f147d 0x1bc328400580de 0xfbe03786528757 0x1352271c06f0a6d)) (q (w 0x1bc36a44d580de 0x14be03786da89f3 0x1b7229bc06f1379 0x1bc341456980de) (w 0x168603786468af7 0x2e222d3c06f0c95 0x1bc5c045a980de 0x17060378c0a8b6b))) (q (q (w 0x201a0ebc06f03ad 0x1bc59445cb80de 0x1756037873e8ba7 0x1c5227dc06f09f5) (w 0x1bc09f45db80de 0x134603784d0827f 0x522160c06f0581 0x1bc18b414980de)) (q (w 0x7b603781ec862f 0x1312152c06f0549 0x1bc28044c580de 0x1476037851c8a03) (w 0x50a1cfc06f073d 0x1bc5a4414380de 0x1f6037807c8bd3 0x3821d9c06f0765)))))) (q (q (q (q (q (w 0x1bc11040e180de 0x180e0378a4c8443 0x6ea10cc06f0431 0xd142e5406f80de) (w 0x4560b481148377 0x23f21cdc3f10735 0xfc4234422b8456 0x84e0b4821288d3)) (q (w 0x167a165c4a10595 0x19400e44a1986e 0xbf615e82fc8b3f 0x2e9c2b682430b81) (w 0x47c6604605877e 0x183609783ac823f 0x31a230fc0991749 0x18ae6ab80070e92))) (q (q (w 0x2a224cb2f0891 0x1a4458f845d06ca 0x260c23e436583de 0x1214101800b00ce) (w 0x26401883650f42 0x7bc6ab823104ee 0x136c5a385e68017 0x146c30c847d0892)) (q (w 0x1e8400586170612 0x8c4242827706ca 0xc404c862b1aae 0x355a005c1ef0012) (w 0x2e0f7800b1272 0x17fc06c82b30d01 0x169c2bd867b0666 0x193206cc1e30d12)))) (q (q (q (w 0x17cc3a741e38b42 0x8f658c823c8407 0x25e2159c615046d 0x103c06d43658c2a) (w 0x38607081f481b7 0x144c2b383f9088d 0x1ff4108870b02ce 0x59e01f83650dc2)) (q (w 0x17e41228d4308b1 0x6a425f875f0c62 0x1abc1e887510d86 0xddc27383188353) (w 0xda41b58b9106ea 0x265433b81a886eb 0x1ad45c8899106ea 0x159c51a807908d6))) (q (q (w 0x7741b5896b1326 0x6e42bc8583007e 0xa2451a41a986d2 0x1bfc01f81dd007e) (w 0x8443fe81670352 0xda411e83650dc2 0x26520b3c1b9036a 0x325c0b341a98116)) (q (w 0x8f608b897882cf 0xcdc383416782ce 0x265c0a3837594a6 0x1c8c15788930462) (w 0x59c0da82110ec6 0x8f44c883650dc2 0x59c0328978847b 0xd940af817c86cb))))) (q (q (q (q (w 0x6d411e87e100f2 0xd9634986de847b 0x1c1a1bbc2570dbd 0x11261f8899300d6) (w 0x15c222cc58303e9 0x100c1f988970262 0x26ac25c816b159e 0x1c14391806b113e)) (q (w 0xdcc10887650ec6 0x11244ca870b0e0e 0x2043bc8377060e 0x6d411e86df02ce) (w 0x6d42be823c8263 0x4bc1ba41318262 0x2e444cb8211101e 0xda41b5813102d7))) (q (q (w 0x5aa098c1b5047a 0x5ae0da836906d6 0x5ca11ec12f02e5 0x1974407812f04ae) (w 0x5ac36f81310eca 0xd744bc4131836a 0x6d4183870b077e 0x59e098899102ce)) (q (w 0x59c4cb82510e0d 0x59e10881311322 0x60a0b5c5390bbd 0xf5c34d41838972) (w 0x1d94374840507fa 0xafc16b835684a3 0x2341c5840086bb 0xe642d0821886e7)))) (q (q (q (w 0x12741fd83fd0046 0x19ba1bac35f0282 0x11e429b43778b4e 0x19741af84fb0aca) (w 0x120c51143998eca 0x30ec51d899487af 0xfee4ff830f1512 0xe8e1d883a30a59)) (q (w 0x662224c597022d 0x287c08b819981ca 0x6543e9449d90ce 0x13241fa41958f16) (w 0xfd43e744bf8ea6 0x12344f343f58fa6 0x5ec0158097131a 0x12344c644c9821e))) (q (q (w 0x25c08784c901f2 0x1326087817f0056 0x11d4285855702f5 0xfb428f44e7821e) (w 0x340ff848b06aa 0x844311850c86ab 0xd54175890704d2 0x7fc03c86450d3e)) (q (w 0x25421aac4f5001a 0x27c01f80790c32 0xe9417589070546 0x1a7c245810f001a) (w 0x27c01f83550c8a 0x25c27a803509ce 0x1e0a151c6150992 0x16c3be87850726))))))) (q (q (q (q (q (q (w 0xd5415186190342 0x13d401f807509ce 0x132404b809f006a 0x45c087817f0c2a) (w 0xa8e4c288c6813f 0x632175c09f0ed9 0xf604f82eb007a 0x142a175c09f0319)) (q (w 0x123407c812513ae 0xf400482eb020a 0x124a01ec09f0dee 0xd940c6876d0026) (w 0x2d204fc6f7007a 0x27e37b809f002e 0x45c1a687530329 0x142c28784b909ae))) (q (q (w 0x822082c12d00ea 0x4142438139076a 0x5ec080812d0092 0x16a082c04912ee) (w 0x18640d387070626 0xf4082812f02a6 0xb9402d410593a2 0x54c30c81a70e0e)) (q (w 0x11044e8803d025e 0x65c15b4105820a 0x4964e8803d0e0e 0x4944b98c710411) (w 0x3d44ca4105820a 0x263408081790126 0x4144e8803d07ca 0x3d452c4125813e)))) (q (q (q (w 0x2744082812502a6 0x1f3204fc03d013e 0x185428d8bad0006 0x1bb4108803f0e3e) (w 0xfc04f812f0a96 0x40466d812b0446 0xe08b83e5131a 0x88a07ac97706a5)) (q (w 0x1f1419b811706a6 0x5ec095812f0006 0x5fa001c3e50202 0x4044c680030126) (w 0x814025400387ca 0x241a025c0b10166 0x287a058c2810b9e 0x1d43688105891a))) (q (q (w 0x49600987790342 0x57c06a80c9029d 0x4044b8817b00be 0xc04f803d0412) (w 0x18640e1830c80bf 0x104421e81270086 0x10941a686c908c2 0x4042468a1f007a)) (q (w 0x1f4a096c48d0a1e 0x12e44bb81970ea6 0x47600b811d0a1a 0x45c08e81970e0d) (w 0x4760968075007a 0x7040df819715a1 0x4e6240803d0386 0x42e085843d16f9))))) (q (q (q (q (w 0xa244fe893d0315 0x7040df89930dfe 0x6e40b389970386 0x1e404d803f0216) (w 0xf41a683b10272 0x42e21284290806 0x42c30c849d00b5 0x29a40b2410b80ea)) (q (w 0x121c0ff8649002e 0x1094665810b08ee 0x4b408e8429083e 0x17c001809f007a) (w 0x200430a8c488217 0x47630c809319b6 0x10a40cb8ba10f9d 0x7fc1d8897700ea))) (q (q (w 0x47401f8013083e 0x476001805f0216 0x7fc08e86370d91 0xf420f8425069a) (w 0x17c08580130006 0x7fc039804a823b 0xf4414850f0916 0x42c08e80930026)) (q (w 0xd4a001c00300be 0x61c3ee404b9596 0x1efc213405f8f76 0x16c0258977066e) (w 0x10ac0c6861900be 0xc3b68003013e 0xfd2001c0030dee 0xa8401f404b830e)))) (q (q (q (w 0x17e12b87e080b7 0x142c039c3670ddd 0xc01e86151462 0x37c07c8127008a) (w 0xf402f81c301f6 0xd32022c6f7091a 0x1a4c00b80fb015e 0x142c287830d012a)) (q (w 0xf430c81170d76 0x11602286f7091a 0x5c07d8aa30699 0x142c28780950d26) (w 0x10c01e81170d76 0x1db437b848d008a 0x109c3b64043831a 0x10c00986f7031a))) (q (q (w 0x1aec02580948087 0x142c08b876d123a 0x10c37b818d091a 0x6844b88a388087) (w 0x28c0e181bf0382 0x2a2403281250032 0x11601e80030086 0xc3a5812d0085)) (q (w 0x1122022c0450086 0x5f40bd80610222 0x10c544804502a2 0x8ac0bd40458006) (w 0xf944c6810107f6 0x1140018043007a 0xf60cf87cc8007 0x2b3a021c6151155)))))) (q (q (q (q (q (w 0x11fc23c840f09c6 0x26a45738398808b 0x2392032c3d10e02 0x2342da40438086) (w 0x249c5608a22812b 0x17cc31f88f0813f 0x1452051c4b90be2 0xd2437e8be30a72)) (q (w 0x14bc38784d1097a 0x2be0de86550db2 0xbdc2ef85390085 0x7ec30180af0562) (w 0x235440f80a30c42 0x260439d83d10e86 0x11e423f86450d6e 0x23b2051c2450662))) (q (q (w 0x18842a685bb0ba2 0x10a057c4030502 0x1adc17b85d90a7e 0x18743b087130c8a) (w 0x7e420283b28087 0x1a6c057861d0086 0x207c1ad843f0146 0xf443a186c511aa)) (q (w 0x84011892c8087 0x15402b84468043 0x2be14d803e8147 0xfa06fc227007d) (w 0x60c4b440f99526 0x406424803e81f7 0x22ca085c523007d 0x59c2c041119236)))) (q (q (q (w 0x1fc208ec01706d2 0xa6c0e241259566 0x4b655988e6824f 0x9b209cc419124d) (w 0x1ce20a7c1ad0356 0x35340b0415f8502 0x5964bb843e82c3 0x233a0bcc117046d)) (q (w 0x1cf20c1c86d1082 0xf343dc41878006 0x252c17483e08317 0x21ea0cac59b0c22) (w 0x13ec326419792da 0x19423f8564833f 0x68614a895480cb 0x140a032c0651351))) (q (q (w 0xc920d3c405099e 0x1c440e6816d08be 0x5820b6c60b034a 0x238c19a83330526) (w 0x58615d8a5b06ae 0x7160f3805504d9 0xa4c043808d062d 0x7364718925051e)) (q (w 0x1a6a102c6f10f71 0x88e4368877081e 0x89e268833f1645 0x8ae293852915ad) (w 0xa2626582490ba5 0x2b642b484790a01 0x1b141e6429b834e 0x3c40ba42a187a2))))) (q (q (q (q (w 0x6ac133882282eb 0x249404a89a484cf 0x118c53d8b6a812b 0xade26d83f10736) (w 0xb964358b1510d9 0x21a2174c5771165 0x62a175c84b0c32 0xbac6ab83d10d8a)) (q (w 0xbae59f827a8317 0x19215cc5f10571 0xa840d687c30f8e 0x4541728c570a96) (w 0x1d9437d83d10d8a 0x14bc268845680cb 0x45619f81bd0caa 0xd242fb82d70bbd))) (q (q (w 0x2cb41228479022a 0x238c1ab8ad901f6 0x1ffc43688730816 0x1c04362862710de) (w 0x1d84506871307a2 0x87c07781e285cb 0xccc19a81d903c2 0xd5c17b851304fe)) (q (w 0x1f2c3e687b30f8e 0x1d844c583d10d8a 0x1c8417282a10576 0xacc0c582eb1302) (w 0x1e413c803e8317 0x51c279831b0a96 0x51e322865f0576 0x215c071804510bd)))) (q (q (q (w 0x189c11b861910b6 0xf4439787010316 0x8ac32640458566 0x152a071c467027e) (w 0x7e4071817304ea 0xcd40e981ab004a 0xbdc140827f0666 0xc4401f88e306ae)) (q (w 0x62c02282f30576 0x19741e8872f0d8a 0xacc3b0898b0eca 0x8fc2ae81d0808b) (w 0x259c2a588e30bee 0xd7c11b861910aa 0x22cc08888c304b6 0x1b140c58169008a))) (q (q (w 0x1d9432e83d10e86 0x11615987611316 0x1cbc23c847f09c5 0xf441118ab301c7) (w 0x189c43b840f10de 0xacc439818b0ac6 0x96e22a835683a3 0xa4c078833303c9)) (q (w 0x7341ab82f7051e 0x206c42d82bb11c6 0x262c1e886c511a2 0x11e427141cd8ec2) (w 0x103c5598acf15b2 0x355c0e681e58456 0x158c313824d14b6 0xf4439787010316)))))))) (q (q (q (q (q (q (q (w 0x16f20e8c2b303a2 0x315a13ac583054a 0x7460e883d10d8a 0x9fe0e880651095) (w 0x7440c5806510bd 0x36427d809480cb 0x1dc41c585370ad2 0xa3c149821f0a7a)) (q (w 0x11e42a785130356 0x2b3c0e682df11c6 0x114032822b1566 0x355c1888ad904fe) (w 0x1c4c1e8872f0e02 0x62c4c087210ec2 0x10c429b40458566 0xe243b8870d0b42))) (q (q (w 0xba468d821f0b3a 0x232445987650df6 0xb7c01488c31022 0x21b446388cb15da) (w 0x11430781111192 0x260439087610e26 0x116159818b03a2 0x2430c815b0c35)) (q (w 0x7440b480b9000e 0x196022818b0566 0x11e4147811509a9 0x1dc44718357165a) (w 0x88c42586c115b2 0x21d443b88730816 0x1c04362886f0ffe 0x2563b0871307a2)))) (q (q (q (w 0xa3c149802901b1 0x18d4576821f0ee2 0xb7c56c840f159e 0x1c0442e8857091e) (w 0x153c47f872107a2 0xd82014c7610e26 0x39423b80430a26 0xaec17c8ab3046e)) (q (w 0x9340e6854f0052 0x189c0328311012a 0x1d8450687131316 0x62c0e889810e42) (w 0xa602284970566 0x234440d816110b5 0x262c1e886c511ce 0xa0413c40458ec2))) (q (q (w 0xfe401f85c30ae6 0xf443978a5b07ee 0x24240b981d300f2 0x232c6028aed05be) (w 0x183c464886d118e 0x197438987210052 0x7443b287611302 0xa6a014c2b30316)) (q (w 0x21ec43985f30556 0x1d0c380886f0ffe 0x196159802907a2 0x18b204ac6191161) (w 0xce4253862f0512 0x2b6404a85f3034e 0x1d4438085b30ac6 0x4fc58240d987a2))))) (q (q (q (q (w 0x7e40ee82970c9a 0xbdc199833503c2 0x238441582bb06ae 0x238c42088eb10c6) (w 0x1b142d9806501b2 0x262c3b2865d07a2 0x60c15980290ec2 0x19601483d10d8a)) (q (w 0x21cc06cc54f0405 0x792088c87710f6 0x23d41e887010e5e 0x13ba09fc56311d6) (w 0x44409f815b8672 0x44603280290566 0x231c46580d9119d 0xa415980650222))) (q (q (w 0x366354829a80cb 0x11e42e583db0d35 0x65c31083450c06 0x36415f8357165a) (w 0x2e0c2a885df018a 0x1d0c3898a0d0e42 0x1d844c086cf0e0a 0x17cc3b289db07a2)) (q (w 0x21ec439840b0c8a 0x36643787ff10ea 0x19540a386f3086d 0xcd40e980ef08a6) (w 0x25142f185df0666 0xd5c5f18b2d0502 0x25443188e30576 0x1b3c35b8713141a)))) (q (q (q (w 0x23c432285130ec2 0x36447588e11056 0x56c159802900ca 0xacc014806501b2) (w 0x10bc23b847480cb 0x178c55981c901ca 0x25443182bb128a 0x144c6698aed070e)) (q (w 0x1d0c47588f111ea 0x1d84506871307a2 0x21b406688ce81b3 0x15ba014c02900ca) (w 0x47a032c2170492 0x654014411183f2 0xeac03d8172827f 0x1f407480e70286))) (q (q (w 0x1ee0de864d052e 0x59203ec3a91a1d 0xb9c1a740e7827e 0x4bc30584db09ba) (w 0x3a60408b050ede 0x1d9432e84270eea 0x34a42b6413f90ce 0x33042c1855303ea)) (q (w 0x21bc34a81d306fe 0xa5a0a1c25d10ea 0x212c59683a914c2 0x16cc3dd833f0286) (w 0x1ffc43787610e26 0x97447182450502 0x4fc2058873178a 0x11a45f2413f8662)))))) (q (q (q (q (q (w 0x8dc0a1c60b09b6 0xfc0b48b210ede 0x10fc3b2865d027e 0x260439080e70052) (w 0x3a43b5413f8566 0x1daa074c7bf084e 0x154c0884147884e 0x1ecc3e3878d00f6)) (q (w 0x1b142d987cd0f96 0x238c3b2865d07a2 0x1d9432e80e904ba 0x144c10d895e80f7) (w 0x1f343e587b30f8e 0x238c03d803f050a 0xcc419b8333066a 0x1c8407385b30052))) (q (q (w 0x10fc09f82b31302 0x9d431e407b82ca 0x17c42fb85f50caa 0x238c58d828f0526) (w 0xf443a1872f0662 0x21dc2a787ff10de 0x10fc159887300f6 0x1f46ab87b881cf)) (q (w 0x1f619b87611316 0x11543df8191028d 0x1ec21f833700fa 0xa60b280e70052) (w 0xa6014862702c9 0x2e2c23c852f0e51 0x1a6c4b483db073a 0x1f625d84f880f7)))) (q (q (q (w 0xbda073c27d007d 0xa40bc40e983b2 0x1e9c21387828053 0xfbc3794111918e) (w 0x11dc534413f8872 0x26604c803e828f 0x1c3425284c3027d 0x1bec04383bf0a2e)) (q (w 0x1d9432e8173003e 0x193c17c413f934a 0x3a4326415b8cae 0x56c07884fb0582) (w 0x238a074c1450282 0x1b145c185d5171e 0x38c34d414187a2 0xa2071c3d11566))) (q (q (w 0x17c05a4029830e 0x56e149835a80bf 0x23c20b0c08d02e9 0x2a6421640cd819a) (w 0xf446441698a1a 0x52e217814a807b 0x178c2ef8453086d 0x249401189e482eb)) (q (w 0x1d8438980f103c2 0x4e623f81388047 0x1242037c06f06ed 0x26d402a823f0756) (w 0x3bc078816f0ace 0x5cc02b8c0882df 0x4c08e4179810e 0x17ea08ec36d001a))))) (q (q (q (q (w 0x60e486869b1662 0x3c0a983c90ce9 0x2fd4331869a82a7 0x646114820c8317) (w 0xc520cac08310a5 0x342c223419797ea 0x1d8450685e3085e 0x1dac61f81a2834f)) (q (w 0x134c53141a38f1a 0x7261ef81a31762 0x17cc5f1816b0c41 0x3941b0416b8576) (w 0x1adc4f482bb1a1e 0x1d8450687130c8a 0x3f402084a8839b 0x7460f4803e8083))) (q (q (w 0xfa0ecc231007d 0x7ac01f41e983de 0x7be13b803e83d7 0x8e20fcc29f007d) (w 0x8bc01f420384ba 0x27604e803e842f 0xfa04dc09b007d 0xa7401f422384e2)) (q (w 0x8be14c803e8453 0xfa118c26f007d 0x9741de42398aaa 0x9365e2803e8493) (w 0xfa137cb25007d 0x2e7401f427198d2 0x9de63c803e84eb 0xfa13ccca1007d)))) (q (q (q (w 0x34dc01f427d99b6 0xa26686803e84ff 0xfa149cb1f007d 0x974593429796de) (w 0xa765b6803e8533 0xfa14fc25d1031 0x4401f42a19002 0xaae5cf803e8023)) (q (w 0xfa160cb73007d 0x9743ce42df8942 0x63e12e818e85cb 0xfa17ccceb007d) (w 0x9742c7430d9592 0xaa612e82a88627 0xfa18acc87007d 0x1f5c01f43179662))) (q (q (w 0xc96345803e8637 0xfa1a2c45d007d 0x17401f435393e2 0xd5612e89c480bb) (w 0xfa1b0c489007d 0x97433543659736 0xd9e282803e84bb 0xfa1b6c47d007d)) (q (w 0xa9c01f437f8da6 0xc1e183803e854f 0xfa0f8c1f1007d 0x49c01f43879062) (w 0x34e069803e824f 0xfa1c4c59f007d 0x1a5401f40c7818e 0x46608c803e8727))))))) (q (q (q (q (q (q (w 0xfa0d9c1b3007d 0x303c01f43998c3e 0x2e005803e8737 0xfa0c1c183007d) (w 0x130428b403f8836 0xece0c380e2873b 0x1fa42b187f117ea 0x189c01487ed0fce)) (q (w 0x9ec47e87e6876b 0xa41da83d10d8a 0xce40c3843e876b 0xa43ee83b50fea) (w 0x74c14080e68673 0x191435b8be311c6 0x21dc4d083b2876b 0xece437886d10e6))) (q (q (w 0xa5429580e30efd 0x6d42fd80f719f6 0xed40f787030136 0x1140698281023a) (w 0x158c179831111c6 0x74c1e887430c4e 0xaec32286b705ee 0xce42b183b3030e)) (q (w 0xc17540d38c4e 0x34e06982f309fe 0x2f4c52d83170ee9 0x29a40c3801d0342) (w 0x21dc439886d07a2 0x34c09040e385e6 0x1dd2069c18702ca 0x29a414a84770762)))) (q (q (q (w 0x238c362827b10ee 0x474069887307a2 0xec40a389dc8343 0x1ed43e782950ed6) (w 0x47406988e3087e 0x9ec1e886c50342 0x61c0b283d10d8a 0x14ac29285de81a7)) (q (w 0x49609287e6828f 0xbcc00e861501a5 0x109c023850a81a7 0x153c0e641a188ca) (w 0x4943f8801d08ee 0xbcc01487ed0fba 0x38c092c18701a6 0x23b40f288e481c7))) (q (q (w 0xf4439787011192 0x60e0c1801c839b 0x2fc147833303c5 0x238c21f81ab03c2) (w 0x191435b8be31a1e 0x1d8450682bb028e 0x87c1e886c502b6 0x1d8450685e303c3)) (q (w 0x144c4c087210576 0x2b920f2c2f3008a 0x2cb42fb8ad900ca 0x60c3b881e511c6) (w 0x1c8438983d10e02 0x177c2f184531302 0x283417980450a26 0x232a032c2bb0ec2))))) (q (q (q (q (w 0x144c2f1806503c2 0x283417981cd008a 0xaec4c087210ec2 0x38c09280d30c4e) (w 0x3d609780f480cb 0x52e2f183b90295 0xbcc06c816b0089 0x191435b83d10e86)) (q (w 0x1940698761141a 0x52c0ce40d981c6 0x1acc467860f0b46 0x1d8450680f501b2) (w 0xaec06989810e42 0x1a5a0a5c06501c6 0x1940a580cd01b2 0x34c4c0872101c6))) (q (q (w 0x3660cc817e80cb 0x131a063cc6b018e 0x36403c809b0bf6 0x31c00187650dd2) (w 0x34c09280650256 0x19406982b680cb 0x10fc1a08c8480cb 0x21ec0cd8abd00b2)) (q (w 0x21d443b815b00ca 0x1b1443788730816 0x34c4c0872107a2 0x26e0c488e680b3) (w 0x112063c02914a1 0x177a06cc2f30a26 0x283406680d9018e 0x16415d80d30ec2)))) (q (q (q (w 0xeec3c140c780ca 0xfc61940d991d6 0x36428985e3085e 0x31c07a82a1019a) (w 0x1943b08a0d0576 0x194299805901a6 0x190a01fc3d10d8a 0xff425c85b9197a)) (q (w 0x88405180510a2e 0x177c22984350be2 0x1d9437d86e90bc6 0x160c1578761141a) (w 0xefc2b685870b12 0xa9202cc9810e42 0x145c25283fd08a2 0x278432a80a300a2))) (q (q (w 0x15b42c480590562 0x1bec37482af077e 0x1ffc4c087210eca 0x21d4205887310de) (w 0x21dc0ad803f10d6 0x16606983d10d8a 0x21ac02c813510f5 0x1c84439887510ee)) (q (w 0x16601f80d31302 0x1640f280d3049d 0xf44362825b007e 0x153c43b403f830e) (w 0x1c4c17988730d7e 0x16601f80d30ec2 0x16402281dd17c5 0xfc32286b705e6)))))) (q (q (q (q (q (w 0x99a01fc2b3030e 0xae45524045835a 0xfc090405989b6 0x19652d8896807f) (w 0x13442b484170d35 0x1dd43dd858b0caa 0x11fc17b83170562 0x74c4348bd308f2)) (q (w 0xa041228393013e 0x238c21f86c50d6e 0xfc09183d10c8a 0x1f7443787ff01a6) (w 0x31e095886d0052 0xf842f7841d05cd 0x10342628516819b 0xf0c43583fd0276))) (q (q (w 0x8ec4d780790286 0x8dc07685a1009a 0x19340de80cd0f32 0x9f43ba82910692) (w 0xbec15e82b101ca 0x9141c981d305ee 0x1adc37486fb0502 0x1d940c388e3087e)) (q (w 0xfc09186270c8a 0x21d4433886f0ffe 0x31c01487dd01a6 0x193433680f2809b) (w 0x94014843f066a 0x251432286b705ee 0xa041c940298576 0x34c17b88e303a6)))) (q (q (q (w 0xaec32286b70246 0x4840c3803f009a 0x21bc08a87ba809b 0x2ec01440c78ffe) (w 0x343c37687c70f66 0x11fc06383370666 0x27c021848308f2 0x1c1421f80d318ae)) (q (w 0x1adc1e886c50eca 0xa0c140803f0c8a 0xf5402688e3050a 0x72014c18705e6) (w 0xbcc43387750746 0x2242ed409f8052 0x7742b382f7011e 0x1f344ee87c70436))) (q (q (w 0x10fc2fe809f0f6a 0x191435b83d10d8a 0x34c47182850506 0x108418c4089809a) (w 0x1f0a047c8670eea 0x6f402c854b0292 0x51c0d581db04be 0x191435b82bb17c6)) (q (w 0xccc1cb8761141a 0xcc4044808f0f6a 0x1b141408283050a 0xf4447185fd087e) (w 0x61c01f8029009a 0x17ba014c18702ca 0x1db401fc42900b6 0x1662a08264809b))))) (q (q (q (q (w 0x212a044c19510c5 0xa66ab8029040a 0xe6a047c09d02fd 0x61c014409f821a) (w 0x22c0f883988053 0x3362f9867e818f 0x2e3a069c6190c35 0xc3c01440d98a5e)) (q (w 0x165c11e86de81c7 0x1b1418a40ed8052 0x3ce37b802907a2 0x189207ac66518c5) (w 0xd0c22383d9067e 0x2cb40fa83570243 0x239c3e788ed0136 0xf44362885f1046))) (q (q (w 0x1342092c7631256 0x4ae56783f903da 0x7d42c189610a8d 0x2b3a09ac3d10e02) (w 0xd5c56c813b844e 0x4d446887cb11c6 0x30cc1c1842f020e 0x28341e887010d8a)) (q (w 0x7cc2e441358ec2 0x12e426f890d1a5e 0xee421785470616 0x7d422385dd0b06) (w 0x8443b08a0d0a26 0x5e4147819e8293 0x2344471815b134a 0x52442d87ed1036)))) (q (q (q (w 0x17c4303890305aa 0x105463185990262 0x4d4097832102ae 0x191433c83d10d8a) (w 0x8440928763130e 0xd5a092c0290c4e 0x1d0c36289671992 0x4d4092801c826b)) (q (w 0x49631381cd07a2 0x49209dc13b11c5 0xa410b80df01e6 0x284c16841258dee) (w 0x153c56b80290b06 0xd5a0a4c3d10e5e 0x206c46887cb0276 0x1c0436281390292))) (q (q (w 0x11e408a413b87a2 0x2cb456c80fb0686 0x239c3e7809b06ae 0x4ec42f882311b2) (w 0xf4438086c5026a 0x1bdc33987631256 0x49607981250052 0x1d0c47884330d61)) (q (w 0x20ac095413587a2 0x2bb429488630fea 0x144c0fa819b088e 0x191433c83d10e02) (w 0x4ae09c87631256 0x4ee095813711d5 0xe3422383f303d9 0x1fc447a809b0536))))))))) (q (q (q (q (q (q (q (q (w 0x4ec42f882311b2 0x191433c83d10e02 0x52609a83f50277 0x52e46386b303e9) (w 0x4d40a581870291 0x5e44f041498422 0x1fd4467812b02b6 0x51c1a183470b62)) (q (w 0x18ec15682d507ea 0x1b141ab8331064e 0x261c322867907a2 0x5243b08a0d0ec6) (w 0x61c01480e3026a 0xf4c4ba83568257 0xf4436281250256 0x1a14619412581e6))) (q (q (w 0xa45ca832f0472 0x5260cd87f48257 0x23220b2c51311d5 0xb0c014414b8296) (w 0x5fe162802882d7 0xa20c1c2c70051 0x8b401441898696 0x66611a8028832b)) (q (w 0xa20cec1d90051 0x56401441d9895e 0x55e0ab802882b3 0xa20aac1550051) (w 0xc8c014415182a2 0x79618f802883c3 0xa20a6c14d0051 0xcac01441ed864e)))) (q (q (q (w 0x816196802883e7 0xa210dc3290051 0x38c112421f865e 0x89607182be8443) (w 0xa206fc0df0051 0xb340144217842e 0x8b61648028844f 0xa211ac31d0051)) (q (w 0x270c01442378642 0x8f640580288477 0xa2127ca310051 0x2ed4014425b8846) (w 0x99e57c802884cb 0xa211cc2390051 0x38c2e042498492 0xa46614802884fb))) (q (q (w 0xa214ac55f0051 0x2ff4014427184e2 0x3e607c8028854b 0xa2159ca890051) (w 0xdf401442b7985e 0xaee68080288573 0xa215fcc2d0051 0x38c1a442898512)) (q (w 0xb1630080288587 0xa214bc2970051 0x1c2401442998532 0x4060808028858f) (w 0xa2164c5190051 0xa7c01442cd8e66 0xb463098028853f 0xa2175c6390051))))) (q (q (q (q (w 0xaac014430b8c76 0xc3e5af80288557 0xa2160c2c10051 0x1e0401442df85be) (w 0xc5e6ad8028862b 0xa2172c2e50051 0xbe4014418f831e 0xc36186802885f3)) (q (w 0xa2189c3130051 0x101c014431d9902 0xc8625a8028863f 0xa2191c5ab0051) (w 0x358401443278bae 0xcae5c880288653 0xa2196c6cd0051 0xd140144325864a))) (q (q (w 0xcce2cb8028865f 0xa219ac75b0051 0x19cc01443378a42 0xd0e1a980288673) (w 0xa202ec05d0051 0xb74014406780ce 0xd161b3802885bb 0xa21a4c0e30bd1)) (q (w 0xdfc014434b86da 0xa9e153802886a7 0xa21b3cb950051 0xb2c0144307860e) (w 0xdb61c380288597 0xa2093c1270051 0xe240144247848e 0x6ce0d9802886fb)))) (q (q (q (w 0xa21bfccff0051 0x38c302410b8216 0xd76071835c8707 0x5ba014c3fb0051) (w 0x38c074416f81c6 0x8fc120873881c7 0x2fc24785e281d3 0x9f21c3c0ef017a)) (q (w 0x4dc3e640e981d2 0x111419b413791e2 0xd920ecc36d03b2 0x4941ea43378452) (w 0x1b1452e81f2824b 0x85c069436587a2 0xc221c4c0b90012 0x32340cb438d882a))) (q (q (w 0xe340728103134a 0x4bc0f082370c32 0x2e40f480df0712 0x4dc12588b08207) (w 0x1d44081861907ea 0x33642428cd707a2 0x3272081c12501e6 0x191433c807902e6)) (q (w 0x7a4069812f17c2 0x336405c80070012 0x3cc0928103090a 0x2de425940f38dee) (w 0x182c1c283cf03f2 0x40e10b819d0312 0x4962478b9710c5 0x1da209bcce10435)))))) (q (q (q (q (q (w 0x4542c581fb07ae 0x9140d18a63099a 0x4a4292835b07d6 0x17c417781070bba) (w 0xb431f815d085e 0x27dc07386ef08ea 0xf4438086c504ee 0xe3c1ca8761141a)) (q (w 0x49c2f584ff087e 0x85c0ab8131046e 0x2f743f7402d81e6 0x10bc0b985f10fda) (w 0x1bbc23a80790c7e 0x2cf413b89f7005a 0x191433c85eb071e 0x55c0988761141a))) (q (q (w 0x6740978237042e 0x1fba016c0f309fe 0x1e40b987ed03ea 0xe142c8831b0b06) (w 0x8440798127005a 0x55c09886450cf2 0x6740978237042e 0x29446aa87ee805b)) (q (w 0x11dc0b984750fda 0xf7c03c8035003a 0x7e419b827f04ee 0x1d8450686450cf2) (w 0xd459e8a2a806b 0x4c40798127005a 0x674097821702ae 0x2adc5968120805b)))) (q (q (q (w 0x183c21f87c503ea 0x215446388111192 0x1d8c362892b005a 0x3cc2d9813707a2) (w 0xb61ea819d0422 0x78410b8c3506d9 0x69a01ac19d005a 0x2ca083c8c90c1e)) (q (w 0x1a6c53184030132 0x1dc25c8b3d0b92 0x182c2f5846d08e6 0x71c11a82950c12) (w 0x186c61982d305c2 0x1c040f082170012 0x23aa04cc19d07a2 0x178c04c85f31a4a))) (q (q (w 0x10bc3b085e1141a 0x49c01a81071866 0x85c0ce821101e6 0xf5401681e1055a) (w 0xcc40af8324805b 0xd4201ac1ed043e 0x72204cc2ab06ce 0xf4423b8701005e)) (q (w 0x2c143bf40b387be 0x191405986790fce 0x7e415382e109fe 0x6dc16982eb00b6) (w 0x55c0f28289095a 0x160401a8099025e 0x49c28d830d053a 0x1ae202dc02d01e6))))) (q (q (q (q (w 0x16c1ea4099865a 0x4ac59e828880b7 0x99a02dc05b005a 0x7ac0df806309ee) (w 0xd8417681ef135e 0x16c01a8183044e 0x1bdc0798127005a 0xcbc28d81b2805b)) (q (w 0xd60ce82c105a2 0x70c15381e90611 0x7b404c8351056e 0x55c14480af0572) (w 0x674149803502b2 0xf3c15f861a806b 0x16e30582170206 0x186402d831f03dd))) (q (q (w 0xc2202dc035049a 0x26651584e503a2 0x186430d822d062a 0x16c01a80df042e) (w 0x183c2a288ce8167 0x87c0f781f1055a 0x1d84506805b0166 0x32f410d4035806a)) (q (w 0xa0405781f90572 0x3cc37b8485006a 0x5cc3f14035805a 0x7a430c80e700f2) (w 0x1bdc097826f06da 0xd40ab86450cf2 0x1bdc471402d805a 0x7b2016c02d0502)))) (q (q (q (w 0x5fc2cc40358662 0x338410d80df06da 0xb411c851b04e2 0x16c00480f480b7) (w 0x9c4670821b01be 0x16e01682390a36 0xf415182af0325 0x1d8c391821100b6)) (q (w 0xb411c851b04e2 0x7cc37b8ce0807b 0xf6c0dd403d807a 0x20c158862108f2) (w 0x17b42e3809b11ea 0x239c45e885f0ac2 0x1c8c1e887431046 0xd5c3b08a0d0ec6))) (q (q (w 0x16e32286cf026a 0x20e42d819b10c5 0x161426a82af11d5 0x4e4119847907ba) (w 0x17b40a38ab3159e 0x1d8c39183d10e02 0xb0a04dc761141a 0x6bc2c2858902b6)) (q (w 0xd5c02d809b05ae 0x14a432286cf0276 0x61c02dc1350466 0xf41a582110296) (w 0xd9201ec02d0a36 0x13a01ec03d030e 0xf601e804f822e 0x1c340ad82d9129d))))))) (q (q (q (q (q (q (w 0x215421f802306be 0x191433c86cf118e 0x22665380888137 0x188434d85f10279) (w 0xf443a185b70b72 0xabc45e40af8b06 0x2bc47140b391ce 0x189c0e682330166)) (q (w 0x8440ce823700b6 0xb43b18723007a 0x3ce5398270815f 0x338413280f503d9) (w 0x146c07980af0672 0xd62057c02d007a 0xe1c13e823f0482 0x26940b980f100a2))) (q (q (w 0x2bc0c5808900b6 0x1b3c33c8a0d01e6 0xb428d86450ec2 0x61c027803d025e) (w 0xa3c04d8382809f 0x1c8c1ad835f12ce 0x1c3436786790e86 0x19141e887630046)) (q (w 0x232c42a88c91a36 0xa92011c8b3118e 0x5cc29f807903a6 0x19143b186791256) (w 0x4bc01180f30a22 0x1bdc4658909118e 0xb401e804f0fce 0x3cc11c82708047)))) (q (q (q (w 0x2b3c0d88374807b 0x191433c840f1566 0x1d9437483d10e02 0x1cbc11587630e46) (w 0x1c341c1404f87a2 0xf628d803c80a3 0x1bdc32286cf05b9 0x84422c80aa80b7)) (q (w 0x13bc14081010662 0x22ec32288e30d9e 0x20ac16140899172 0x14ac2f982d90dae) (w 0x9e40fb862100f2 0x26e6118a2b0a9a 0x160c119804301f5 0x40419882110156))) (q (q (w 0x10e32286cf09de 0x10c42e8b090f71 0x1d9437d80230112 0x10e59e805b005a) (w 0x90c393807d00f5 0xefc573856d030a 0x1f944f482af15b2 0x10c3f487ed0fde)) (q (w 0xf443b187010e46 0x16c01185b3005a 0x2a0a021c3d50c4e 0xd5c289829b165a) (w 0x22d445c88bb1182 0x19143678853101a 0x1d8c49583d10e02 0xa04122809a80f7))))) (q (q (q (q (w 0x1b3c09388e306ae 0x1ec1e887430c8a 0xa6c596820a80f7 0x1fa43f687f513d2) (w 0x8c03d87db0faa 0x1d8c49583d10e02 0xf5402d802d0086 0xd04071813e8087)) (q (w 0xa342c180ab119e 0xa04122827d055e 0x1c8c471816106be 0xcc438686790d6e) (w 0x10fc68d86450ec6 0x230c40888b31192 0x10c42a87e7118e 0x8e02d8023005a))) (q (q (w 0x23c44a6851300a1 0xd7c3b1872311d6 0x8a021c6450cf2 0x29c40854023830e) (w 0xb428d827101e6 0x3a2028c023090a 0xefc15781790e1a 0x1d9437486450cf2)) (q (w 0x6c66b87630e46 0x103c0c8405b8172 0x16c09683bf159e 0x1d9437487010272) (w 0xf443978cd70456 0x73464e805b9042 0x2bf4567407b8c4e 0x1c0403d818b00b6)))) (q (q (q (w 0x16e0c38cd707a2 0x15a410c84311009 0x2b6438683ef0b42 0xefc0d88ae706be) (w 0x19e445288ab1142 0x1c8c1e887010c8a 0x6c30c87e30ec6 0x16c06389530116)) (q (w 0x16e0288023005a 0xe0c046838b0dcd 0x346c0c3870d06be 0x231c45988c90c1e) (w 0x19e4391805b0fce 0xb402886450ec6 0xe0a011c023090a 0xb61df851306e6))) (q (q (w 0x8f2028c37d0045 0x16e09782c709e2 0x1ee08687030301 0xe743e0407d8116) (w 0x6a2044c8ab1142 0x1f40a8814d013e 0x14401182471146 0x674627836c8047)) (q (w 0x2f5c11482b480a3 0x54050804909ae 0xbe416f84430652 0xccc1b3810b147a) (w 0x13fc11c80510256 0x12ca00ac51b0046 0x592028c4db0516 0x86c15681a70e62)))))) (q (q (q (q (q (w 0x84409a83570662 0x10ec02883d10d8a 0x1d84506842f0046 0xccc0ce861b1866) (w 0x1f600a80090472 0xedc11182310071 0xe942d786cb075e 0x11c403e82db069e)) (q (w 0x14406f847308da 0x67430d8c330876 0x5400483330472 0x136414e40158046) (w 0x94c1a940398576 0xe41a2803303de 0x42c16082ab014e 0x762019c023033a))) (q (q (w 0x7f40084039842e 0xd9c07c89af17c2 0xe427b821e80a3 0x1f600a80330e82) (w 0x12dc028c06300a1 0x96c10f81b700fa 0x5401987410072 0x30cc27b81368073)) (q (w 0x540198039000e 0x5fc11a8598802b 0xe652e821a8067 0xad2019c033026d) (w 0xe141b084751926 0x4dc0bf80d71796 0xcc30884ff03fe 0x37c011803d06da)))) (q (q (q (w 0x13f407a4033842e 0xdc08c407d826e 0x8cc23a87ef01ca 0x13842c1838f0896) (w 0x1994171863d039e 0x13fc0ff813709fa 0xcc004807d0c22 0x8c00a803d0c8a)) (q (w 0x1fba019c0df0422 0x22ea01bc7ed0292 0x1f645c88c10336 0x8cc04dc2af07fd) (w 0x844065807d026a 0xf43b187230066 0x2861b680150046 0x308c515820101cd))) (q (q (w 0x29c01f8942814f 0xdb40508b5b0046 0xf44362803301be 0x22f201fc015007a) (w 0x26c059407d80fa 0x84403e81350466 0x26e01e87630e46 0x1fb43f782af0fc9)) (q (w 0x71c16980388143 0x26c47182811456 0xf44362803f0012 0x5401e80df0066) (w 0x217a00ac3d506ca 0x1fc2019c85d0106 0x1c45754037806e 0x318c32085f10646))))) (q (q (q (q (w 0x66c3c1403989b6 0xf669587870f0a 0x269458283a90926 0xdc3b2865d02e6) (w 0x29a019c0390066 0x19740b98079167a 0xf0c0f140398eca 0x2cb42c680c50562)) (q (w 0x7d44ed85df088e 0x1fbc3fa8a5113d2 0x1f543f487ed0fb6 0xcc27f81430072) (w 0x8c0ab836d0036 0x8dc06f8211025e 0x28343b1892b002a 0x196a019c19d0ec2))) (q (q (w 0x71c017403f81aa 0x166421382ef007e 0xfe2468c63082a 0xe0435d89d500e5) (w 0xfc582803d091a 0x1d9432e801d02e6 0x269419e83a901ca 0x1d8c39180a1025e)) (q (w 0xf41bc8038807b 0x1c8c01980a1003a 0x67406f82370ec6 0x5409780230422) (w 0xce67081ec802b 0xf4436280150201 0x2adc3d8401587aa 0x1ac3d840398fea)))) (q (q (q (w 0x13fc215403d8fea 0x13fa00ac0150006 0x1743b6403f8006 0x1c610881f280bb) (w 0x7ca00ac37d0029 0x146c538407386a2 0x42c16082d106fe 0x67400a80230016)) (q (w 0xa0434983628107 0x56414486df0a12 0x54011800b02ae 0x2e041812f033a) (w 0x2c079851b0909 0x52005c083002a 0x338414b40838c32 0x26e01180b5002a))) (q (q (w 0x26c004861b0909 0x2c0418015042e 0x19d4028861a8137 0x26c168821f045a) (w 0x14600a800b0106 0x26e0c6842708dd 0x2be10d818719c1 0x2ce0408413122d)) (q (w 0xae41bf83370ef5 0x20c3f180b3015e 0x335c00580df042e 0x172057c051002a) (w 0xae204dc0230136 0xdfa05ac229045e 0x2d41a181ef03d2 0x1f8c10f80b30ef6)))))))) (q (q (q (q (q (q (w 0x2c02880af0c32 0x87a028c01519ae 0x162057c0670572 0x1384107863f0b8a) (w 0x2ac15a831b0056 0xae41bf82ff060a 0x4dc0b58361046a 0x144242804d0c22)) (q (w 0x85c06f80150046 0x4412783088057 0x264111823103f2 0x30cc30d80d1045a) (w 0x37c00a84850106 0x8c45154011842e 0x22aa02cc0df03a2 0x100c2e785830466))) (q (q (w 0x29c30c8079122e 0x4409b816b06c2 0x13410880df0056 0x540118051090a) (w 0xa0464540118016 0x2bc0f983310e72 0x13400580110526 0x4600a802300a2)) (q (w 0x2c00a83e319cd 0x8c008823701be 0xe5440483c08057 0x12e40e784a31232) (w 0x24ba028c7650df6 0x8cc57588e508ee 0x2692041c5830b5a 0x1d9432e8173003e)))) (q (q (q (w 0x190402880ad003f 0x186445088a50106 0x4bc3b187230142 0x17c400a8cd70422) (w 0x8dc06f800b18c6 0x121401580230022 0x2d6c073402b802a 0x20e0b9807900a3)) (q (w 0x55c1b681e900be 0xdc008812f0046 0x1d9432e82110056 0x2c00a86450d9e) (w 0xfd41a384be80bf 0x1f40c3801f0086 0x844097803700be 0x2c00a8cd70022))) (q (q (w 0x7e00a84850056 0x136c552850717c9 0x8dc005802302ae 0x18cc24c402b8022) (w 0x2ac06482f10c0e 0x8c4180844d06da 0x1e402881d103d2 0x1b3c39180a102e6)) (q (w 0x1d9432287630cba 0x4bc00586110056 0x8dc0f080df0422 0x7c30c8485009a) (w 0xae00a80110046 0x1b3c3b2865d0105 0x191436780390c8a 0x164008804d025e))))) (q (q (q (q (w 0x2c00f80230056 0x7942cc401f802a 0x26c21f402b82d6 0x4401581ed0662) (w 0x54033800b003e 0xae00a84850046 0xa0464e811b02e5 0xd43b2865d0e72)) (q (w 0x5400f8011025e 0xd4025805c806b 0x1e45f040358056 0xde3b2865d02e6) (w 0xda021ca510ccd 0x4400f812f060a 0xac01a82ad0086 0x12140c380150016))) (q (q (w 0x134019400b802a 0x8e011801f0016 0x5ac116836104dd 0x5400f800b0046) (w 0x3384148400b8022 0xa84615836d0412 0x46005801500f6 0xc0c5f0401f843e)) (q (w 0x7c1bf808f013a 0x2c00a807b0022 0x53404f89788023 0x91c00a801102a2) (w 0xe94258400b8016 0x185c1c8800a8023 0x300c2e6400b8016 0xc440054015919e)))) (q (q (q (w 0x24940b78172803f 0xae0c3801e8047 0x1642019c2ad0409 0xd6015859b19c2) (w 0x1c5c2fb85590c41 0x3ec27d894f08fe 0x15bc2b8811100ae 0x5cc2c1838701d6)) (q (w 0x98c12f8591124a 0x238c47283310506 0x76c0ea8a0506ae 0x1d9432e81ab03ba) (w 0x1c8c1e887430d8a 0x2c3b08a0d0ec6 0x47c29383a6806f 0x8c1c380f1050a))) (q (q (w 0x1d9432e8925136a 0x1d844c58963141a 0x9844714043835a 0x10e3ae80430097) (w 0x3c41d385d504d9 0x7dc17d82bd171e 0x239469682f711c6 0x258c021881b11a2)) (q (w 0x26742d98123006e 0x2c3b0898b0ec6 0x160c52e8590806f 0x1361e886c503ea) (w 0x177a028c25f121d 0x142fb86a506ba 0xe1c0138005874e 0xf443628261124a)))))) (q (q (q (q (w 0x8743fd8761141a 0x14fc2a9854310ba 0x123c322885700a2 0x238c42d87631256) (w 0xdc42d885d009a 0x84401940378016 0x77402682f70662 0x1fb43ed87ef087e)) (q (w 0xd43b0898b006e 0x2faa019c00b0056 0x111c0ef83d90b42 0x1d8c4ce826d03ea) (w 0xde3ae800a806b 0xdc0d680910045 0x1d9432e85630016 0x19740a78022806f))) (q (q (w 0x8e3b1899d0eca 0x7dc38e404d8122 0x23ac69685f306ae 0x1d0c01b881b11a2) (w 0xcc2d983d10d8a 0xde28d802b066a 0x814108855b0acd 0x193417b82ad057a)) (q (w 0xa0c19883411316 0x238c21f81f70ec2 0x1fb43fa8c1f03ba 0x2c01b87d50fd2) (w 0x146c01583350066 0x14ec02b85e4806f 0x882028c85703ae 0x177c028826d00aa)))) (q (q (q (w 0x2e1434686a3044a 0x5cc48780bb0506 0x215c3fd8563124a 0x1d94374865d0c8a) (w 0x1d845068763133a 0x1b145c180518d4e 0x1f6c43185f307a2 0xcc005803710b6)) (q (w 0x2cb429381bc806f 0x8542898b170756 0x8c1c380f1043a 0x2674492814f0ace) (w 0x258c50687631256 0x2443b0898b03ba 0x16a421b40238016 0x156438b871b09d6))) (q (q (w 0x18842f0844f0742 0x1d0c0ea82f512da 0x15607885f307a2 0x9b41d381fb0c41) (w 0x3c402a896304d6 0x19744928173070e 0x26741e887430eca 0x1d84506898b0ec6)) (w 0x17cc47288d11036 0x2c01188eb0122 0x238b66 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1761313),(2,2268332863415512049817689111522755286745941991266080342022),(5,1589294),(8,8302021236949836644506),(10,1135030266030350432),(12,657604719695413264),(14,1753270),(15,1080990367426723872),(16,517972787932028935),(17,41875570507364788827384322473823830047),(20,1008924524702474336),(21,131956831961270),(22,60154341418833614508570154457943392266),(23,4381532852081048213366829793575056),(25,5132019140781561569072258103533600),(26,11327920134627694021264090269067654552687088877578),(27,4766935767915831501441207580385312),(28,1441290429827121182),(29,1139543212648317146),(30,138549068562462),(31,126456051949601),(32,65289816583988174828748935),(33,38884584281562563884103208037796544543),(34,166042362306595),(35,1139532211424223265),(36,1139534415481421978),(37,25841409196047),(38,3911173644627768246303),(39,70726329848515658860716059),(40,319895668047494216718176414226669071761439),(45,716157561896673387),(50,131954481946656),(53,8388870173),(54,916146359274931756155043266610),(55,136129065463146915423031930185143363387398),(56,12617728043),(57,1135006073687982234),(58,123709487775768),(63,1558330689396105290),(68,12766200861180943933466),(69,126456119214177),(74,16912932988),(81,58830448975883),(82,1139534415481356442),(84,117657408643153),(88,1062963870932803631),(91,1504261105521393678),(102,67707741789498652026699808),(105,70730240945603495507083379),(108,247613398103517349160107237410),(109,66196436765371991681392654),(110,53332421509149),(112,20605366676720917908702815054700265506),(118,47523592668805978374303172069622546446),(123,131952066846832),(130,1013428126745829526),(139,1761394),(142,1925315),(145,139104395567159),(146,916151800031929279537000103990),(160,309515234700982517364443725839),(161,76473450475234845865468019),(163,203417369485362),(166,10671579283),(167,166029410197518),(168,10671579275),(169,8670956120620299018355),(170,14698143899),(177,8264798946442770391071),(179,94018043199622),(180,1080987620392665232),(182,626470506329990310133056618611),(184,1288047087694594070),(185,1288047087694594062),(186,111838108831314865574789138),(187,716157013214765191),(195,33),(196,16980091061),(199,1053945678844493871),(202,15772000427),(204,15771984011),(207,2028377149487147582856308617043978),(208,76473229073756517844279329),(210,1139543212648005808),(212,8486511180838037700742),(218,873792345753075846),(219,873796743799586950),(220,124804368777350),(224,873793445264703622),(225,873797843311214726),(226,50184320121860138040179832348880232454),(235,255045873156951779398740230154),(241,247603725516224686323537100806),(243,10847144912192706764806),(246,12617924778),(250,517973337956999210),(257,1053936882281431087),(258,103366039781530),(259,1139543212648169641),(260,10201727009),(262,117269752556264099083411545),(265,8301854571868054609943),(269,12617924762),(271,11946770586),(272,1342130966025822218),(274,1378131176279400466),(283,12684976283),(285,10671562899),(286,87421577379930),(291,14429708334),(292,9335106441476708581423),(296,53331481591822),(298,981863890114248736),(299,13086498847),(302,131951059394592),(313,9335137998014946754675),(314,1085460978416599086),(317,1441290985154633760),(332,626468389196880210121209200687),(335,1053940179675463727),(340,131953543487535),(345,14429708435),(348,100617327837352),(353,307039355139001662269479469084),(354,986405975736017011),(355,87421577379868),(356,138550546153626),(357,8080520681630714650758),(358,1080951332146298992),(359,117657408233504),(361,819754100241612915),(369,9335043393282626437235),(370,9335106444225487724591),(371,1013429226861772953),(372,8634085152665811779610),(373,846778446986428531),(382,11437499269896189689875),(387,15772180526),(389,846776797584769139),(391,129204562944139),(392,1080990366620311584),(393,128657558495279),(395,100616723710103),(396,132506252443793),(398,12617703571),(400,8670789457197181001843),(403,129205234032779),(405,120410617757855),(409,819748601005752435),(410,132506923581613),(413,12282019937),(414,896339319089546933522122850346),(420,16322417255883433553510406),(422,1013426478418247825),(426,1080943079433035808),(431,1288079523354763275),(435,12148097178),(440,50030933434397),(443,16321753051493542756696070),(447,873798945037435014),(451,916146359717950851494646571027),(456,1892534),(462,12765628837499559452698),(463,15052993577442152284185),(465,1139534415212855441),(467,264949393471234821048244518918),(469,1823976541990764550),(470,25840670990362),(482,68727195140188),(483,1058469622188712090),(485,131953677353057),(488,413),(493,1630361895557537869),(496,1139543211977146562),(499,104581381609640741120475162),(503,1841990940500246534),(504,139103322202307),(512,183623408467982),(531,1139534413803233425),(539,1522266157712302098),(543,491552),(547,58830449360938),(562,76473229073769164979773555),(565,107212987293711),(573,1139514066327568409),(578,1499250),(583,8634112154473641828406),(586,1013427577862815896),(591,968361341395017863),(593,1558296054712582170),(597,9335115471219240435867),(611,12323479003411914555406),(628,68009751991583457846370444),(630,284756435760210560451598303238),(637,14351814606019314769930),(639,126458199982195),(641,1585320401323032608),(650,194620672491619),(651,1558304301117038618),(653,15436898419),(654,284758551601791844287768707086),(664,175925014765585),(676,1139540462862540915),(680,13873563895874768879689),(691,463901001343385614),(713,7158160953350030573706),(714,277331515939561726010775109666),(722,9335002864184515059827),(724,14942272545964605792262),(735,1657386792527921199),(746,14942074387581001416719),(752,63779392602162),(754,1504242962169978911),(766,3154378769),(774,85215305531423),(775,8634112177563386011744),(776,1139543211977056371),(781,70730241085215083955568755),(786,307042983687456028022492430370),(788,626468390340871114055342456947),(802,432),(810,15089887040847405711394),(814,3514655),(816,1914056233065988110),(820,79173226307600),(826,8080637785666051260531),(830,1008885487811026976),(835,3186983),(838,3186987),(839,1135030261601239129),(845,53332488618016),(846,2951812344557387202574),(847,3547439),(848,13651153627726985224245),(849,3186995),(851,819741997224288271),(853,3187043),(858,5387097863744825712655),(859,3547447),(860,1139543212648317098),(862,968354193495605302),(871,3547457),(876,3318099),(884,3514703),(893,3514715),(895,1080944184179867760),(898,3514721),(901,1053922586415644778),(902,409868250168680467),(905,3449191),(912,3416427),(913,3481963),(920,1666400589322010674),(932,1859767),(937,68727195009084),(944,420),(945,424),(946,428),(947,8486322008206566809616),(1026,58830046847058),(1035,2028471242300489109506482273075206),(1064,277330306866150144393750110242),(1137,393248),(1155,131951059410991),(1159,29058531360),(1170,17594266599438),(1172,106394770266968808303108128),(1173,3481959),(1174,517972787932479526),(1177,68722698223645),(1183,175929444130848),(1184,1080983764853334109),(1201,1396179110094872614),(1202,34458075608697675058839579),(1204,53332488683552),(1205,1139543212648317130),(1212,117657543196806),(1216,416),(1221,3449143),(1225,1134987379708313724),(1230,3481903),(1234,17594266632214),(1237,14765744323),(1244,3416445),(1261,63779392733266),(1265,138554169442365),(1268,8633787858466026315806),(1271,1008926169741123611),(1277,138553499271261),(1279,118208171483271),(1282,175925014822929),(1285,1441290435330170912),(1286,3449203),(1288,14020088508102268911645),(1294,94018915745931),(1296,1085497268072218825),(1298,116009148301459),(1306,26391433527334),(1309,87421510361227),(1320,1134993975368638494),(1323,2213825487468602064910),(1325,7583686688),(1334,13208332681418425950255),(1343,15101264077),(1368,1504255606821888014),(1369,62128917250080),(1371,175930249314333),(1388,193520556646432),(1395,1585320401255899168),(1430,1612345298024587305),(1451,13355960682703672369243),(1457,100615985512595),(1464,648596970684858415),(1473,175930249486368),(1474,14315123789751940145186),(1477,13429788193594314203180),(1479,14905419600110645796898),(1494,1058470171877130378),(1507,138551150141612),(1509,873796744135131270),(1528,963870386017198219),(1535,25840670990358),(1557,100615985512601),(1567,123155503587356),(1573,107212048482320),(1577,12323438472114914017294),(1580,138553566380233),(1598,100615985438855),(1606,123159664853081),(1607,131955691233424),(1614,12282216478),(1626,87421443252359),(1630,12683968544),(1632,13208386729564038815782),(1633,1134986279256858705),(1634,79171347423260),(1648,1548320),(1680,8265123210014256840797)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577049 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x842c6805303c5 0x862b381f5088e 0xaf4010838b074d 0x2cb453685df12c6) (w 0x1fbc3fa89e903ba 0x1f543f487ed14a2 0x262c3b1892b0046 0x860058761141a)) (q (w 0x1d4c31683dd102d 0x8e062834905ae 0x8c0ef80271259 0x197449281730146) (w 0x28342ef87510eca 0x1d8c49585510ec2 0x1a9c011c3d10e86 0x218c24785f310ba))) (q (q (w 0x215c42d87db024a 0x1d8450680210ff6 0xcc015800b006e 0xce2b1804c8057) (w 0xd9a015c03f0055 0x77451a40378422 0x1363308762807f 0x3bc17a85a902e9)) (q (w 0x76c131892502e6 0x28343b2865d0db2 0x13ec17e40538ec2 0x14c13680850baa) (w 0x1d8c3b0899d1316 0x2e3c5c286ab0a2a 0xac16a800b11c6 0x1fb4468881b0ac6)))) (q (q (q (w 0xbf201bc02b006e 0xcc01b405381de 0xf4436280390016 0x844140803e8067) (w 0xcc0c486b9034a 0xac28d800b006e 0xb540284033803e 0x218c2f9800b0fb6)) (q (w 0xde019885b0056 0x84414086a704d1 0xdc0c486b9034a 0x2c0198763133a) (w 0xce00f802b0a36 0x85410e81d5033d 0x2674026826b124a 0x175201bc0910ec6))) (q (q (w 0x7a01cc26300a6 0xda00fc0330042 0x86468881b05aa 0x13ec09982c306ad) (w 0xa0c01c892502e6 0x845c78b85050a 0x1fb4472801f0c4e 0xac16a881b11a2)) (q (w 0xf4436287650cba 0x2c01987611316 0x81415682f68043 0x1d844c5803f0422) (w 0xe9a01bc18903ba 0xbec07082bd004e 0x1fa43f7892d05ee 0xdc14280430faa))))) (q (q (q (q (w 0x840ee801f0c4e 0x1d844c5802b05aa 0x75a00fc00b0066 0x249410e8215070e) (w 0x1d8c4ce804d04d6 0x8a010c761141a 0x218c35381250be6 0x215c3fd8761141a)) (q (w 0x217424787db10b6 0xb543538020806f 0x21743ed885b10ae 0x75c01385428043) (w 0x5cc1c380a30756 0x24ac3b2865d124a 0xe63b08a0d0ec6 0x98c13080e10a85))) (q (q (w 0x841418b8f0072 0x123c42e80370c4e 0x1fec42b885b0fb6 0xcc3b1892b003e) (w 0x61c01582d50016 0x861d687da803f 0xae005860d003d 0xce09783ad0015)) (q (w 0x12aa01bc02b0079 0x1ae42cd896b046e 0x9ec3f840398076 0xac1e886c5127e) (w 0xe201bc0370016 0xaf41d3403d8a36 0x159c2f98b2d0bbe 0x24ac3b08a0d0d42)))) (q (q (q (w 0x9c17d403f8ec6 0x1d843f4898b007e 0x15ca021c1dd125a 0x1c8c02183f90096) (w 0x24b43b187f513d2 0xac3f681dd0fde 0x24b2015c00b006e 0x774025804381c2)) (q (w 0xaf401383aa8097 0x9ac5c782f705f6 0x1adc34f89630096 0x24b4021821d0c8a) (w 0x1fa43f7804383ba 0x189c01987ed0faa 0xdc005801f0056 0x2c00f812f0042))) (q (q (w 0x296c005401f8722 0xae1d3826c8043 0xdda019c617003d 0x2ec0a283ef073e) (w 0x12e30c801e806f 0x22b2028c33f06ad 0x12c005805394b6 0x15664e801e8097)) (q (w 0xaa011c02313b5 0xa145c2868703ce 0xeac34381c48057 0x53c1428b8f170a) (w 0x2b64428862080af 0xf443a187650e0a 0x17cc32286cf1706 0x9b42b585de80b3)))))) (q (q (q (q (q (w 0x9c01282250bca 0x9e5c2802b0d46 0x94015c22104d9 0x2e1402b868d0002) (w 0x9a000c2830176 0x1d8450687650dd2 0x244322869f029e 0x30c0608730804b)) (q (w 0x28344d289250282 0x2fc2f040278ec2 0xae410d4057817a 0x295c2018331040e) (w 0xee410882810d3a 0x25ac35c803902da 0x17601d83350016 0x17e2fb85f501b1))) (q (q (w 0x146c048805d0129 0xcc025801f0016 0x19e00380d280bb 0xeb409782e50116) (w 0xe9c1c5892c80f7 0xa0c142803503ae 0x1f1448780a300a2 0x230c46488c70c1e)) (q (w 0x2440a786cf00f6 0xeb405d86450d3e 0x1b445c405197fe 0x51c487805f006e) (w 0x1c00d8249055a 0xbcc045825115b2 0x1d8450687650e0a 0x1a7c048814f17fe)))) (q (q (q (w 0x27bc1d6812f0c8a 0x314a01bc3ad00a2 0x18a433a845b0772 0x18440a1804909b6) (w 0x22e41b887ca80a3 0x147424d89da80bf 0x53c45588a10a26 0x191434f800b0122)) (q (w 0x22ac5ab88a080db 0x17dc32a872b1716 0x243c141828500da 0x2440a789810e42) (w 0x2c1d686450d3e 0x17c30c84c7114a 0x1ba4172803700a2 0xeb409780910eca))) (q (q (w 0x1201bc00b0b66 0xd412f892d0716 0x144c14182850146 0x23ac47088f1121e) (w 0xeb40a780bb006e 0x16cc179809117fe 0x2834322869f0d9e 0x7c02e800b0ec2)) (q (w 0x2002c0330096 0x1b3c468890f1706 0xf12000c69f029e 0x10dc1b784510b2a) (w 0x1b6435182250e62 0xa0c1428b8f170a 0x2e0c34f814f121e 0x186445240358d9e))))) (q (q (q (q (w 0x1d8450682f3006a 0xeb405d86450122 0x1a34015403797fe 0x243c1418b8503ae) (w 0xd22015c69f029e 0x14940a3853d0716 0xdc1af802b0a4e 0x53c05d80011706)) (q (w 0xbcc0488bff075a 0x1b3c3b2865d0b66 0x283438986450d3e 0x62b1800b0ec2) (w 0x5cc01581450069 0x1d8450687650cba 0x15c32286cf1706 0x944874027804e))) (q (q (w 0x2ec32288d111ca 0x8a012cbff075a 0x1a7c0a780270a26 0xd22011c5f30c8a) (w 0x51c66080a303be 0x8c293852511aa 0x2ec2f98b83004a 0x2445ff83ad029e)) (q (w 0x1c4c322869f0d9e 0x140008761141a 0x7c179800b0066 0x602a804b0b66) (w 0x149c29485bf11b1 0x60c38000800b 0x2dc200fc1b50665 0x8e0be817b0062)))) (q (q (q (w 0x2c0be80930531 0x37420782cc804b 0x27fc012823d058e 0x9600082b30052) (w 0xccc16981cb0405 0x25c0be4027853e 0xae01086fe8053 0xc84483802511e9)) (q (w 0x232c37f88e300b2 0x4188853514b6 0x2c322869f008a 0x3da012c00b00a6) (w 0x4005802514b6 0x1e1c24f88ac804b 0x191452d86cf140a 0x96000800b004a))) (q (q (w 0x22f44a0801b09d9 0x296c00288cb0dfe 0x1a7c02283d10e5e 0x5440aa814d0c8a) (w 0x40058025025e 0x841e588ca800b 0xcc40384025800a 0x241c03c8355009a)) (q (w 0x94086818102ee 0x9600280010016 0x13b2019c6170351 0x208c46588bd1282) (w 0x554097802111b2 0x5440a680330036 0x61c0008005004a 0x6e1a38cc4800b))))))) (q (q (q (q (q (q (w 0x24cc31885830161 0x1a6c2018cc5068e 0x861e8875113f6 0x960008321003d) (w 0x25a43478ab7187d 0xd632286cf13f6 0x41998a1d003d 0x7c159801c803f)) (q (w 0xa1c3b3401f8002 0x13434f826d0c2a 0x127c0c080790c8a 0xccc108800b021e) (w 0x7c00e80010012 0xca01bc619003f 0x2ac43bd404596c6 0xee403c87650dd2))) (q (q (w 0x4340bb86750302 0xdc0a980450012 0x24a2004c01f0002 0xcec00f40379856) (w 0xee3a4803a8097 0x5dc3b28705006e 0x4004804b021a 0x54a004c01f000a)) (q (w 0xde00080450c32 0xdc08681770cf9 0x7c00080090016 0xdc01d8014806f) (w 0x2600f80050012 0xc4c14c8ce10595 0x7c03380010016 0xde00580090626)))) (q (q (q (w 0x3fc19d80cd119d 0xb1416581810662 0x19c18986190c36 0x40058313006e) (w 0x228a01bc009003e 0x11630b86190116 0x1ba426380a91145 0x60403c86190eca)) (q (w 0x4022810d02ee 0x1a6c3a98cc2808b 0x2401b80448097 0x338418e4009803e) (w 0xe428b870a803f 0x1ac3b289930df6 0x8f416381b91a42 0x5540a68151025e))) (q (q (w 0x12c00d8cc2806f 0x542818035196a 0x1c1430a803d13f6 0x2401b81550eca) (w 0x6e00e8001000a 0x1ea43d387910085 0xe7442e40398f46 0xf642a87b910a6)) (q (w 0xe421f833108f5 0xb8401740398c4e 0xc2c17585a5038e 0x9541988477031e) (w 0x1b3c01c8cb506ae 0x80c08781550c8a 0x10c463402f82a2 0xbc40888c31192))))) (q (q (q (q (w 0xf401b86270246 0x4bc0aa87650df6 0x8465a8034805f 0xbc4fd83e705d2) (w 0x5543b286fb006e 0x6c1c8801d025e 0x400480050016 0x22c465a80208037)) (q (w 0x544b48619191a 0x2c01d89fb0066 0x5540a68151000a 0x1600d80010012) (w 0x22200ac6190035 0x5445187650df6 0x240aa812f000a 0x18419940058002))) (q (q (w 0x160c380048013 0x5601282b30001 0x52004c009004d 0xaa427440158c32) (w 0x1dc27f81c71442 0x87c16481950aea 0xf1c1a6817b1796 0xcac008837b0092)) (q (w 0x540a98025144a 0x8c000800b000a 0x400a81530016 0xdfc2c9821e8023) (w 0x540a980110037 0x7c0bd40118002 0x6a00ac001004a 0xc9a00dc0011476)))) (q (q (q (w 0xec483802b197a 0x87a00fc0010016 0x602010c37f036a 0x9642bf8063062e) (w 0x6641878327178e 0x6c000801f0042 0x4245b88180803f 0x5400d801f001e)) (q (w 0x46000800b0022 0xbea00ac199062d 0x185419e85310ece 0x260436786b70e42) (w 0x1a407280a50c8a 0x2419981810422 0x4400082990746 0x7e00280750016))) (q (q (w 0x7040da81c300e5 0x1e2a010c0011476 0x9e2fe843f0cd2 0x7e00f800b0042) (w 0x7c08980090301 0x7e00580110002 0x3c0bd80cf053d 0x4400f800b0002)) (q (w 0x6d467082048023 0x2a00fc01106fe 0x7c0008a3b059e 0x445b180110c32) (w 0x8c00540118002 0x40088029000e 0x3f40128008800f 0x30ac0be823b02f6)))))) (q (q (q (q (q (w 0x1e003800b0002 0xc400d80030039 0x4003817b02fa 0x2dc400a83208023) (w 0x5ec0be80310016 0x2fc200ac0010022 0x2dc40308003062e 0x5f4008817b0062)) (q (w 0xe003800b0002 0x3c0018c2b0011 0x5f4018800b16e2 0x54008800102f6) (w 0x70c1a881ec8007 0x5440db81c1036a 0x1e0008003029a 0x5440dc81b51759))) (q (q (w 0x40018155029a 0x31f44ff801c8013 0x32f2004c0090002 0x6d400c81ed050e) (w 0x5340a8800b036e 0x972007c0010006 0x824002800b04e6 0x82412e40118012)) (q (w 0x661048026802b 0x2600580090022 0x4632286cf1415 0x544385805b1325) (w 0x31f44bc401b829a 0x5340a883a3003a 0x7e00080050006 0x12541f389ff00b5)))) (q (q (q (w 0x10a44f18c590972 0x61c008843f0632 0x55409787650df6 0xc002800b003e) (w 0xb8a008c0090002 0x145c091818f0972 0x1e143be87730662 0x1bec00a85fd087e)) (q (w 0x5540a6812f0eca 0x44104800b0012 0xb3a004c0010006 0x82400580090c32) (w 0x2c00880190022 0x323c020842c8013 0xf8453f850f001e 0x53421384650342))) (q (q (w 0x1400080090006 0x32d40c38026801f 0x2c00780070023 0xb9a003c0010012) (w 0x3e00283e10c22 0x14342a483e902d1 0x2c12e80470a16 0x240078005084e)) (q (w 0x14008801a800b 0xc0058009000e 0x7408b80018002 0x34000c001090a) (w 0x161b580008007 0x2003c0130001 0xda40004009802e 0x3640180008017))))) (q (q (q (q (w 0x59a007c8890001 0x4600380030012 0x14442816301b5 0x400380090006) (w 0x430a887e8027 0x5e08e8000802b 0x1f8437f825714b5 0x2400180070002)) (q (w 0x4c05b88828033 0x4e0008885081e 0x26ac25c81630d35 0x1c0048003110a) (w 0x13ec037401b8002 0x13c0b8870d041a 0x61c559869b15ce 0x23400d8883077e))) (q (q (w 0x1ba43828013010e 0x221420787650cba 0xc1c44987e10dfe 0x4007800d0032) (w 0x4e0048003000e 0x1efc44f84b91421 0xc1c44983f11356 0x414109401b8002)) (q (w 0x61c43f892501ca 0x45a00ec00105e6 0x61c43f870d005a 0x1c843b286e90fc2) (w 0xc1c44983bf1302 0x220c00e80870002 0x1f844c089b90036 0x186443f401b8002)))) (q (q (q (w 0x64009801b109e 0x400a888f0dfe 0x4e00180070012 0x56000818700c9) (w 0x5400cc24710fd 0x312a009c0010026 0x3b408b401584ea 0x61c3b2865d0c32)) (q (w 0x1c008800910fe 0x5200dc0010006 0x400980790102 0x6a008c0110006) (w 0x6a00ac00108d6 0x43f080150022 0x128c4b289688023 0x223c690851d100a))) (q (q (w 0x1bec0c3887f0c2a 0x1ba405b84050812 0xcac44183bf0eca 0x221400b88930022) (w 0xc003800d001e 0x2c00280010012 0x4bc6908516802b 0x220c00a807902fa)) (q (w 0x1d9437d80110656 0xc00380171126 0x2c00280010012 0x15b41ed8624802b) (w 0x144c4b18553007e 0x191435b85b31982 0x260439087610e26 0xefc200838b016e)))))))) (q (q (w 0x1d94374832b1106 0x223c2b3821503ba 0x224c00886bd0c2a 0x3c0068013002e) (w 0xc00480070002 0x21fc08b800b000a 0x12e403f400d8002 0x1e435a831902fa)) (q (w 0x1d9437d8015001a 0x441958883077e 0x1c00980171126 0x1400080090006) (w 0x400880190016 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h28 h31 h32 h39 h43 h55 h59 h60 h61 h78 h80 h95 h96 h123 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u64 := (R u63 (R u60 (R u32 Z3271 32) 60) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577049 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3986,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1000 82),(R (R u39 Z1984 39) u55 55),Z2990⟩,⟨⟨(R u39 Z309 39),Z4083,(R u39 Z309 39),(R u39 Z309 39)⟩,Z1182,Z2241,Z3493⟩,⟨Z545,(R u123 Z1376 123),(R Z2458 u64 64),Z3758⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1740 98),(R (R Z2752 u119 119) u125 125),Z3911⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4008,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1044,Z2053,(R (R u60 (R (R Z3093 u28 28) u59 59) 60) u64 64)⟩,⟨⟨(R Z348 u103 103),(R Z4114 u43 43),(R Z348 u103 103),(R Z348 u103 103)⟩,Z1218,(R Z2299 u61 61),Z3546⟩,⟨Z611,Z1481,Z2539,Z3803⟩,⟨(R u32 Z794 32),(R u34 Z1813 34),Z2787,Z3931⟩⟩,⟨⟨⟨Z176,Z4028,Z176,Z176⟩,(R u18 Z1081 18),Z2102,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u1 Z423 1),Z4132,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1260,Z2333,Z3602⟩,⟨Z631,(R u32 Z1513 32),(R (R Z2619 u55 55) u59 59),Z3854⟩,⟨(R u82 Z902 82),(R u39 Z1867 39),(R (R Z2883 u55 55) u64 64),(R (R Z3950 u43 43) u78 78)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4047,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1132,(R u98 Z2152 98),Z3341⟩,⟨⟨Z489,Z4151,Z489,Z489⟩,(R u82 Z1322 82),Z2367,Z3649⟩,⟨Z672,(R u34 (R u1 Z1666 1) 34),(R Z2697 u124 124),Z3883⟩,⟨Z937,(R u98 Z1936 98),(R (R Z2935 u59 59) u61 61),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3995 u43 43),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1010 82),(R u39 Z2016 39),(R Z3013 u124 124)⟩,⟨⟨(R u39 Z316 39),Z4089,(R u39 Z316 39),(R u39 Z316 39)⟩,(R u32 Z1191 32),Z2253,Z3500⟩,⟨Z550,(R Z1388 u95 95),(R (R Z2482 u111 111) u128 128),Z3764⟩,⟨Z781,(R u39 Z1752 39),Z2757,Z3915⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4012,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1053,Z2057,Z3197⟩,⟨⟨Z377,(R Z4118 u43 43),Z377,Z377⟩,(R Z1230 u96 96),Z2309,Z3561⟩,⟨Z615,(R (R Z1496 u95 95) u125 125),(R u34 (R u18 Z2560 18) 34),Z3816⟩,⟨Z830,(R u98 Z1828 98),Z2799,Z3935⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4033,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1089 18),Z2114,Z3318⟩,⟨⟨(R u65 Z437 65),Z4136,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1273,Z2339,Z3616⟩,⟨Z637,Z1525,(R u123 Z2635 123),Z3861⟩,⟨(R u82 Z909 82),Z1898,Z2901,(R Z3954 u78 78)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4054 u43 43),(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z2161 98),Z3395⟩,⟨⟨Z517,Z4155,Z517,Z517⟩,(R u82 Z1329 82),(R Z2381 u78 78),Z3686⟩,⟨Z724,(R u98 (R u65 Z1692 65) 98),Z2710,Z3895⟩,⟨Z948,(R u98 Z1943 98),Z2948,Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3999,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1023,(R u39 Z2020 39),(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨(R u39 Z320 39),Z4093,(R u39 Z320 39),(R u39 Z320 39)⟩,(R u32 Z1199 32),Z2262,Z3522⟩,⟨Z557,Z1452,Z2488,Z3784⟩,⟨(R u32 Z785 32),(R Z1794 u103 103),Z2767,Z3920⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4018,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1064,Z2070,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R Z401 u80 80),(R Z4123 u43 43),(R Z401 u80 80),(R Z401 u80 80)⟩,Z1239,(R (R Z2325 u111 111) u125 125),Z3574⟩,⟨Z619,Z1500,(R u98 (R u82 Z2586 82) 98),Z3827⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1838 98),Z2805,(R Z3940 u78 78)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4039 u43 43),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1109 82),(R u34 Z2122 34),Z3325⟩,⟨⟨(R u65 Z447 65),Z4141,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1283,Z2344,Z3620⟩,⟨Z658,(R (R Z1552 u78 78) u96 96),(R u60 Z2655 60),Z3873⟩,⟨(R u82 (R Z916 u66 66) 82),Z1903,(R (R Z2910 u119 119) u128 128),(R Z3958 u78 78)⟩⟩,⟨⟨⟨Z276,Z4058,Z276,Z276⟩,Z1158,(R u123 Z2210 123),Z3428⟩,⟨⟨Z529,Z4161,Z529,Z529⟩,Z1337,(R u63 (R u39 Z2396 39) 63),Z3704⟩,⟨(R Z747 u31 31),(R u34 (R Z1729 u2 2) 34),(R (R Z2724 u55 55) u61 61),Z3900⟩,⟨Z961,(R u39 Z1959 39),Z2965,Z3977⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4004,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1037,Z2028,(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨Z332,Z4097,Z332,Z332⟩,Z1211,Z2277,Z3539⟩,⟨Z599,(R (R Z1471 u31 31) u61 61),Z2513,Z3794⟩,⟨Z790,(R u34 Z1801 34),Z2779,Z3924⟩⟩,⟨⟨⟨Z139,Z4024,Z139,Z139⟩,Z1072,(R Z2088 u43 43),Z3223⟩,⟨⟨Z406,Z4127,Z406,Z406⟩,Z1247,Z2329,Z3589⟩,⟨Z625,(R u32 Z1504 32),Z2598,Z3833⟩,⟨(R u82 (R u65 Z866 65) 82),Z1852,Z2875,(R Z3944 u78 78)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4043,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1120 82),(R u34 Z2134 34),Z3333⟩,⟨⟨Z469,Z4145,Z469,Z469⟩,(R u18 Z1306 18),Z2357,Z3637⟩,⟨Z664,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2670,Z3879⟩,⟨Z926,(R u34 Z1911 34),Z2921,Z3963⟩⟩,⟨⟨⟨Z300,Z4062,Z300,Z300⟩,(R Z1178 u119 119),(R u60 Z2235 60),Z3467⟩,⟨Z541,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2446,Z3735⟩,⟨(R (R Z772 u80 80) u111 111),(R u98 Z1735 98),(R (R Z2747 u119 119) u125 125),Z3905⟩,⟨(R u18 Z971 18),(R u39 Z1971 39),Z2972,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3990,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z1007 82),Z2011,Z2997⟩,⟨⟨(R u39 Z310 39),Z4084,(R u39 Z310 39),(R u39 Z310 39)⟩,(R u32 Z1184 32),(R u60 Z2242 60),Z3495⟩,⟨Z546,Z1381,(R Z2459 u64 64),Z3760⟩,⟨Z778,(R u98 Z1742 98),Z2753,Z3912⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4009,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1046,Z2054,(R (R u60 (R (R Z3094 u28 28) u59 59) 60) u64 64)⟩,⟨⟨(R Z349 u103 103),(R Z4115 u43 43),(R Z349 u103 103),(R Z349 u103 103)⟩,Z1224,(R Z2300 u61 61),Z3553⟩,⟨(R Z612 u80 80),Z1490,Z2541,Z3806⟩,⟨Z795,(R u34 Z1814 34),Z2788,Z3932⟩⟩,⟨⟨⟨Z184,Z4029,Z184,Z184⟩,(R u18 Z1083 18),Z2103,(R Z3229 u128 128)⟩,⟨⟨(R u1 Z424 1),Z4133,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1262,Z2335,Z3613⟩,⟨Z632,(R u32 Z1514 32),(R (R Z2620 u55 55) u59 59),Z3858⟩,⟨(R u82 Z903 82),(R u39 Z1868 39),(R (R Z2884 u55 55) u64 64),(R Z3951 u78 78)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4049,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1135,(R u98 Z2154 98),Z3359⟩,⟨⟨(R (R Z510 u66 66) u78 78),Z4152,(R (R Z510 u66 66) u78 78),(R (R Z510 u66 66) u78 78)⟩,(R u82 Z1323 82),Z2369,Z3665⟩,⟨Z675,(R u34 (R u1 Z1668 1) 34),Z2700,Z3884⟩,⟨Z938,(R u98 Z1937 98),(R (R Z2938 u59 59) u61 61),(R Z3970 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3996 u43 43),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1011 82),(R u39 Z2017 39),(R Z3015 u124 124)⟩,⟨⟨Z317,Z4090,Z317,Z317⟩,Z1192,Z2254,Z3505⟩,⟨Z551,Z1428,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3765⟩,⟨Z782,(R u39 Z1765 39),Z2761,Z3917⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4015,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1057,(R Z2059 u103 103),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z378,(R Z4119 u43 43),Z378,Z378⟩,(R Z1234 u96 96),Z2311,Z3564⟩,⟨(R Z616 u80 80),(R (R Z1497 u95 95) u125 125),(R u34 (R u18 Z2561 18) 34),Z3817⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1829 98),Z2800,Z3936⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4034,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1094 18),Z2115,Z3319⟩,⟨⟨(R u65 Z440 65),Z4137,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1274,Z2341,Z3617⟩,⟨Z638,Z1533,(R Z2643 u119 119),Z3864⟩,⟨(R u82 Z910 82),(R Z1899 u103 103),(R (R Z2906 u119 119) u128 128),(R Z3955 u78 78)⟩⟩,⟨⟨⟨Z249,Z4055,Z249,Z249⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2163 98),Z3417⟩,⟨⟨Z518,Z4157,Z518,Z518⟩,(R u82 Z1331 82),(R u63 Z2385 63),Z3688⟩,⟨Z725,(R u98 (R u65 Z1694 65) 98),Z2719,(R Z3896 u78 78)⟩,⟨Z949,(R u98 Z1944 98),(R u123 Z2952 123),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4000,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1025,(R u39 Z2021 39),(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨Z328,Z4094,Z328,Z328⟩,(R u32 Z1200 32),Z2267,Z3524⟩,⟨Z562,Z1453,Z2499,Z3787⟩,⟨(R u32 Z787 32),(R Z1795 u103 103),Z2768,Z3921⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4020,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1065,Z2074,Z3220⟩,⟨⟨(R Z403 u80 80),Z4124,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1241,(R (R Z2326 u111 111) u125 125),Z3575⟩,⟨Z620,(R u32 Z1501 32),(R u98 (R u82 Z2587 82) 98),Z3828⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1839 98),Z2859,(R Z3941 u78 78)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4040,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1113 82),(R u34 Z2125 34),Z3327⟩,⟨⟨(R u65 Z449 65),Z4142,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1285,Z2345,Z3632⟩,⟨Z659,(R u32 (R (R Z1627 u28 28) u31 31) 32),(R u60 Z2656 60),Z3874⟩,⟨Z917,(R Z1904 u103 103),(R Z2911 u128 128),(R Z3960 u78 78)⟩⟩,⟨⟨⟨Z277,Z4059,Z277,Z277⟩,Z1167,(R u123 Z2212 123),Z3456⟩,⟨⟨(R Z534 u43 43),Z4162,(R Z534 u43 43),(R Z534 u43 43)⟩,Z1341,(R u63 Z2398 63),Z3706⟩,⟨(R Z748 u31 31),(R u98 Z1730 98),(R (R Z2726 u55 55) u61 61),Z3901⟩,⟨Z964,(R u39 Z1962 39),(R u60 Z2966 60),Z3978⟩⟩⟩,⟨⟨⟨⟨Z88,Z4005,Z88,Z88⟩,Z1038,Z2031,(R (R u123 Z3068 123) u124 124)⟩,⟨⟨Z334,Z4098,Z334,Z334⟩,Z1212,Z2283,Z3540⟩,⟨Z600,(R (R Z1473 u31 31) u61 61),Z2525,Z3799⟩,⟨(R u32 Z791 32),(R u34 Z1802 34),Z2781,Z3927⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4025,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1074,Z2091,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u1 Z417 1),Z4128,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1248,Z2330,Z3591⟩,⟨Z627,Z1507,Z2610,Z3835⟩,⟨(R u18 Z890 18),(R u39 Z1854 39),Z2878,(R Z3945 u78 78)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4044,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1121 82),(R u98 Z2145 98),Z3335⟩,⟨⟨Z478,Z4146,Z478,Z478⟩,(R Z1311 u28 28),Z2358,Z3639⟩,⟨(R Z665 u78 78),(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),Z2679,Z3880⟩,⟨Z934,(R u34 Z1917 34),Z2932,Z3964⟩⟩,⟨⟨⟨Z302,Z4064,Z302,Z302⟩,(R (R Z1179 u95 95) u119 119),Z2236,Z3488⟩,⟨Z542,(R (R (R Z1366 u28 28) u31 31) u59 59),Z2448,Z3739⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u98 Z1736 98),(R (R Z2748 u119 119) u125 125),(R Z3907 u43 43)⟩,⟨(R u18 Z983 18),(R (R u39 Z1979 39) u55 55),(R u60 Z2977 60),Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3991,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1008 82),(R u39 Z2013 39),Z2998⟩,⟨⟨Z314,Z4086,Z314,Z314⟩,(R u32 Z1187 32),(R Z2245 u43 43),Z3496⟩,⟨Z547,(R u123 Z1382 123),(R Z2460 u64 64),Z3762⟩,⟨Z779,(R u98 (R Z1745 u66 66) 98),Z2755,Z3913⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4010,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1048,Z2055,(R (R u60 (R (R Z3096 u28 28) u59 59) 60) u64 64)⟩,⟨⟨Z353,(R Z4116 u43 43),Z353,Z353⟩,Z1227,(R Z2302 u61 61),Z3559⟩,⟨(R Z613 u80 80),(R Z1494 u95 95),(R u34 (R u18 Z2551 18) 34),Z3810⟩,⟨(R u32 Z796 32),(R u98 Z1826 98),Z2793,Z3933⟩⟩,⟨⟨⟨Z185,Z4030,Z185,Z185⟩,(R u18 Z1087 18),Z2109,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u1 Z426 1),Z4134,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1267,Z2336,Z3614⟩,⟨Z633,(R u32 Z1515 32),Z2624,Z3859⟩,⟨(R u82 Z906 82),Z1877,Z2897,(R Z3952 u78 78)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4051,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1141,(R u98 Z2157 98),Z3372⟩,⟨⟨Z512,Z4153,Z512,Z512⟩,(R u82 Z1325 82),(R Z2377 u78 78),Z3680⟩,⟨Z684,(R u34 (R u1 Z1669 1) 34),Z2706,Z3885⟩,⟨Z940,(R u98 Z1938 98),(R u123 Z2941 123),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3997,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1012 82),(R u39 Z2018 39),(R Z3017 u124 124)⟩,⟨⟨(R u39 Z318 39),Z4091,(R u39 Z318 39),(R u39 Z318 39)⟩,(R u32 Z1196 32),Z2256,Z3517⟩,⟨Z555,(R (R Z1442 u96 96) u124 124),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3773⟩,⟨(R u32 Z783 32),(R Z1770 u43 43),Z2762,(R Z3918 u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4016,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1058,(R Z2060 u103 103),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z386,(R Z4120 u43 43),Z386,Z386⟩,Z1235,Z2320,Z3566⟩,⟨(R Z617 u80 80),(R Z1498 u125 125),(R u98 (R u82 Z2577 82) 98),Z3823⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1836 98),Z2802,Z3937⟩⟩,⟨⟨⟨Z194,Z4036,Z194,Z194⟩,(R u82 Z1103 82),Z2117,Z3323⟩,⟨⟨(R u65 Z443 65),Z4138,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1280,Z2342,Z3618⟩,⟨Z656,Z1535,Z2647,Z3866⟩,⟨(R u82 Z912 82),(R Z1900 u103 103),(R (R Z2907 u119 119) u128 128),(R Z3956 u78 78)⟩⟩,⟨⟨⟨Z261,Z4056,Z261,Z261⟩,(R (R Z1155 u31 31) u55 55),(R u123 Z2199 123),Z3422⟩,⟨⟨Z520,Z4158,Z520,Z520⟩,(R u82 Z1332 82),(R u63 (R u39 Z2390 39) 63),Z3697⟩,⟨Z726,(R u98 (R u65 Z1695 65) 98),(R (R Z2721 u55 55) u61 61),Z3897⟩,⟨Z950,(R u98 Z1948 98),(R u123 Z2954 123),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4002,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1027,Z2025,(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨Z329,Z4095,Z329,Z329⟩,(R u32 Z1202 32),(R Z2273 u124 124),Z3536⟩,⟨Z564,(R (R Z1469 u31 31) u61 61),Z2511,Z3789⟩,⟨Z788,Z1799,Z2776,Z3922⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4021,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1069,Z2083,Z3221⟩,⟨⟨(R Z404 u80 80),Z4125,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1242,(R Z2327 u125 125),Z3577⟩,⟨Z621,(R u32 Z1502 32),Z2594,Z3829⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1840 98),Z2871,(R Z3942 u78 78)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4041,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1115 82),(R u34 Z2128 34),Z3328⟩,⟨⟨(R u65 Z450 65),Z4143,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1288,Z2354,Z3633⟩,⟨Z660,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R u60 Z2664 60),Z3875⟩,⟨Z922,(R u34 Z1906 34),Z2912,Z3961⟩⟩,⟨⟨⟨Z289,Z4060,Z289,Z289⟩,(R Z1176 u95 95),(R Z2218 u111 111),Z3460⟩,⟨⟨(R Z536 u43 43),Z4164,(R Z536 u43 43),(R Z536 u43 43)⟩,Z1355,(R u63 (R u39 Z2402 39) 63),Z3732⟩,⟨(R Z749 u31 31),(R u98 Z1731 98),Z2736,Z3902⟩,⟨Z967,(R u39 Z1963 39),(R u60 Z2968 60),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4006,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1039,Z2051,(R u60 Z3085 60)⟩,⟨⟨Z340,Z4101,Z340,Z340⟩,Z1214,Z2285,Z3542⟩,⟨Z601,Z1478,Z2537,Z3800⟩,⟨Z792,(R u34 Z1810 34),Z2782,(R Z3929 u43 43)⟩⟩,⟨⟨⟨Z172,Z4026,Z172,Z172⟩,Z1075,Z2094,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u1 Z420 1),Z4129,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1251,Z2331,Z3593⟩,⟨Z628,Z1510,(R (R Z2615 u55 55) u59 59),Z3837⟩,⟨(R u18 (R Z900 u2 2) 18),(R u39 Z1855 39),(R (R Z2880 u55 55) u64 64),(R Z3947 u78 78)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4045,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1129,(R u98 Z2148 98),Z3337⟩,⟨⟨(R Z483 u2 2),Z4147,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u82 Z1316 82),Z2361,Z3641⟩,⟨(R Z666 u78 78),Z1659,Z2680,Z3881⟩,⟨Z935,(R u34 Z1922 34),(R (R Z2933 u59 59) u61 61),Z3965⟩⟩,⟨⟨⟨Z305,(R Z4081 u43 43),Z305,Z305⟩,(R (R Z1180 u95 95) u119 119),(R u60 Z2239 60),Z3489⟩,⟨Z543,(R (R Z1367 u31 31) u59 59),Z2453,Z3745⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u98 Z1737 98),(R Z2749 u119 119),Z3908⟩,⟨(R u82 Z997 82),(R (R u39 Z1982 39) u55 55),(R u60 Z2978 60),Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3992,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1009 82),(R u39 Z2014 39),Z3010⟩,⟨⟨(R u39 Z315 39),Z4088,(R u39 Z315 39),(R u39 Z315 39)⟩,(R u32 Z1190 32),Z2250,Z3498⟩,⟨Z548,(R u123 Z1383 123),Z2472,Z3763⟩,⟨(R u32 Z780 32),Z1746,Z2756,Z3914⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4011,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1051,Z2056,Z3177⟩,⟨⟨Z362,(R Z4117 u43 43),Z362,Z362⟩,(R Z1229 u96 96),Z2307,Z3560⟩,⟨(R Z614 u80 80),(R (R Z1495 u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),Z3813⟩,⟨(R u32 Z797 32),(R u98 Z1827 98),Z2794,Z3934⟩⟩,⟨⟨⟨Z187,Z4031,Z187,Z187⟩,(R u18 Z1088 18),Z2112,Z3317⟩,⟨⟨(R u65 Z434 65),Z4135,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1268,Z2338,Z3615⟩,⟨Z634,(R u32 Z1516 32),(R u123 Z2629 123),Z3860⟩,⟨(R u82 Z907 82),Z1886,Z2898,(R Z3953 u78 78)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4052,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2160 98),Z3392⟩,⟨⟨Z513,Z4154,Z513,Z513⟩,(R u82 Z1328 82),(R Z2380 u78 78),Z3684⟩,⟨Z697,(R u98 (R u65 Z1689 65) 98),Z2707,Z3886⟩,⟨Z941,(R u98 Z1942 98),(R u123 Z2942 123),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3998,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1021,(R u39 Z2019 39),(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨(R u39 Z319 39),Z4092,(R u39 Z319 39),(R u39 Z319 39)⟩,(R u32 Z1197 32),Z2258,Z3521⟩,⟨Z556,Z1447,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3774⟩,⟨Z784,Z1781,Z2763,Z3919⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4017,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1063,Z2064,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R Z400 u80 80),(R Z4121 u43 43),(R Z400 u80 80),(R Z400 u80 80)⟩,Z1236,(R (R Z2323 u111 111) u125 125),Z3572⟩,⟨Z618,(R (R Z1499 u95 95) u125 125),(R u98 (R u82 Z2583 82) 98),Z3826⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1837 98),Z2804,Z3939⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4037,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1107 82),(R u34 Z2119 34),Z3324⟩,⟨⟨(R u65 Z446 65),Z4140,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1282,Z2343,Z3619⟩,⟨Z657,(R (R Z1547 u78 78) u96 96),(R u60 Z2652 60),Z3868⟩,⟨(R u82 Z914 82),(R Z1901 u103 103),(R (R Z2909 u119 119) u128 128),(R Z3957 u78 78)⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4057,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1156,Z2200,Z3424⟩,⟨⟨Z524,Z4159,Z524,Z524⟩,(R u82 Z1334 82),(R u63 Z2392 63),Z3703⟩,⟨Z735,(R u34 Z1723 34),(R (R Z2722 u55 55) u61 61),Z3899⟩,⟨Z960,(R u98 Z1949 98),(R Z2963 u125 125),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4003,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1032,Z2026,(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨Z331,Z4096,Z331,Z331⟩,Z1205,Z2276,Z3538⟩,⟨Z565,(R (R Z1470 u31 31) u61 61),Z2512,Z3793⟩,⟨(R u32 Z789 32),(R u34 Z1800 34),Z2778,Z3923⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4023 u43 43),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1070,(R Z2086 u43 43),Z3222⟩,⟨⟨(R Z405 u80 80),Z4126,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1245,(R (R Z2328 u111 111) u125 125),Z3579⟩,⟨Z622,(R u32 Z1503 32),Z2597,Z3830⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1841 98),Z2872,(R Z3943 u78 78)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4042,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1119 82),(R u34 Z2131 34),Z3331⟩,⟨⟨(R u65 Z452 65),Z4144,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1293 18),Z2356,Z3635⟩,⟨Z663,(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),(R u60 Z2665 60),Z3877⟩,⟨Z924,(R u34 Z1910 34),Z2920,Z3962⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u78 78),Z4061,(R (R Z298 u66 66) u78 78),(R (R Z298 u66 66) u78 78)⟩,(R (R Z1177 u95 95) u119 119),Z2223,Z3465⟩,⟨⟨Z539,Z4166,Z539,Z539⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2435,Z3733⟩,⟨(R (R Z771 u80 80) u95 95),(R u98 Z1732 98),Z2745,Z3904⟩,⟨Z970,(R u39 Z1965 39),(R u60 Z2969 60),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4007,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1043,Z2052,(R (R u60 (R Z3092 u59 59) 60) u64 64)⟩,⟨⟨Z343,Z4102,Z343,Z343⟩,Z1215,(R Z2297 u61 61),Z3543⟩,⟨Z607,Z1479,Z2538,Z3801⟩,⟨(R u32 Z793 32),(R u34 Z1811 34),Z2783,Z3930⟩⟩,⟨⟨⟨Z174,Z4027,Z174,Z174⟩,(R u18 Z1077 18),Z2096,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u1 Z421 1),Z4130,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1256,Z2332,Z3596⟩,⟨Z630,(R u32 Z1512 32),(R (R Z2616 u55 55) u59 59),Z3849⟩,⟨(R u82 Z901 82),(R u39 Z1866 39),(R (R Z2881 u55 55) u64 64),(R Z3948 u78 78)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4046,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1130,(R u98 Z2151 98),Z3339⟩,⟨⟨Z488,Z4148,Z488,Z488⟩,(R u82 Z1319 82),Z2363,Z3642⟩,⟨(R Z669 u78 78),(R u34 (R u1 Z1663 1) 34),Z2692,Z3882⟩,⟨Z936,(R u98 Z1932 98),(R (R Z2934 u59 59) u61 61),Z3967⟩⟩,⟨⟨⟨Z308,(R Z4082 u43 43),Z308,Z308⟩,(R (R Z1181 u95 95) u119 119),(R u60 Z2240 60),Z3491⟩,⟨Z544,(R u123 Z1371 123),(R Z2456 u64 64),Z3756⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u98 Z1739 98),(R (R Z2750 u119 119) u125 125),Z3909⟩,⟨(R u82 Z998 82),(R (R u39 Z1983 39) u55 55),(R u60 Z2981 60),Z3985⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
