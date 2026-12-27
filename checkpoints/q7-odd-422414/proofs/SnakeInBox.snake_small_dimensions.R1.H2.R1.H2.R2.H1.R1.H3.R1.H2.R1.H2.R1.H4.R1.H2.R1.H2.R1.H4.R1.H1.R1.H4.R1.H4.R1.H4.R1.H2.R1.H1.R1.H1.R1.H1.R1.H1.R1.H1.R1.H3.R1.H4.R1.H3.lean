import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2076580 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 10469810204) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 90068884478223274941366282) (lf 7047028745) (lf 112434676543674628493180980)) (node (node (lf 918828891648401546) (lf 126456051843126) (lf 918828891648401546) (lf 918828891648401546)) (lf 106114751783081) (lf 14832836821) (lf 3547567)) (node (node (lf 83573018345606) (lf 827482) (lf 83573018345606) (lf 83573018345606)) (lf 12282290327) (lf 63229100089443) (lf 3195205)) (node (lf 105563922071696) (lf 139100906021037) (lf 130307900334251) (lf 3219847))) (node (node (node (lf 4764852231) (lf 1335363) (lf 4764852231) (lf 4764852231)) (lf 4094009387) (lf 6241755211) (lf 66528306077785)) (node (node (lf 3288473615) (lf 131953878499386) (lf 3288473615) (lf 3288473615)) (lf 1466419) (lf 66526963769431) (lf 3391773)) (node (node (lf 1946378251) (lf 15436914790) (lf 1946378251) (lf 1946378251)) (lf 16711688361) (lf 2007269) (lf 3490135)) (node (lf 1876137) (lf 1441222253865304112) (lf 139104127639757) (lf 95667175669776))) (node (node (node (lf 9740205152083120300038) (lf 16107462768) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 11142049619144025096206) (lf 7583932433) (lf 14020102025498824769596)) (node (node (lf 5570256915) (lf 138551351017536) (lf 5570256915) (lf 5570256915)) (lf 102816619585683) (lf 51133398212635) (lf 3162411)) (node (node (lf 102265051635858) (lf 131957099724906) (lf 102265051635858) (lf 102265051635858)) (lf 1414163272302936090) (lf 127558852591782) (lf 3309923)) (node (lf 127005338443943) (lf 1728707) (lf 7584161841) (lf 138548129792016))) (node (node (node (lf 10403029131) (lf 15369355310) (lf 10403029131) (lf 10403029131)) (lf 26941189365777) (lf 116562394103954) (lf 8658034785)) (node (node (lf 954862087519248530) (lf 16241942642) (lf 954862087519248530) (lf 954862087519248530)) (lf 1482931) (lf 68725987057741) (lf 3522871)) (node (lf 8117414157133615939732) (lf 68723570860085) (lf 136904835915945) (lf 3457393)) (node (lf 1384615) (lf 56630687883271) (lf 134706483716275) (lf 128653061865496)))) (node (node (node (node (lf 1597575) (lf 131951865233436) (lf 1597575) (lf 1597575)) (lf 129204361732267) (lf 14564270217) (lf 136905641320629)) (node (node (lf 1140973575) (lf 136351656640566) (lf 1140973575) (lf 1140973575)) (lf 132504104607919) (lf 48934106587207) (lf 3457291)) (node (node (lf 1253401) (lf 16107044954) (lf 1253401) (lf 1253401)) (lf 12282405017) (lf 133606435250403) (lf 3342661)) (node (lf 417827) (lf 106115557073053) (lf 129758144315562) (lf 3441021))) (node (node (node (lf 9597689991) (lf 737315) (lf 9597689991) (lf 9597689991)) (lf 12684992683) (lf 630797) (lf 1693419988130267224)) (node (node (lf 792713258540826760) (lf 12885450816) (lf 792713258540826760) (lf 792713258540826760)) (lf 32439284424723) (lf 66526963769429) (lf 3440927)) (node (node (lf 50031738724379) (lf 16108003440) (lf 50031738724379) (lf 50031738724379)) (lf 1116998272919437480) (lf 56631493189671) (lf 3490139)) (node (lf 1026919682631073954) (lf 12953559217) (lf 139104396091565) (lf 9664225296))) (node (node (node (lf 756688309946753158) (lf 16644333688) (lf 756688309946753158) (lf 756688309946753158)) (lf 1360112928808026126) (lf 1513271052548505616) (lf 139104127525053)) (node (node (lf 14161191059) (lf 1597530) (lf 14161191059) (lf 14161191059)) (lf 6863008549520194945170) (lf 1558296054712647706) (lf 3440943)) (node (node (lf 51131384569883) (lf 133057014022256) (lf 51131384569883) (lf 51131384569883)) (lf 102816351084699) (lf 62129454243881) (lf 3457383)) (node (lf 127005875364007) (lf 1646787) (lf 132506990739632) (lf 95667712540696))) (node (node (node (lf 11476787339) (lf 133052584837166) (lf 11476787339) (lf 11476787339)) (lf 35737416622097) (lf 6241820755) (lf 8657838145)) (node (node (lf 3691192343) (lf 16913031292) (lf 3691192343) (lf 3691192343)) (lf 1482901) (lf 105180088500219139439820828) (lf 3506491)) (node (lf 1812127759) (lf 68723839311925) (lf 9150666052579048063144) (lf 3424627)) (node (lf 15637815465) (lf 13490512007) (lf 134156727763122) (lf 138548666662936)))) (node (node (node (node (lf 1335443) (lf 11677319203) (lf 1335443) (lf 1335443)) (lf 102816082649227) (lf 58829979623499) (lf 139104933028053)) (node (node (lf 9961448974183116652550) (lf 13087752250) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 106114751733905) (lf 1540279456911474758) (lf 3277077)) (node (node (lf 88520954929289) (lf 827488) (lf 88520954929289) (lf 88520954929289)) (lf 16711688375) (lf 1876069) (lf 3162443)) (node (lf 1466531) (lf 139100905906333) (lf 62129722712109) (lf 3441023))) (node (node (node (lf 11208351879) (lf 1876003) (lf 11208351879) (lf 11208351879)) (lf 15906250925) (lf 14832738445) (lf 16712114409)) (node (node (lf 1204243) (lf 12885688384) (lf 1204243) (lf 1204243)) (lf 92487031301390908245950482) (lf 66526963769369) (lf 3178789)) (node (node (lf 6107127819) (lf 16644874360) (lf 6107127819) (lf 6107127819)) (lf 1116998272785121432) (lf 1612345298024710182) (lf 3318163)) (node (lf 56628540153895) (lf 106115489988768) (lf 8855504637150434525356) (lf 9664462864))) (node (node (node (lf 1006739467) (lf 102266258800686) (lf 1006739467) (lf 1006739467)) (lf 792729753094504590) (lf 63228026200147) (lf 139104060407996)) (node (node (lf 12013756563) (lf 1597541) (lf 12013756563) (lf 12013756563)) (lf 8929061901273685835922) (lf 53332555817045) (lf 3162419)) (node (node (lf 121506840682651) (lf 138554706460786) (lf 121506840682651) (lf 121506840682651)) (lf 103366643761306) (lf 66528037642313) (lf 3391851)) (node (lf 8486285992611741450374) (lf 1745097) (lf 1990771) (lf 10201096216))) (node (node (node (lf 7453250302387237781643) (lf 105565330604086) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 62126769446957) (lf 7852466261) (lf 3227907)) (node (node (lf 3691175955) (lf 1876054) (lf 3691175955) (lf 3691175955)) (lf 30239992635415) (lf 138553297895628) (lf 3375425)) (node (lf 19193315342) (lf 95509714816837451367415836) (lf 1925227) (lf 3342709)) (node (lf 1400875) (lf 598087) (lf 2007157) (lf 100066027552796)))) (node (node (node (node (lf 1006706695) (lf 12482723875) (lf 1006706695) (lf 1006706695)) (lf 6862972516324592599178) (lf 15772246155) (lf 9150688575524852891828)) (node (node (lf 11745239183) (lf 12483076154) (lf 11745239183) (lf 11745239183)) (lf 7084346957107568115856) (lf 1777753) (lf 3490073)) (node (node (lf 14563942553) (lf 16107044960) (lf 14563942553) (lf 14563942553)) (lf 12953493657) (lf 958565) (lf 3293523)) (node (lf 1417379) (lf 9298023808193998979228) (lf 110016824881924623227781164) (lf 83572547584016))) (node (node (node (lf 13356032135) (lf 15436374118) (lf 13356032135) (lf 13356032135)) (lf 26941189349415) (lf 1630351) (lf 68727329366109)) (node (node (lf 1812127763) (lf 128655746220096) (lf 1812127763) (lf 1812127763)) (lf 133602945179827) (lf 136354006204568) (lf 3326245)) (node (node (lf 85232590957988797898440714) (lf 131956831289446) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 33539064422427) (lf 127558852821190) (lf 3490145)) (node (lf 88858040197222780681601030) (lf 680003) (lf 70926084186217) (lf 128652524994576))) (node (node (node (lf 2885902347) (lf 11677646894) (lf 2885902347) (lf 2885902347)) (lf 96768768655502) (lf 63228026183699) (lf 8658067569)) (node (node (lf 10182981059645553156114) (lf 15705071722) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 7852171315) (lf 68725718605901) (lf 3408183)) (node (lf 121508719763613) (lf 35738222026797) (lf 136905372803303) (lf 3309933)) (node (lf 7046766631) (lf 1876181) (lf 1666395641519816754) (lf 10201333784))) (node (node (node (lf 86321394720907) (lf 12214550582) (lf 86321394720907) (lf 86321394720907)) (lf 91882494582086001678942224) (lf 14564368595) (lf 3350935)) (node (node (lf 5838921751) (lf 16241279062) (lf 5838921751) (lf 5838921751)) (lf 170427993604118) (lf 6510321753) (lf 3506497)) (node (lf 106113677893777) (lf 139101174472891) (lf 1630362445917470762) (lf 3424633)) (node (lf 58827831894059) (lf 729161) (lf 68727329415221) (lf 13087506460))))) (node (node (node (node (node (lf 1138823) (lf 15369207836) (lf 1138823) (lf 1138823)) (lf 90068884532266470469812234) (lf 14564270279) (lf 112434676557187076642734132)) (node (node (lf 918828892453707914) (lf 128655075131446) (lf 918828892453707914) (lf 918828892453707914)) (lf 97318524493969) (lf 16443449557) (lf 3383707)) (node (node (lf 100065759912082) (lf 1876058) (lf 100065759912082) (lf 100065759912082)) (lf 100617327796375) (lf 106993846205060452603936802) (lf 3227973)) (node (lf 105563922038928) (lf 139100906021021) (lf 129207851638955) (lf 3375485))) (node (node (node (lf 2617434119) (lf 1597603) (lf 2617434119) (lf 2617434119)) (lf 4094042157) (lf 7315497035) (lf 13872528070710125199448)) (node (node (lf 79724190736521) (lf 133053390143546) (lf 79724190736521) (lf 79724190736521)) (lf 32439284441139) (lf 53332287348761) (lf 3490077)) (node (node (lf 3959660571) (lf 15704342629) (lf 3959660571) (lf 3959660571)) (lf 16711688345) (lf 1892455) (lf 3539287)) (node (lf 1482925) (lf 175930450911292) (lf 139104127639725) (lf 100065222246416))) (node (node (node (lf 84122371432583) (lf 16241279011) (lf 84122371432583) (lf 84122371432583)) (lf 1360113478899417126) (lf 7584096329) (lf 14020102025498287898684)) (node (node (lf 5570453523) (lf 704579) (lf 5570453523) (lf 5570453523)) (lf 133603213631667) (lf 50033349713947) (lf 3326251)) (node (node (lf 102265051635850) (lf 133056611369066) (lf 102265051635850) (lf 102265051635850)) (lf 1414162721943142426) (lf 127008761233574) (lf 3342691)) (node (lf 127005875314855) (lf 1859779) (lf 13577380161132188991536) (lf 85772107743256))) (node (node (node (lf 11476770955) (lf 126455514972206) (lf 11476770955) (lf 11476770955)) (lf 35737416622121) (lf 133055068520594) (lf 8658034753)) (node (node (lf 1237015) (lf 16643981379) (lf 1237015) (lf 1237015)) (lf 12685058227) (lf 53332555702301) (lf 3359035)) (node (lf 8117414157133615939724) (lf 68723570860077) (lf 136905372803273) (lf 3482023)) (node (lf 15637749927) (lf 12027664485213765386246) (lf 134706483585203) (lf 131951596797976)))) (node (node (node (node (lf 1204363) (lf 133051376877596) (lf 1204363) (lf 1204363)) (lf 102815948431499) (lf 15638012041) (lf 139104664576213)) (node (node (lf 3154255887) (lf 138550679928886) (lf 3154255887) (lf 3154255887)) (lf 106114751766673) (lf 48934106587159) (lf 3211535)) (node (node (lf 1261056275853262868) (lf 16241279066) (lf 1261056275853262868) (lf 1261056275853262868)) (lf 16711606453) (lf 8634112179769926238370) (lf 3162439)) (node (lf 811043) (lf 139101174472877) (lf 129207784521898) (lf 3359103))) (node (node (node (lf 11208302727) (lf 1335386) (lf 11208302727) (lf 11208302727)) (lf 11611234445) (lf 14832738507) (lf 1693423836756508760)) (node (node (lf 792721505079378060) (lf 13087801408) (lf 792721505079378060) (lf 792721505079378060)) (lf 63225878470707) (lf 53332287332377) (lf 3473695)) (node (node (lf 3959644179) (lf 16241279077) (lf 3959644179) (lf 3959644179)) (lf 1116998272919437464) (lf 1612345848116297798) (lf 3539291)) (node (lf 1368103) (lf 12953559201) (lf 132507057627309) (lf 13087408144))) (node (node (node (lf 900812294115631238) (lf 16912449571) (lf 900812294115631238) (lf 900812294115631238)) (lf 97318524510375) (lf 1728595) (lf 139104597410012)) (node (node (lf 10403111059) (lf 786499) (lf 10403111059) (lf 10403111059)) (lf 8929061901273753084066) (lf 1558296054712582170) (lf 3457327)) (node (node (lf 10478164998020038606868) (lf 136355548954736) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 846779546229620890) (lf 66527500755017) (lf 3309929)) (node (lf 127005338427527) (lf 1679555) (lf 16175169712) (lf 100065759117336))) (node (node (node (lf 11476885643) (lf 136351119769646) (lf 11476885643) (lf 11476885643)) (lf 62126769446959) (lf 7852433491) (lf 3162371)) (node (node (lf 5838675991) (lf 737366) (lf 5838675991) (lf 5838675991)) (lf 2007221) (lf 105181121517887267174711324) (lf 3522875)) (node (lf 157231907782670) (lf 68723839311917) (lf 8855486620552901755048) (lf 3506547)) (node (lf 1384585) (lf 15503777927) (lf 1099011914909499570) (lf 10469269532)))) (node (node (node (node (lf 1597587) (lf 11678277678) (lf 1597587) (lf 1597587)) (lf 129205167055019) (lf 58829979607051) (lf 139104933028021)) (node (node (lf 9731956875) (lf 12482953274) (lf 9731956875) (lf 9731956875)) (lf 132504104607913) (lf 1540279456911474710) (lf 3293461)) (node (node (lf 10805780631) (lf 1876064) (lf 10805780631) (lf 10805780631)) (lf 12282306713) (lf 827491) (lf 3342667)) (node (lf 1859747) (lf 7084401006900703232156) (lf 68726792478797) (lf 3473791))) (node (node (node (lf 13355835527) (lf 1335397) (lf 13355835527) (lf 13355835527)) (lf 15906349229) (lf 15906480269) (lf 16712114393)) (node (node (lf 1543675923) (lf 12885729344) (lf 1543675923) (lf 1543675923)) (lf 92487031319405306755432466) (lf 136903762026649) (lf 3227941)) (node (node (lf 6107389979) (lf 16912449637) (lf 6107389979) (lf 6107389979)) (lf 1531963) (lf 128108608643239) (lf 3375457)) (node (lf 30239724199943) (lf 1597507) (lf 9298226494919463764140) (lf 9664503824))) (node (node (node (lf 1812062219) (lf 105564793733166) (lf 1812062219) (lf 1812062219)) (lf 96768768688294) (lf 63228026216531) (lf 1139544861982818492)) (node (node (lf 14161240211) (lf 1876163) (lf 14161240211) (lf 14161240211)) (lf 1482805) (lf 53332555817037) (lf 3277107)) (node (node (lf 103914386186381) (lf 138555109113976) (lf 103914386186381) (lf 103914386186381)) (lf 102816283967642) (lf 66528037642281) (lf 3457387)) (node (lf 8486322021408760414342) (lf 1876169) (lf 64329148555315) (lf 13087473688))) (node (node (node (lf 1155085) (lf 12214362166) (lf 1155085) (lf 1155085)) (lf 35737416572945) (lf 7852499029) (lf 3260675)) (node (node (lf 5838659603) (lf 15435874390) (lf 5838659603) (lf 5838659603)) (lf 1396146124410372118) (lf 121510263619740) (lf 3408193)) (node (lf 157231907782670) (lf 106115557187765) (lf 59930565173323) (lf 3252619)) (node (lf 32438747504683) (lf 5973286983) (lf 68727597867123) (lf 102265050841116)))) (node (node (node (node (lf 4764803079) (lf 12483584058) (lf 4764803079) (lf 4764803079)) (lf 8633859947400709554314) (lf 1053954476615417994) (lf 9298262528114529304756)) (node (node (lf 11745222795) (lf 15369453626) (lf 11745222795) (lf 11745222795)) (lf 8855301943827497320616) (lf 53332287348821) (lf 3522841)) (node (node (lf 7969714099905612644488) (lf 16241279072) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 16711688373) (lf 1876195) (lf 3342675)) (node (lf 1482915) (lf 1581121) (lf 139104396091627) (lf 85771570872336))) (node (node (node (lf 7305658333200028598407) (lf 15704342563) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 26941189349391) (lf 13557612686) (lf 68727329235005)) (node (node (lf 3422740499) (lf 131954281152576) (lf 3422740499) (lf 3422740499)) (lf 102816485367955) (lf 136354006106264) (lf 3162407)) (node (node (lf 102814874558611) (lf 133056342933606) (lf 102814874558611) (lf 102814874558611)) (lf 32439015923739) (lf 127558852821158) (lf 3514795)) (node (lf 88859811084653856798556166) (lf 811075) (lf 7584194665) (lf 131951059927056))) (node (node (node (lf 5033385995) (lf 11677679662) (lf 5033385995) (lf 5033385995)) (lf 96218677297294) (lf 102157552558725185994768402) (lf 8658067553)) (node (node (lf 86321931657363) (lf 16107044931) (lf 86321931657363) (lf 86321931657363)) (lf 4094074901) (lf 68725718605853) (lf 3424567)) (node (lf 121508719730829) (lf 35738222026781) (lf 132506789404873) (lf 3342701)) (node (lf 3288670217) (lf 1026937276964864194) (lf 1666395641519685682) (lf 10201374744))) (node (node (node (lf 95117487743115) (lf 12214599734) (lf 95117487743115) (lf 95117487743115)) (lf 106114751783085) (lf 14832804051) (lf 3449251)) (node (node (lf 47832446984199) (lf 16643981398) (lf 47832446984199) (lf 47832446984199)) (lf 1396146124410372118) (lf 70925010313305) (lf 3522881)) (node (lf 106113677861009) (lf 103916399665309) (lf 1630362445917274154) (lf 3449251)) (node (lf 58827026554891) (lf 860233) (lf 68727597867093) (lf 10469687324))))) (node (node (node (node (node (lf 1204359) (lf 126454307012636) (lf 1204359) (lf 1204359)) (lf 102816082665643) (lf 15638012103) (lf 139104933028083)) (node (node (lf 1171471) (lf 131953610063926) (lf 1171471) (lf 1171471)) (lf 132503030849705) (lf 16443482325) (lf 3211529)) (node (node (lf 100065759912070) (lf 15435874394) (lf 100065759912070) (lf 100065759912070)) (lf 100617260679318) (lf 106994141352965631956762658) (lf 3260741)) (node (lf 319523) (lf 106115557138589) (lf 129758144512202) (lf 3391869))) (node (node (node (lf 4764917767) (lf 704547) (lf 4764917767) (lf 4764917767)) (lf 7315365933) (lf 761933) (lf 1693423836756607080)) (node (node (lf 97316511015053) (lf 136351925076026) (lf 97316511015053) (lf 97316511015053)) (lf 63225610018867) (lf 66526426882121) (lf 3359007)) (node (node (lf 6107144219) (lf 15705350250) (lf 6107144219) (lf 6107144219)) (lf 16711491737) (lf 57731273482279) (lf 3359067)) (node (lf 1876141) (lf 1441222253865304112) (lf 130307900154029) (lf 102264245534736))) (node (node (node (lf 92919001391241) (lf 16241680498) (lf 92919001391241) (lf 92919001391241)) (lf 1360113478899417102) (lf 6510157841) (lf 139104664527069)) (node (node (lf 10403094675) (lf 1597526) (lf 10403094675) (lf 10403094675)) (lf 133602945163411) (lf 1558296054712647754) (lf 3359023)) (node (node (lf 102264984453258) (lf 136355146301546) (lf 102264984453258) (lf 102264984453258)) (lf 103916399648939) (lf 1908841) (lf 3408231)) (node (lf 127004935774343) (lf 630857) (lf 132507057856689) (lf 10200834072))) (node (node (node (lf 13624254603) (lf 128654538260526) (lf 13624254603) (lf 13624254603)) (lf 26941189333009) (lf 1744981) (lf 8657969249)) (node (node (lf 1677910035) (lf 16644595832) (lf 1677910035) (lf 1677910035)) (lf 16443154611) (lf 68725987057693) (lf 3391803)) (node (lf 8117414155484147122316) (lf 68723570860061) (lf 136905372803241) (lf 3359091)) (node (lf 1450153) (lf 12027736542807803314182) (lf 134156727894226) (lf 133051108442136)))) (node (node (node (node (lf 1335435) (lf 136349911810076) (lf 1335435) (lf 1335435)) (lf 129205167038635) (lf 1044953874296258696) (lf 139104664576181)) (node (node (lf 3154239499) (lf 105565599039546) (lf 3154239499) (lf 3154239499)) (lf 132504104607917) (lf 48934106488855) (lf 3244303)) (node (node (lf 1261056275853262856) (lf 16643981402) (lf 1261056275853262856) (lf 1261056275853262856)) (lf 12953510057) (lf 8929260084949279064226) (lf 3211591)) (node (lf 1368227) (lf 139101174472861) (lf 1941613) (lf 3383707))) (node (node (node (lf 13355786375) (lf 786467) (lf 13355786375) (lf 13355786375)) (lf 15906218155) (lf 15906480331) (lf 13872528070710125199448)) (node (node (lf 792721505079378056) (lf 12885606464) (lf 792721505079378056) (lf 792721505079378056)) (lf 63225610002451) (lf 66526963769417) (lf 3490079)) (node (node (lf 6107127827) (lf 16242221170) (lf 6107127827) (lf 6107127827)) (lf 1116992775226982552) (lf 1612345848116297766) (lf 3244381)) (node (lf 30239724216359) (lf 106115557105825) (lf 139104127393965) (lf 9664380944))) (node (node (node (lf 900812294652502150) (lf 16912769148) (lf 900812294652502150) (lf 900812294652502150)) (lf 97318524510351) (lf 50033618231379) (lf 139104597409980)) (node (node (lf 12013723795) (lf 1597536) (lf 12013723795) (lf 12013723795)) (lf 8929043885775664726162) (lf 1558295504352788506) (lf 3522863)) (node (node (lf 10478164998020038606860) (lf 138554572243056) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 103366643826858) (lf 66527500754985) (lf 3342697)) (node (lf 127005875298439) (lf 1745091) (lf 16175136944) (lf 102264782405656))) (node (node (node (lf 13624369291) (lf 138550143057966) (lf 13624369291) (lf 13624369291)) (lf 62125695688721) (lf 5704933397) (lf 3187075)) (node (node (lf 47830433718279) (lf 786518) (lf 47830433718279) (lf 47830433718279)) (lf 16443220149) (lf 139103053717661) (lf 3277117)) (node (lf 19193348118) (lf 68723839311901) (lf 9150634525732254580904) (lf 3539315)) (node (lf 1908905) (lf 1035937878814244998) (lf 1099011914909499570) (lf 10940022812)))) (node (node (node (node (lf 873787397950750854) (lf 12214255651) (lf 873787397950750854) (lf 873787397950750854)) (lf 129204361715851) (lf 12175328511995280900106) (lf 139104664330421)) (node (node (lf 96216999387271) (lf 12482986042) (lf 96216999387271) (lf 96216999387271)) (lf 132503030800529) (lf 1540279456911376406) (lf 3375385)) (node (node (lf 10805780629) (lf 15435874400) (lf 10805780629) (lf 10805780629)) (lf 16711606441) (lf 860261) (lf 3211601)) (node (lf 10773348927599370633250) (lf 9298023808194401697964) (lf 68727060930637) (lf 3506559))) (node (node (node (lf 11208417415) (lf 1876131) (lf 11208417415) (lf 11208417415)) (lf 15906218125) (lf 1663175) (lf 136905574121688)) (node (node (lf 1812111379) (lf 15369502784) (lf 1812111379) (lf 1812111379)) (lf 102816619602099) (lf 136903761928345) (lf 3260709)) (node (node (lf 50031738707987) (lf 16913309820) (lf 50031738707987) (lf 50031738707987)) (lf 33539064487979) (lf 128108608413863) (lf 3408225)) (node (lf 56628540203047) (lf 581699) (lf 9298240007367613317292) (lf 15369109520))) (node (node (node (lf 2885804043) (lf 11677491246) (lf 2885804043) (lf 2885804043)) (lf 792729753094504590) (lf 50033618214931) (lf 3129472)) (node (node (lf 14161436819) (lf 15436636262) (lf 14161436819) (lf 14161436819)) (lf 4094074931) (lf 68725987057755) (lf 3309875)) (node (lf 121506572230797) (lf 1548349) (lf 108807456308923179341512744) (lf 3506539)) (node (lf 1384489) (lf 1745101) (lf 64329148424243) (lf 10201251864))) (node (node (node (lf 15944059559947) (lf 13087719478) (lf 15944059559947) (lf 15944059559947)) (lf 62126769446953) (lf 6241820693) (lf 3293443)) (node (node (lf 3691175943) (lf 15704342614) (lf 3691175943) (lf 3691175943)) (lf 170427993702438) (lf 138553297895580) (lf 3440961)) (node (lf 88521223381137) (lf 106115557187757) (lf 59930564976683) (lf 3375481)) (node (lf 58827026571307) (lf 7047028807) (lf 66528306159701) (lf 105563585773596)))) (node (node (node (node (lf 1543626759) (lf 12885426211) (lf 1543626759) (lf 1543626759)) (lf 8633913990596238000266) (lf 1679437) (lf 9298276040562678857908)) (node (node (lf 11745222791) (lf 126456320278586) (lf 11745222791) (lf 11745222791)) (lf 8855234388183685070992) (lf 66526426882133) (lf 3244315)) (node (node (lf 1269787) (lf 16643981408) (lf 1269787) (lf 1269787)) (lf 16711590041) (lf 1908965) (lf 3359063)) (node (lf 1417385) (lf 70922862567473) (lf 132507057873101) (lf 9663963152))) (node (node (node (lf 22541666230281) (lf 15704809578) (lf 22541666230281) (lf 22541666230281)) (lf 26941189316623) (lf 7584096333) (lf 14020102025498824900700)) (node (node (lf 5570224147) (lf 133053792796736) (lf 5570224147) (lf 5570224147)) (lf 133603213615283) (lf 51133398278219) (lf 3309863)) (node (node (lf 102814874558603) (lf 136354877866086) (lf 102814874558603) (lf 102814874558603)) (lf 1414163272303001642) (lf 1044962122311188646) (lf 3539297)) (node (lf 100617059377319) (lf 1630403) (lf 62129722695729) (lf 133050571571216))) (node (node (node (lf 5033517067) (lf 11677728814) (lf 5033517067) (lf 5033517067)) (lf 1450033) (lf 102158438020455122562727954) (lf 8658067521)) (node (node (lf 99516339658901) (lf 16107724912) (lf 99516339658901) (lf 99516339658901)) (lf 7852236853) (lf 68725987057749) (lf 3473719)) (node (lf 6936696433977169445004) (lf 68723839311931) (lf 132506789404841) (lf 3285391)) (node (lf 7046832169) (lf 1630279) (lf 1666395090623021106) (lf 15369175064))) (node (node (node (lf 95118293082253) (lf 12214640694) (lf 95118293082253) (lf 95118293082253)) (lf 97318524526737) (lf 16443416787) (lf 3482023)) (node (node (lf 100615582834835) (lf 16912449622) (lf 100615582834835) (lf 100615582834835)) (lf 12282388647) (lf 1585337444088905816) (lf 3547567)) (node (lf 88521156264080) (lf 139100906021045) (lf 1630361895557480490) (lf 3539321)) (node (lf 58827831861259) (lf 598025) (lf 68727597867061) (lf 10469720092))))) (node (node (node (node (node (lf 1335431) (lf 128653330300956) (lf 1335431) (lf 1335431)) (lf 96218878664843) (lf 15638143177) (lf 136905641320661)) (node (node (lf 1140973579) (lf 133053121708086) (lf 1140973579) (lf 1140973579)) (lf 106114751783057) (lf 16443416725) (lf 3260681)) (node (node (lf 100065692762246) (lf 15704342618) (lf 100065692762246) (lf 100065692762246)) (lf 12953510069) (lf 106994141370980030466244642) (lf 3293509)) (node (lf 352291) (lf 139101174472885) (lf 129758144512170) (lf 3416479))) (node (node (node (lf 4765048839) (lf 1335382) (lf 4765048839) (lf 4765048839)) (lf 11879686315) (lf 893005) (lf 1693423836756607064)) (node (node (lf 720655664502898824) (lf 138550948364346) (lf 720655664502898824) (lf 720655664502898824)) (lf 63225878454323) (lf 66526426882073) (lf 3408159)) (node (node (lf 32437539397651) (lf 16107044965) (lf 32437539397651) (lf 32437539397651)) (lf 864791196094234776) (lf 57731273252903) (lf 3391835)) (node (lf 1876149) (lf 175930450911280) (lf 139104396091597) (lf 105562780467216))) (node (node (node (lf 110511187435657) (lf 16643981347) (lf 110511187435657) (lf 110511187435657)) (lf 1360113478899384334) (lf 7584096273) (lf 139104664527037)) (node (node (lf 12013707411) (lf 737347) (lf 12013707411) (lf 12013707411)) (lf 133603213598867) (lf 12765561280206010400794) (lf 3408175)) (node (node (lf 1286173) (lf 138554169589866) (lf 1286173) (lf 1286173)) (lf 103916399648923) (lf 66528037642343) (lf 3424615)) (node (lf 100617059360903) (lf 11953940565911115726914) (lf 16175169768) (lf 10939990040))) (node (node (node (lf 10403045515) (lf 131953073193006) (lf 10403045515) (lf 10403045515)) (lf 62125695688745) (lf 5973385299) (lf 8657969217)) (node (node (lf 1677910023) (lf 16912449603) (lf 1677910023) (lf 1677910023)) (lf 1548469) (lf 68725718491165) (lf 3473723)) (node (lf 8117414157133615890572) (lf 35738221977629) (lf 132506789159081) (lf 3391859)) (node (lf 11879653513) (lf 15503794375) (lf 134156727894194) (lf 136349643374616)))) (node (node (node (node (lf 1597579) (lf 138548935098396) (lf 1597579) (lf 1597579)) (lf 129204227498123) (lf 1663051) (lf 134706483601589)) (node (node (lf 3154239495) (lf 12482797626) (lf 3154239495) (lf 3154239495)) (lf 132503030833297) (lf 47834326425623) (lf 3178773)) (node (node (lf 1261056275853246472) (lf 16912449626) (lf 1261056275853246472) (lf 1261056275853246472)) (lf 12953510041) (lf 8929278099347788546210) (lf 3342663)) (node (lf 1400995) (lf 139100905971869) (lf 68727060930667) (lf 3408255))) (node (node (node (lf 10134610055) (lf 1335392) (lf 10134610055) (lf 10134610055)) (lf 12685025453) (lf 15906611405) (lf 136905641238745)) (node (node (lf 792721505079361672) (lf 12885639232) (lf 792721505079361672) (lf 792721505079361672)) (lf 92484965266054652776169490) (lf 53332287234073) (lf 3522847)) (node (node (lf 3959644171) (lf 16643981413) (lf 3959644171) (lf 3959644171)) (lf 1116998272919339160) (lf 1612345848116068390) (lf 3342685)) (node (lf 56628003282983) (lf 12953460897) (lf 9298240007368016167116) (lf 9664413712))) (node (node (node (lf 1138699) (lf 100067235512366) (lf 1138699) (lf 1138699)) (lf 96218744414351) (lf 63227757764691) (lf 139104597278908)) (node (node (lf 14161207443) (lf 1876035) (lf 14161207443) (lf 14161207443)) (lf 8929061900174174208146) (lf 1810525) (lf 3244337)) (node (node (lf 103914654638235) (lf 136355683172466) (lf 103914654638235) (lf 103914654638235)) (lf 103366643826842) (lf 57731273269289) (lf 3359083)) (node (lf 6715398561535624495238) (lf 1679561) (lf 132506990739632) (lf 105563317338136))) (node (node (node (lf 13624500363) (lf 102266795671606) (lf 13624500363) (lf 13624500363)) (lf 35737416605713) (lf 6241853525) (lf 3195139)) (node (node (lf 47832447000599) (lf 827478) (lf 47832447000599) (lf 47832447000599)) (lf 1499191) (lf 139103053652125) (lf 3350935)) (node (lf 19193348110) (lf 68723570745373) (lf 9150666052578913616040) (lf 3309941)) (node (lf 15637749897) (lf 1646665) (lf 133605831098546) (lf 95667980976156)))) (node (node (node (node (lf 1105927) (lf 12215148598) (lf 1105927) (lf 1105927)) (lf 129205167022219) (lf 15772262603) (lf 9298276040563618513076)) (node (node (lf 9731956871) (lf 12483035194) (lf 9731956871) (lf 9731956871)) (lf 132504104607889) (lf 1540278906820018198) (lf 3424537)) (node (node (lf 10805780617) (lf 15704342624) (lf 10805780617) (lf 10805780617)) (lf 16711606425) (lf 893029) (lf 3244369)) (node (lf 1384611) (lf 9298010295745849426076) (lf 110016382146554406048989228) (lf 3539327))) (node (node (node (lf 13355901063) (lf 15435874339) (lf 13355901063) (lf 13355901063)) (lf 1433647) (lf 1663119) (lf 2072701)) (node (node (lf 5570207763) (lf 126456722931776) (lf 5570207763) (lf 5570207763)) (lf 100617462112403) (lf 119311240331416) (lf 3309861)) (node (node (lf 50031738707979) (lf 128658296356966) (lf 50031738707979) (lf 50031738707979)) (lf 33539064487963) (lf 127008828350631) (lf 3440993)) (node (lf 56628540137479) (lf 614467) (lf 1974385) (lf 126453501706256))) (node (node (node (lf 5033287691) (lf 13087653934) (lf 5033287691) (lf 5033287691)) (lf 96768768688270) (lf 63227757748243) (lf 8658067577)) (node (node (lf 7748434236364146507923) (lf 15704342595) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3557187605) (lf 53332555816989) (lf 3359031)) (node (lf 121508719730843) (lf 35738222026805) (lf 108807751488355205353373736) (lf 3539307)) (node (lf 3288670247) (lf 1876173) (lf 1666395641519816786) (lf 10201284632))) (node (node (node (lf 24740957921293) (lf 12214517814) (lf 24740957921293) (lf 24740957921293)) (lf 62126769446929) (lf 7852433429) (lf 3326211)) (node (node (lf 5838659591) (lf 16107044950) (lf 5838659591) (lf 5838659591)) (lf 170427993702422) (lf 138553297830044) (lf 3473729)) (node (lf 106113677893785) (lf 106115557187741) (lf 1630362445917470794) (lf 3408249)) (node (lf 32438747488267) (lf 4899528713) (lf 66528306159669) (lf 10469531676)))) (node (node (node (node (lf 2617368583) (lf 12886237248) (lf 2617368583) (lf 2617368583)) (lf 1417261) (lf 630859) (lf 2039929)) (node (node (lf 1187857) (lf 128655343566906) (lf 1187857) (lf 1187857)) (lf 8855301943827363070096) (lf 53332287348809) (lf 3326235)) (node (node (lf 1946378259) (lf 16912449632) (lf 1946378259) (lf 1946378259)) (lf 12953395353) (lf 1941733) (lf 3424599)) (node (lf 1482921) (lf 175926223011888) (lf 132507057873069) (lf 10939924496))) (node (node (node (lf 40133852274697) (lf 16107044899) (lf 40133852274697) (lf 40133852274697)) (lf 25841409253391) (lf 6510190609) (lf 14020102025498824900668)) (node (node (lf 3422773267) (lf 136352327729216) (lf 3422773267) (lf 3422773267)) (lf 133602810945683) (lf 51133398278171) (lf 3326247)) (node (node (lf 85772310036618) (lf 138553901154406) (lf 85772310036618) (lf 85772310036618)) (lf 1414163272303001626) (lf 1044962122311188646) (lf 3162467)) (node (lf 96218610196615) (lf 1663171) (lf 7584194609) (lf 136349106503696))) (node (node (node (lf 80396297311661228071944203) (lf 11677769774) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 35737416622125) (lf 133604958691475) (lf 8658034801)) (node (node (lf 117108525703317) (lf 16241279043) (lf 117108525703317) (lf 117108525703317)) (lf 7852171285) (lf 53332555767837) (lf 3506487)) (node (lf 8117288054694580748428) (lf 33539064504349) (lf 136904835915977) (lf 3375473)) (node (lf 11879653543) (lf 56630687899719) (lf 134706483716307) (lf 126454038577176))) (node (node (node (lf 112710479126669) (lf 15369420854) (lf 112710479126669) (lf 112710479126669)) (lf 132503030849709) (lf 14295916693) (lf 3514795)) (node (node (lf 100615582834823) (lf 786522) (lf 100615582834823) (lf 100615582834823)) (lf 12282388631) (lf 1859683) (lf 3178821)) (node (lf 105563922071704) (lf 103916399599773) (lf 130307900334283) (lf 3187075)) (node (lf 90067113590792198824411146) (lf 7047159881) (lf 112434528969722038816768052) (lf 10469769244))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x25563d8826d10b9 0x255e136827710a5 0x255c3d0826b0f4d 0x25663c686a492af) (w 0x25760b6895b8de2 0x1d1c4afc77b0d91 0x24542a3891c92c3 0x25963c686f092c7)) (q (w 0x252c48c84b10fc5 0x25a6099816c92cf 0x1bea4b5c90d114a 0x25b61d386fb8d02) (w 0x1ab41d3867f0df1 0x25c608e834e92df 0x1bd44b9c77b0ef1 0x25de1d3862512eb))) (q (q (w 0x1df24bcc133112d 0x25ee35786270d02 0x1cda4bec78d0d89 0x26063bc897f8ef6) (w 0x1cca4c1c5470c45 0x1e2c32a498592b2 0x1e343ba49878d06 0x262e3c6878a9313)) (q (w 0x1b8a4c6c6550e66 0x1cc435b46e38f1a 0x263e1e381950e0e 0x14c44c8c67d0e91) (w 0x262e4c587749327 0x265e4c189958caa 0x1b124ccc7750c49 0x262436b499b92ca)))) (q (q (q (w 0xefc1e185849313 0x267e0f1856e933b 0x1aba4d0c9810c4d 0x84c12d49a38d02) (w 0x269e0da8242934b 0x26a608e81f106a1 0x1a94362816f048a 0x111c3df46a58d06)) (q (w 0x26b6161834c9357 0x20224d7c26b074d 0x19524d8c90909ae 0x1ab433f89b38f2a) (w 0x1b2c3b186aa936b 0x26e607c8968936f 0x5ba4ddc4470f4d 0x7e412249bd8266))) (q (q (w 0x6441638014937f 0x1b463bf86d09383 0xac60ca82b10d62 0x14d620285350ad9) (w 0x18fa4e1c2eb0c39 0x271632b85fd06c2 0x99e13385530b85 0x25c24e3c9b702dd)) (q (w 0xe8c0b7897186aa 0x1a0c33e86f10d56 0x5c2362c6c50d96 0xb8416449c981d2) (w 0x8a4116864c9397 0x273e37186f0939b 0x22c24e8c3a3067a 0x166c2e349d382ee))))) (q (q (q (q (w 0x1cb43b9870293ab 0x14ea274c4e9078e 0x18142f449d78392 0x276e2cd858493b3) (w 0x27761d2895b02e1 0x277e4608377114d 0x22324f0c3190351 0x277e4ef838d0706)) (q (w 0x18141ed85630c69 0x22fc45e84ef09da 0x230445588b51176 0x27961c1834e93c7) (w 0x279e46288270029 0x1be439cc73b0e71 0x27ae33d86da93d3 0x27b63c287870de5))) (q (q (w 0x1ccc4f7c78d0e49 0x27ce33f86e893e3 0x1a9c4fac7870dc9 0x27ce4f9872893ef) (w 0x27e64468669112d 0x5dc4e9865b1181 0x27ee32e891e93a7 0x22ba4e9c9d30cd2)) (q (w 0x524fec8ff0cd2 0x4f4415c8c91056 0x1e0a4ffc8950276 0x23a400a4a0193de) (w 0x207c00a48e9909a 0x233400a481f9156 0x206c00a482f905e 0x1e4432a481b9122)))) (q (q (q (w 0x194411883b09123 0xc7c4f04a038716 0x28160e4825293c3 0x91c503c67d0d95) (w 0x2c0a04a098dee 0x20d400a41418286 0x1e3436b414387b6 0x282e4ba8626906b)) (q (w 0xbe4506c8350de1 0x2846150833e941f 0xbe4509c67f0dbd 0x14843254a158d5a) (w 0x1dec38f4a178a3e 0x125450dc6a91433 0x287e3c6871c943b 0xbea510c9eb0d51))) (q (q (w 0x41a511c6ad1426 0x205c00a4a258196 0x1d8c3c9481790ea 0x91c513c6550d96) (w 0x1b3634086cc9453 0xe2c515c27b0761 0x28be0e48304945b 0x21ec43b84a11111)) (q (w 0x28ce3c387849463 0x6a233fc67f0d59 0x209c42c83730502 0x1ab6117889311e2) (w 0xde449a884d13c1 0x209c0d44a3586ea 0x1bfc1e3482791e2 0x63c0c8834c946f)))))) (q (q (q (q (q (w 0x147c290864c9473 0x278651c89e11477 0x213649a884d0351 0x28e618c831f13c2) (w 0x19e60ca86790d71 0x5435cc06704b5 0xd441a680d105fa 0x14842f34a3d840a)) (q (w 0x29061bc834e947f 0xd3c521c06b0699 0x291e4f483a4948b 0x292642e8211105d) (w 0x1622525c21304a5 0x27d436c4a4d8426 0x294630285e6949f 0xe92529c5090b0d))) (q (q (w 0x1e1c3934a099412 0x295e28485ee94ab 0x18d252cc4530991 0x15644794a5b8c0a) (w 0x195c48e4a5d91ee 0x199448e4a5f8cb6 0x198445f4a618cbe 0x198c48e4a639162)) (q (w 0x2222531ca630cd2 0x1b6a532c87b0cc2 0xa341d8495f92be 0xfb2534c38b14cf) (w 0x1aac0b84a6b877a 0x5c2365c6cb0cfa 0x29be42c8a6d943a 0x96a538c1c90a81)))) (q (q (q (w 0x114c4824a738392 0x1e2a53bc93b14eb 0x29e632a83a512ca 0xf0c2a14a7b86da) (w 0x25bc0b84a7d877a 0x84435c835092df 0x204c42b80148d73 0x2a06280891694ff)) (q (w 0x2a0e3ff812511fd 0x2a1648a86611279 0x2a1e28d85210bc9 0x2a2604d821104ad) (w 0x742545c6cb048d 0x1cec3ca41d1831a 0x2a364da81708f2b 0x298448c86611295))) (q (q (w 0x2a4620385cc951f 0x21aa3b0c67d0ec1 0x23fa549c8590942 0x2a563ff891f09b6) (w 0x162254bc55b0819 0x173254cc2290466 0x2a763158a9b8a8a 0x2a7e1b281f90681)) (q (w 0xcae197819f0655 0xcbe0ce81a30659 0x1da2550c269074d 0x1e343b247698ef6) (w 0x2a8e2c685ca8ecb 0x1d3a552c1ed0b99 0x79414c474f92ca 0x242422387ae954f))))) (q (q (q (q (w 0x19044f683a29553 0x2ab6150834c9557 0x23da557c7750c55 0x19ec3c44ab1888e) (w 0x16ca3c4c7790c82 0xb9c1a745b38a3e 0x28cc3bb4ab385c2 0x273e4e7833e8eef)) (q (w 0x7944134ab58746 0x257e4af8248956f 0x1ac455cc77f0cd5 0x7ec55dc1950002) (w 0x151431241f583ea 0x2af6258862683f7 0x172a3b3c7870ecd 0x19ac0004abf84ba))) (q (q (w 0x1b5c17b466b8cda 0xa242e6466d8d06 0x1b5e2f8863e8d07 0xbea560c5f30bb5) (w 0x18aa527c33d149e 0x8724c4c2f91312 0x1e1c3634ac3844e 0xd541d146e58dca)) (q (w 0x2b1e1a786f1158b 0x2b2645281f910d5 0x1902340c6810dd5 0x146c28646eb8be6) (w 0x19f436e450d8326 0xaac1a988968cfb 0x1b42c54acb8542 0x26043154acd80d6)))) (q (q (q (w 0x2b462a38aae959f 0x225a569c59b0b0d 0xd543274ad58556 0x166c3254ad78be2) (w 0x2b6e55887ac95b3 0x1eb256ec2ab0bb9 0x283417b4adf888e 0x2b8604587b0941b)) (q (w 0x133c571c5f10c9d 0x1d4e3b1875295cb 0x2b9e32882ed0c95 0x2ba6114822f04ad) (w 0x1d22575c1df04ad 0xaac19f467d8cfa 0x1d463c387508e93 0x1a0419e4aed8db2))) (q (q (w 0x2bc62ad85c695df 0x19ee33d86db05e9 0x173236dc4471291 0x12143284af384ba) (w 0x1c463bf871095eb 0x1eea57bc3790c9d 0x9ac57cc86704d2 0x255c57c4afb846e)) (q (w 0x2bf62c7864295f3 0x15b257fc77b0e8d 0x2c062e385cb03d2 0xf6a581c19d0661) (w 0xbac30d4b0588f6 0xd3c446461b8c6a 0x2c262538626960f 0x19f6297867d05f1))))))) (q (q (q (q (q (q (w 0x15ae31a81ed0ad5 0x742585c5250b85 0x2c3618281d183c2 0x1f1e3e987c70029) (w 0x1bfa587c2e70761 0x1bfe1e380011572 0x2ae615182a91575 0xcb20cbc1970029)) (q (w 0x179a588c3b103ca 0xb0c1824b1389fe 0x2c5e1618352962b 0x192a58cc37506a1) (w 0x6d44794b1b8906 0x142e28d850a963b 0x2c7e32d86691181 0x13da523ca4709f9))) (q (q (w 0x179227ac4f507aa 0x7b431a44f7890a 0x213c04587a29643 0x2c96327886c9647) (w 0x13f2218c4310151 0x2ca60b68b27930a 0x17ba595c0eb02d9 0x1e1c3534b2d8586)) (q (w 0x19544c58626965f 0x13f2598c5f31317 0x29543c74b33931a 0x135432a84c5166b) (w 0xf40864b378cb6 0x2ce628485e4807b 0x5c259dc9f70681 0x6a259ec2f71442)))) (q (q (q (w 0x2c8432582e70466 0x19741b683a2967f 0x198c50583a29683 0x15f419d85dc9417) (w 0x2d1614985c89687 0x17325a3c58f0aed 0x2cbc3934b498ab2 0x4cc26589690e4f)) (q (w 0x115422686fe965f 0x18ac12e8a9a9697 0xbb41a64b4d874e 0x48c0b64b4f85ca) (w 0x3ac2518a1c96a3 0xa40264b539656 0x132a014c0af0156 0x2bac12d4b5589aa))) (q (q (w 0x27c64f884fc95d7 0x1bbc3894b578992 0x2d6600084150cee 0x15ba5adc2c30bcd) (w 0x183c30381a90b3e 0x142420c858a96bb 0x85c30782c896bf 0x14245af85e50bde)) (q (w 0x1c825b0c00b1026 0x2d8e17b8a139426 0x5b25b2c34f10a1 0x2da60928b67936a) (w 0x5b45b5ca2105ed 0x2dbe2cd886c96db 0xb845b8c59f0351 0x219a5b9cb210ad6))))) (q (q (q (q (w 0x197c32b8b6f96de 0x1c7c4bf84fc96eb 0x29bc042843a8e3f 0x29be049843a92ff) (w 0x13f422384d516dd 0x126453787a1131a 0x204c30385e916e6 0x2dde42e885b10c2)) (q (w 0x124c5bcca1b02e1 0x10ec5a5808516f7 0x29bc3d08b7d887e 0x21544bf83df07c2) (w 0x218c027885f1022 0x216407c885d10b6 0x2dde42e8b771526 0x2dbe332865b16dd))) (q (q (w 0x215c1f6885d16ee 0x10ea5b0cb61109e 0x135c5994b7787da 0x287650e816c96ff) (w 0x85c58b4b8181f2 0x2e162ae853a9707 0x6a42da8b878386 0x1794107860f0c16)) (q (w 0x2184409850916be 0xf845be420f87aa 0x2d4c3d08b5f87be 0x12cc3e480eb14de) (w 0x181c2f48b730932 0x217c409881110aa 0x216c431804f10c2 0x11141e34b7d90ba)))) (q (q (q (w 0x1bbc3848b3309a6 0x3dc07980010cee 0x2e2642f881110aa 0x1e845c48b5f12fd) (w 0x217c408885514de 0x216c42e8863009e 0x21740998b7d1526 0x214442c846510b6)) (q (w 0x133c59944659706 0x215c1f6846492ff 0x10ea232cb61041e 0x215c1f6846500ce) (w 0x2172107cb61041e 0x83e107846596de 0x1e1c537c78f0ca9 0x5943f74b5f8f0a))) (q (q (w 0x18f431f84db06aa 0x1e2c3c6878316c3 0x21ac4368b750caa 0x181c3058487090a) (w 0x15fc42d85e50be2 0x1634107806500da 0x83e0428a8c80cb 0x12cc3e480ef0876)) (q (w 0x179428485e916e6 0x204c43088590c0e 0x19543ca872096df 0x2dba5bec4950f2b) (w 0x181c2f2850907da 0x16041a943ed90ae 0x25a25b7c9c10bde 0x2e2607c8b83936a)))))) (q (q (q (q (q (w 0x21445c5c85910b6 0x13f25b7c85716de 0x18f43c287870e6a 0x21745498b8d89aa) (w 0x2e462c68b8f90b6 0x21b25c9c4e51665 0x17a42f8860b1722 0x19400a8b6f01a2)) (q (w 0xfb61f6881310ae 0x181c3058b8f10d9 0x213c16285e90be2 0x542c6846507da) (w 0xfb6409885700ca 0x4cc31e8a0116a9 0x2dd442d885d09aa 0x2704435886d10a2))) (q (q (w 0x17bc2f886070c16 0xfb4207857f0bca 0x1962c6885700ca 0x1fba1f6cb8310a1) (w 0x135c4368a018706 0x13545928b6f89aa 0xfb44c684fd164b 0x21743e4885b01d6)) (q (w 0x2dcc24c84b30902 0x204c30385e910b2 0x282c4294b7390c2 0x17c41aa813f06ee) (w 0x16042f4834d06a6 0x140018b2d0586 0x2e465af863c971f 0x17c4305886d09aa)))) (q (q (q (w 0x2e5e26a8b32972b 0xc4c0d485a310da 0x204c1f680eb0f92 0x2e542f482b910c2) (w 0xfb642d858d171e 0x2ccc592c4cf1649 0x213c5c58851172a 0x216c42e8a9307da)) (q (w 0xfb6435858d10b2 0x1e163c287870f1d 0x2df2384c709078d 0x2dcc1f6478f81f2) (w 0x7145c243ed80ca 0x14ea0e2c1a90b6a 0x6745ae85390072 0x1794307860b038a))) (q (q (w 0xfb20e2c3d50a12 0x204c03281c508ca 0x2dc42b5406590c2 0x27b432141c59642) (w 0x1196042817087db 0x190a307c73b0e41 0x27023c2c6550f0a 0x2c10c4217842e)) (q (w 0x1a043cb49ed8592 0x2dc632a834316bb 0x2dce39e86fb1681 0x1e5c370c6fd0dc1) (w 0x3bc5c2c65505ee 0x2e3e332885c9717 0x17945cac5f11721 0x13f25ccc86d0cb2))))) (q (q (q (q (w 0x1ccc430856b0932 0x2e6e32a878b0f1a 0x2e6c4358a9315a1 0x219c32a878b0f1a) (w 0x19645cc85e110c6 0x2e6643684d510ce 0x864001806916ed 0x16742c68b98973b)) (q (w 0x215c03283db0b42 0x2e542f44b9990c2 0x19642c684d51732 0x1684436859d10ce) (w 0x218442b806507b6 0x1a410b8218972b 0x2e7e0998b709733 0x21723c9c7930ca9))) (q (q (w 0x27b25cac85b172a 0x14ec01c81c3042e 0x6a430e85610a72 0x17942f7858b05ca) (w 0x16842d28b950a12 0x204c03283db085a 0x5b2032c85710c2 0x265431549ed81f2)) (q (w 0x2a4c2f8856a932b 0x1e0c599863d0932 0x135432a878b0f1a 0x19942c6886110b6) (w 0x2e562d0886d10ce 0x180438387310edd 0x19945574ba1878e 0x21ac54989870a8e)))) (q (q (q (w 0xf6c23c847d0ad6 0x215c4308665172a 0x2e56433886300ca 0x21725d1c5470a55) (w 0x128c5994b95972a 0x71418e8ba58f92 0x216423e84791026 0x216c2cd886d09aa)) (q (w 0x215c5ca859d07b6 0x2cca5d3c06510c2 0x13545d38ba99526 0x2e542cd886d10b6) (w 0xc6c0e24ba790ba 0x2dd432e886b10a6 0xf6c23c847d174e 0x2e542cd859d10da))) (q (q (w 0x19442b88611026 0x2e560f0853a838b 0x16940d44ba78ac2 0x169623e860907b6) (w 0x15845d5c1c30a75 0x11ec59f864e975b 0x168430283db08f2 0x1c0e38183c6967f)) (q (w 0x7142848ba70b49 0x204c430885700ca 0x16342f88b8c8b4b 0x215c0328b3f10da) (w 0x13125c6c81310c2 0x8b42c5840f13e2 0x35423083d50b6a 0x14242258b8d0bce)))))))) (q (q (q (q (q (q (q (w 0x2cfc43684d5038a 0x204c430885700ca 0x2e3607c82f693e3 0x1f2436f8317109e) (w 0x216439484a30e76 0x8b42c5840f098a 0x179c17082a10352 0x13544f885a5174e)) (q (w 0x21b40e285090896 0x218442b8065167e 0x169642d885d1026 0x14ec01c84190029) (w 0x8b42b7858b0a72 0xfac2a149f1833a 0x14e44cf8542975f 0x179c2f88b60933f))) (q (q (w 0x34c06a80c910da 0x11842d0842f0866 0x163442b886107b6 0x3260e2850900ca) (w 0x7c442881330681 0x10d41f5858b042e 0x193c1aa850910ae 0x11ec4f885e70b6a)) (q (w 0x3241ea845f08fa 0x1e3439d87830dd2 0x2a4c248871d0e42 0x112c42b881310b2) (w 0x16944cf83dd00ca 0x216c43081c50a12 0x156431a40c990ba 0x217426a8ba8842f)))) (q (q (q (w 0x11e423e885b042e 0x166c2ce886d07b6 0x19442b88610192 0x196c42e40c9838a) (w 0x2cfc21ac86d038b 0x204c0648b7510d6 0x196032885710c2 0xd0a064c6050c95)) (q (w 0xae42f4445f8266 0x17c431e459d8c12 0x14ac24c85bb0ad6 0x1e2c3c687830f1e) (w 0x19543c8877b0e8e 0xf74232843a8b4b 0x1e5c37e86af0b4a 0x219c43080f90caa))) (q (q (w 0x12da232c4d510c6 0x18f42f8856b062e 0x38c0b845a58b76 0x24c00a82c5060a) (w 0x6ac21d8085012e 0x1694295852d07ba 0x1e843c186af0e8e 0x111c3c686fd0ef6)) (q (w 0x19543c587970f22 0x135443188671026 0x216442e8465109e 0x161427f886110ae) (w 0x218442b83db082e 0x11960328867171e 0x216a2d2c1330995 0xd145ce446588ca))))) (q (q (q (q (w 0x17a42158a990b12 0x21b430280c90c9a 0xf6c032881308ca 0xf1a232c86110ae) (w 0x13fc2f246af8e0e 0x1d1c4c1852b0be2 0x1e443c6877b0eea 0x1c1e2a3865f0f16)) (q (w 0x17942f782e50c39 0x135432f8b328e3b 0x25c5cc472190d6 0x10ec3d085e9139a) (w 0x1dd44c184470be2 0x1e2c383878d07ba 0x162432f88571026 0x21b432f84170caa))) (q (q (w 0x219c4318a930e42 0xf6c232885d10d6 0x216c032886110ae 0x14c40ec855688cb) (w 0xafc4e541d98a56 0x16742f482bf857a 0x159411381a90c12 0x105c2c485c70b96)) (q (w 0x19442b83db08ca 0x2142383c81310c2 0x1c8609981251402 0x218403287071601) (w 0xe94429446588ca 0x1e2e2a285c68e0f 0x1e443bd87470a56 0x1ca639d87288e8f)))) (q (q (q (w 0x2e6a3c6cb5d0ca9 0xafa3c8c4d50c0e 0x159411381a90b3a 0x218440985c70b96) (w 0x12243a342bf8bd2 0x135432a8b371666 0x1e4415f8589081e 0x181c2f284ff00ca)) (q (w 0x2174431885908ca 0xe8c4b28724857f 0x103c42981290996 0xe0454c838b10a2) (w 0xb8c59087ef0352 0x133c24084ed06aa 0xafc43680c90c9a 0x17a403288611026))) (q (q (w 0x214a15fc4650c0e 0x2c840d486690716 0x193424082e310ba 0x204c0e2886d0192) (w 0x71630385e910c2 0x1940e282bf10b5 0x265c43341c588ca 0x2dcc27e42bf90c6)) (q (w 0x135439b84fc88cb 0x1c963c6833e8b3b 0x21b23a3c66110b9 0x1e4626784d50c96) (w 0x2e5c436897f0c95 0x216c42e8a930e8e 0x204e03281c510d6 0x21745498b01057d)))))) (q (q (q (q (q (w 0x1d1c43088130be2 0x71603281c510d6 0xafe32a8b350991 0x1722409c377069d) (w 0x105c1ed49658a8a 0x1dec3bc86269307 0x17942f88a930b3a 0x181c436885b10d6)) (q (w 0x71428485e50c16 0x218442b898310ba 0x71403285090b0a 0x1de62ac85c68b3b) (w 0x196c435860510d9 0x17942ce885d0cc2 0x14320e2c1c50a12 0x64c285450d8786))) (q (q (w 0xb3e0c882ce8a17 0x11820e7c18d039d 0x148430c44618782 0x143e0c9850e8b3b) (w 0x862166c1910599 0x63c10e4219831e 0x86e0c7821a843b 0x74a231c3c108c5)) (q (w 0x64416841d3831a 0x14d628e853485a3 0xb2a30bc5210c2d 0x64416442cb8322) (w 0x186629089c28593 0x106a30ec5210c39 0x147c2d8441b877e 0x15a628e85688b63)))) (q (q (q (w 0x16d22b7c51d0add 0x147c2d745b58a3e 0x15b628e856c8b5f 0x2be24c1c1911395) (w 0x63c56149978736 0x8060c38200933f 0x18022aac5150aa9 0xedc20a46018a32)) (q (w 0x80e0c38202882b 0x180a2abc5150aad 0x14642ff46038a32 0xace0c482b28bff) (w 0x6e2157c189055d 0x145c2cc41b9830a 0x165e28b85968b33 0x116a22ec3b908b9))) (q (q (w 0x61c0ff445b8772 0x6160c281ba83ff 0xf8a0ddc3b507c9 0x62c28243e3876a) (w 0x140e0c5850287cb 0x2a5a282c18b0a0d 0x198455e450787ce 0x99e32f82669387)) (q (w 0xac24e5ca351471 0xedc5ac42b18312 0x7d60c381f493e3 0x2d2a500c669148d) (w 0x66451e4a358772 0x28f632e8a7a9473 0x233ac6750001 0x19bc00046778cee))))) (q (q (q (q (w 0x19c633880008cdf 0x17a000c6730001 0x1ac40ca405f8d12 0x1a2635981948ce7) (w 0x652358c6b50329 0x1c041e341958d6e 0xf1e38283c68d67 0x1a8232ac7970ca9)) (q (w 0x1dec34b46a18f0e 0x17e3b1805e8d2f 0x1a8a34cc73b0d31 0x1bf434d46a38e76) (w 0x1ad63bf873e8d37 0x1aea35bc77f0e15 0x1dfc36046bb8efe 0x19be3c0866e8d83))) (q (q (w 0x19c2359c7810d65 0x1dcc34446718ee6 0x1bf63b987028d13 0x2343c75d0d0d) (w 0x1d7435840018eba 0xf1e3ae83c68d63 0x1c62349c7310d25 0x1cc433a47018e62)) (q (w 0x1abe39886ae8ceb 0x1afa34fc6ef0d3d 0x1bbc36146bf8dde 0x19de37786768d87) (w 0x520c6c18d0029 0x64c00a419b8336 0x63e0c780148327 0x520c8c1910029)))) (q (q (q (w 0x208400a41998332 0x1c0e41980148ddf 0x52382c8390029 0x210400a470b908a) (w 0x1cc63f680148e33 0x5239dc8490029 0x1e7c00a473f907a 0x1e00381a8802b)) (q (w 0x6a2006c00d0351 0x208c0d440118022 0xf961dd83e48353 0x1412281c3bb0a05) (w 0x144c1f245058776 0x140e289850287cb 0x142a282c5130a09 0x146c287475d8786))) (q (q (w 0x14d60f185348a1f 0x1bba0c9c3c30325 0x234438143b38766 0x6a646981a88ddf) (w 0x1c2a381c8d50e09 0x237438c470591c2 0x1c663fc87308e17 0x1cfa398c8e50e75)) (q (w 0x1eac00a473b91b2 0x1cfe1bc89e0802b 0xcfa3b1c65b172d 0x261c4cc477393ea) (w 0x3400381908ef7 0x1e060998b2a8eff 0x29ba3c3c35b0745 0x10bc2e5479794aa))))))) (q (q (q (q (q (q (w 0x118406a85e68f3f 0x152c2a6898e8f57 0x173e31885ce8fdb 0x2c323fcc06b0435) (w 0x86a410c005019e 0x34c1a9834f0452 0x261c37848238016 0x19044b884c89067)) (q (w 0x261c537878314aa 0x1b5633a86d49073 0x20f64d9867f1655 0x27b23b9c7730d4d) (w 0x11ec27b4841824a 0x179c23e85ee89ef 0x173411885b2908b 0x1d4c3c948498b8e))) (q (q (w 0x193c11985b091a3 0x3dc079867691a7 0xdac33c499982e2 0x291e1c483b093c3) (w 0x1d0a1f6c3ed0749 0xe9a53dc3e50cee 0x25d43154a979066 0x9742a28975874e)) (q (w 0x29fa55ec5cb0b8e 0x2b0e0068011000e 0x2caa57cc44b0bd1 0xa845894b0d824a) (w 0x219c2c787849627 0x9741f6478590ca 0x15642e385cd0b1a 0x2cd61bc865087db)))) (q (q (q (w 0x190259fc0f912dd 0x20cc5a04b4b96be 0xc6c1908ac296b3 0x20cc1d14b5d90c2) (w 0x2dce551864296c3 0x176a5bac59f0b95 0x29bc41c87670542 0x2e5e2c685849073)) (q (w 0x193a5b6c2ab16d9 0xc40c64b998706 0x1e263c486269737 0x1d2a5cec35516c1) (w 0x3ac5bd4bb18d5e 0x2b5c3134bb3894e 0x287c37d87750746 0xdd41d84bb58e46))) (q (q (w 0x1c3c0dd4bb7851a 0x234c3254bb98cee 0x4744f648d38c22 0x2ef62cf85c89777) (w 0x1672410c0d51041 0xa841a74bbf85da 0x9741d84bc1823a 0x192c5df86509787)) (q (w 0x2f162848b00977f 0x171a561c8611585 0x18341c88ac30aba 0x133c2d387910ca2) (w 0x19423c8c4d70fde 0xf6a5b7c4cf16de 0x19445e3c4ed09de 0x215c09287210fde))))) (q (q (q (q (w 0x19e43ad4bc990c2 0x2c6e2408b1a9797 0x13325e6cb3310b9 0x163c31e4b439686) (w 0x19041128596979f 0xb941a745978c7a 0x2f4e22584c897a3 0x214a5eac2970761)) (q (w 0x14242c24bd7874e 0x2f6e30685e697b3 0xec25eec3dd0a71 0x1cb42754bdf82f2) (w 0x27a427e472d8dfa 0x1d642cb4be18746 0x17cc5e745978d5e 0x8b41e785b48eb3))) (q (q (w 0x14245ec858b00ca 0x150c202853a979f 0x2f661bc8350880b 0x27525f1c25d0159) (w 0xa8417b4be5880e 0x2fa609e835097cf 0x176c26483370c81 0x29bc3b48a551466)) (q (w 0x16f43124beb9122 0x2fb61ae8a788b7b 0x1fe2411c0d51045 0x16d25f7c34f044e) (w 0x114c41c4bf1841a 0x2fc42c248398be6 0x8341a84bf18b16 0x2efa5fac37517e7)))) (q (q (q (w 0x2b5c1d14bbf8b4e 0x166c3bc4bf79316 0x14e401c81ce97f3 0xb841674bfb8a76) (w 0xc8c4294bfd860a 0x115c079849697ff 0x300e2b183da9803 0xf6a602c55f0a71)) (q (w 0x186a603c4b50966 0xe8a30dc3d10ac6 0xe043284c0986ba 0xdf43274c0b8b46) (w 0xb32607c613181b 0x30461a6835101a2 0x7fe33986c103fd 0x304e44887690bad))) (q (q (w 0x2b0c60ac1e50b99 0xc1260bc5c70b3e 0xad41a74c198582 0x4745b34c1b86f6) (w 0x168c1c88650983b 0x15940f285c8983f 0x184c5614c218b36 0x309628685849847)) (q (w 0x309e1c783911585 0x2d0c0fe84590ced 0x13445b7870910a2 0x204442a885f09a6) (w 0x7f62bb858d0afa 0x1fba2bbc4990ec5 0x2d0e26784d7183e 0x307e161820d0699)))))) (q (q (q (q (q (w 0x1fba614cba717f5 0x133c26b864f184e 0x30b6119864e9857 0x5b2617c5ab1585) (w 0xb0c1a74c3181d2 0x182415e85e89867 0x30de1b483a2986b 0x30e631a8609182d)) (q (w 0x179261dc5a90c99 0x2e433a47ab8f56 0x30fe11880a8987b 0x6ea620c5a7180d) (w 0x19dc4f8870f078a 0x1324012805b0172 0xf162498491098a 0x862387c11d02dd))) (q (q (w 0x75c4c74c43845a 0xf44308856a988b 0x25c0498a7e988f 0x28dc388841494ff) (w 0x15141f0852a9893 0x17c405f86350cd6 0x312e28085d70bba 0x175c2ee82d90c05)) (q (w 0x313e6258a36989b 0x19325ebc32317ad 0x9cc33c4c518b46 0x214c1d183a706d6) (w 0x17e438a84490646 0x217c2cb87090d66 0x172a2cbc81110aa 0x31562cf8c53851e)))) (q (q (q (w 0x2ffa614c3171851 0x88c2fc867904ea 0x10f42e1863d0e12 0x156443387850b1e) (w 0x128c3e48c290a8a 0x215442f849f0936 0x261c3af87831022 0x234c1ed45f990ca)) (q (w 0x16fc1aa87068f0b 0x1634378864d0646 0x6ea469c987174a 0x2e962498491004a) (w 0x30921e2c4530789 0x13f25ffc40f0a46 0x1acc38649819302 0xe2c1c38ac2984b))) (q (q (w 0x31661e884f298af 0x316e13882750cf1 0x31762a681b10a59 0x5c262fc3790699) (w 0x2ffc2624c6181f2 0x287c2b88453078a 0x1dbc2ff43c593de 0x15142a04bff8d5e)) (q (w 0xb742388bfe98c7 0x190c31e843d18cb 0x31a630385e498cf 0x31963218c650c79) (w 0xbdc17a80fb0309 0x1c2433c86bd05aa 0x10f413a83a30d5e 0x1bc43af89eb0b86))))) (q (q (q (q (w 0x217c4c3889111a6 0x18d42a2881110aa 0xc8c429849b093e 0x2b0c10f8317109e) (w 0x2c8425187c9063a 0x79461740fb8932 0x171c2e688490c12 0xf6a469c559042e)) (q (w 0x2f962cd8be51636 0x172a617c2e30591 0x15745a24c6b851a 0x31b613982b0968b) (w 0x3122637c2c706a5 0x31ce2648c718262 0x127c24d8729087a 0x114c59989b3166e))) (q (q (w 0x216c42e885510be 0x219c42c886910da 0x2fac4284c758ae2 0x114c43585f31072) (w 0x312c431483990b2 0x104c2fc84c9146e 0x1ca43b38aff087a 0x2cdc24c849f0936)) (q (w 0x2ccc4d98a6f1122 0x215c63a88650a1e 0x114c408885510be 0x21a4433883910b2) (w 0x17e642e885b10da 0x165a157c6d3055d 0x2cdc3788783083e 0x126c25187c9130e)))) (q (q (q (w 0x16dc2b88763093e 0x21b4434885908a6 0x165e2fc885d10b6 0x132241cc5591851) (w 0x2bfc2088413189e 0x224459b87290ece 0x20e443189b314de 0x127c24d84a30f92)) (q (w 0x219428787630932 0x215442f88570b2e 0x114c436885d1022 0x17e442c885b10d2) (w 0x165c54987628b2f 0x165e42d886d10ba 0x17e642d876310d9 0x157c59b844b0389))) (q (q (w 0x14245e78c29081e 0x31cc2624bcf90da 0x1d04282852b0912 0x10f463286af0b76) (w 0x224452a8a3315fe 0x1f245e7886314de 0x17e424f849b0946 0x216442a885f0ae2)) (q (w 0x219c2e8885b10da 0x1e0c63344898c3e 0x163c599849f130e 0x217c30f848910ca) (w 0x1744436885910aa 0x305a244cba910ce 0x25a42f48851057a 0x1f2431e80eb0be2))))))))) (q (q (q (q (q (q (q (q (w 0x30e42e384b50b1a 0x1cf44d181c50ac6 0x1f2225ac7351466 0x3ac2ddc84f062e) (w 0x12d4225849301f2 0x21b427e8733143e 0x132420f8c70896b 0x1bc45eb45f9898a)) (q (w 0x172c12e8987179f 0x30e42b1806517af 0x12d424c84a30f92 0x164c0db8a3480cb) (w 0xa84427863d05f6 0x17942f78b2d0be2 0x2d9c029813310a2 0x217c225848b151a))) (q (q (w 0x27ac4c387831022 0xf840ec44b59122 0x1c242b9874b0cee 0x104c0968c650d5e) (w 0x12d426284c90822 0x2bfc46988630a16 0x26cc44887830e52 0x126424f849b130e)) (q (w 0x187c0328865179a 0x204442a885f10ae 0x174442d886d10b2 0x21742cb84890b6e) (w 0x17e2032c85d1752 0x2ccc24f849b0f2e 0x114c42a885f0ae2 0x5a4010849683b3)))) (q (q (q (w 0x4b438489990cee 0x1314264843d0826 0x126c33f860f0e52 0x219459989b3093e) (w 0x114c408885510be 0x76642c81d910ce 0xf1627e83c50e65 0x1f24549859b17ad)) (q (w 0x21542cd83c50946 0xf1642c88691022 0x313420886af0edd 0x29bc3948767098a) (w 0x20e443185011366 0x127c24d84a30f92 0x143c59984a11526 0x114c0ec83c510ca))) (q (q (w 0x215442f885710d2 0x76631b885b10b2 0x309c20b8c4709e5 0x1934064858914a6) (w 0xc7456185a3139a 0x128c30287c91642 0x218459984991526 0x217403281d910b2)) (q (w 0x122615085e6878b 0x148c07c82f70a16 0x224407d884f13d6 0x128c30287c9062e) (w 0x219c1e28b331526 0x1940ec885910ae 0x2cac2dd40fb90ba 0x1814326872113da))))) (q (q (q (q (w 0xf162cd885b10b2 0x2b643268c2709e5 0x15142b386230be2 0x166c1e783d113aa) (w 0x103c5e28584896b 0x7145e4844b098e 0x25cc1e2886b096a 0x1ccc39b89a313de)) (q (w 0x216c43084fd0e7a 0x21740ec80fb0b36 0x9745e744b580ca 0xf143e485cb12b2) (w 0x166c25a8a930946 0x217403281d910b2 0x27ac5c643c581f6 0x179c448884f0542))) (q (q (w 0x85c3e4850b062e 0x181459984990946 0x4cc5b244b590ae 0x2ea2263c11d0e42) (w 0x76407d83c5096a 0x196032885910ba 0x3ee0e683eb0a81 0x217443684d510b5)) (q (w 0xb0426341d980ca 0x26f44e48851109e 0x77c2a043c582de 0x36c0ba8160896b) (w 0xf140b787c90e42 0x106410c43c5810a 0x2dbc263c5850b0e 0x21722b9c59b1686)))) (q (q (q (w 0xf122c9c06509f2 0xf160428a7f0e1e 0x165e51b86b71749 0x16ee1aa838d0e0d) (w 0x165a2fcc60f0ed5 0x219c383c4430f2a 0x134c3a5c85510be 0x114c42e806509a2)) (q (w 0x148c42d886910b2 0x1bec12e85ba8f2b 0x175c2ae876d0b92 0x13fc32885f1184e) (w 0x1e542b9859b15b2 0x19426b87ef099e 0x21a442c845310ba 0x19da2ddc1d910b6))) (q (q (w 0x103c26680b90262 0xf7438483c50876 0x124422187a1004a 0x183c39484470926) (w 0x15cc43389b30cfe 0x215442f85bb0a1a 0x134c0ec84cf1022 0x19426b87ef09a2)) (q (w 0x21a442c845310ba 0xc2c0e745bb90b6 0x171c0ef82311586 0x14e429d83eb0b9a) (w 0xf545df41cf8ab2 0x18542d48ac28f2b 0x309c61583db0ca2 0x218442b855d0ab6)))))) (q (q (q (q (q (w 0x1e5e26b87ef099e 0xf6c61586151585 0x14ec1f381df0462 0x1e5c29c85cd0b8e) (w 0x148c3a581cf0f2a 0x134c0ec84cf10c2 0x114c42e806509a2 0x143c42d886910b2)) (q (w 0x19da0e7c8570b76 0x2ec38481fd0826 0x12442ee802507be 0x1ca43a887670926) (w 0x14044d98a6f0c1e 0x16ec43281cf10c6 0x764408885510be 0x217403284d109a6))) (q (q (w 0x216c434885908a6 0x73e032885d09f2 0x2b0a0fec3e71809 0x1014172853903c6) (w 0x7142f785e507ce 0x159c4ea45bb8a12 0x19442ef8c27038a 0x133c2b9859b15b2)) (q (w 0x1c1a2b9c4d70fde 0x217c29185bb0896 0x2d0c26884d310aa 0x7640e7857310ce) (w 0x6e22ddc85d00ca 0x3dc29585310a92 0x12fc4f6816d091e 0x103c09884cc8a93)))) (q (q (q (w 0xf84079843b0cee 0x1524248849307ba 0xf1435f86b50a0a 0x110c3d08709146e) (w 0x183c3948aff088e 0x217c4d988910cfe 0x1744267881110aa 0x134426981d9039e)) (q (w 0x217403284d70fde 0x15c442c85bb10c6 0x73c42d857310ce 0xf1642e806503b2) (w 0x15435a83e50af9 0x3dc2218a35146e 0x19fc3a88b6702de 0x26cc53784bd097e))) (q (q (w 0x215442f88670e96 0x134c0e785d11022 0x219442e806509a2 0x794615454990b2) (w 0x2b0c1f384b48ae7 0x15cc305860d07b6 0x215c2e385cd0b52 0x15243c8879710c2)) (q (w 0x1940ec81cf0a46 0x284442844b590ba 0x2c942f383550e42 0x21aa2a4c4cf0c9e) (w 0x15242f886050c4e 0x2244537897313ea 0x76442b84b50a16 0xf1442e8065039e))))) (q (q (q (q (w 0x16c2032c59310b6 0x17041d341cf87aa 0x261c4b986f10c56 0xb7431241d99122) (w 0x12d62298492878b 0x282a285c4530921 0x27041a745498be6 0x3ac2298b7a8ae7)) (q (w 0x16ee4c38ad08b27 0x2d722efc6130c9d 0x1c1e2e386bf8b52 0x172c326828d1845) (w 0x1c1c2b286bf18ae 0x1c1e318864c8d7f 0x2cf2390c28d16b9 0x1834327474b81d2))) (q (q (w 0x1e56306864c8f23 0xbe23cbc6810681 0x10bc2e347a18dc2 0x18bc32547c987b6) (w 0x192317c5a70b8e 0x8c432647ef971e 0x10d621a80649023 0x1afc429866910b9)) (q (w 0x1943f78867086a 0x10d43a3886a886b 0x10f4384406580ca 0x13223a3c679086b) (w 0xe0c3f847ef8252 0x213e26a84d71116 0xd42428c4470f45 0x7c412248558422)))) (q (q (q (w 0x1196272846490af 0x216e1b684e51401 0x221242fc21306a5 0x14242c5486184ee) (w 0x21960f8825690c7 0x2f82433c8511109 0x4bc33b486b8962 0x98c33948d38256)) (q (w 0x26412b4a7f84be 0x4b4098867495a3 0x2c961ab83a295b3 0x2d0e12f82630329) (w 0x2d761a882e306a5 0x21fc008800d102d 0x2dbe26b8b5696cb 0x17925b2c00716c9))) (q (q (w 0x962241c48308f2 0x84c1a84b7b812a 0x2ea613f8256971f 0x96a5dfc47908c1) (w 0x96a5e2caeb03a6 0x193a5e4c58b0a6e 0x15c4f84bcd85c6 0x9644cf825a979f)) (q (w 0x29b60758a6c933f 0x12ea5ebc2bd0699 0x2d9225cc4b907a2 0xa2c52344bb90fe) (w 0x291e163834e90ff 0x9625b2c6691365 0xe1425d4beb8132 0x151c4ba4c058712))))))) (q (q (q (q (q (q (w 0x3140b3497584d6 0x102c01440c582c6 0x74a014c0af03de 0x24c40b4c1783c6) (w 0x18242f34c23812e 0x7041294c27857a 0xdd41b984ba9853 0xd44068834c9857)) (q (w 0x312e11785ca9873 0x12ea54fc129153d 0x313e18c8c4d863e 0x172a62bc12502dd) (w 0xaac2ec4c718512 0x31d617282cc98e7 0x91263bc27f0b95 0x283c1d34c798d9a))) (q (q (w 0x3360668190941f 0x17bc2f282e50591 0x1a0e2ac868298f7 0x31f60c7818d04b5) (w 0x31fe44b81f9122d 0x1612372c6e50679 0x1502621c58b1886 0x10bc2794407880e)) (q (w 0x176a640c64f0c9a 0x1d9c2ed4c838556 0x321e3668242990b 0x90a644c2ab05e9) (w 0x144c55d499b9336 0x1d443a243bb8776 0x1b9637282488e8b 0x322e01880330a85)))) (q (q (q (w 0x32364b985f30c49 0x18fa647c5450b85 0x6d448a47778eee 0x324e2f4891a9923) (w 0x1e2264ac5590a75 0xcf23c4c5f30962 0x101a64bc2a306c2 0x16b432843e787ce)) (q (w 0x7e42808578880f 0x1d403b8aba8b5b 0x1de28085d880eb 0x1eaa64cc5630b8d) (w 0x32762418c9b8c0a 0x1dfc2d183810c99 0x18d44c182e10a3a 0xf0406a8c9d1642))) (q (q (w 0x327630285e70bca 0x327e2c3842d0b15 0x1eaa365c6cb0491 0x289c1244ca18906) (w 0x28a60da8a28944f 0x21ea651c763115d 0x3e42494c919922 0x329e33389ae994b)) (q (w 0x161a654c36d0ffd 0x27b452e4cab8b3e 0x1d842e18cad910a 0xe9c37886f712b2) (w 0x22ba657c545132e 0x32bc45888c1166e 0x23aa4e9c32713a6 0x32be59b87d7107a))))) (q (q (q (q (w 0x32bc47e883d0fd1 0x23b40778b66995f 0x32bc658c87b0fb2 0x1964332891e995f) (w 0x288417a4caf995e 0xc8c6578885195a 0xac0b380a913a6 0x95c2a1813f0356)) (q (w 0x1b40c88c8b07d6 0xa8464e8351023a 0x16342c5840f0896 0x161c11882350466) (w 0x13dc655856b0a46 0x83464f83db08fe 0x260c59082e10efe 0x14741e085e701aa))) (q (q (w 0xae2f28ca10c6a 0x1eaa2b5c0f91679 0x5ba015c02b07a2 0x2bbc32a49d39346) (w 0x1ef414388bc95df 0x3400387049943 0x9ec0034cad925a 0x9ec3bf4caf8502)) (q (w 0x1c40d4cb38502 0x94a65ac89b001a 0x34003818f031a 0x19c5cd4cb78352) (w 0x32d25cdc25704a6 0x6a40c74cb58022 0x32ee61c8b9a9973 0xd4265bc011196d)))) (q (q (q (w 0x32f61028cbb9976 0x32fe32684850b39 0x1ddc3124cc18ca2 0x330e008881e8eef) (w 0x22d41028211000e 0x331e22388b0998b 0x22d4003800d1985 0x71c07f83049987)) (q (w 0x179c42286189993 0x333611685ca9997 0xd3a4c0c9810c4d 0xca2667c3530452) (w 0x33460f082e105fa 0xd32669c3eb0075 0x331c3d34cd58466 0x335e2848542998f))) (q (q (w 0x22ea66cc5090a75 0xb9c1a64cdb888e 0x337e0f0825299bb 0x32fc6054ce183ca) (w 0x150a605c3810b46 0xe046084cbf87ba 0x339623d846099c7 0x8b457acaf50b39)) (q (w 0x30b43254ce7939a 0x96c104899e985b 0x33ae2d48c7699d3 0x824676c5a30b0d) (w 0x814574835099df 0x33761708cdc99e3 0x203a30bcaf50c2d 0x1fca57ac4d509ae)))))) (q (q (q (q (q (w 0x1722679c89709ae 0xc840034cf58b36 0x13544454cf78636 0x2acc166834e99f3) (w 0x1ff4272890e99f7 0x111c3de4af595ea 0x17cc3de4cfd9292 0x18143264cff8f82)) (q (w 0x1c7e38f84b49a03 0x16c2681c5011101 0x19341098d05885e 0xbac66e8d078c9e) (w 0x214614388509a13 0x1e9a685c0450159 0x84c2c54cdb99b6 0x2be62f88af89a1b))) (q (q (w 0x338254acaf51529 0x27046654d0f8426 0x34460058013000a 0x344e52380d30bd1) (w 0x34163268d050c9d 0xdcc6844d1585d6 0x345e0e582589a13 0x6fc5bd4d199916)) (q (w 0xbc01a82589a37 0x347e1048caa9a3b 0x3486116823104a5 0x348e12c80690439) (w 0x7940f0819d19c2 0x349e2a385c29a4b 0x1722694c0470235 0xdf43264d2b8ab2)))) (q (q (q (w 0x1da42ee4d2d8c26 0x34c63fc8ab29a5f 0x1732699c6691665 0x166c3264d358aca) (w 0x1ac689813e9a6f 0x193a69cc34d069e 0x7e42bc4d3b871e 0x34fe2b0853a9a7b)) (q (w 0x312a6a0c25d0151 0x19844a94d438466 0x22c252fca5f123e 0x194a4fdcb1f13f6) (w 0x2a5a58fcbc70722 0x264c3c94d458cd2 0x2a4c42e49938a02 0x222425387ca9527))) (q (q (w 0x1f1c25387309a8f 0x128425387d89a93 0x1f9c251891c9a97 0x12c43ea4d4d9a96) (w 0x3541674d4f91da 0x23ea2f1c2e50bc6 0x1f826a6cd4d1a9e 0x246a6a8c9170946)) (q (w 0x94a6a9c7e50946 0x128445f4d5580d2 0x35566aa82589aaf 0x17726acc4330101) (w 0x17e622984b50bf2 0x356e0f481e304b1 0x33dc00680110e75 0x33de190831b124a))))) (q (q (q (q (w 0x146c3ae81c1196d 0x147425b86349abb 0xf4c2908d5f87b2 0xd4410880cc9ac3) (w 0x1b0c38940cd869e 0xa4c14684ba8d87 0xa2c14884ba8e27 0x1c2404686769ac7)) (q (w 0xf3c1ea84b69acb 0x143e1e1850e9acf 0x353a627c30f189d 0x443bf4d4b9a96) (w 0x1bae32b86ea8eff 0x2ea257ec65915f9 0xf4c30d4d4f8412 0x35a632b8c368c37))) (q (q (w 0x302a1ddc18b0775 0x19a41d14c0b8346 0x1c76543871c9ad7 0x2ffa543c3d9188d) (w 0xedc6244bff8a32 0x31260d18d08988f 0x2cc258fc1a5163d 0x19745554b318cae)) (q (w 0x21ae330886a9557 0x1fb261bc65d186d 0x198c55e47ed8a2a 0x2ed63318bb4957b) (w 0x4125a6c6631699 0x1dfa081c103000a 0xb1c68941058352 0x1d6632f87588eff)))) (q (q (q (w 0x2fb2390c2890e41 0x195c3c44bed8cba 0x25d633389748f13 0x29e21f6c66907d9) (w 0x1a340484d0986b6 0x226c65a468d8ce2 0x211430e85e6996b 0x344e0e38bfc8c3b)) (q (w 0x14b2555c36d1555 0x32dc5614d6d8a02 0x17342e5851d0466 0x35c639c84fc9adf) (w 0x8720dcc0270371 0x35ce1298d55045a 0x16ca6bac307196d 0x4c40f45b3879e))) (q (q (w 0x1d0c2824d77801e 0x333666682569af3 0x35ee18683071585 0x35f628e851f0b91) (w 0x15b26bfcd730b95 0x81c0cc45b38b66 0x35dc15c82c51986 0x14ec202856e9aef)) (q (w 0x15141ee8a709b03 0x24fc2a389529b07 0x361e1d4864c9b0b 0x16d26c4c3df1469) (w 0x253a2dac587193e 0x31f249dc93b0a8e 0x32bc0068d8b8022 0x32be13d82810352)))))))) (q (q (q (q (q (q (q (w 0x1c00680110e61 0x23b26c7c9311b1b 0x364648d88ff096a 0x364e47c85f311f9) (w 0x172a6cacaa50659 0x32c09f4d978b52 0x102e205804c9b33 0x2a2219c4330105)) (q (w 0xdcc65b4d9b8132 0xbf41a64d9d86ea 0x36861168c769b3f 0x2cd26d1c7f9069d) (w 0x82c09f4da58b36 0x208e1a7834d1046 0x17a26d3c2c31995 0x1942411c2c31046))) (q (q (w 0x114c2eb4da98b52 0x36b62b385cc9b57 0x36be2d486171875 0x24d26d8c22d0699) (w 0x36ce498892d0be6 0x1cc447485f31959 0x36cc003800d0022 0x9466cf82509b67)) (q (w 0x440c94db580ce 0x36de28d8007001a 0x4126dcc1f10699 0x440c64dbb856a) (w 0x25342f989489b7b 0x1bb635886ec9b7f 0x30e41a8806d027d 0x370607584b480db)))) (q (q (q (w 0x32ea6e1c5470c49 0xf2c5f84dc58426 0x10ea5f8c3c3077e 0x34c2f74dc78a6e) (w 0x48408f86769b93 0xd441bf8dba8243 0x68c68a4dcb86a6 0x373e25384b49b9b)) (q (w 0x341466081cf0b39 0xfa61f4843a839f 0x35526e8c1c704b5 0x8c46604dd3845e) (w 0x8c42c34dd5839e 0x16cc2e64dd78b6a 0x132457c86408b67 0x261c394878315f3))) (q (q (w 0x15742e64dd99366 0x30a26eec2931bb7 0x12845994ddf8502 0x377e1098dde9bc3) (w 0x262625380ef1311 0x36da6f1c2ab05ed 0x36da6f2ccdd19c2 0x36da6f3c3210636)) (q (w 0xd3a6f4c30b062a 0x443e34deb86fa 0x1f7400387dd001a 0x34003873a9bdb) (w 0x30e26f7c9250022 0x1c0c74df1840a 0x7840d48df38022 0x18726fac30505ce))))) (q (q (q (q (w 0x1d1469e4df79b6e 0x1ff23a2c1b50a5a 0x5bc4de8df98246 0x37f62ac8bfa9bf7) (w 0x171a6ffc6cd137d 0x37e2700c51d0a3e 0x1d1465a4df98266 0xeac65b834d0d7e)) (q (w 0x12ec0d4818f0b1a 0x14042e285450622 0x1c38285590e06 0x414528800d0022) (w 0x16a46f78db70a3e 0x1afe190831b0b36 0x6d469e8aed05e9 0x32d46b782ab0e8b))) (q (q (w 0xc4425d858d06f2 0x156438185010b8a 0x3400880070e0a 0x36dc28f810514a2) (w 0xc6c2cd85a91bde 0x1afc1d84aed8642 0x94a35fcaed0b8a 0x63c0c68ac30e42)) (q (w 0x440d4800d000e 0xc8418d851f0b52 0xaac28087448e43 0x1d1462f8cb48e8b) (w 0x1c8411b8bfb0e06 0x2944382818f0d7e 0x41400880071bde 0x12ec6db81a9001a)))) (q (q (q (w 0x147c2c6859b0b52 0x1afe19083110636 0x155c211846b1761 0x17742ec83f503ba) (w 0x90c29685310afa 0x281c28081f90e8a 0x1d9c36e87531322 0x6d415582f50db2)) (q (w 0x1c845698cf68e43 0x32b462f8cb50e8b 0x1bbc1d9870314a2 0x187c2db8191031e) (w 0x6a46db83110976 0x32b21d9c31b0642 0x260c10c8a510e8a 0x12ec30f85b70666))) (q (q (w 0xc6c1908db70622 0xde43264745846e 0x24843a2889b15db 0x1c2908511119e) (w 0x1afc190831b0766 0x33dc6c38cf48767 0x260c5288cad0e42 0x233c4908aed196a)) (q (w 0x3429085110a3a 0x1afc30f85b70766 0xc846db83110976 0xf4c6af43b38636) (w 0xecc00885210646 0x8dc6fe831b0642 0xc6c1908db70622 0xa246be8cb68767)))))) (q (q (q (q (q (w 0xc8418d83b31586 0x1f2c25185928767 0xf4e2b5887910f6 0x1d1607c80e90fa9) (w 0xe2c14685cf0c99 0x19f21d9c6bf0766 0x12c459945cf836a 0x19f648d87e50cc2)) (q (w 0x1c6441784d71055 0x1afe0068011000e 0x340088007105d 0x58403080809763) (w 0x87412b4cf782ce 0x1fca6afc0030062 0x357c0e94d6f824a 0x1f3407588929b0f))) (q (q (w 0x1f2c07588769c07 0x26dc4de47458e8a 0x3400a4e05848a 0x2ec64898bb0802b) (w 0x3400880070e05 0x446564e079242 0x38160458e049c13 0x24f2643cc870ca9)) (q (w 0x1952705c889036a 0x2434330808b1bfe 0x37fe48388950f5e 0x1ef4706c1f91c09) (w 0x25ec6184e0f9286 0x3c009814492f7 0x384e32c87929c23 0x30c270ac0f905f1)))) (q (q (q (w 0x266c1d04e178246 0x14b42f88b129337 0x27ac57f862505ea 0xaf45ed4b1392e6) (w 0x33b61068cec9c33 0xe9270dc1f10485 0xaa417d4e1d84d6 0x184c5314e1f8172)) (q (w 0x2bc45e34e2193f6 0x57403f84f09c47 0x26d44f64e2582c2 0x15561ff85549c4f) (w 0x25ba714c08d0ce9 0x320a715c2690116 0x14946444c8388a6 0x19543ba86e10c4a))) (q (q (w 0x147431a4525930e 0x255c45d4e2d8a42 0x163c69e495795f6 0x29c0f3829a95f7) (w 0xa1c1d841e78156 0x38be17e82528537 0xf3438e4e31869a 0x17a21e6c3c30782)) (q (w 0xa2c1d8471d8586 0x2c0e0d18b029c67 0x18ac0ee801b1575 0x25cc1d3810d092a) (w 0x1cdc37d869b143e 0x13f41ac873d0e66 0x13aa71ac66310d6 0x4cc469872f084a))))) (q (q (q (q (w 0x256434a44eb8246 0x6c010810d02e2 0x124c24a846909d6 0x38d4267890f176a) (w 0x2404463882901d6 0x13ae095812f0266 0x8422e88d30e35 0x287c0b88493092a)) (q (w 0x15241d186f112b2 0x38d427584dd06ba 0x2404097812b0cc6 0x3ac0998829118e) (w 0xb7c34b810a89d7 0xd5c5928a0b0dea 0x23ac47f80eb09d6 0x4246a586630266))) (q (q (w 0x38c508830485bf 0x7844ac86e302da 0xd5c59283310de2 0xe6c084832b05a6) (w 0xff406c810e8657 0x19dc33587090d1e 0x1a5c0b7834100aa 0x134c26889590dc6)) (q (w 0x21ac37886f509ae 0x39c07286630746 0xfec0ea898e821f 0x17c4175862d0662) (w 0x133c26984d10c9e 0x1be44b9873909fa 0x198c1cd861f0dea 0x17342a888f689d7)))) (q (q (q (w 0x15140ee81950d5e 0x134432785f10c5a 0x230c33184cf09a6 0x18b612e882511de) (w 0x29fc34582730121 0x15c335866f0ce6 0x5bc2d280e501ce 0x1ccc4d189ef02da)) (q (w 0x2162048c4fd0e7a 0x19cc12c866b011a 0x78407280e7010a 0xcc40b6816f03aa) (w 0x193c3be82eb1346 0x97404884cf0c5a 0xd6447e84eb074e 0xe6c30f835506ba))) (q (q (w 0x23bc46181090cc6 0x43c4ae4091904a 0x23b447580910746 0x352c46188ef104a) (w 0x198c16f832b0212 0x10fc41640918c3e 0x1a1c35883c70082 0xd6c1ac80d90d22)) (q (w 0x100400d80b70772 0xe9c28a81dd08ee 0x42c24984950746 0x1bc43158627021a) (w 0x25644b986971432 0x2440758b2b0d52 0x187c6a582df0656 0x2db2048c1090cc6))))))) (q (q (q (q (q (q (w 0x3482087c8770e8a 0x6ac6c042df8392 0x6fe0df82588657 0xf1e099808b02dd) (w 0x10d2200c36913c1 0x1dc2275c4a9095a 0xb74300862d98b6 0xe8c31586250952)) (q (w 0x1a2e27087ec8d0f 0x1a4613e8283104d 0x137627084dd0e11 0xd3a34ac4270c79) (w 0x8c0c246b18576 0x14ec6ad8d808047 0x1cbe04c8ade830b 0x279a435cd930c49))) (q (q (w 0xdf4413498f8276 0x364c63949e18702 0x4cc22d4c7391f2 0x2e8c0dc852c9c6b) (w 0x316c21a41b98a8e 0x16fe2df8578886b 0x15e25d1c7750d0d 0x26c12b4e378ea6)) (q (w 0x2bf427287fa9c73 0x267a71dc35506ee 0x4bc3354e3d813a 0x39065b088ac9c7f) (w 0x390e1ae865d16c1 0x142469fc1c11a7d 0x391e09187fa9c8b 0x22b41ae865d1c81)))) (q (q (q (w 0x384e71b8e129c93 0xc744134e378b1e 0x2a8e55185789c97 0x1e5c32a4e4d8ea6) (w 0x393e72488928f2f 0x3946142827f104d 0x103c475813316a9 0x394e1ae8b6096ab)) (q (w 0x173272ac59f18ed 0x95c0188e57982e 0x1b846444e5984a6 0x17fe3b885fe9cb7) (w 0x397647581330e49 0x397e2f7884508c1 0x132a730c1ab05f5 0xec22bac6430aea))) (q (q (w 0x32bc1d84e638512 0x26f418c8177010a 0x13546ec4e658e8a 0x2be2733c1330cb6) (w 0x209a57cca3314aa 0x399c4764e698712 0x23c473289689ccf 0x196c4764e65936a)) (q (w 0xd943fd8e651cd7 0x39964758e6706aa 0xa24733c28715b5 0xd0404288649cdb) (w 0xc7c413486582de 0xc641d883891cdf 0x21412c4e7182ee 0x26d43c688649ce7))))) (q (q (q (q (w 0x393c73288928f1b 0x399673688ec90cb 0x25a4736c3230e89 0x195c37488fb0cfe) (w 0x23ac0998e5d067e 0xa0413d88269ceb 0x43c73bce710632 0x4cc73a83650ff6)) (q (w 0x39d643b82ab11d6 0x23e273cc44711d9 0x293a73ac8931cea 0x95c12c81f10356) (w 0x39a61c28e68949f 0x219672788651ce9 0x27de1a089f702e5 0x23da727ce790f59))) (q (q (w 0x156c2e64e759cf2 0x39f607a866a9cf7 0x197443282a11cb9 0x397644988ad06ba) (w 0x2cc00e83f90dfd 0x1904214805108ee 0x52c0b7816d09fa 0x19fc39c8783029a)) (q (w 0xcfc37486e30d46 0x196c1b2812309ca 0x2ce1438bde80a3 0x1d1432d8b8510ed) (w 0xa8402887fb1cee 0x23bc412889310ca 0x209a028ce5d1186 0xec4140827b05c2)))) (q (q (q (w 0x14602888ec8297 0x10a61c78391104d 0x33d223bc3a31159 0x10e42a146a38aba) (w 0x97454b486584b2 0x22b473fc6691cbb 0x7ee2f881fa9d03 0x22b433483551c81)) (q (w 0xf6c6d688269d07 0x1944305860d0b4e 0x23f446288f10c9e 0x45c2834e8580a2) (w 0x209a283c19f03a6 0x357c2838e879a4a 0x2a442e5859b1ae6 0x23c46cb8e85178e))) (q (q (w 0x3a0c02888fd118a 0x1eb455888ed1d02 0x17a2283c17511da 0x3a044764bd397a6) (w 0x35cc6ae85e69d03 0x23f42e586470b36 0x19242e54d5d80a2 0xe441c78d5c8c93)) (q (w 0x2d826aec05111fa 0x23dc1aa88ad0cce 0x3a1a6aece811aba 0x193c328860d0b36) (w 0x3a0e02888fd1b2e 0x35cc6af8e7b1cad 0x3a0c5e385cb0b36 0x23f446288f11b2e)))))) (q (q (q (q (q (w 0x151c3bd4d5f80a2 0x58c0628b9a9caf 0x3a0e462822d046a 0x23cc0e085090809) (w 0x16841ed8e571d0b 0x182c69288c511e2 0x181447d8e83104e 0x183447b86510be2)) (q (w 0x199c02888fd0c9e 0x10d22d0c8ad11ee 0x2a5c5b084a906ae 0x193447d85f11316) (w 0x209447788c31a02 0x1c2272bc8ad0cce 0x2ccc62d843d0952 0xb4c18e88fb152e))) (q (q (w 0x199c41288ef1186 0x1a9c52a8bd29d07 0x95c04289bd17a7 0x3a1e0998827139a) (w 0x261c2a386f11745 0x16c447d8e85152e 0x3a0c743819d064a 0xfbc4768e570c8a)) (q (w 0x133c5e384ef11d6 0x357c47b86670b42 0x23bc2838e811aba 0x224c462882511e2) (w 0x1744456805111fa 0x16863348b608a0f 0x1fec1ad864591da 0xc460b4ba3915a)))) (q (q (q (w 0x224c2838ba2982f 0x2e8e4b488ea8a0f 0x23b46aec6691739 0x35344c54d5f915a) (w 0x17c430288fb1caf 0x4cc5e989689d07 0x193c26788eb17a7 0x23b43348d5f1d06)) (q (w 0x1d1402888fd1126 0x78c6b94e85915a 0x365c2cd85cd104e 0x3a2619b8b849d0f) (w 0x141c7424e8b96ce 0x169c6d683da8a0f 0x5d402380ac9b5b 0x7743124e858f5a))) (q (q (w 0x3a2e7458b609d1b 0x19ca235c46b0c05 0x351447646038d76 0x23b2747c25d0d77) (w 0x22b47208e918cd2 0x26f404282569c83 0x26cc5b8867f03e2 0x23e415588eb0266)) (q (w 0x224c4568e9110ee 0x3562740c5071d02 0x5840b2865302ea 0x34406381a305ca) (w 0xb4616882cb0016 0x5940ba82351ab1 0x2c06880c702c2 0x19442f085e318f6))))) (q (q (q (q (w 0x1fec063c2d10c9e 0x3a04720835506b6 0x22b402888fd1126 0xaac28388f885a3) (w 0x141e43b88930542 0x1d1412e8a0d073d 0x21452745e390ee 0x21dc3a285e3167a)) (q (w 0x23ec3318e828bc7 0xd5447e864f0c0a 0x141c16888ad0bc6 0x2e8a2f1c89300a2) (w 0x23e46f186df0cfe 0x224c16887450bc6 0x107c37f42d190ee 0x3d402b85e388ce))) (q (q (w 0x169426484fd01e2 0x1ca439c8969137a 0x19a419f86e90cfe 0x23ac1f788ed0266) (w 0x23c447788c3178e 0x283626788c5104a 0x11da4e7c123139d 0x28343fd89cf1d22)) (q (w 0x178a4e7c8ad10ee 0x13f407880f500aa 0x5bc1a185a50992 0x1b8c4f7873902da) (w 0x4cc37886f912b2 0xd0c4f985a48bc7 0x3d4335805500ae 0x4cc0b6816f01e2)))) (q (q (q (w 0x19cc1398e848dc7 0x230c0b786e3010a 0x974099882511de 0x1c5413984488dc7) (w 0x1c24359819518b6 0x13f4233841f0d5e 0x295439985a50992 0xe9c37186a712b2)) (q (w 0x23b409986690bc6 0x1fec5e388eb07de 0x273c1ac835b06ae 0x209447888ef1186) (w 0x133c4568877118a 0xd642338c448dc7 0x107c26482f309fa 0x1ccc1d18b25074e))) (q (q (w 0x25642f18a5513d6 0x2cbc33486a70d52 0xfbc476813312d2 0x23bc4618bc711d6) (w 0x133c462882511e2 0x48c3b98e1685e7 0x1d1417987fb06b6 0x141c16886e30faa)) (q (w 0x14447e88771126 0x4dc5b842d1915a 0xfbe302864e85e7 0x193a283c2ab0e49) (w 0x1b8e1c385e385d6 0x34923b9ce6505a1 0x39d44e7c1ed19ea 0xcbc3d685e3104e)))))))))) (q (q (w 0xe3473b83b102f2 0x178e168805111fa 0x48c47686610f19 0x1fec47d83550f1b) (w 0x27ce44987730bc6 0xcb4506c17b15bd 0x35344bd4a4f91da 0x23dc527831f0faa)) (q (w 0x193c32885f11d0e 0x1b8c47d866110ee 0x23b42f187fb0246 0xec4449805111fa) (w 0x178e3b989f305a2 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,564555065922452710034360025104),(17,10847144907794660253719),(20,8596975459854200217740),(21,9187577560622870315190),(30,10330573020586223779857),(40,837769597994115158),(47,128451098641342737766514699),(50,1425454),(54,914334090999971996),(58,16616688715103144019930474951534026758),(59,13651113095330943262770),(72,66524816039961),(89,869298093920854161),(98,8117414157133615882380),(99,626464157735294765016619917465),(100,1139547611231781084),(102,58639839069350577686372486),(125,127558852468871),(129,12215058583),(130,1026919683100868776),(135,6715299453201327546394),(144,15089733908563463725062),(160,12483526811),(161,64080595611984007657504902),(165,7121289987599868624982),(194,74962256293718159898493070),(198,873790146729820294),(199,873792345753075846),(200,873796743799586950),(201,124804368777350),(202,14905419600110310195234),(203,873791246241448070),(204,873793445264703622),(205,873797843311214726),(212,107214464712872),(220,7261830583424573286802588852142120),(221,1468229558448218118),(223,792729753027199111),(226,8966176081197418266670),(231,626472622208523650349258932396),(232,126455515504774),(233,1035927981128999046),(236,576527280340926529),(243,594269253716565678909459382412),(250,2170465435547780508135207559380998),(253,1693488165703123065),(254,136904701657289),(255,2028384577127457100133599765872650),(256,10994736874783114616842),(257,10994736881380184383498),(263,9597616150),(267,1121530463808970968),(268,837765199746654346),(269,1053937981860438154),(270,1053944578930204810),(296,56826413428426639160983694),(307,13577348635934796931113),(333,869298093920878737),(343,14757656497436332810258),(344,282280554095039643588122443794),(345,11289920815357093109778),(351,576511335945879578),(356,837769598330101906),(357,1089973376620331187),(358,1089971177462849682),(359,1089973376486105234),(360,864793395251765334),(367,1067480117562171565),(377,4722776342874684735499),(405,9150666051479267508263),(407,136351657074840),(473,139104932995265),(477,29922832695026112912244742),(482,13872528070709319540789),(483,1288079525166833681),(486,138555110088899),(489,6715299453201394581518),(497,1468220762355195910),(498,194621209362531),(499,127008157278374),(500,111064164450439),(502,616566985867709923647262564412),(503,1139547611231649980),(512,123617277192009961460531234),(514,127008761258150),(515,1139531665762648237),(517,1049431082355728518),(522,1486246156249423882),(525,128656552321162),(532,1139514620849135702),(536,8154384215269987958920),(537,1067447680156934282),(538,18777373921608059592012769921887248418),(557,12470404365078758055954),(558,12470512453668838203410),(559,1414180314733232170),(560,14228807826),(561,16242073746),(562,4722929486155286585373),(565,13724936103172250427444),(571,1441257442465464380),(577,133605831155925),(580,134156727894067),(602,12618090910408166268950),(604,16644776088),(605,819754099772031030),(611,8707921672960638042284),(622,123315045737123898500644930),(628,2028478672963555933725056765018140),(629,123314898221719753516064834),(634,16913244316),(635,133605831188693),(641,194620672491619),(642,194621209395299),(643,4722884429816101527578),(645,12618090910408166268998),(646,16242229475),(647,16242262243),(658,316949224343263288595967336503),(666,136355079839911),(676,4612231017210124443708),(682,13282160193960348950568),(683,13282196226605859799080),(692,1117024664621465768),(693,47832447205390),(694,1117020816129196200),(695,1117024664621220008),(697,73449401725068866288173190),(698,63145347830456800377835441619514777626),(699,119305401016411),(713,4243161012903637884942),(715,56826565873199333472240387547522990146),(716,13429788193594314162220),(718,1117027414004367540),(720,6510092348),(722,1558296054712582203),(726,109412029912708484048576559),(727,1135039063399416012),(728,1080994218401956012),(729,5111781311226231937892171847663784),(730,9298240006267967209642),(733,576527280341049432),(734,113643749955257346238029873),(735,13355951674954057392170),(743,3837386676579804241942),(751,1139547609687883957),(753,9150575954744755740758),(764,34760233285634986286137366),(767,15053083660431359901748),(768,13724936101522781667380),(769,10884029392041627942946),(775,3514711),(779,9150688575525389566132),(780,138555110105300),(781,9298280542513911234761),(782,9298276039463032750258),(790,112736502093620529255030818),(791,9335174030110165246157),(802,5771894844),(804,1139543211708489904),(810,3539072),(821,14351864145614343323654),(822,227052842532886),(823,14499438098204019736582),(824,14647012050793696149510),(825,14315123789751604543522),(826,14942159955973048975366),(827,15089733908562725388294),(828,15089887040847405711394),(829,231450889044006),(830,1089954680828477532),(831,3514655),(832,3547451),(833,1121528813870129327),(835,34348856770753160829398245299835048008448632823842),(836,14647165183078376472610),(837,170161290163813531935665755039884986646562),(838,163421989087055435124835434502),(840,810745251450986582),(841,3318037),(842,14020102025498824769613),(843,3449113),(844,3514649),(845,3547417),(847,3350811),(848,3416349),(849,9335137998015349260457),(850,15237857384421594095630),(854,7121294490094010843182),(855,14942313105852063088706),(856,846779546430816403),(857,14499591248083033849922),(858,3187043),(859,3187015),(860,846779546028261515),(861,5771894832),(863,8412526040113757782109),(864,3186987),(865,2711851),(866,11179569179663431901198),(869,211692274780913678),(870,3547439),(872,3186995),(874,11326598117525976858630),(875,14020628948305098670140),(877,1090003058870198289),(880,3547447),(881,139102986444981),(882,18136064235225958058344462),(885,14020088512500852293692),(886,11695686131284848214050),(887,80273610948709),(893,3547457),(894,14647165200672710262850),(895,2028448957264014187361744988487686),(896,3318099),(897,1035908187906162790),(898,1089951383434608754),(899,1139547610761994428),(900,15052993570294320398402),(901,1080944184179867760),(903,19194404878),(904,3187019),(905,8892199938323725557814),(908,702641815480746012),(910,1099011913835569335),(911,316947410253454002462005059606),(912,19940752691209069401735408180678549551),(914,576493741612089370),(915,2842911),(916,3514715),(918,2515266406971510306941989988876316),(919,788208557455319126),(920,1116972981198831736),(924,3514721),(925,1053922586415644778),(927,1139516821147582617),(930,12215058455),(931,18777373921608059592012762774524723234),(932,11585073225236054728730),(933,30239925411854),(935,2974017),(936,3416427),(937,3481963),(940,114852565094406983399596124),(942,15705358563),(944,3481969),(945,68725987041368),(946,3383667),(947,3416435),(948,3449203),(953,837769598128742486),(955,38690238458685894813351996),(956,136905372827879),(957,70376865300584),(959,1099011912359174291),(960,1288079527045980185),(962,5132066196407620016681475903127746),(963,1441222253865295901),(964,37783396492990289057120281),(965,16175169641),(966,53199192968452319968976925),(967,576509136654090295),(968,1139544311153000629),(969,3473536),(970,1139544312226742453),(971,576493741612023834),(975,132505983885488),(976,238047958712342),(981,134156727894228),(995,684627416971264024),(996,72846340947973834312057026),(1014,2454431560583041301546289728946210),(1015,12765561280206010277917),(1020,1053937981860438171),(1032,1139544858761240749),(1033,869297544366366874),(1035,819735405792378934),(1037,837749804301860922),(1039,864771402066083904),(1040,1035943925054292115),(1041,4949509652879197543757999110463644),(1043,98967590600790),(1045,80273610948698),(1047,80273610948704),(1049,2629760),(1050,3383607),(1052,9187564043226314031257),(1054,70374582861849),(1056,1288079527045947421),(1058,133605831123122),(1060,1135039612953886924),(1062,1135006073687965820),(1063,57128644878783260614418486),(1064,58337386208482036852465718),(1066,846779546028163211),(1067,1360181098931675150),(1069,4612122915974116933661),(1071,1058448728716075162),(1072,8855256846250518388753),(1073,1094503917571096746),(1074,1040455770549117094),(1075,1080963975791517750),(1077,113648325292729778725257302),(1087,869289846577012881),(1096,3440768),(1128,2973824),(1129,15089733922307694616582),(1140,1134987379708313724),(1181,9150675058121249792105),(1194,783705507583754289),(1195,8855301942176215605295),(1196,3383583),(1197,2629919),(1198,21542158358),(1199,1400645325454360590),(1200,2941231),(1201,1117019159009239136),(1202,132506990280809),(1203,1117024659184681049),(1204,157236270161942),(1205,1288165845353037846),(1206,238052857880624),(1207,576496489652731918),(1208,102816283074587),(1209,3449209),(1210,4464621029226359300143),(1211,4722911482203211309104),(1212,102261024579611),(1214,3383599),(1215,121504625598552),(1216,4722911482202741768280),(1217,102266796662930),(1218,2892063),(1219,3383424),(1220,38690090808156164995727385),(1221,70376865300568),(1222,2891904),(1223,6899789433930282745942),(1224,3481959),(1225,4722884455657577693222),(1226,70376865202264),(1227,1080959577744744497),(1228,123623216985055448723996682),(1229,38688024574640084908064806),(1230,15839617219),(1231,8633913992245169733770),(1232,1589841045327085656),(1233,3547423),(1234,1058448728514674830),(1235,11142297321521979711530),(1236,103366642720795),(1237,1116971880479072353),(1238,1094478076094898346),(1239,1441222257086570543),(1240,1080949679992873053),(1241,3506304),(1242,2351232),(1243,2482463),(1244,1288079527045980215),(1245,864770300876431424),(1246,157236270161934),(1247,11142315338119512449038),(1248,8965991420966902775942),(1249,1693419988130209817),(1250,14020088512500382261301),(1251,20334198798),(1252,157233853964302),(1253,869297543963680892),(1254,139104596893867),(1255,9335137971073623384233),(1256,4722659249834732961834),(1257,29058351118),(1258,139104396075240),(1259,1044962122311065775),(1260,1139547611231568050),(1261,1139543212648317130),(1262,4722659249833994534926),(1263,851266649557827642),(1264,1139514622124294230),(1265,4482947370538222625624776283914304),(1266,1139513522008596634),(1267,80273610948694),(1268,2892097),(1269,3449143),(1270,157236001693722),(1271,3383643),(1272,32039338462675541940060166),(1274,3416379),(1275,2213875024314650247182),(1276,105565599572026),(1277,16913006721),(1278,12885958746),(1279,707150362641645626),(1280,3579082729848245289008),(1281,1139531664957218976),(1282,1040432131049119914),(1283,3481903),(1284,38688024574640084908032014),(1285,544999332492353596),(1286,7121168376112117194838),(1287,4722659247085215596566),(1288,1414228693312036890),(1289,2810167),(1290,157783609884694),(1291,16980418780),(1292,3449175),(1293,2810143),(1294,396364600662245398),(1295,3383639),(1296,2547999),(1297,1292563332980850710),(1298,100065961238662),(1299,576486593645559822),(1300,4722830383871055749134),(1301,869298093920985248),(1302,1139516820342284448),(1303,1040432131183337622),(1304,136351656386614),(1305,3416445),(1306,2028466291749516060052333485178886),(1307,14315123807345938333762),(1308,58639839069354977142349958),(1309,16980418748),(1310,68723839205405),(1311,133606032556210),(1312,1139516821147631770),(1313,846779546229497995),(1314,103366643826827),(1315,1094478076094660755),(1316,6899852479376994861102),(1317,1058448728581857446),(1318,1062978718233223343),(1320,1139547611231699122),(1321,1094504467595583658),(1322,3416411),(1323,1094503917571162290),(1324,12765664863547799822362),(1325,1139547611231748312),(1326,1121524407836917846),(1327,16913465473),(1328,16644055153),(1329,16644571265),(1330,136351656714294),(1331,1085473625686253728),(1332,1139543209829310624),(1333,126457260597382),(1334,396364600662237198),(1335,3408000),(1336,1044962120432017583),(1337,1040432130981970062),(1338,1035891143059628115),(1339,1089997560506671187),(1340,70373106745392),(1341,282281160218219458583758716934),(1342,15503745190),(1343,117269494144196338226946082),(1344,1053905541636317280),(1345,10469769243),(1346,136354877939814),(1347,9335174029561080512725),(1348,102816149790859),(1349,216198623187353614),(1350,8590114830),(1351,16644964481),(1352,132505715417264),(1353,136351119515694),(1354,16912711773),(1355,8590467120),(1356,129206173802669),(1357,16174678121),(1358,13873037007705393274968),(1359,94905289007702009469853725),(1360,1441222253865197585),(1361,13356528173640116355114),(1362,16174678185),(1363,864788446912544912),(1364,131951059804250),(1365,563013731270271005),(1366,103366643761203),(1367,1855553423341846616),(1368,131947905597457),(1369,12550840474),(1370,4722659249834732961818),(1371,98967926177878),(1372,16616688732438838669006218255830958086),(1373,2028404384168011861222355525255174),(1374,1085497260689260609),(1375,16175169585),(1376,13651153631026661179442),(1377,810743601982406702),(1378,175934545068097),(1379,15200959387733859500097),(1380,9150422825756194070571),(1381,6272586602632224104499),(1382,129207784136843),(1383,1589841045326987352),(1384,96768768688273),(1385,1139543212648317098),(1386,837732759052410931),(1387,139102985822269),(1388,14942272563556993163270),(1389,131951059804246),(1390,13651108582383788974135),(1391,79172421296214),(1392,79171280035855),(1393,139102986403957),(1394,139100838338653),(1395,139104060407989),(1396,103915594293390),(1397,96218677321870),(1398,1139544861982597307),(1399,576493741612089386),(1400,132506990731465),(1401,16175136817),(1402,138548934877277),(1403,1139544860908855483),(1404,8458366497383761163934009743867930),(1405,109412398870107956040917039),(1406,14020088508102268911676),(1407,3449191),(1408,9150670557827942875336),(1409,136352328163480),(1410,8412710709141372993730),(1411,7084396498901283635258),(1412,13872528070710125060121),(1413,911162558709718156508953706535),(1414,1288079527045734425),(1415,106115020226720),(1416,74960522106096258303393944),(1417,1042418960044743255793500348454),(1418,1094477526070509718),(1419,1094477526070542490),(1420,869297544030929050),(1421,139104060383445),(1422,1035875196986581031),(1423,76473561164692741804105885),(1424,136905573990569),(1425,819750799357165583),(1426,1441222253865295925),(1427,1292603468309823576),(1428,4722803382616940822550),(1429,157236001456153),(1430,1094498968359362743),(1432,68727597850712),(1433,70375254491224),(1434,1139540462862344379),(1435,563003285842837578),(1436,1099011915513651410),(1437,1292566082363932698),(1438,30239925387278),(1439,4722758331775045730318),(1440,175930249584669),(1441,122105197422654854925770786),(1442,1085497268072095913),(1443,13356005721448725102666),(1444,136905372786864),(1445,576529479565541436),(1446,13873392827809613414465),(1447,134702725243050),(1448,157234122432534),(1449,436896997308579865),(1450,12766061198457352929339),(1451,38689205310399632647012378),(1452,70377133318173),(1453,1099011914909311159),(1454,102816485294234),(1455,3121280),(1456,8590467132),(1457,188569935560726),(1458,28723388481),(1459,8590147606),(1460,70374851321878),(1461,157783609982998),(1462,517946396431826966),(1463,38689205305894383349112858),(1464,576493191252230170),(1465,114856844986737211151712316),(1466,132506923172013),(1467,8486412110995305644166),(1468,23018520590),(1469,792729752825897095),(1470,576509136654090262),(1471,576514084724998173),(1472,396364600662482970),(1473,70374851567638),(1474,70372435574806),(1475,1085494518957400233),(1476,576510785921441847),(1477,576508584750628889),(1478,170430141227058),(1479,1058449279075868826),(1480,576529479565672540),(1481,576529478290440221),(1482,127558852821161),(1483,129207784521837),(1484,1139544860908806301),(1485,7158129430352400441490),(1486,12684623937),(1487,576510784042319914),(1488,2515308503280075497729613917339700),(1489,157235934617622),(1490,103375185313602399407587400),(1491,136904701657257),(1492,1085463729074946190),(1493,1044962122311065769),(1494,1121523315976364201),(1495,127008760971399),(1496,98967590600800),(1497,544983389170769934),(1498,12655605966224877092929),(1499,1085473625619144864),(1500,252561531298705554139634548742),(1501,157240565358647),(1502,1085496718383251629),(1503,14564352146),(1504,103366642786331),(1505,106115489857585),(1506,8486322025257252274310),(1507,9335079443521531822237),(1508,71032915207958055708082318),(1509,13466573562360965169186),(1510,1139544860908757171),(1511,32039338462675541940101126),(1512,1103485275349622938),(1513,73753440915803519813378070),(1514,1085473625686147217),(1515,1094478076094881962),(1516,1139516821147566234),(1517,1139544311555596466),(1518,127558852821063),(1519,869298093987963025),(1520,4722803382616941142076),(1521,720655664502865969),(1522,76473450479740094625972418),(1523,170436315242518),(1524,846779545692643467),(1525,96768768655505),(1526,68723839295536),(1527,70729097265498520244568235),(1528,1135039063264878779),(1529,1058449279075852442),(1530,1058452027854921882),(1531,96723400612533925896192065),(1532,1139547611097555175),(1533,8560329705972183711912),(1534,8929061901822569136274),(1535,297140974714950986839901093940),(1536,1540294300318351379),(1537,75264524651118265860980930),(1538,7121294492848293650486),(1539,9187505488733100589209),(1540,1441222257891876923),(1541,9335169527061300076717),(1542,1139544860908806325),(1543,1139547609687875765),(1544,8929070911221921120426),(1545,576524531696156754),(1546,16175136937),(1547,1049465169229701263),(1548,842273746773524627),(1549,842273747780214938),(1550,10402922518),(1551,8966176069101918019757),(1552,1139547611097555113),(1553,819735406262214710),(1554,12064621030353373036610),(1555,1121529913046163637),(1556,1040428282691272873),(1557,7121294495598012334134),(1558,139104597278893),(1559,851282596369686674),(1560,157233853972505),(1561,1094478076094898330),(1562,1121529911972421813),(1563,175930249584693),(1564,103366643761299),(1565,1139544862318100653),(1566,122406174359336165880971270),(1567,8744535893397986181256),(1568,626472924403071551763662782617),(1569,8670987639222433071242),(1571,32040223946946570214768650),(1572,9335133471323024957615),(1573,132506990387373),(1574,7121262966551658831926),(1575,106114416058422),(1576,1139544861915447469),(1577,132506990256273),(1578,132506923147409),(1579,157236269916174),(1580,121509726724252),(1581,123616834470152191827386402),(1582,13208413748962376736809),(1583,1139516821147631786),(1584,157236001693710),(1585,127006881923177),(1586,4237315833064303522959802078134545244209348674),(1587,34712091304462774460099080442617871615343930703938),(1588,1121529913046376658),(1589,132506990420141),(1590,18943527341843943880276972752645275665),(1591,1094477525197996179),(1592,132506990420143),(1593,916151800326586246175534833719),(1594,1103514961828012178),(1595,132506990272685),(1596,1950085030084952078),(1597,8966135548799832473746),(1598,7158124910807975280774),(1599,1053944573828915243),(1600,1139544860371943580),(1601,111829918476942290041921591),(1602,1878064824006098994),(1603,576487143736950822),(1604,1396179110363324454),(1605,127008760782983),(1606,15532735039543343734888),(1607,13577853047339735679024),(1608,1035927976296177703),(1609,1098993769745629280),(1610,1121528813870399654),(1611,11585118260682304167978),(1612,136905372827849),(1613,1139547611231699156),(1614,9335174031210683580598),(1615,129207784546474),(1616,8929021365024385925136),(1617,864759854442152000),(1618,1540279456911474743),(1619,175929444278319),(1620,702630267789516861),(1621,1085496717980573866),(1622,8929034874177625145458),(1623,8412584591307564245134),(1624,819738703655862298),(1625,564559297937638673671957897362),(1626,837768498281513018),(1627,8412526042313250930856),(1628,54408008332827574003646598),(1629,7158183480145401471146),(1630,7158183480145401471149),(1631,127008760971335),(1632,9335169527061367193780),(1633,864790096045736000),(1634,58035339234529919429312576),(1635,105562780868672),(1636,824256600088977543),(1637,1135043461848514738),(1638,1085464278965002382),(1639,102816283992218),(1640,136352328212647),(1641,8523143442064859005063),(1642,1067455927970799786),(1643,1094503917571063974),(1644,1094503917638443174),(1645,1080969473349656640),(1646,12550840490),(1647,96768768688297),(1648,11745444009),(1649,76473487157030168680571050),(1650,14832787602),(1651,76473708765660331235451051),(1652,6862977020473640075402),(1653,139104395583661),(1654,1139539913509134509),(1655,1139539913509036205),(1656,842269349196808334),(1657,837755298839748666),(1658,1139543212648366256),(1659,544755279439118145865691332752),(1660,9297978721614351261750),(1661,8929070911221920907410),(1662,1090003060883603553),(1663,9298248963432396005392),(1664,1139547611231781052),(1665,8486321992267675230262),(1666,9335151511563211866284),(1667,626471413208682846405227020459),(1668,576496490391142429),(1669,6494015110253986848910),(1670,1058470170803527855),(1671,129205167055017),(1672,9298276039463032807571),(1673,73146875099735434166681735),(1674,9335133493863080435884),(1675,1040428282691043463),(1676,1040455770549117063),(1677,792729753027223687),(1678,96768768532615),(1679,1085496717980590253),(1680,130303873360038),(1681,70729023428980979902275750),(1682,128655344132265),(1683,111225898316026438285582384),(1684,65289410570967669760229521),(1685,1121528814205984944),(1686,1139547610761617589),(1687,1896078671618916402),(1688,8633918499143869104299),(1689,53332488683585),(1690,136905372336297),(1691,1139544862318485692),(1692,9003105586046356045980),(1693,1139544860908757149),(1694,13355929156955920621615),(1695,1121523315976298665),(1696,653100020690649137),(1697,16174784685),(1698,6510092336),(1699,9150404799260976144438),(1700,74959009283906837427200087),(1701,10201538649),(1702,16644243545),(1703,1085496714558021774),(1704,1053925882802675799),(1705,1089954680358510679),(1706,96768768655499),(1707,9150449805020680085568),(1709,128104850071694),(1710,12684369985),(1711,12886450262),(1712,16711983256),(1713,7121262966551994310710),(1714,16617053857906804222925970537476907014),(1715,14564303000),(1716,1441220608355999797),(1717,175928370536508),(1718,13208386729564038815782),(1719,837755298705260571),(1720,1932114615396434008),(1721,8744810635517526139046),(1722,68915892985501815422681256),(1723,4929100957977402469016370397888576),(1724,224308023345251),(1725,869295345074798638),(1726,16175112368),(1727,8892384588107202551974),(1728,9150666051479267508390),(1729,1040432130981437511),(1730,9298276032309361516649),(1731,4746653355894328173782950527434919),(1732,17115838912022541379696567684838801414),(1733,4624869764775942602002249773301894),(1734,9150611980242568675448),(1735,1116991675178483832),(1736,1540364119910842390),(1737,1135040155125456982),(1738,9150670528137773056152),(1739,139104395591853),(1740,85772310077578),(1741,792729751416569992),(1742,68915893012529460567990440),(1743,846779546565165223),(1744,132502896615595),(1745,70729097265498520043225259),(1746,9335137998014611202235),(1747,9298276039463032807607),(1748,1139543211641372845),(1749,13651113095330339184727),(1750,626470506403817828721353949353),(1751,76473708765689468830515373),(1752,1067456478330634413),(1753,76171477310752275358351477),(1754,465521978805671028006778527883),(1755,124806650757288),(1756,103366643826731),(1757,8412557571359201657000),(1758,564559297457987292910505246854),(1759,9298249016208954138736),(1760,12618090910408166268953),(1761,13872528070710125273191),(1762,8670843516337842946223),(1763,1040456322049695886),(1764,1094498966211616915),(1765,68915671624569631903293594),(1766,1139542662825083061),(1767,103367622207080622914215958),(1768,824254950485901447),(1769,851276548451647627),(1770,626472622208523650349258932401),(1771,9298240006267967250602),(1772,601692661014597148005957599258),(1773,132506654736553),(1774,132506654875817),(1775,8671010152272834715817),(1776,576527279267217495),(1777,1396179110363324438),(1778,1022419931495760042),(1779,136904432951468),(1780,136904432869548),(1781,1139513522210095258),(1782,810742502202212376),(1783,1053941280395296874),(1784,846779546028318867),(1785,68915929865476964667949194),(1786,564557786411420262863350186122),(1787,76171477315255875388407976),(1788,10469466139),(1789,157240632238094),(1790,75264524642109965081100456),(1791,614088988508833439255334617135),(1792,1974501),(1793,102264782405655),(1794,3357573160184586780689),(1795,1035926881885814886),(1796,8929251051358054056050),(1797,9150620988537844391975),(1798,3948013091778749390865),(1799,599233706487747262475506417711),(1800,13087752347),(1801,4612194984566090121258),(1802,170430141227046),(1803,1288061932712206361),(1804,1139544311555645621),(1805,1360181098931675174),(1806,11806492730053185994799),(1807,11437247068317056983059),(1808,134703060787329),(1809,626470506366937860170722066589),(1810,623985859804967667872587481233),(1811,70374583099418),(1812,122406174417886808991981574),(1813,576496489585623057),(1814,16711983320),(1815,824257149912080554),(1816,6936818045462236225706),(1817,869298093786661009),(1818,102157404975764845696868370),(1819,563012083009732650),(1820,96768768688267),(1821,7707793551371443539972945437532246),(1822,8633913992245169700999),(1823,117570471193471488425607174),(1824,12885606460),(1825,8389140539),(1826,9187573052624927580329),(1827,85767678812187),(1828,105561505579067),(1829,1121490876490784854),(1830,15680817926927519858730),(1831,9664602198),(1832,1085466478122491990),(1833,70377133318203),(1834,132506923163821),(1835,1116976279062519924),(1836,8892366571509669814442),(1837,1950121864529895462),(1838,11879317569),(1839,133605830836370),(1840,1396207697397170198),(1841,1085473625686270112),(1843,8855306447427191185494),(1844,869298643206905942),(1845,8658067542),(1846,136902151159831),(1847,869293695672983638),(1848,869291495643095126),(1849,96768768655375),(1852,7584006161),(1853,132506654941360),(1854,117570471175457089647689738),(1855,11879063617),(1859,626470506403628659943610376278),(1860,4722641234886199042070),(1861,576496490391199766),(1862,13872528070710124748841),(1863,11878973505)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076580,get4 s2076580 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076580 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23ea4bdc65f1b85 0xd541c687fb0f1a 0x1dcc02888fd1126 0x268c5d1478d85a2) (w 0x1d146a684fd0e7a 0x23ec4768661099e 0x1eb46cb8ab093e7 0xc6418f817b104e)) (q (w 0x224c3c683b113e6 0x1dcc168805111fa 0x209a2f1c8ed0bc6 0xe1c1c587738642) (w 0xb4402888fd0bc6 0x27ce1c588268f1b 0x293e47683b31ccd 0x2b42558c17915bd))) (q (q (w 0x43c47c8605139a 0x2ac43fd817d0246 0xc8418d8323104e 0x23b4527878d0762) (w 0x178c1d988f71126 0x14602888fd05a2 0x1b5a087ce4911f9 0xb46529802b0b1a)) (q (w 0x190a087c10f1125 0xfd42ab45e389aa 0x1c922abc52d0a62 0x195437082a91c3e) (w 0x2a4421783da8daf 0x1424168478d8b96 0x293e14b85cc85a3 0xd04548c13311d5)))) (q (q (q (w 0x14b42fd868a9563 0x6d431f8643138a 0x162c479858d09fe 0x7c40f988630b12) (w 0x20944618b551562 0x23ec42c88770cb6 0x195434089b30e52 0x224457f89870f06)) (q (w 0x1a2e47e88ed0cb6 0x9740458bdf0f59 0x23cc0da82430492 0x2716028885910ee) (w 0x118423f84f702c9 0x2c035806318f6 0x14428488631886 0x6d419a82f495a3))) (q (q (w 0x2d5456888f3138a 0x43c028885910ee 0x23f41b287fb06aa 0x6b417a49c59126) (w 0x1444e2868a965f 0x1b8436689b30e52 0x23f4476865b0caa 0x5a417c468b9126)) (q (w 0x7e455849c58492 0x2f0c1214ab191ea 0x2dc25d1c35503f2 0x1f525e1c12b0552) (w 0x26fc4e4825d1ce2 0x195436689b30cfe 0x2f7e1b287fb0cb6 0x19cc0bc81ad1745))))) (q (q (q (q (w 0x23c045866b0f5a 0x1fec5e18bdf011a 0x325c558836506c6 0x230c34588f503f2) (w 0x216443b882511de 0x1a04366810f00a2 0x23f4476865b0caa 0x5a417d468b9126)) (q (w 0x6b41dd4ba38492 0x4bc1b18ba30366 0x325c5e18b71067a 0x195434086e10d9a) (w 0x18fc2c685868777 0x32225efc9870f06 0x140c3a18679035a 0x15c45ef83610a4a))) (q (q (w 0x1954370882511de 0xeec0f981f109fe 0x7e447a43618556 0x31cc15583bb06c2) (w 0x1da434588f91b26 0x216443b88fb1122 0x23b432d889300a2 0x774296436191fa)) (q (w 0x19ac3a186730a0a 0x924046808f0cee 0x2b421ddc1b50486 0x5ca292c89316aa) (w 0x1494479468b85e2 0xd941b187fb0776 0x15c4548834106aa 0x216441288ef1186)))) (q (q (q (w 0x1ca45e185d100a2 0x224457f86cd1366 0x196c32a8681192e 0xeee44988fd10ee) (w 0x149643b8e6d05f1 0x4bc046868b16e1 0x6cc0d686730cd6 0xeec55883630a4a)) (q (w 0x19fc3708681192e 0x230c4d986551786 0x216443b882511de 0x196c087889300a2) (w 0x4ac71f43bb91fa 0xbd419d816e8a4b 0x195437089b30cfe 0x1a2e476865b036a))) (q (q (w 0x14b4298854f07c5 0x1d043868ab90a0a 0x2a4433a866f067e 0x6d436b868b011e) (w 0x23bc46182d111e6 0x7c42e88877104a 0x7e447a81f303ee 0x261c3c186550d02)) (q (w 0x23b432d889115fe 0x5bc11f82f485a3 0x1b841688339066a 0x21dc4d986550cfe) (w 0x23b41dd88fd0cb6 0xb4602888591126 0x6b41ddc5250ce5 0x325c5d183630366)))))) (q (q (q (q (q (w 0x1b843668b71067a 0x1d221b1c6550d02 0x196c32a86811522 0x5bc11f8c8887c7) (w 0x1b841b183e30672 0xaac4d986550cfe 0x196c1b082d111f2 0x209447788c311da)) (q (w 0x23f4028885910ee 0x3c473e42d19126 0xd8e282855686c3 0x7dc0d981ad1571) (w 0xa345ba43e383e6 0x14c60fc8aee8a0b 0x2ae433b8d7918b9 0x166c2e5454f8552))) (q (q (w 0x1a2e67a88f68aaf 0x11ae2ec846b0bb9 0x19e435a87710a06 0x142464e46d78ce6) (w 0x98c0468ab89563 0xcd41248243003a 0x1b84568c2f505f2 0x19a40da86550d9a)) (q (w 0x230c5684aef86b2 0x2b461ac882511de 0x14242f381fb0a75 0x166413589be83f7) (w 0x15f42bc842300ae 0xcd455c81fb11ea 0x19e43ad88c30542 0xd5c412835911de)))) (q (q (q (w 0x18ac0638d4c96ab 0x14ec2028545178e 0x2314478850903f6 0x1fec1aa88ed0cd2) (w 0x22b44498e4106b6 0x30f2202c2d111f6 0x7e42be8b7100b6 0x2d545c2840511ea)) (q (w 0x65433986b507ca 0x2b440d581b3035a 0x1d4436686e112e6 0x174453786551122) (w 0x23cc1ab83590cd2 0x22b472088fb15de 0x2164168863711da 0x2094449887700a2))) (q (q (w 0xbca202c8c311de 0x2f422d867503ee 0x1d9c2ec85dd0bea 0x2dc2179c70114de) (w 0xbcc28181f90a4a 0x6cc0ca86730d6a 0x2e143708c89165e 0x101447c82ab0caa)) (q (w 0x209447788c315de 0x19a4028885910ee 0x39041ab835911da 0x101647d88ad1126) (w 0x23dc22dc26b1a89 0x1eac3ae859b0e03 0x181468083ef09da 0x23e2568c52311da))))) (q (q (q (q (w 0x1b845688aef9912 0x23b433481b50caa 0x2b461ad87fb06aa 0x23d469e8d710ea9) (w 0x18d427f85090932 0x13b45e3855f0f56 0x34041f7858d099e 0x19a446288f10c0a)) (q (w 0x23aa3aac8f311da 0x4d44754b55826e 0x7e45b88b550cea 0x1ad43b8846b0a06) (w 0x6b40ca86730cf2 0x1d9c3708c890366 0x23e41558a6f0caa 0x23bc4618ad10eaa))) (q (q (w 0x23b43348637104a 0x1fec1ab835906aa 0x3904202861f06b6 0x216443b8893115a) (w 0xd02202c2d100a2 0x2b460da89c5938a 0x9742a285470d15 0x7401282470a5e)) (q (w 0x7dc0f9854f05f2 0x23bc46188f515a2 0x2712012c1b5104a 0x6d417a452f83f2) (w 0x153c15580248a9f 0x1b343708aff0a5e 0x29bc32a889113ea 0xe1c4f94025836a)))) (q (q (q (w 0x103c26688ea8a9f 0x27140f8833b10c6 0x1ca415085ef0896 0x14bc47a85091366) (w 0x1b8453789f50d9a 0x198401288f30caa 0x198432a86e105ea 0x194471188f68677)) (q (w 0xf9469e858d0b22 0x2d5433a8ab90e82 0xd0447a8e47071a 0xa8415483e303f6) (w 0x209447888ef1186 0x6ac47985d1118a 0x23da297c1ad0366 0x2b4c2c685450b86))) (q (q (w 0x16462848a530a76 0xcf447a81f10472 0xcec0d5852f0a62 0x1d444fa802511e6) (w 0x1d7c448897314de 0x176219dc661130e 0x1d040ca85030bee 0x14bc09586748a5f)) (q (w 0x7dc0f98c890366 0x1d24298833d165e 0x1b8419d88f90556 0x29bc32a89f50ece) (w 0x209447788c3004a 0x14442c88771126 0x23ec330840505a2 0x7455c402591da))))))) (q (q (q (q (q (q (w 0x23bc46182f9011a 0x168c3ae412b904a 0x209c1508d0114a2 0xc6c19082f50a9e) (w 0x195437081b50a46 0x19543708aef10ee 0x23dc3328877036a 0xe2c6f3433b8766)) (q (w 0x34f42c68d008a9f 0x1e12345c4ff0a9e 0x218e1e883d509ee 0x17944e2c0d51305) (w 0xcf437387530d16 0x23d40fc86050542 0x216444982d11562 0x234434549f380a2))) (q (q (w 0x2ac447a89f314a2 0x23cc1d988f70cca 0xb4447684050676 0x94449805110b2) (w 0x2b4672d865493e7 0x168c6f34aef8cca 0x17642f8854f0c9a 0x323a2a7c8f509fe)) (q (w 0x153c2c3853b0b1a 0x7c457781ab0472 0x1d9c3af88f5067a 0x29bc4c3853113ea) (w 0x23cc4f988f90556 0x216443b88930676 0xecc47b866500a2 0x23b420282d1004a)))) (q (q (q (w 0xcee0478e28804b 0x153e11181f30485 0x18ac3b784a90c01 0x2340ee86750c4a) (w 0x90c17c801d0256 0xa8c15483350492 0x174431b88251186 0x25cc47688fb0cc2)) (q (w 0x1b8417a81b50a9e 0x198432a88910d9a 0x4ae0da88ed11f6 0x1dbe2d1831b0ee5) (w 0x68c164c0d50591 0x16c62d88a510bca 0xfbc217876f0eba 0x4ac1d986051a02))) (q (q (w 0xd5420282d11126 0x216443b8523004a 0x1984568412b80a2 0x2bbc47b476f91f6) (w 0x4ac47c876f0766 0x216443b8893036a 0x101447682d100a2 0x23ac02b84cc8257)) (q (w 0x112c31281dd1572 0x14242f385ef0be2 0x1ca441288ef1186 0xa8444889731366) (w 0x1b8417c801d0486 0x14442c824910ee 0x1dce44986550d9a 0x193455c85f11d19))))) (q (q (q (q (w 0x34f42be858d00ae 0xf9419d874093e7 0x743b988f513e6 0xcd4124824305f2) (w 0x23bc46182a9066e 0x29bc3a88355104a 0x153c44889730dc2 0x23ec33086550d9a)) (q (w 0x4ac479876f11f2 0x14442c88ed004a 0xbd4168889310ee 0x198432a86e110ee) (w 0x29ea2a7c8ed11f6 0x26fc2bd8d3d00ae 0x16f2112c223044a 0x19342cc89bf0be2))) (q (q (w 0x15f42c6842300ae 0x1ad43ad83e51a7a 0x89455c86730cf2 0xaa419a81fb11ea) (w 0x23bc46182a10546 0x23cc1aa8637104a 0x17440d681b30356 0x896305864e83f7)) (q (w 0x23d2151ca9116e1 0x7c40fc82390b22 0x1d4447981fb0546 0x25cc32a86cd14de) (w 0x6ac4c3875f1122 0x14bc097867483f7 0x5a405c82450446 0x1d9c41288ef1186)))) (q (q (q (w 0x2dc432a86cd14de 0x15c474486610556 0xa8e33082ab16e2 0x262c2ed84a91c69) (w 0x88c38d867305ba 0x2e44df86770cd6 0x23bc4618de302d2 0x1b345378767104a)) (q (w 0xaac33086550dc2 0x2dc415188f516aa 0x2e647c82ab0cc2 0x176c3a185f70cf1) (w 0x14bc17980bd0a06 0x19d40b98a6f0ece 0x7cc19c823f0a5e 0xaac05c81f903ee))) (q (q (w 0x6cc0d681fb11f2 0x29bc33f87670a9e 0x230c47d86611366 0x21dc449882511de) (w 0x23b4168805110b2 0x23d205cc12b004a 0x23e45588a510d16 0x7ee43b82a10556)) (q (w 0x23d4217868b0b61 0x2ac43028d0107de 0xd5402888591126 0x101416883b3004a) (w 0xa8e09588f30172 0x199432a86e105e9 0x2dc47368e8885e7 0x29bc3a881fb10ee)))))) (q (q (q (q (q (w 0x2f46f1433991e6 0x176c28187430cee 0x7cc36b82dd0bb2 0x6b419c81f903ee) (w 0xa8c47c82f30366 0x1d443b386e103f6 0x23bc4618a6f0caa 0x18dc43b8893104a)) (q (w 0x4ac30f88f3004a 0x23dc332805110b2 0x101416880b90766 0x12043c6402591da) (w 0x2e64db824480a3 0x284426a813315f1 0xc54413412b8266 0x159441341f78616))) (q (q (w 0x89c118858883f7 0x17342d58c028547 0x28cc5b942d18b96 0xa54147882685e7) (w 0xf9603e80aa8673 0x273a202c2e70c99 0xbac2024503850a 0x23ec6a68b4c880b)) (q (w 0x19a44c387750de2 0x3a1c2e5452f91da 0x97429783090a9f 0x19a44c386f1074e) (w 0x17722c8c02511da 0x164447b45ab8a02 0x153a2c8c10f115a 0x23dc012830b1ca2)))) (q (q (q (w 0x25fa2a7c10f0b22 0xb9c184864f1a9a 0x23b4334802505d6 0x1dd434383a68b23) (w 0x13aa2d8c6690de2 0x9d413883570cf2 0x1dd41d383a30c56 0x23cc2a389870de2)) (q (w 0x224c41288ef1186 0x13ae47d88ed0cd2 0x209c18980910fa9 0x72412982090b22) (w 0x23ec747889309d6 0x3f44f34091804a 0x17841828cc909d7 0x143c58182290c9a))) (q (q (w 0x94c6b98d81043a 0x9469281c91aaa 0xd5c30181b88b23 0xe8c280827504e2) (w 0x1bc42d88aff074e 0x23cc2a389871122 0x94177882511de 0x6e644988fb0cd2)) (q (w 0x23d40dc8e8f0b21 0x18dc47688ad0122 0x21642a785b7021e 0x6e63488ade8123) (w 0x34042c8c43715d1 0x16c62d182090b12 0x16c4286843714e5 0x168c10485870b12))))) (q (q (q (q (w 0x38ba2d8c02503ee 0x16f63028a51139a 0x1dc423583350b7d 0xe9c1d18b2518b6) (w 0x29bc37887510ece 0x16f447c8501130e 0x187c31b882511de 0x19a401281f71cba)) (q (w 0x23d4479875d1126 0x6e43978258866b 0x9418583350392 0x21642a780910b62) (w 0x24608788ad11da 0x6e62cd8e7f0b95 0x26ba19ac1ed1755 0x6e447b846b9066))) (q (q (w 0x43c45688ed0cd2 0x7a44ea41b98122 0x16c615c8bda8a9f 0x1aea2dec55d13a9) (w 0x342a2dfc8f704d6 0x22c3d6829502ea 0x34244df87fb010a 0x224c33486550d9a)) (q (w 0x18ac23886008c07 0x1dc454d84718c4a 0x97c1d183570cf2 0x209c0ea860304ba) (w 0x1bc431b882511de 0x224c33489870eea 0x22c3d646038ba2 0x97414789bf0d0f)))) (q (q (q (w 0x195436685a90b96 0x16c4301468b9126 0x2f2c2cc4603804a 0x163455f8a968d6b) (w 0x180c47c85011a7a 0x23cc47d852f0d16 0x19a44498a6f0ea2 0x26bc47b460391da)) (q (w 0x261c37886030d17 0x23d447686690eba 0x15f421185988c07 0x1d063a8872f9a7a) (w 0xcf41a081270561 0x1b9c3a9872e824f 0x13fc3fd875b024e 0xb4c2d8838f0cf2))) (q (q (w 0x94177882511de 0x174444981f90c6e 0x193c2d38b04824f 0x183409385e90c9a) (w 0x23c46ed88270572 0x39ec2db8025118a 0x169c30583da824f 0x1fec5e386510c9e)) (q (w 0x2314478835506b6 0xac46cb81268563 0x224a093ce7b1126 0x3740b042b19c8e) (w 0x10a45e381750b63 0xd04413811d0562 0x7e446288f11bb6 0x92373ce7b1126)))))))) (q (q (q (q (q (q (q (w 0xac41a0472f8612 0x10a644983550852 0x1f45e3817502c5 0xd04373811d0562) (w 0x224c0fc88c511e2 0x121c2ce42b19cf6 0x16a403e8b1f02ce 0x2f1c0ba872f104e)) (q (w 0x10a4158835b0ff6 0x19542978681170e 0x1eb473d81270a1e 0x974134826304be) (w 0x9446288f10d76 0x23d40fc88ed0cd2 0x29e2093c6031126 0x103c21d416784d6))) (q (q (w 0x6e409387008563 0x24408788ed115a 0x7dc1178556824f 0x6e62cd80251a02) (w 0x1bc10c82271b2d 0x6e42868ad30b0a 0x9742ab41b98b36 0x6e611b81b88433)) (q (w 0x10a63028c3b03ed 0x90c21181af0d69 0x1d445038d3d0afa 0x23e42808a6f0f26) (w 0xd541ac83570852 0x9441288ef14f2 0x224c0fc85b70c6e 0x294415089d0835f)))) (q (q (q (w 0x1d6c2cc42439126 0x34f42be86790846 0x29bc2988751054e 0x23bc12188f90a02) (w 0x7e42db8637104a 0x6bc12f82631126 0x14043a08a6e8487 0x19e4214875b11f2)) (q (w 0x97c121835506ae 0x1d740fc81af04c6 0x23bc47981b911ea 0x19a40128893104a) (w 0x2fe40d7c5b70c6e 0x16a46ed88268373 0xc2c53c825d1a56 0x16a43bc4243804a))) (q (q (w 0x143c5d68827054f 0xd541ad87fb0eaa 0x148c18581b90486 0x23b43348893035e) (w 0x43c09385bf004a 0x3412048c091115a 0x1d442be410f8c26 0x6be280812794de)) (q (w 0x2d0a0dcc4cf0c95 0x218c3d542438676 0x121e17a888a8853 0x2f82297cca31181) (w 0x1d8c43c459986aa 0xd3c15082f50b3b 0x1b8412c81ab0b32 0xaca2dfc4fd0e7a))))) (q (q (q (q (w 0x385443846038daa 0x121a35dc73d0dc2 0x16642df834f0542 0x1b8412c81ab0d76) (w 0xe9a243c4fd0e7a 0x19fc3788c610142 0x21e470a86df106a 0x12fc6524599915e)) (q (w 0x19fc30789ed0b7f 0x13544458e150dbe 0x135448646d58b32 0x121a380c9530dcf) (w 0x121e12c81ab0daa 0x1dd41d1863b0c4d 0x252c13b8a788e5f 0xdec6c68d5b0b9a))) (q (q (w 0x1d0612b820506aa 0x12ea3aacc1d069d 0x37c40ca82bb03aa 0x2f841aa836b069e) (w 0x2c409880f70cea 0x21e440b816f02e2 0x268c43e881510e6 0x13f439e86fb1ad2)) (q (w 0x274544808518c2 0xaee27e873d1346 0x268c15d8c6110e1 0xaee04284fd0e7a) (w 0x15ac4ac82a1158d 0x22bc43c875b98c2 0x2144fd82bb09aa 0xdec1bf84ba8577)))) (q (q (q (w 0x23043ad888a8edf 0xaee04289fb0576 0x256439986e709f9 0x1b9e4a9888918c2) (w 0x31843adc4d5164d 0x23a44ff88170ee7 0xaec09e813b013a 0x2144fd83330dce)) (q (w 0x1bc44ac8c608577 0x2a843b988ae8dcf 0x27ec2ce87738dce 0x22c3b9478d8116) (w 0x9a40458b3e8ee7 0x1e34460888b136f 0x114c2ed478d93f6 0x1a7c0608138939f))) (q (q (w 0x1c2404389ed194a 0x138426a8445118e 0x189c27e851508e6 0x287c4b987390c56) (w 0x1bd437c86e712b2 0x167465183a70de2 0x1a7e12e81470666 0x329427e84bf121d)) (q (w 0x256450f873913da 0x222c1d386f10df2 0x1a7e12e869f1182 0x1cf2373cad90329) (w 0x243426a84fd12da 0x97434f88bf12a6 0x9060d582408d3f 0x372a4e8c21117d1)))))) (q (q (q (q (q (w 0x13f214cc299044e 0x189c1d189d58c76 0x25cc378873313e7 0x27ca508c6a912b2) (w 0x20d439c86f10eea 0x17f415949f38dbe 0xd5436985491416 0xa8405f834f0002)) (q (w 0xbdc08e8053003e 0x3e463089ed1c2a 0xccc3d18a1113e6 0x1f043ce87a913f6) (w 0x1eba53dc4a10f4e 0x27b44434a918ec6 0x2d5c22584530bd2 0x166650885990daa))) (q (q (w 0x22244f68a211c29 0x78419482eb0b32 0x96408e83490356 0x19415d848704ae) (w 0x16664fd869f0f1a 0x1bc43578c370329 0x256421f826f04e6 0x27b2510cc61167e)) (q (w 0x47436f8a9b8cfe 0x33441a78ac79c2a 0x24c412c87410356 0x24bc4718a208e83) (w 0x25645dd4a21908e 0xe9c19486f11566 0x2a4a568c25d03ca 0x214568808b0e82)))) (q (q (q (w 0x127c24d8a311442 0x16664fd85990942 0x96424381ab158d 0x2b443c6886d0576) (w 0x16644a9888b0942 0x1b5427e448793f6 0xaec12c81ab0d76 0x12843b9869f10a6)) (q (w 0x121c46088bf10e2 0x1efa15dc9fb0302 0x32e215dc2bb14f6 0x94c12c8205013a) (w 0x24b2243ca891832 0x6a46db8c7d1a22 0xdfc1278df50a92 0x71c1a7835306aa))) (q (q (w 0x1666544848705fa 0x71c10281a918f9 0x5bc042848704ae 0x166408e813d0276) (w 0x9fc4a444879422 0x166660c8b15195a 0x71c12589ff06a5 0x17cc26a859905fa)) (q (w 0x1ce431384fd088e 0xe9c37a86f912e6 0x121e243833304ba 0x189c27e863b14f1) (w 0x1bd437c89730e72 0x121c0328269074e 0x38c2243c18113f6 0x166665b820506fe))))) (q (q (q (q (w 0x1c006818d0609 0x6366dd81a90022 0x166413f84471299 0xa642e64599926a) (w 0x111c08e8545129a 0x25644b9816f0c56 0x22c1d386f10dea 0x6342cc806504d2)) (q (w 0x27ec2508487126a 0x27412d42998302 0x81451c81c7090f 0x8ac0b2459986fe) (w 0x5bc08e863b9b96 0x22c1d386f112b2 0xdfc2cc806504d2 0xa6449888e51b1e))) (q (q (w 0x207a34fc18113f6 0x37c44e885990012 0xdfc31d46bb86fe 0x5bc3ad88ae8c77) (w 0x194045863b023a 0x22fc66184a10d76 0x60434f88b51182 0x12843b1469f93f6)) (q (w 0x454089869e8d77 0xaee15d83090626 0x1f043df84a11521 0x5241d142bb8576) (w 0x1ce437889ed09fa 0x1a7e36f88350cfe 0xd3c1a982290731 0x9742e6894c8dab)))) (q (q (q (w 0x18ac1d385450b82 0x1aa44ac89730de2 0x49448745c182da 0x222c40780f90b82) (w 0x1d06420890c8b83 0x9ac39a82f31109 0xdb442d84fd04ba 0xbce25087f109ca)) (q (w 0x4e6338869d0271 0x6cc04680bf0ec6 0x5c40b687f70fd6 0x27cc2328e1505ee) (w 0x128417980f91422 0xbce19984a10b82 0x8cc2e0c22d06a1 0x2cca34ec5cb0ce3))) (q (q (w 0x1d6e2508a9513f6 0x22fc4a98b591019 0xaec0ba87738eb6 0x112c65242bb93f6) (w 0x1bc42f88a1f0bd2 0x15241d18a0b1236 0x2aea2a4c34f06aa 0x35a4060836b04e6)) (q (w 0x27b465283a3074e 0x22433f860f0de2 0x15ac36f8835010e 0x24442a482a105ee) (w 0x1e3607c88cb105a 0x96442dc25d14f1 0x21404581ab1526 0x256441a8c611c2a))))))) (q (q (q (q (q (q (w 0xd3c1aa83a30de2 0x9cc37388fe90db 0xe8c1d38d6906d6 0x22433f86f113da) (w 0xbdc2b586df106a 0x3e4465882d1222 0xa84436878c8dcf 0x1b9e48e891f0dce)) (q (w 0x9743c6c09d04b1 0xe9c0d5806510db 0x27ac3788e151542 0x27b441786a912b2) (w 0x1b9c08e813d0276 0x1b9e45889fb10f6 0xdec1bf83131761 0x18ec5d849f3869e))) (q (q (w 0xad448981150626 0x256c0b7463b93e6 0x21740458aa113e7 0xc4c1848bb10b32) (w 0x27ec373863b023a 0xaec3d888cd1162 0x139c375463b8302 0x127425282b30e12)) (q (w 0x1b542a486d305a6 0x47c09082a10002 0xbdc029801f023a 0x28cc63089ed1c2a) (w 0x1bc43798959106a 0xccc43d80f91682 0x232c416891113f6 0x22c43ff836d123a)))) (q (q (q (w 0x27ec5ac449d923e 0x129648f88b10ffe 0xaee15d863b02ea 0x139e25d85651109) (w 0x15261da83b9092d 0x19231dc67f16c9 0x2140d5823d04b2 0x2fc30146d384ba)) (q (w 0x22c3d746038312 0x284605c8c609417 0x2d9c54686d31745 0x195437086cd01f2) (w 0x29ee04e8d169443 0x10ea548c0f91519 0x31e432a4a9387ba 0x1945918ac784d2))) (q (q (w 0x111426e4ad1840a 0x1a543844aef89fa 0x9ce13983a68d2b 0x1c24582c4010745) (w 0x127c24d843f04e6 0x2c7e4c387630de2 0x2cbe07c8b6b13d9 0xe9c0b780a10f45)) (q (w 0x2d9c37889a301f2 0x2cfe08e89870caa 0x12ec37880f90cd9 0x19b61aa837f0746) (w 0x18c08283d70101 0x19b41a881650456 0x2e741a740638542 0x45459f80630103))))) (q (q (q (q (w 0xaec4fd831d064a 0x1bb41b8406382ea 0x59661281ba822b 0xdc6134808b1421) (w 0x2772336c09b15d5 0xc5c03146ed8116 0x268c4f640638576 0x1fc41b685a0967f)) (q (w 0x389c3f84b559c4e 0x2dd614a8d3496e7 0x2d5608e89fb16a9 0x2d525c3c0d3177d) (w 0x27ec60e4b5580c6 0x2d565aa888b01f2 0x1925d5ccf100c9 0xd4467881f11442))) (q (q (w 0xe9c4018355020a 0x20d43788b410746 0x3e42b582f7010a 0x2d643f84a218542) (w 0xc7419286d51442 0x2d5403182bb13f6 0x2d5607c8b689443 0x8bc6954bad921e)) (q (w 0x27ec5d64bbb8466 0x2c9c6304bad901e 0x28845d6888a9787 0x18e15d831700c6) (w 0x214a510c08b1519 0x330c042808b19e2 0x21c418e83250ad6 0x3e460e82a1175b)))) (q (q (q (w 0x2f2e3d389fb10e2 0xdfc5edc3251985 0x30745e5834f06f6 0x5d44fd887101f2) (w 0x2cba5efc1811797 0x1fd415088af024a 0x47418e86d497c3 0x2f2c07c8be116ce)) (q (w 0x18c15d89fb10e2 0xaee18b82ba80c7 0x27ac730406380c6 0x2f2e07c8a208dab) (w 0x2e125f0c7791229 0xa8443d8be981f2 0x1bb613486ec9807 0x3e46018c1d0101))) (q (q (w 0x18c43d88b113f6 0x2061508e6080c7 0x300e07c8a8316cd 0x21e2031c2bb00c5) (w 0x282c54682bb81f2 0x1ae436a86a8984b 0x3441a3813f02da 0x2f0a36ac2a1023a)) (q (w 0x2f0e4868a0b0942 0x30de2508b271081 0x2104630808b0f35 0x2a5452f8bc3136a) (w 0x13f44c28c56987b 0x28c43f88b2310f2 0x2a5452f8065187a 0x21046f0880c987b)))))) (q (q (q (q (q (w 0x316e25084fc988b 0x1b7c10287391b1e 0xeac18c82f706a2 0xa8407c86d5063e) (w 0x1b560bb8a9514be 0x1b5462eca311665 0x5ec0bb8a95187a 0x1efa36ac32314be)) (q (w 0x282c5464c738942 0x19042fd845c98f3 0xd3c38d83550dd6 0x22408e811f0242) (w 0x28cc63089ed0926 0x1ccc39a89a3143e 0x231c25084fd0e7a 0x24343fe87af1052))) (q (q (w 0x26d4622411f81f2 0x2a5452f8c5d023e 0x222c61b890e823f 0x2a5408f8953101e) (w 0x5dc36a832314be 0x1176187811f82f6 0x18a36ac1251651 0x12844a546eb88ba)) (q (w 0x21ea38dc4fd088e 0x282c5d54b299806 0x2ec408e8125010a 0xc7c18c8b2f0ad6) (w 0x2eae43d87ff0542 0xc8c1d58a5f0ea9 0x5dc43d80f91756 0xc3c03186eb02f6)))) (q (q (q (w 0x22c563406380c6 0x1baa563c0650dd7 0x15842a046eb83e2 0x2eae3698c608ac3) (w 0x13d2601c43f0dfd 0x5441a74c3782ea 0x172c4cb4c4582b2 0x1ed40828205045a)) (q (w 0x1bc41d3825d0142 0x3e42b582f7106a 0x2b4425d40a18542 0xd440f880a10f46) (w 0x6045ef815902a2 0xc9418e806313f6 0x13d2050c063186e 0x18c0508997988a))) (q (q (w 0x13f40458c728143 0x1b7c12c873900ca 0x3e42b582f7010a 0x173443083a695a3) (w 0x28c427e873d0df6 0x5d456888710f46 0xa8403189fb099e 0xca40f681e519a2)) (q (w 0x18c27a80a105c2 0xc5c050c063132e 0x363c2cc8ac690c3 0x7c415a88e50f7e) (w 0x13f467f89a0958f 0x133c56384a10532 0xd440ba82b513f6 0x44c031815102b2))))) (q (q (q (q (w 0x28443082c30626 0x2846f088be8143 0x218403189fb099e 0x2844fd87728143) (w 0x286031899710c2 0x284089c17709e9 0x9a450840a180c6 0xa844fd8b848533)) (q (w 0xc5c43d44f581f2 0x13d605084f50ee7 0x127437381750f61 0x1bc4550449d8142) (w 0x2174430c9870dcf 0x1ec41898bb10b32 0x129445888cd02ea 0x27ec27a849d056a))) (q (q (w 0x28603189970142 0x28224ec6591231 0x1f3a031c0630226 0x13545a540a18946) (w 0x81413e82568227 0x13d603f83da894b 0x32aa2ccc7630fad 0x30409c485d841a)) (q (w 0xa0c0de82588273 0x6f40f28258932f 0x6a40068df29343 0x303c1f782cc9423) (w 0x2b1e1c1813b02a2 0x21e43d78a0b0531 0x273c3de429980ca 0x2a34537808b0ece)))) (q (q (q (w 0x1944e685f10c0a 0x2b461928104939f 0x4124e7c2a1139e 0x1845908117187e) (w 0x4fc3028d010126 0x2b1c51d82cd0302 0x18c18e834701a2 0x3e437587a2859b)) (q (w 0xa6418e8065139e 0x5d451d835103e2 0x23c09042998706 0x10745b38a8d0e12) (w 0x8b4308865109e6 0x20a44808065139a 0x21e407c87fd118e 0x202c51a85da8243))) (q (q (w 0x23c3b388010fd6 0x2a3453781250262 0x176c44346eb96ce 0x1bac3b380f90916) (w 0x17c4032812114de 0x1944279841d0c0a 0x4144e68611045a 0x1bae1508a3b06a2)) (q (w 0x2b1c14c8bad0f4d 0x1baa14cc2a102ea 0xc940828381059a 0xc7424d849f0532) (w 0xa6624c8e2d00c6 0x21e4166cb7f0fe1 0x24c21d83dd1702 0x2b1c09f818100da))))))))) (q (q (q (q (q (q (q (q (w 0x4741a4834701a2 0x25fc328434780c6 0xc7456846eb845a 0xd4451d86eb12ff) (w 0x38b44bf49cf80c6 0x18c4e783810232 0xfba14cc299068e 0x12d427e88bd099e)) (q (w 0x1aa44ac8a190e66 0x5d43d3808b18c2 0x2c9a1a3c0f90706 0x1fd44bfc84109ae) (w 0xd1e43888af068e 0x21ec0ba8bcb0f61 0x273c5418b2e939f 0x194150829910f6))) (q (q (w 0x273e1928a108533 0x28ec6078651045a 0x2b461c18c45069a 0x2c9e394848b0991) (w 0x19444d98b67099e 0xc945088121045a 0xc741a7834d023a 0x126c24f84991c5a)) (q (w 0x29445908db68243 0x3409f4b4b8c0a 0x3e44424bad8022 0x2dd453c8b6704d6) (w 0xc74032811d175a 0x2f7e1c083551c5a 0x273e5ef89cf06a5 0x38b418e81210702)))) (q (q (q (w 0x296445e4bdf8932 0xe043538b4b14aa 0x48442084d7024a 0x2f7c43888af0fea) (w 0x1ffa090c499063a 0x4845944a5996aa 0x1bac713887a8243 0xd3418e83251422)) (q (w 0x1bae1a7811d1476 0xdf41c08e2d139d 0x1bac5948065068e 0xa6456881810242) (w 0x1eea090c11900c6 0x1b42c442998116 0x365a1a3c20d0b46 0xe0400646eb851e))) (q (q (w 0xc5c09049cf948a 0x9745a488b68243 0x281c17d8245036a 0x318435486ab13d6) (w 0x1e9c45d80f90116 0x2d2e334866510e2 0x22c443d83710f61 0x2b1c1a881f11696)) (q (w 0x18c1c181750542 0xa845974371862e 0x1bac6dd4ac7824a 0x2dd456388711697) (w 0x199445a87f51176 0x2cbc43d4b558cd2 0x2d2c5efca830542 0x22c4333891916ea))))) (q (q (q (q (w 0xdc40c08b551226 0x22f21b8c9fd00c6 0x2d2e225845313b2 0x268c420831710e1) (w 0x4945a584c90e56 0x2d5633487f509ae 0x30de1c0837d1761 0x2ec40da85a917c1)) (q (w 0x1aa44f5831d1c2a 0x1dcc5ba87ff1082 0x2d5445886671232 0x27f41b88ad10302) (w 0x48603280630242 0x23e21b8c1df17f5 0x17842f887650bb2 0x20e410b86f109fe))) (q (q (w 0x28a447981191542 0x19a443b844711ee 0x19404582690542 0x1dce0ba87ad062e) (w 0x1fec322c36d0c89 0x2341b08a36987f 0x132c62b8467083e 0x29541fc89a30992)) (q (w 0x2d9c53786551666 0x230c62ec12509ae 0x23b4639c82511de 0x19a443b87fb11d6) (w 0x3592644c8ed18fb 0x1164233841f011e 0x268c26484cb18ae 0x19545998a5507f2)))) (q (q (q (w 0x323e09284d714de 0x32241618c9791f2 0x230c03287730ff6 0x19a4475882511de) (w 0x1dce09088ed115a 0x1aac2a08a070481 0x7c40c7816f07d6 0xd34522811d0276)) (q (w 0x23cc1f68355069e 0x111c51488f714ba 0x5d43d682690116 0x23ac26a8669118a) (w 0x90645688ed187e 0x23f4120831710ed 0x9063b9812100ca 0x23ac43b8c7300c9))) (q (q (w 0xc5c4768ad10ff6 0x22b433487730482 0x1ff2090c12111da 0xbdc505869f02ea) (w 0x22bc25080f90ad6 0x1e8a120c90d10f2 0x298c0328be910c2 0x11140b243ed8542)) (q (w 0x6cc0da844d087e 0x286417d8493092a 0x3e463086a913d6 0x1e9c43884a10116) (w 0xfb445988a9117e 0x13f20b2c2a100ca 0x25cc39c862715ca 0x5921f6c6f50df2)))))) (q (q (q (q (q (w 0x298c150824102ea 0x2fa20b2c0650242 0xa54082456b8542 0x28c41664773851e) (w 0x25fa568ca630ad6 0x1fd44388ae58942 0x5945684c3f917e 0x48453180650482)) (q (w 0x21843d741658542 0x166c4a2424180ca 0x21843df4ad19296 0x193c2f8898a98e7) (w 0x328e59984cf1913 0x1946398cab8942 0x2b8c2ed4cad8706 0x22445998769099e))) (q (q (w 0x22fc45e84a108a6 0x5d41c18cad115e 0x26bc38a844895c7 0x17c431183fb0d66) (w 0x133c26f84e30c9e 0x224459986fb12e6 0x231c48086b38caa 0x36ea38ac90d0942)) (q (w 0x1c541c08cad8626 0x1ff40328903013e 0x32e61898db68e2b 0x323c4a74cf58b0e) (w 0x238c4978847101a 0x235c41d8c8e99ff 0x20ee4a188071246 0x147c1618c0b1959)))) (q (q (q (w 0xfc4280859691af 0x202c229850b0bba 0x134c26887f71002 0x2ccc307876909ae) (w 0x165e41d89b31122 0x235c660834519e9 0x33fc25085971816 0xa8403180650e2a)) (q (w 0x22f22cbc2c3056a 0x22a445787f5191e 0x1942cb88b3103a 0x5941618ae30302) (w 0x48453180630542 0x255c54b8cda82cb 0x2914116821b0b36 0x31141c18651069a))) (q (q (w 0x2a322cbc06502ea 0xe9a38aca970da6 0x1fde37d89a31756 0x125431583dd18c5) (w 0x24143fb87230efa 0x1a7c70a81ab036a 0x22bc3fe80f90942 0x203234fc90d10f2)) (q (w 0x211c444883b98ba 0x235e03288e3125e 0x98c12f82d90229 0x2a5c4c58b6117d2) (w 0x25fc3f588010c6e 0xb3625082cd0942 0x1fae032833311ae 0x1942cb869f187e))))) (q (q (q (q (w 0x594031812114c6 0x9060ba82408b2f 0x200618983090319 0x1aca46bc3811b61) (w 0x231c4808065173a 0xd1a359c09f0ffa 0x1acc0c049238702 0x243445784a10482)) (q (w 0x906031812114c6 0x31cc359c4a11315 0x8b410d859b19b6 0xd3452286510be2) (w 0x5d462283830c9e 0x2c9c5b34ae380ca 0x135c593cb331366 0x203461fc1251757))) (q (q (w 0x31ce0928b2698c7 0x124a36ac4d70da9 0x2ccc5b3860f097e 0x128466dc9b3195b) (w 0x147c46b880101c6 0x17c4267898099eb 0x2e7467fc64d0ca2 0x318e6318cf50942)) (q (w 0x20041c088d719fd 0x1fd425086d501c6 0x2b8c63188b5117e 0x298c0b285970482) (w 0x29620b2c0630242 0x3e471587b102ea 0x9064588a6310f6 0x5d42cbc8610f61)))) (q (q (q (w 0xd9c5a14a5980ca 0x315c19d83a70746 0x2d9c378867f01e6 0x2a0c571c9871366) (w 0x23fc52c8c638ffe 0x244441688cb1162 0x484531806502ca 0x12a42568c0282cb)) (q (w 0x1ce40b784fd0262 0x1be407a80f112b2 0x22c5508e2b0de2 0x300e62e87fa94b3) (w 0x215c1a64cf582ea 0x5d45ac87fa90af 0x22b447e88610f5a 0x4c425686fe99ff))) (q (q (w 0x25cc2f8816f0c4e 0x3d4078864f12b2 0x1bd426784d309a2 0x296471583830de2) (w 0x1eb40c0808b1542 0x23b441288ef1186 0x10f437f4a59915a 0x21dc67a8a589a13)) (q (w 0x23ec41288ef1186 0x59447688eb19fe 0x2966032812114c6 0x59445688610f59) (w 0x33d6032812114c6 0x5341d280731a81 0x24c35086f106aa 0x279c3538959148a))))))) (q (q (q (q (q (q (w 0x44407f80fd02da 0x1fec09284d701c6 0x922039c8eb02ea 0x13cc21880850d8a) (w 0x26b430581f1044e 0x208c08b81ab0ca2 0x2c541c088d71246 0x23e416180731002)) (q (w 0x33d40ba87fb191e 0x22b44758cff14b2 0x23bc478882511da 0x48453181651186) (w 0x368c1a6407380ca 0x45e4968e088223 0x4866db8a110b0d 0x17020a6c38117e5))) (q (q (w 0xe046d441658702 0x22243a0880c8b83 0x1d065f388888d43 0x2966150811d165d) (w 0x33025f9c63b02dd 0xd3c08282c302ca 0x13cc50b41659476 0x5921ebc3d707b2)) (q (w 0x32ac4a543d98702 0xf660ce83d899eb 0x33fe4a684d51211 0x342e3e084d50f5d) (w 0x3446404836d1299 0x344268bc067027d 0xe8c4d783a7157e 0xdec5e84abf8de2)))) (q (q (q (w 0x414508835297a3 0x16602c82029a23 0x238c49788471075 0x20ee480872c8407) (w 0x350619285a91761 0xd4a352c6a50de1 0x2ec26acca11175a 0xe9a6b2c3250dd6)) (q (w 0x137c38446a58d4a 0xd9c33c44df89c6 0x7c40d5824889c7 0xb0c4d68b150d8a) (w 0x1ff45ac890e8d8b 0xd7407c86ec9ae3 0x21e43d7890f0ddb 0x1bb444b4d79912a))) (q (q (w 0x1bb648f887b0f62 0x229a6d1c133164d 0x223c44c87a5163e 0x21846854b1f9032) (w 0x35e43768b1f1b46 0x1bb6039806513f6 0x22c07c8b830f49 0x21ba6bcc0651646)) (q (w 0x26d44de4db19522 0x30946bc8db11be7 0x1cc6d8c09100ca 0x6d42cd8be09beb) (w 0x22c7068a8b122e 0x1ec448c80f904d2 0x27e4334866710f6 0x1943768df513fa))))) (q (q (q (q (w 0x1fca376c0730122 0x223c44c889518ba 0x2d9a4fcc86f1032 0x1ff407c8be18246) (w 0x135c5b94df590f2 0x27e46fa8da30266 0x38525b9c0650cd2 0x27ac19f834107c6)) (q (w 0xd6c35386a913ea 0x23fc54188971372 0x20b4465887b0ffe 0x2440328b731222) (w 0x1cc376817516e7 0x21bc4db87a48ddb 0x37d671587ae936f 0x3e46fa863b1371))) (q (q (w 0x1b9e4ac86e69beb 0x37d443c87a3078e 0x90447f4df594c6 0x298c03289b71bea) (w 0x90603980910dda 0x2e0c4528ae50fe5 0x26de07c80650d3e 0x26dc44b8b8911fd)) (q (w 0x4cc5d549b794c6 0x21bc3f8887915cb 0x298c04889b710f6 0x1cc376824102ea) (w 0x21c45e580648483 0x2d2c4f180c68ddb 0x126427d84c908a6 0x31e332865b0cc2)))) (q (q (q (w 0x22f41f7811913c5 0x196c33080c7096a 0xe3c5ed40c78cca 0x295450c80c70722) (w 0x26e407c86a70d52 0x22c44fe81810266 0x298c4fd888d10e2 0x46618e8cc2818f)) (q (w 0x1bb24dbcc3b064a 0x90404887a7018e 0x22cc62e40c780e6 0x21c445788a9103a) (w 0x2b1c5aa46ed8fea 0x298c45789e38fea 0x31c0ba86ed13f6 0x19412088b110e2))) (q (q (w 0xc5c063c0730122 0x1bb663987f28483 0x342c6d149fd99e6 0x2d2e0458a0b158f) (w 0x1c92563cac70f5d 0xe446d447258542 0x19443087a496ab 0x2e240ba89fc9713)) (q (w 0x27f60398091112a 0x243c3e086e71379 0x128457746e786ba 0x20a4463890f11a6) (w 0x5bc48687af1202 0x1be44ac8739137a 0x27741d280f70de2 0x2b1c5a582690dce)))))) (q (q (q (q (q (w 0x2bd46d18d708dcf 0x328a373c6e702ea 0x243425088d386aa 0x1acc4d549dd94f2) (w 0x133c1aa864f0be2 0x38345684ac79b46 0x19442f886b30f7e 0x29e41aa8ac70c9e)) (q (w 0x27764ee8da3099e 0xcec3cb83571685 0x3cc33f89bd0476 0x1ebc0998b671366) (w 0x9a43d4879d0f66 0x7e43cb49dd93ba 0x48c2e5859b120e 0x9743fe890906b6))) (q (q (w 0x15145574ac784d6 0x1284557c5cd130e 0x135c406880915df 0x9741358ac71b46) (w 0x1b9c4ee8175152e 0x1cc048806513fa 0x8ec4de42418482 0x26cc5f687970cfe)) (q (w 0x1ffa373c13306ba 0xf1c3d8817515c6 0x23fc09989b30cfe 0x244441688cb112e) (w 0x1cc04880650482 0x35046298bb08483 0x27f618b8a6293bb 0xf1a120c0c70482)))) (q (q (q (w 0x2b1e45787a7136a 0x2b1c0ba8ae50fe9 0x22c40488065115e 0x27f40398241111a) (w 0x1b5c48d4073818e 0x245419f8ab106ae 0x21ec0da81ad07c6 0x245c465882d1222)) (q (w 0x31e30f891f03e6 0x1a920d6c2bb11d5 0x19a453c866906aa 0x209c07c84ba83e7) (w 0xc7419286a506fe 0x9a4045863b02e2 0x2f9c1a742418cd2 0x2d9c32a811d0dc2))) (q (q (w 0x1e8c07c86690577 0x357403282410f5a 0x18ee33488608483 0x328a120c3170481) (w 0x12843b187c10706 0x18ec03246d78f7e 0x1eb436b87ae8c77 0x90633482410c76)) (q (w 0x1e6a36bc67f18ad 0x1e743d987a318ba 0x1e6a563c7af0f52 0x18ec3d687af187e) (w 0x2842120c2410cd2 0x14e231dc34d11ae 0x26a2572c3c3077a 0x29e45b38c8706aa))))) (q (q (q (q (w 0x6d413589a98cd2 0x19543708e149713 0x4e46524bab8cd2 0x2f2e0da8baa8273) (w 0x19a432a87f71351 0x2f6e43c806504d6 0xa3c639c31d1b6d 0x2f6c4848dfd1692)) (q (w 0x1945e58905064a 0x4e25edc1ad10f2 0x4e64488b671432 0x127c593812d1a11) (w 0x205443e8d098936 0x1bec4d74d4190e6 0x2e246a084fd0e7a 0x26be046808f0cd2))) (q (q (w 0x26a460987611615 0x16342f884530f26 0xfbc328864f110e 0x13545c4884f1116) (w 0x9ac33489af099e 0x2c9a427c669151a 0x110c38449a98cd2 0x19dc4d484d309a2)) (q (w 0x3dc079808d02d2 0x3e4439881510fa 0x213e135884f03e6 0x12ea1f2c28f07c9) (w 0x2dd44d4c3e5063a 0x213c0428bcb110a 0x139a4d7c669151a 0x172c2e682d30ce2)))) (q (q (q (w 0x7cc56c825d1686 0x21cc40a887d01ee 0x4ec5f980f9110a 0x2dd44d480851846) (w 0x213c4d780f9110a 0x139e22d806483e7 0x19a432a87f71755 0x37f41f28c728fef)) (q (w 0x1fdc442888116ea 0x2f6c0f9808509ce 0x139e3348a8d00ca 0x9741358b491109) (w 0x139c07c8881152e 0x2f6c334806503e6 0x139e15e811083e7 0x23dc5ba83e51c95))) (q (q (w 0x213e032808508b6 0x2dd419c869d104d 0x116c08e88f7063a 0x19a432a89a302de) (w 0x7ce03281f3109e 0x1fdc43c8c3f0fe1 0x90403981f30cd2 0x19403981f318fa)) (q (w 0x128409c41f38482 0x19a441488c7121a 0x4e607c81470666 0x29e41aa8741069d) (w 0x1b8408e8bab0da6 0x3e4334865516ce 0x28642df445b8942 0x3e44488b671666)))))))) (q (q (q (q (q (w 0x23c046813908b6 0x3e4546866900ca 0x3cc24941398cd2 0xfec3848a350cee) (w 0x134432785f10c46 0x25cc50c84cf09a6 0xe0c22dc8911666 0x23c04687631116)) (q (w 0x205443e866900ca 0xe9a2dfc87910e6 0x4b407b866b14fe 0x35a40b781710262) (w 0x13f439e86fb1346 0x116a34ec66909aa 0x268c07b816f0262 0xe0c3a0c655151a))) (q (q (w 0x22242df869d1116 0x205443988791462 0x19a4032813910fa 0xd8417c413983e6) (w 0xda4370823d14fe 0x19a45b08655152e 0x1c543d045bf811a 0x1c56334869d8caa)) (q (w 0x29bc52a841f0995 0xd8451b87a189a6 0x12b4254871502d2 0x2094475808d0cd2) (w 0xe0c65188c311de 0x230c33485bf11fa 0x2a321b0c82511de 0x2b640b745bf8cd2)))) (q (q (q (w 0x2a5c1b489a31686 0x1c563348b610caa 0x2d844b983c50229 0x23dc2e685451122) (w 0x974135825f04c6 0x1c5447e83830d4a 0x23ec1b085bf01ea 0x23bc41288eb10ee)) (q (w 0x1940a381391186 0x3d60f983330cd2 0x19433487eb0d3d 0x4e417982028273) (w 0x4e603286690d3e 0x4e444482cd05e5 0xccc33480650d3e 0x23ac60188768273))) (q (q (w 0x80e46188ef104a 0x1940f980f50272 0x135459340f58cd2 0x7ce03e80a68273) (w 0x3d2166c20b06a1 0x73466942f3862e 0xd8602180ff012e 0x307a1e2c13d131d)) (q (w 0xd84003875d06fe 0x146c0c983130612 0x4ec09e82c31cbe 0x27fc09c88e88b7f) (w 0x2f8c1d34139823a 0x5bc04281390086 0x19a432a86fb1346 0x7cc4004139823a))))) (q (q (q (q (w 0xf1402180ff012e 0x4f4199813911e2 0x11ac67a41398276 0x330431d8dbb1b5e) (w 0x28ec33483130612 0x36bc34541f38706 0x195440086fb0346 0x28ec0f983c501fe)) (q (w 0x19a42df81390706 0xd3c1bf8cb88273 0x7ce60d82c30c3a 0x64406f83cb09e1) (w 0xd3c0b1815d0416 0x6941bf807d1b96 0x3441545bf833a 0x363c25087631206))) (q (q (w 0x24c053463b909a 0x25c056468b80f2 0x16fc31d469f8086 0x9741a782c10d3e) (w 0xc4c5b083a706aa 0x306c33486550df6 0x1abc5a183a68b7f 0xda425684a9084e)) (q (w 0x44c5998b910df6 0x23f46c984d50caa 0x23bc41288eb11f6 0x19a40f985bf1186) (w 0xc4c0b241f38272 0x4e460d81f30706 0x1409f413980ca 0x325c3fd41f38006)))) (q (q (w 0x36dc11780aa8b7f 0x35c231dcda7135a 0x20942df469f8cd2 0x1a7c59388c311de) (w 0x18ea2dfcaf50cd2 0x186049806b00c2 0x16bc0b78959157d 0x106c21d8849010a)) (q (w 0x14dc299861907aa 0x34c0e8871d0a12 0x18409f80fd1832 0x16fc18983091b4e) (w 0x7cc08e866900ca 0xc3 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,564555065922452710034360025104),(17,10847144907794660253719),(18,12483739734),(20,8596975459854200217740),(21,9187577560622870315190),(30,10330573020586223779857),(40,8892357585753643434160),(44,10994736881380184383515),(47,128451098641342737766514699),(48,2810231486197260600070629414957552138734805057),(49,1135009921240342615),(50,1425454),(54,914334090999971996),(57,105564794527897),(58,16616688715103144019930474951534026758),(59,13651113095330943262770),(64,1396214301983170582),(72,12886425686),(80,7084234324780115484736),(89,869298093920854161),(92,1292559484488859662),(98,8117414157133615882380),(99,33800726919224779196733512467716167641602028003354),(100,1139547611231781084),(102,58639839069350577686372486),(122,58035339243536567719698497),(125,127558852468871),(129,12215058583),(130,1026919683100868776),(135,76473745650166568704188588),(136,8633923006042299809964),(137,4722929496601251242044),(138,2515266397298923014271456770277404),(139,1089970077414260850),(140,9187343334405087371328),(143,623980117370530091627346403415),(144,8707921674059747000488),(147,576519582752784426),(149,8458542304514384256673518287552571),(156,41209861133066923477654966837785141313),(160,12483526811),(161,64080595611984007657504902),(165,7121289987599868624982),(166,1139539910891774106),(178,626472620216036571570293244058),(179,576522879072960559),(194,74962256293718159898493070),(198,68915671624575129729958038),(199,873792345753075846),(200,873796743799586950),(201,124804368777350),(202,14905419600110310195234),(203,873791246241448070),(204,873793445264703622),(205,873797843311214726),(212,107214464712872),(214,12214550551),(215,4722884455657577725994),(220,139104597409885),(221,1468229558448218118),(223,792729753027199111),(226,8966176081197418266670),(231,626472622208523650349258932396),(232,126455515504774),(233,1035927981128999046),(236,576527280340926529),(243,594269253716565678909459382412),(249,10470252679),(250,2170465435547780508135207559380998),(251,136901479989334),(253,9187564044322738634838),(254,136904701657289),(255,2028384577127457100133599765872650),(256,10994736874783114616842),(257,6715317474747401027631),(263,9597616150),(267,1121530463808970968),(268,139104396075057),(269,1053937981860438154),(270,1053944578930204810),(274,1139544311153205436),(288,6899865994024838766657),(289,2028404388097315963414624241598479),(296,56826413428426639160983694),(307,13577348635934796931113),(313,1441222253865148433),(332,1080943082922696719),(333,869298093920878737),(337,129206173704365),(339,1139547611097522349),(343,14757656497436332810258),(344,13288718411),(345,11289920815357093109778),(349,846779542873235478),(351,576511335945879578),(356,950361788171845811),(357,1089973376620331187),(358,846779545893945483),(359,1089973376486105234),(360,75264524628591470422917293),(367,1067480117562171565),(377,75262716663003768691630145),(405,9150666051479267508263),(407,136351657074840),(410,127008761110697),(412,1085466478122246230),(413,14942159963120948363279),(419,9335110950576108970140),(432,1040432129505370247),(433,59822521789457141373682874577469112358),(440,70126220951324129169359015),(473,139104932995265),(477,2028404386283927211470834052063238),(482,842259452384034902),(483,1288079525166833681),(486,138555110088899),(489,6715299453201394581518),(491,16980418716),(492,76473708517959602951004314),(497,2028404386284037923464322595741730),(498,8892109854235006476430),(499,127008157278374),(500,111064164450439),(502,97025631923322395114086488),(503,1139547611231649980),(512,123617277192009961460531234),(514,16980476085),(515,1139531665762648237),(517,1049431082355728518),(522,1486246156249423882),(525,128656552321162),(532,5132066197616877931740325570429122),(536,8154384215269987958920),(537,1067447680156934282),(538,18777373921608059592012769921887248418),(557,23112091084588242738108959159767144488438971056134),(558,76169447921195741166182487),(559,1414180314733232170),(560,14228807826),(561,16242073746),(562,4722929486155286585373),(565,70376328011823),(568,931043344366755122988932988980),(571,1441257442465464380),(577,133605831155925),(579,96218677297287),(580,134156727894067),(590,131950053400672),(594,842269349196734606),(602,12618090910408166268950),(604,16644776088),(605,819754099772031030),(611,8707921672960638042284),(622,123315045737123898500644930),(623,123314123386407213708361757),(625,1012665177679282903948303024157),(627,73450877464594764864536748),(628,2028478672963555933725056765018140),(629,6752197464743073595478),(634,68916594038347704447410317),(635,133605831188693),(641,1139543209359564969),(642,132506923311277),(643,4722884429816101527578),(645,12618090910408166268998),(646,16242229475),(647,16242262243),(658,14351864159359312551942),(663,1135012665723912256),(664,4722848401019082522671),(666,136355079839911),(676,188022327369750),(679,1139543212647915689),(682,13282160193960348950568),(683,139104396075184),(688,1121523314097201318),(692,1117024664621465768),(693,98414881333303),(694,1117020816129196200),(695,1117024664621220008),(697,73449401725068866288173190),(698,63145347830456800377835441619514777626),(699,119305401016411),(712,111613115228333),(713,4243161012903637884942),(715,648588721528512559),(716,684615869347332120),(718,819723858168447030),(720,6510092348),(722,1558296054712582203),(725,13651108587333000773682),(726,109412029912708484048576559),(728,66497856869815823421882521),(729,5111781311226231937892171847663784),(730,9298240006267967209642),(733,576527280341049432),(734,1139543212648358057),(736,1139543211641364653),(743,3837386676579804241942),(751,1139547609687883957),(753,114852675792881974801817660),(764,34760233285634986286137366),(767,15053083660431359901748),(768,13724936101522781667380),(769,282270278373146871828672757766),(775,3514711),(779,9150688575525389566132),(781,9298280542513911234761),(782,9298276039463032750258),(790,112736502093620529255030818),(791,9335174030110165246157),(802,68725248630813),(804,1139543211708489904),(810,3539072),(821,14351864145614343323654),(822,96218677321867),(823,14499438098204019736582),(824,130304678666394),(825,14315123789751604543522),(826,14942159955973048975366),(827,15089733908562725388294),(828,15089887040847405711394),(829,231450889044006),(830,1089954680828477532),(831,3514655),(832,3547451),(833,1121528813870129327),(835,79170608947215),(836,14647165183078376472610),(837,720662261773983880),(838,163421989087055435124835434502),(840,810745251450986582),(841,3318037),(842,67798335417630530421870603212197265474),(843,3449113),(844,3514649),(845,3547417),(846,70373106704406),(848,10552654602935479500887),(849,9335137998015349260457),(854,7121294490094010843182),(855,14942313105852063088706),(856,846779546430816403),(857,576527280542326871),(858,2515296122368525333366585419956258),(859,3187015),(860,846779546028261515),(861,563016480385097815),(863,8412526040113757782109),(864,3186987),(865,2711851),(866,4929091055666161466927752958828558),(869,211692274780913678),(870,3547439),(872,3186995),(873,3288653839),(874,4722803382067185033238),(875,235851351302158),(877,1090003058870198289),(880,3547447),(881,139102986444981),(882,18136064235225958058344462),(883,4722929482855208149039),(885,139104395567249),(886,460560847443929815417430401082),(887,80273610948709),(893,3547457),(894,14647165200672710262850),(895,2028448957264014187361744988487686),(896,1135043453593067613),(897,1035908187906162790),(898,1089951383434608754),(899,1139547610761994428),(900,15052993570294320398402),(901,1080944184179867760),(903,19194404878),(904,3187019),(905,8892199938323725557814),(908,702641815480746012),(909,871584749912737490003192111121),(910,1099011913835569335),(911,316947410253454002462005059606),(912,19940752691209069401735408180678549551),(914,806214706070511642),(915,2842911),(916,3514715),(918,2515266406971510306941989988876316),(919,1020159311159652016200616706113),(920,1116972981198831736),(924,3514721),(925,1053922586415644778),(927,1139516821147582617),(928,2821300181224150724866816303682512754936397838),(930,12215058455),(931,18777373921608059592012762774524723234),(932,11585073225236054728730),(933,30239925411854),(935,2974017),(936,3416427),(937,3481963),(938,846779546229276694),(940,114852565094406983399596124),(941,9298023790048097083479),(942,15705358563),(944,3481969),(945,68725987041368),(946,3383667),(947,3416435),(948,3449203),(951,6973711533059362496566),(953,8892357563211104788625),(955,38690238458685894813351996),(956,136905372827879),(957,70376865300584),(959,1099011912359174291),(960,1288079527045980185),(962,5132066196407620016681475903127746),(963,1441222253865295901),(964,37783396492990289057120281),(965,16175169641),(966,96768768655495),(967,576509136654090295),(968,1139544311153000629),(969,3473536),(970,1139544312226742453),(971,576493741612023834),(975,132505983885488),(976,576514084724908058),(981,134156727894228),(995,684627416971264024),(996,72846340947973834312057026),(1014,2454431560583041301546289728946210),(1015,12765561280206010277917),(1019,53332152950839),(1020,1053937981860438171),(1024,8412557571358731739286),(1032,1139544858761240749),(1033,869297544366366874),(1035,819735405792378934),(1037,837749804301860922),(1039,864771402066083904),(1040,1035943925054292115),(1041,4949509652879197543757999110463644),(1043,98967590600790),(1045,80273610948698),(1047,80273610948704),(1049,2629760),(1050,3383607),(1052,9187564043226314031257),(1053,307037240588872625725987373084),(1054,70374582861849),(1056,1288079527045947421),(1058,133605831123122),(1062,1135006073687965820),(1064,58337386208482036852465718),(1066,846779546028163211),(1067,91280836198947207556489230),(1069,97315369525308),(1070,1085496717980688557),(1071,1058448728716075162),(1072,70373106638865),(1073,5132066197314535769347329586012354),(1074,1040455770549117094),(1075,1080963975791517750),(1077,113648325292729778725257302),(1078,96218408607793),(1087,869289846577012881),(1096,3440768),(1128,2973824),(1129,9334629028576300302397),(1131,1139541010403442861),(1140,1134987379708313724),(1169,1139539910891774108),(1181,9150675058121249792105),(1194,783705507583754289),(1195,8855301942176215605295),(1196,3383583),(1197,2629919),(1198,21542158358),(1199,1400645325454360590),(1200,2941231),(1201,1117019159009239136),(1202,132506990280809),(1203,1117024659184681049),(1204,157236270161942),(1205,1288165845353037846),(1206,238052857880624),(1207,576496489652731918),(1208,102816283074587),(1209,3449209),(1210,4464621029226359300143),(1211,4722911482203211309104),(1212,102261024579611),(1213,1693419988130340967),(1214,3383599),(1215,38689205305894383684870173),(1216,4722911482202741768280),(1217,102266796662930),(1218,2892063),(1219,3383424),(1220,38690090808156164995727385),(1221,70376865300568),(1222,2891904),(1224,3481959),(1225,4722884455657577693222),(1226,70376865202264),(1227,824254950418817166),(1228,123623216985055448723996682),(1229,38688024574640084908064806),(1230,15839617219),(1231,8633913992245169733770),(1232,100617059377294),(1233,3547423),(1234,1058448728514674830),(1235,11142297321521979711530),(1237,1116971880479072353),(1238,1094478076094898346),(1240,1080949679992873053),(1241,3506304),(1242,2351232),(1243,626472924513770010811273781312),(1244,1288079527045980215),(1245,864770300876431424),(1246,157236270161934),(1247,11142315338119512449038),(1248,8965991420966902775942),(1249,1693419988130209817),(1250,116010960470195),(1251,20334198798),(1252,157233853964302),(1253,869297543963680892),(1254,139104596893867),(1255,76472970648195005167239307),(1256,846779546028187787),(1257,29058351118),(1258,106390195055584518381174845),(1259,1044962122311065775),(1260,1139547611231568050),(1261,1139543212648317130),(1262,626472924402814813595258462304),(1263,851266649557827642),(1264,1139514622124294230),(1265,344407131439967457971029290889121899216951),(1266,1139513522008596634),(1267,80273610948694),(1268,2892097),(1269,3449143),(1270,157236001693722),(1271,3383643),(1272,32039338462675541940060166),(1273,21542158350),(1274,3416379),(1275,2213875024314650247182),(1276,56221765929555004024635439),(1277,16913006721),(1278,105565398442113),(1279,707150362641645626),(1280,3579082729848245289008),(1281,1139531664957218976),(1282,1040432131049119914),(1283,3481903),(1284,38688024574640084908032014),(1285,79170877382671),(1286,7121168376112117194838),(1287,4722659247085215596566),(1288,1026919682631098536),(1289,2810167),(1290,157783609884694),(1291,16980418780),(1292,3449175),(1293,2810143),(1294,396364600662245398),(1295,3383639),(1296,70371898474513),(1297,1292563332980850710),(1298,100065961238662),(1299,576486593645559822),(1300,4722830383871055749134),(1301,869298093920985248),(1302,1139516820342284448),(1303,1040432131183337622),(1304,136351656386614),(1305,3416445),(1306,2028466291749516060052333485178886),(1307,14315123807345938333762),(1308,58639839069354977142349958),(1309,16980418748),(1310,68723839205405),(1311,133606032556210),(1312,1139516821147631770),(1313,846779546229497995),(1314,103366643826827),(1315,1094478076094660755),(1316,6899852479376994861102),(1317,1058448728581857446),(1318,1062978718233223343),(1319,132506721984657),(1320,1139547611231699122),(1321,1094504467595583658),(1322,3416411),(1323,1094503917571162290),(1324,98416693272631),(1325,1139547611231748312),(1326,1121524407836917846),(1327,16913465473),(1328,16644055153),(1329,16644571265),(1330,136351656714294),(1331,1085473625686253728),(1332,1139543209829310624),(1333,126457260597382),(1334,396364600662237198),(1335,3408000),(1336,1044962120432017583),(1337,1040432130981970062),(1338,1035891143059628115),(1339,1089997560506671187),(1340,70373106745392),(1341,127005405601927),(1342,15503745190),(1343,117269494144196338226946082),(1344,1053905541636317280),(1345,10469769243),(1346,136354877939814),(1347,9335174029561080512725),(1348,102816149790859),(1349,216198623187353614),(1350,8590114830),(1351,16644964481),(1352,70374583099406),(1353,13557153863),(1354,16912711773),(1355,8590467120),(1356,129206173802669),(1357,235851083079706),(1358,13873037007705393274968),(1359,94905289007702009469853725),(1360,1441222253865197585),(1361,13356528173640116355114),(1362,16174678185),(1363,864788446912544912),(1364,131951059804250),(1365,563013731270271005),(1366,103366643761203),(1367,1085464275810459736),(1368,9335174031210683621558),(1369,12550840474),(1370,4722659249834732961818),(1371,98967926177878),(1372,16616688732438838669006218255830958086),(1373,2028404384168011861222355525255174),(1374,1085497260689260609),(1375,124528657642255237165621295),(1376,13651153631026661179442),(1377,810743601982406702),(1378,175934545068097),(1379,55011880825205346424709136),(1380,9150422825756194070571),(1381,6272586602632224104499),(1382,129207784136843),(1383,1589841045326987352),(1384,9335169524304802873450),(1385,1139543212648317098),(1386,837732759052410931),(1387,139102985822269),(1388,14942272563556993163270),(1389,131951059804246),(1390,13651108582383788974135),(1391,79172421296214),(1392,79171280035855),(1393,21269676398850402855282113452049670170),(1394,15571148995),(1395,139104060407989),(1396,103915594293390),(1397,96218677321870),(1398,1139544861982597307),(1399,8892123347439286231127),(1400,132506990731465),(1401,16175136817),(1402,138548934877277),(1403,1139544860908855483),(1404,8458366497383761163934009743867930),(1405,109412398870107956040917039),(1406,14020088508102268911676),(1407,3449191),(1408,9150670557827942875336),(1409,136352328163480),(1410,1012731670923939723004470427682),(1411,7084396498901283635258),(1412,13872528070710125060121),(1414,1288079527045734425),(1415,106115020226720),(1416,74960522106096258303393944),(1417,1042418960044743255793500348454),(1418,1094477526070509718),(1419,1094477526070542490),(1420,869297544030929050),(1421,139104060383445),(1422,1035875196986581031),(1423,5111627777340887417805687205929018),(1424,136905573990569),(1425,819750799357165583),(1426,1441222253865295925),(1427,4722803382617142648858),(1428,819740902679117911),(1429,157236001456153),(1430,1094498968359362743),(1431,47832447205402),(1432,68727597850712),(1433,70375254491224),(1434,1139540462862344379),(1435,563003285842837578),(1436,1099011915513651410),(1437,1292566082363932698),(1438,30239925387278),(1439,238050106335258),(1440,175930249584669),(1441,122105197422654854925770786),(1442,1085497268072095913),(1443,13356005721448725102666),(1444,136905372786864),(1445,623965305852141165065663799311),(1446,13873392827809613414465),(1447,134702725243050),(1448,157234122432534),(1449,436896997308579865),(1450,1139543211641249949),(1451,38689205310399632647012378),(1452,70377133318173),(1453,1099011914909311159),(1454,102816485294234),(1455,3121280),(1456,8590467132),(1457,188569935560726),(1458,28723388481),(1459,8590147606),(1460,70374851321878),(1461,157783609982998),(1462,517946396431826966),(1463,38689205305894383349112858),(1464,576493191252230170),(1465,7084387493902395080769),(1466,136905372278929),(1467,8486412110995305644166),(1468,23018520590),(1469,792729752825897095),(1470,576509136654090262),(1471,576514084724998173),(1472,396364600662482970),(1473,70374851567638),(1474,70372435574806),(1475,14564352155),(1477,576508584750628889),(1478,170430141227058),(1479,1058449279075868826),(1480,576529479565672540),(1481,576529478290440221),(1482,127558852821161),(1483,129207784521837),(1484,1139544860908806301),(1485,7158129430352400441490),(1486,12684623937),(1487,576510784042319914),(1488,2515308503280075497729613917339700),(1489,767614100285683728870908674075),(1490,103375185313602399407587400),(1491,136904701657257),(1492,1085463729074946190),(1494,8412526040113757782171),(1495,127008760971399),(1496,98967590600800),(1497,544983389170769934),(1498,12655605966224877092929),(1499,1085473625619144864),(1500,252561531298705554139634548742),(1501,1121528813870096557),(1502,1085496718383251629),(1503,14564352146),(1504,103366642786331),(1505,5030394147126133765057172090576943),(1506,8486322025257252274310),(1507,9335079443521531822237),(1508,71032915207958055708082318),(1510,1139544860908757171),(1511,32039338462675541940101126),(1512,1103484725190959258),(1513,73753440915803519813378070),(1514,1085473625686147217),(1515,1094478076094881962),(1516,1139516821147566234),(1518,127558852821063),(1519,819753548941885527),(1520,70372703838230),(1522,76473450479740094625972418),(1523,170436315242518),(1524,70374583099442),(1525,96768768655505),(1526,68723839295536),(1527,70729097265498520244568235),(1528,1135039063264878779),(1529,53330676236302),(1530,1058452027854921882),(1531,96723400612533925896192065),(1532,1139547611097555175),(1533,8560329705972183711912),(1534,8929061901822569136274),(1535,297140974714950986839901093940),(1536,1540294300318351379),(1538,7121294492848293650486),(1539,9187505488733100589209),(1540,1441222257891876923),(1541,9335169527061300076717),(1542,1139544860908806325),(1543,1139547609687875765),(1544,8929070911221921120426),(1545,576524531696156754),(1546,16175136937),(1547,1049465169229701263),(1548,842273746773524627),(1550,10402922518),(1551,8966176069101918019757),(1552,1139547611097555113),(1554,6715263431551402827823),(1555,1121529913046163637),(1556,1040428282691272873),(1557,7121294495598012334134),(1558,139104597278893),(1559,851282596369686674),(1560,157233853972505),(1561,1094478076094898330),(1562,1121529911972421813),(1563,1139514622124294240),(1564,103366643761299),(1565,1139544862318100653),(1566,623996739916046320495001083991),(1567,576514084724989981),(1568,626472924403071551763662782617),(1569,8670987639222433071242),(1570,995398333932773533),(1571,32040223946946570214768650),(1572,9335133471323024957615),(1573,132506990387373),(1574,7121262966551658831926),(1575,106114416058422),(1576,1139544861915447469),(1577,132506990256273),(1578,132506923147409),(1579,157236269916174),(1580,121509726724252),(1581,12987084355170791555159),(1582,2596396046595079620664215745085469),(1583,1139516821147631786),(1584,157236001693710),(1585,25922542313852152369884579874614927394),(1586,4237315833064303522959802078134545244209348674),(1587,34712091304462774460099080442617871615343930703938),(1588,1121529913046376658),(1589,132506990420141),(1590,18943527341843943880276972752645275665),(1591,1094477525197996179),(1592,132506990420143),(1594,1103514961828012178),(1595,132506990272685),(1596,648588721125711894),(1597,8966135548799832473746),(1599,1053944573828915243),(1600,1139544860371943580),(1601,111829918476942290041921591),(1602,1878064824006098994),(1603,576487143736950822),(1604,9335043396577738563672),(1605,127008760782983),(1606,15532735039543343734888),(1607,2596433185703174020308357112676381),(1608,1035927976296177703),(1609,1098993769745629280),(1610,1121528813870399654),(1612,136905372827849),(1613,1139547611231699156),(1614,9335174031210683580598),(1615,129207784546474),(1616,8929021365024385925136),(1617,9334899248403843915864),(1618,1540279456911474743),(1619,175929444278319),(1620,702630267789516861),(1621,9334899248403843915863),(1622,129662016957051046172745750),(1623,8412584591307564245134),(1624,819738703655862298),(1625,564559297937638673671957897362),(1626,837768498281513018),(1627,8412526042313250930856),(1629,7158183480145401471146),(1630,7158183480145401471149),(1631,127008760971335),(1632,9335169527061367193780),(1633,864790096045736000),(1634,58035339234529919429312576),(1635,105562780868672),(1636,824256600088977543),(1637,1135043461848514738),(1638,1085464278965002382),(1639,102816283992218),(1640,136352328212647),(1642,1067455927970799786),(1643,1094503917571063974),(1644,1094503917638443174),(1645,4722803382067185508374),(1646,12550840490),(1647,96768768688297),(1648,11745444009),(1649,76473487157030168680571050),(1650,14832787602),(1651,76473708765660331235451051),(1652,6862977020473640075402),(1653,139104395583661),(1654,1139539913509134509),(1655,1139539913509036205),(1656,842269349196808334),(1657,837755298839748666),(1659,544755279439118145865691332752),(1660,9297978721614351261750),(1661,8929070911221920907410),(1662,1090003060883603553),(1663,1135039055009685597),(1664,1139547611231781052),(1665,8486321992267675230262),(1666,9335151511563211866284),(1667,626471413208682846405227020459),(1668,1427401516953125714095247612919263401703718918),(1669,1134986277444886544),(1670,1058470170803527855),(1671,129205167055017),(1672,8412557569709464420506),(1673,73146875099735434166681735),(1674,9335133493863080435884),(1675,85772310036623),(1676,1040455770549117063),(1677,792729753027223687),(1678,96768768532615),(1679,1085496717980590253),(1680,130303873360038),(1681,70729023428980979902275750),(1682,128655344132265),(1683,111225898316026438285582384),(1684,65289410570967669760229521),(1685,1121528814205984944),(1686,1139547610761617589),(1687,1896078671618916402),(1688,8633918499143869104299),(1689,53332488683585),(1690,136905372336297),(1691,1139544862318485692),(1692,9003105586046356045980),(1693,1139544860908757149),(1694,13355929156955920621615),(1695,1121523315976298665),(1697,16174784685),(1698,6510092336),(1699,9150404799260976144438),(1700,74959009283906837427200087),(1701,10201538649),(1702,16644243545),(1703,1085496714558021774),(1704,1053925882802675799),(1705,1089954680358510679),(1706,96768768655499),(1707,9150449805020680085568),(1708,68915671611063231336218780),(1709,128104850071694),(1710,12684369985),(1711,12886450262),(1712,16711983256),(1713,7121262966551994310710),(1714,76473745654640479168503904),(1715,14564303000),(1716,1441220608355999797),(1717,175928370536508),(1718,13208386729564038815782),(1719,837755298705260571),(1721,8744810635517526139046),(1722,68915892985501815422681256),(1723,4929100957977402469016370397888576),(1724,460568707159069454262040453135),(1725,869295345074798638),(1726,16175112368),(1727,8892384588107202551974),(1728,9150666051479267508390),(1729,1040432130981437511),(1730,9298276032309361516649),(1731,4746653355894328173782950527434919),(1732,17115838912022541379696567684838801414),(1733,4624869764775942602002249773301894),(1734,9150611980242568675448),(1735,1116991675178483832),(1736,1540364119910842390),(1737,1135040155125456982),(1738,9150670528137773056152),(1739,139104395591853),(1740,85772310077578),(1741,792729751416569992),(1742,68915893012529460567990440),(1743,846779546565165223),(1744,132502896615595),(1745,4722803382617142648891),(1746,9335137998014611202235),(1747,9298276039463032807607),(1749,13651113095330339184727),(1750,626470506403817828721353949353),(1751,76473708765689468830515373),(1752,7084387493902394982528),(1753,76171477310752275358351477),(1754,465521978805671028006778527883),(1755,124806650757288),(1756,103366643826731),(1757,8412557571359201657000),(1758,564559297457987292910505246854),(1759,9298249016208954138736),(1760,12618090910408166268953),(1761,13872528070710125273191),(1762,8670843516337842946223),(1763,1040456322049695886),(1764,1094498966211616915),(1766,1139542662825083061),(1767,103367622207080622914215958),(1768,824254950485901447),(1769,851276548451647627),(1770,626472622208523650349258932401),(1771,9298240006267967250602),(1772,601692661014597148005957599258),(1773,132506654736553),(1774,132506654875817),(1775,8671010152272834715817),(1776,576527279267217495),(1777,1396179110363324438),(1778,1022419931495760042),(1779,136904432951468),(1780,136904432869548),(1781,1139513522210095258),(1782,810742502202212376),(1783,1053941280395296874),(1784,846779546028318867),(1785,70374851567630),(1787,76171477315255875388407976),(1788,10469466139),(1789,157240632238094),(1790,75264524642109965081100456),(1791,614088988508833439255334617135),(1792,1974501),(1793,102264782405655),(1794,3357573160184586780689),(1795,1035926881885814886),(1797,9150620988537844391975),(1798,3948013091778749390865),(1799,599233706487747262475506417711),(1800,13087752347),(1801,4612194984566090121258),(1802,170430141227046),(1803,1288061932712206361),(1804,1139544311555645621),(1805,1360181098931675174),(1806,11806492730053185994799),(1808,134703060787329),(1810,623985859804967667872587481233),(1814,16711983320),(1816,6936818045462236225706),(1817,869298093786661009),(1819,563012083009732650),(1820,96768768688267),(1821,7707793551371443539972945437532246),(1822,8633913992245169700999),(1825,8389140539),(1826,9187573052624927580329),(1830,15680817926927519858730),(1831,9664602198),(1832,1085466478122491990),(1833,70377133318203),(1834,132506923163821),(1835,1116976279062519924),(1836,8892366571509669814442),(1838,11879317569),(1839,133605830836370),(1841,1085473625686270112),(1844,869298643206905942),(1845,8658067542),(1847,869293695672983638),(1849,96768768655375),(1852,7584006161),(1853,132506654941360),(1861,576496490391199766)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076580 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2cb421580851b8d 0x34c27986c503a2 0x4fc32880fd1832 0x208c4e788d70c16) (w 0x7cc33480650586 0xc245d683811246 0x2aa0e8c31307ae 0x8d4160813f0126)) (q (w 0x7446608dd511ae 0x2eb449183810dd6 0x1841eb83130612 0x90407a82f30272) (w 0x1d6c6c7406180e6 0x261c55f41d1904e 0xc4c18481d10ce2 0xbcc09c866900ca))) (q (q (w 0x184039824101ea 0x346dd8dea83a3 0x16be0828d588a6f 0xf5c189830907b2) (w 0xbcc09c806103a2 0x18607a824100e6 0x2cc207ac37f0599 0x4400a41398942)) (q (w 0xe046884015800e 0xb9408241d186fa 0xc00281448483 0x440068144859b) (w 0x30946bc8bf285e7 0x222a2dfc66900ca 0x397405546198ec6 0xbcc03e86690c77)))) (q (q (q (w 0x474192831d0b7e 0x1b9c481469f8122 0x1a96334889b126a 0x1a9434f808517e5) (w 0x474030806500e6 0x16fc0998b1e8d3f 0x16fe3348065184a 0xf2c21580710331)) (q (w 0x5740b180df09e2 0x2ac0218227045e 0x23a2038c07d014e 0x25c415881b0dce) (w 0x1c633480710126 0x1c406d8d5d02b9 0x4cc437407180fa 0x21347298cb489e3))) (q (q (w 0x58425984851642 0x20aa259c6691c4a 0x32d4003800d0dce 0x1a963528669109a) (w 0x1b164158da31035 0x1a9603283250d49 0xe5435280db0965 0x24403985bf00e2)) (q (w 0x1a7c18e806500c2 0x514049863a80e3 0x301c69441458cd2 0x36c06284ef178e) (w 0x31603e8391034a 0x36c4062807d0289 0xb345128e110cd2 0x285c0ab864c818b))))) (q (q (q (q (w 0xbca0a2c5210a3e 0x51418e80c5064a 0x2400786c4818b 0x11c72e80ae828b) (w 0x36c2678145178e 0xe4403e815d02c6 0x3a2a0a2c669034a 0xc9465a84bb01f2)) (q (w 0x36c40628145063a 0x1cc03886690122 0x101a038c31700c2 0x2dca062c39109de) (w 0x1c618b806100e2 0x225445284d51bc1 0x21e20a2c669114e 0x55e334888b0dce))) (q (q (w 0x152448088291571 0x8f411d81331746 0x1b34370808f011a 0x19545468b670c1e) (w 0x97c07c866916ca 0x55c54b816384c6 0x2443348065028a 0x55e3fb886e828b)) (q (w 0x1e5a0b1c1631a89 0x116c1aa8a790476 0x19fc07b816f011a 0x21e40998b6516ce) (w 0x20544398a311112 0x1940ab816310fa 0x5160a280910cd2 0x55e33483ed074d)))) (q (q (q (w 0x58e37e87170891 0x229c44a86bb1149 0xb3626a8da2847b 0x243a179c90d12a6) (w 0x25321cac6691ca6 0x9ac1ca8763155e 0xbcc2508d4504ba 0x116a1cac669047a)) (q (w 0x2d921f6c08f011a 0x55a203c669195a 0x12843348a7906aa 0xe3c19d874082af) (w 0x2ccc1698cf31686 0xc4c2e585a9196a 0x55c12e826b1142 0x2294250840701e6))) (q (q (w 0x20644478899112a 0x55e03283950cd2 0x26f2203cac91289 0x19fc07983570486) (w 0x19a45b28b670f2e 0x172c5688ac90266 0x351412e826b1296 0x238c4978847121a)) (q (w 0x2422121c065072a 0x351412e826b155e 0x112625080650cd2 0x2a5c11d88d30f2d) (w 0x4cc5b2867f137a 0x55c12184a10892 0x2443348065072a 0x1860308071028a)))))) (q (q (q (q (q (w 0xcea038c9731539 0xe446804145817e 0x365c08241578b46 0x90e1508b848477) (w 0xaee43d83550575 0x215a1cac31d1ac9 0x2cf435582a1140e 0x442224c0f918c2)) (q (w 0x1ec222dcd2d0b36 0x2464224808b072a 0xaec4fd8667073a 0xd54032887b01f2) (w 0xc5c03088ed123a 0x112215dc061123a 0xe543d882690116 0xe7a1cec8ed0706))) (q (q (w 0x116c4ee439f84d2 0xc943758bdf186e 0x2564378839f0f62 0x24641ce87ff1082) (w 0x23fc5b089fb0cce 0x21ec15d891d00ca 0x247215dc06111da 0xaee15d8061062e)) (q (w 0x1a721cec66308d5 0xa546ed439f8cc6 0x21ec07c839e852b 0x165c032439f80c2) (w 0x112603082bb0cc6 0x172c042870f0ce1 0xe9c5d8825d07ca 0x246418486630626)))) (q (q (q (w 0x1bec4d9867f073a 0x318c33180650caa 0x1cc47f839f0892 0x232c416891100ca) (w 0x18447682bb0cc6 0x4f409d882e8577 0x11264af82fa873f 0x91a22dc65d0dcd)) (q (w 0x22c7068e05018e 0x4cc1ca87b104d2 0x2464531891f11fe 0x281c22d89b30cce) (w 0x1aac33f89f50ece 0x4cc03289ed0d4e 0x21ec15d889711fe 0x2ec2063c06111da))) (q (q (w 0x24641f283130612 0x26f43d88085073a 0x24744d9867f078e 0x194039831714c6) (w 0x18415d889711fe 0xf8c17c4073818e 0x27d44f5833f0682 0x3e442086a70d52)) (q (w 0x232c416891100ca 0xd6c47f813311da 0x1cc3ff82bb112e 0x298c57140c780c2) (w 0x1ffc063887b062e 0x20b4488806500e6 0x23fc09988ed1196 0x18603082bb112e))))) (q (q (q (q (w 0x2e52039c66702cd 0x365c5d840c783da 0x13fc10b842882cf 0x16342178579180e) (w 0x91e3028d0107de 0x132a15dcc1f1001 0xa8417a439594aa 0xf8e15e834e873b)) (q (w 0x1c621f2c37b104d 0x10a600680070022 0x3400380110e15 0xaac22985dc88b7) (w 0x251c26a89068967 0x165e1178d968a93 0x16fe2c38229098d 0x18ee2f289c50bcd))) (q (q (w 0xb262f282c90bcd 0xaea09bc1370ce9 0xb2215dcc0b0702 0x181452889b705c6) (w 0x4d609a81368d3b 0xc944db8bbb1985 0x1fd209bc605063a 0x133c26b864f13be)) (q (w 0x3854456469f8c6e 0x214c32a86e1036a 0x1a960308871116e 0x13ec1ee82b10989) (w 0x183c22984b5092e 0xe0408244fb8e52 0x1a7452889b71c32 0x385234ec8b50c0a)))) (q (q (q (w 0x22f427d86c58dbe 0x6d404283250d3a 0x3e445786651176 0x318227dc871115a) (w 0x13ec36288710cfe 0x22dc0da875d115a 0x22c453189fb10e2 0x30841138cc289f7)) (q (w 0x1a765698557063a 0x14340648bc713c5 0x326445688af0d3a 0x199445d84fb0b36) (w 0x22d435289fb14c6 0x21c445588531162 0xab45dc44fb80c2 0x12d45c28497093e))) (q (q (w 0xab64d9860f08a6 0x18143d5883910c5 0x1a965ba8dfc8d3b 0x2e442f882430bcd) (w 0x135435288bb0b1e 0xab445e869d1182 0x22c047808d0f4e 0x22ac454881d116a)) (q (w 0x22b407c88530a46 0x2a3445c88af10e2 0x22b407c84fb1162 0xbea34ec06110e2) (w 0x2042f746a58542 0xf7422588bd0a86 0x12843c78493096a 0x13ec458869d117e))))))) (q (q (q (q (q (q (w 0x183c43888ad01f2 0x22bc32a86e11366 0x31042e3408180c2 0x1e5a34ec559042e) (w 0x7e4099824706aa 0x2cca123c7930ea6 0x22ec123869f1a12 0x22cc45a86050d3a)) (q (w 0x22b445588a9103a 0x23c28788b9115e 0xa3c08c4247811a 0xd3208ccb4916ea) (w 0x7c411f869d8d4a 0x2bf4446857906aa 0x46445d8afb0b1e 0x1e9c12388c109aa))) (q (q (w 0x21c445680f90116 0x261c3c186550dc2 0x22e445787930ea6 0x3e44588a8d09fe) (w 0x6ea08cc871115a 0x234337870d07e2 0x90c1a9423f811e 0x130c446857d03e2)) (q (w 0x8fc0b9811d0266 0x12843c7849308aa 0x20427f8119117e 0x1e4c33f860f0ea6) (w 0x22b445780f91366 0x22c4454881d1172 0x148c030887110a6 0x6ac65f408189f6)))) (q (q (q (w 0x22a440e82ac8233 0x22bc456852310e2 0x2e4420b8b968487 0x17c430384d507b6) (w 0x142401588c103fa 0x22d412188bd1562 0x8fa121c8af1156 0x1e3c307849308aa)) (q (w 0x8fe25080f91366 0x22a440e8243117e 0x22b407c88af0a46 0x214c046808f10e2) (w 0x21c454888ac8487 0x22c427d80810486 0xc946fe408180c2 0x90c5fc850e8487))) (q (q (w 0x298c33288bb026e 0x22c427d808113f6 0x113c37f408180c2 0x19dc3d08708826f) (w 0x90e046808f02d2 0x18ac124854d03e9 0xc140d5824307c2 0x12d41ef80e301e6)) (q (w 0x22fc25085f50a16 0x177415082d9062e 0x22cc28084531826 0x261c3ba88a9103a) (w 0x1da450c8793140e 0x90e45b88531122 0xb0c44681f9173d 0x208472f42478542))))) (q (q (q (q (w 0x90c45e82470bde 0x22e43ae88ad115e 0x18442980811162 0x27c41ef8c008487) (w 0x133426884d3188e 0x355a156c4530992 0xab40b484b5062e 0x2074459808d011e)) (q (w 0x29544488a190ae2 0x13c621441794de 0x133407b840f055a 0x15c4199813302e6) (w 0xaec46042ad88a6 0x38c1898b311986 0xc5c45f84a1096a 0x105c156888d0612))) (q (q (w 0x26cc50c8a550cfe 0x22f4286889114de 0x214c40e88b3116a 0xab645b88ad115e) (w 0xaee2498d890929 0x1344384854b0c55 0xaec0798b330cee 0x1dd4250808f011a)) (q (w 0xaee4488a19130e 0x128415d84d31665 0x20744598317117e 0x22b445788531152) (w 0x350c45d42bb916e 0x18ac6618547183e 0x37cc44683090626 0x1dd418b88bf0942)))) (q (q (q (w 0x22dc45688af130e 0x20412182ad0576 0x117a121c0611162 0x27f412142ad83f2) (w 0xc5c04042438102 0x151417e853a8577 0x1dd42f8862b0bce 0x142a20bc9871316)) (q (w 0x113e45e850f17ba 0x117e09884130999 0x3cc22f83f51771 0x112c249849101ee) (w 0x151422782470bd2 0x29544c5862b0be2 0x224453787751432 0x22b445784a1130e))) (q (q (w 0x22c4454881d1172 0x90c291808110a6 0x18415d88bf14c6 0x17c40dc84c8848f) (w 0x4cc537898b14aa 0x330c60585a3111a 0x22fc25083130612 0x22bc45e88ad08a6)) (q (w 0x6e459888c08373 0x22b42508a63117a 0xaec45f8081048e 0x105a0dcc0611162) (w 0x6e428488ad0942 0xaec53188bf048e 0x18445880810486 0x2061138a1080c3)))))) (q (q (q (q (q (w 0x36ba0dcc1b51ad9 0xdd450842438716 0x2512123c34f06a6 0xaee4a389410766) (w 0x1ee21fac31f1761 0x222220bc89f078e 0x27ac3598e0b1c2a 0xa346c7444f9122)) (q (w 0x5dc1c683b1063e 0xa346db44c38632 0xe2c1c38db689f7 0x15362f886b28a97) (w 0x17d61c583871b1d 0x1a7e0d183871a09 0xa4c14681050221 0x1b1614684e70d4b))) (q (q (w 0x179a373c1051cbd 0x2432375c2e305da 0x25144a9880d153e 0x148408246fd914a) (w 0x1c3e6db8ccb0c76 0x1c56332865b1299 0xec41c4831f0e1d 0x7e44a047178632)) (q (w 0x26f445347199142 0xc7c0828df68eb7 0x2fa441347a79afa 0x44418f8c4f0542) (w 0xe2c1fa47eb86ee 0x2ec21fac3b1161e 0xa4c14687f78632 0x48c3cb43f587ea)))) (q (q (q (w 0x1b960fc86e49043 0x208e2838dd91235 0x16fc2da851f1421 0xddc2d748399b6e) (w 0xc645db83b11afa 0x21260bd8297063e 0x213e1bb81770761 0x7e421486611041)) (q (w 0x32d46f783d70bea 0xe1c1c683b31762 0x1dda2fac3550716 0x21343d38d8f1b66) (w 0x172c52f858d0466 0x17341918b0f0a8a 0x1c123bbc35502f6 0x1c0088d8f0272))) (q (q (w 0xe2438b884d001a 0xc641d58c3d0273 0x1ddc6be80250646 0x1c1603080650bea) (w 0x7e4045813313ed 0x225c3d888ff01f2 0x1ddc382891710f6 0x1942fa8355004a)) (q (w 0x17d603083a900c2 0x48c385866516cd 0x3e400680070022 0x12ec65a83d70852) (w 0xe2c1c3838d1762 0xaac49681388e0b 0x37bc19185310e1e 0x5dc6028389196a))))) (q (q (q (q (w 0x242209cc3550632 0x249c46d880918ba 0x1bf2298c885107e 0xc8c32a86811bc2) (w 0x1c1438a8139152a 0x1e5a09cc3a9004a 0x247c0fc81330cb2 0x245c44b891911fe)) (q (w 0xd542fa87050272 0x4e6012806100ca 0x17d66be8d971b19 0xc642fa866115dd) (w 0x8fc48545f58766 0xed40da89bf0592 0x1b342f881890556 0x262c5c2878f190e))) (q (q (w 0x128407c81f90caa 0x32d46f78db70cc2 0xecc18c84c30e26 0x2012261c28d04ba) (w 0x33cc70784d70b5a 0x143c6ff8bfb082e 0x193c2c685c50c1a 0x2ccc26786bf0ca2)) (q (w 0x19fc3a986a10942 0x9403289b30f26 0x1efa20bc3d704ba 0x22944a2890d1c1a) (w 0xa3426184170cc2 0x1942fa825d052e 0x1841d98139004a 0x1d4209805e882f)))) (q (q (q (w 0x65415481b30cea 0x994156824906be 0x27d450389f704c2 0x1a9c355808b1c1a) (w 0x5ec4b487ff0f62 0x7e407c813302ee 0x21ec44b83f511fe 0x244441688cb122e)) (q (w 0x940308065082e 0x37fc5988e0e80bf 0x213465a870f0942 0x97414b828d1b1e) (w 0xc640bb83b10646 0x2ccc25082f280eb 0x941918a5f047a 0x368c0d68a8c8367))) (q (q (w 0x6ca124c9f91696 0x9403a81b3952a 0x5dc5338bb080eb 0xc8c52f42618632) (w 0x1ffc1b2879704cb 0x247c0fc813304c2 0x1d448b889711fe 0x4e4030806500be)) (q (w 0x34142a68d8e80bf 0x22946d1890c80eb 0x193426785f10d66 0x2a3c03a82311406) (w 0xc640bb83b10646 0x32ac3504075804a 0xaa619189b30cfe 0xab61458447158d)))))))) (q (q (q (q (q (q (q (w 0x2a3a179c2a900c1 0x18403a82f30646 0x1d602f8139004a 0x4cc5b3832314c1) (w 0x225c48c88ff01f2 0x94030807510f6 0x36cc359407580be 0x8fa1afc70f1b1e)) (q (w 0x1efc2c789bf1a4e 0x1e8c3d4879d0f5e 0x1f043dd87b90f4a 0x1e4c3b086550d9a) (w 0x26fc2a4423f8e2a 0x8fc38d808b047a 0x1ce4366835f0516 0xc8c12e89b30caa))) (q (q (w 0x1c5418c81770762 0x2d9a11fc0250366 0x247c07c81330cb2 0x21ec44b891911fe) (w 0x4e402f8075047e 0x17e012806100ca 0x48203ac54b0b7d 0x14842ab828d0632)) (q (w 0x1d62cd80750c9a 0x443c185e31055 0x16344c3800d000e 0x21342df865b0a3e) (w 0xd5418c83891b6e 0x8fe14b87768273 0x4e454a82650491 0x1d411f802500ca)))) (q (q (q (w 0x14143fb806100be 0xd7a09cc06100be 0xec4191828d14be 0x9418c817704c2) (w 0x4e4030805f00ea 0x17c03a81b28273 0x208a11fc13900c2 0x18413282498e4a)) (q (w 0xd9443d891f11fe 0x225c48f8a830ffe 0x1d409c8a95047e 0x18203ac05f00c2) (w 0x4e603a80250e0a 0x112c2f6893b1271 0x18ac65285f11b02 0x378c15081ab036a))) (q (q (w 0x2e1470a84a10d66 0x32d46db8d8f01f2 0x1b844d9860f0976 0x8fe4c387750caa) (w 0x17c430b8a53089d 0x8fc11382310c9a 0x9865e18878847f 0x169211fc23f0761)) (q (w 0x26cc20784cf0e52 0x23fc5d882a31406 0xec4012823f112e 0xc640bb8323151e) (w 0x1d402f806100ca 0xaa4012423f8272 0x4e411f8323151e 0x94594806100ea))))) (q (q (q (q (w 0x18411f8323151e 0xe2441c413980ea 0x16941e38d0a847f 0x31e2132c7290cfe) (w 0x103c11e8265035a 0x26cc1af828b0546 0xa2c5708172847b 0x23fc5d880f90266)) (q (w 0x19fc11e887b112e 0xc8c54780251366 0xc640bb823f0762 0x1d402f806100ca) (w 0xd94124405f8272 0x247c54187ff0cb2 0x21ec44b891911fe 0x4e402f8a950366))) (q (q (w 0x1cfa02fc06100ea 0xaa203ac177176e 0x18402f807506f2 0x28ec36285f48273) (w 0x5ce02f806106f2 0xd1c326860d0241 0x114c4a781730b36 0x21043538a550992)) (q (w 0x2034486812509ae 0x28ec09c866114ca 0x17c03a83b306f2 0x198462e412180c2) (w 0x230c47788eb11f6 0x4843fd8877104a 0x17c03a83b300ca 0xc64030412180c2)))) (q (q (q (w 0x4e435281668273 0x17c1bc81211476 0xbac5d8413980c2 0x4e42cd83470c9a) (w 0x17c03a83790242 0x2c9c130407580c2 0x2f64267811d15b6 0x1cfc113828b1406)) (q (w 0x5dc191884f151e 0x23bc62e88ea8243 0x80a09cc8251186 0xc8c547837905e6) (w 0x18402f80650242 0x1834682412180ea 0x2ab45c241678346 0x2ec4547822702e7))) (q (q (w 0x6ce18c8323109e 0xc8c5418a8f16cd 0x21ec47680f90366 0x1841bc80750242) (w 0x3174401407580be 0x144441888cf1206 0x21342d7865b0243 0xdcc1bb83751856)) (q (w 0x2edc52f87ea8367 0x18418c81770646 0x18211ec07500be 0x3e45f3423f8646) (w 0xec438981110493 0x6cc08f8319176e 0x184032805f00ea 0x19444889eb0406)))))) (q (q (q (q (q (w 0x1d411f8a5f047a 0x222c518859c847b 0xa84130cadb171a 0x27ac113828b069a) (w 0xc8c42788910fd6 0x19402f81b30632 0x8f403a871500c2 0x5ec0318ada84cb)) (q (w 0x4441248c4e8553 0x47c29883b1055a 0x6cc132889113d6 0x1d438a806500be) (w 0x994101823d00c2 0x1d4032823d0e2a 0x17c42448db2823f 0x363c6db86b3170a))) (q (q (w 0x297c41381b381f2 0xc8c4278713176e 0x16ba11ec31902ee 0x30f2132c319176e) (w 0x4e43fd42ad80ea 0x1945998a31055a 0x8fc09cc075152a 0x17c4248075047a)) (q (w 0x1174132423f80c2 0x8fc32d893511fa 0x1d402f8061047a 0xa2c0d98d62847b) (w 0x9841068aac847f 0x22444f5823f053a 0x213c1bb8715023e 0x8f418c805f0646)))) (q (q (q (w 0xe5211fc06100ea 0xa8c537811d081e 0x23ac41384d517ea 0xc64427823f11fa) (w 0x1c5408f805f00c2 0x30aa08fc075047a 0x6ce1d883750366 0xa2c6b181210b5d)) (q (w 0xc6438a81390366 0x1d411e82a90646 0x18402f811f00ca 0x4e61ba8e328243) (w 0x19408f81210405 0x47e03a823d0e2a 0x2464113865902e5 0x2ec41ba8bb70762))) (q (q (w 0x247c07c80630632 0x1d408f887b11da 0x18418f806100be 0x18e6d186ec80bf) (w 0x17e030830f00bd 0x1863eb8b830f99 0x1d625180eb19b5 0x17c45787cf115a)) (q (w 0xc1c6c7411f846e 0x446db86e68243 0x1094234883a82e7 0x256439984fd088a) (w 0x282c3d78bb302e2 0x20aa0d9c8c701d6 0x80e008800d000e 0xec41458291060e))))) (q (q (q (q (w 0x240c48681b302f2 0x23ea0d9c14700ea 0x18dc0d9823d9946 0x8dc02f8d4d071a) (w 0x1f9c1f687408367 0x1f143ea87d10fae 0xc446a681b30fb6 0x6ce1c6823700be)) (q (w 0x1d43fe8be11129 0x135c031406180c2 0x18407587c30fae 0x1fec5bf88ea80c3) (w 0x592030cd4d00c2 0x328c3f34063983a 0x594075823c82cb 0xde4183830d00c6))) (q (q (w 0x17c1888d4d00c2 0x2d12030c1b3046e 0x24a422d40638b36 0x186030811e82cb) (w 0x80a08fc1791c65 0x284462f41b39206 0x563da80148407 0x8f63f484b112a5)) (q (w 0x1eba11fca951665 0x33fa130c1b3023e 0x99627e8d0b088e 0xa2e3f484a311f9) (w 0x994354828d00e1 0x3ac08f808b02e2 0x6cc130890d11d6 0x353427e8a950fae)))) (q (q (q (w 0x23f2038c23700be 0x1c426a87e900ea 0xc1c1888d4d09fa 0xc344c6823700be) (w 0x6cc1c4823e80e3 0x9860758b82823f 0xe247348ded196a 0x17c6a6811f047e)) (q (w 0x2a543c4411f846e 0x36dc6c78da7022e 0xddc1ba884d1bda 0x17c1838311023e) (w 0xc340388355046e 0x47e25187de80e3 0x1c43e78075115d 0x22b411b805f00c2))) (q (q (w 0x342a030c06100e2 0x4145284071888e 0x9960458592847f 0x131a121c1a30485) (w 0x286c4b4429d8b36 0x243a156c4b50553 0x4cc48742f38eb6 0x5e443f4347914e)) (q (w 0xe563ae8cca86bf 0x1e921e3c39b00c1 0x5b404587af0266 0x1d8c47543ed82e2) (w 0x2cc44a443f59a9a 0x7e44a34417929a 0x12ac3844445914e 0x252a227c43d0886))))))) (q (q (q (q (q (q (w 0x1c6de4417882e 0x341222dc00d0352 0xe2c628445d9022 0x130e67988948913) (w 0x14463f981251129 0x25244a08dbf00ed 0x2d444b487fc8a63 0x164e2c78b908a9b)) (q (w 0x70c2cec1e90a75 0x9164e382448b5b 0x23da214c8030851 0x23d22dfc7e30946) (w 0x128c44945e39aa2 0x128c3fd45ed8f9a 0x16ec38545f58f86 0x102a30bc7030e62))) (q (q (w 0x8d421941ef83de 0x10ce11b89568817 0x373207ac13d01e9 0xecc121467585ce) (w 0x1a8632f8d268487 0x36ba1ecc1a307b1 0x61c0ff46a58346 0x7fe28b86b4830f)) (q (w 0xb4228bc1891571 0x196c08942d1834a 0x119632d84648227 0x2a5a355c6631541) (w 0x35f402846b38cc6 0x1ad614782d080a3 0x1e6a095c65b0255 0x26c422387af09ae)))) (q (q (q (w 0x1b161168a108d7f 0x2dba101c1050405 0x89c10d46e78252 0x1bf62c789168ddb) (w 0x1e92382c30d1761 0xf042f2470f9442 0x1c5e1838bb08e27 0x1c6e4ca8b311b09)) (q (w 0x315a392cb2b0fc9 0x1f04487880f0116 0xdd41b98d8e8e83 0x1dde11985b48eb7) (w 0x1e2640281291209 0x6423d3c1bd1495 0x128444b47a98582 0x2fc465d47eb9126))) (q (q (w 0x415747f78426 0x265438d893a8003 0x16ce2d985ca855f 0x23f2157c2af082d) (w 0x28aa20bc91f0942 0x1740c3471b8712 0x95c0f88340830f 0x200e69182528ffb)) (q (w 0x209c6c784a11761 0x1236246852a9023 0x2292295c30d196d 0x17dc3f648218fd6) (w 0x208e06580cc8fdb 0x3552418c2051421 0x1e40bf4839837a 0x14da41dc0ad0152))))) (q (q (q (q (w 0x14da424c3510702 0x63a29bc8490416 0x21261a8834f0582 0x2122238c62d08e1) (w 0x1a043fe462d8706 0x11e02380a68ffb 0x62e0c4818b0bb9 0x20e22d5c4530b55)) (q (w 0x1bc45fb4839850a 0x8a414e484f930e 0x2154424429d95a6 0x21561728bcc9093) (w 0x37220c1c18319ed 0xd74089485781a2 0x4de22b813690c7 0xa7a22bc6f90745))) (q (q (w 0x7345d746f983ca 0x226e0e38e3c90ff 0x96412d81e51061 0x233e10d8cdc918f) (w 0x2bf2469c25d04a5 0x23d447b88fd06da 0x77c69a48d78ff6 0x24d66fe85590a76)) (q (w 0x17ae23d84850bd5 0x31ea4a3c2111789 0x255e1e183c10026 0x38608d82e901c1) (w 0x257e32f86571299 0x263632b86591295 0x1c9c4c7c1330991 0x182410b49a992d2)))) (q (q (q (w 0x26de0da8a26935f 0x1e7e21582a30f3d 0x4aa4dfccc71175 0x2716353812b93ea) (w 0x24624afc95f12a5 0xc7c6db46fd8dfa 0x271e0bb83190e36 0x31624e7ca1502d9)) (q (w 0x19a445d49dd879e 0x19846c749e38cca 0xa4c14689f19762 0x101c330891693ef) (w 0x27e6199806503f2 0x27f6486866111fd 0x257a501c0e9139d 0x814082495f931a))) (q (q (w 0x27442b9498d857a 0xd444c6834e8ae7 0x282e2b98d1b131b 0x63a50ac1cb16f5) (w 0x26b4619806b0276 0x289609d81929443 0xd322b0c1c10ac1 0x15cc4e0813b031e)) (q (w 0x1d3c653457393a2 0x289609e8a248e9f 0x3237ec6fd123d 0x5dc19640f581ea) (w 0x28ae108818e944f 0xe8c12e83551975 0x298612e8e1a9497 0x299e49c81b51109)))))) (q (q (q (q (q (w 0x127638a849d123d 0x283a38aca4b074d 0x1cfa507c0e904ba 0x292e1bc8289197a) (w 0x32ec15e82810209 0xde451d821318be 0x8fe6db823e9523 0x97404281ab04a9)) (q (w 0x1b841d3817105f2 0x2ad212ac6fb1346 0x2a760e483050542 0x33840c6ccdd0319) (w 0x2ad60178dd0953f 0x26ca55ccdd30d71 0xecc4a846d78dae 0x2afe332865b1292))) (q (q (w 0x5b2563c1b51515 0x167c6b94ac99346 0xf0c3894ad18356 0x2b6e30784948e27) (w 0x124a570c9a302e1 0x6d42244ae396c6 0xf740428a6c95df 0x286e50d849695f7)) (q (w 0x1322585c03103a5 0x32da58fc6a714aa 0x95a593c3210636 0x35ba594c253182e) (w 0x23ca5a5c16d12d2 0x3042563c877158e 0x20c25a8c3790636 0xc845a8831b1476)))) (q (q (q (w 0x1b42c5483186f2 0x5c25b1c21316a3 0x1f40bf4b6f8116 0x48c0b74b738152) (w 0x2e605c817096f7 0x2c0804b7f8116 0x30437f4b898006 0x2d437f4b8d88d2)) (q (w 0x111c48d447588ea 0x2c1658284dc972b 0x2b25cbc5a9022d 0x184410b4b7396e6) (w 0x1de41188b48973f 0x2eae14781169747 0x39408580b502d9 0x29e0aa80a6816b))) (q (q (w 0x55618f8319022d 0x1e5a5d6c9b502d5 0xc2408b4baf83e2 0x2f2e1aa8a789787) (w 0x1d2427c663109d 0xc744a74bcd8cca 0x2f6e48d8d530942 0x2afe3308abf129d)) (q (w 0xe9c1d181d70801 0x2f860e389a497bf 0x22ba5f1c2eb118d 0x26c0c84be9896a) (w 0x268c0b54bf1890e 0x2fd60e4854297e7 0xafa030c0611161 0x46424b4bf788a6))))) (q (q (q (q (w 0x4664f58a1905f6 0x22c44f186310b8d 0x2fe653189fb0c9a 0x165c2b282e71985) (w 0x22c44f18bf90b8e 0x324a5fcc9fb14c6 0x2ec2600c44b08a6 0x27ec326859705ce)) (q (w 0x199c48c85c70aca 0x300e5318bf90cd2 0x175c3b689a31619 0x140447f88ed08a6) (w 0x17c3ff89170fb2 0x89c13f80c5193e 0x2ec41ed850d1236 0x17c430986110c0a))) (q (q (w 0x326448a85651806 0x298c2e587790b8e 0x2464466891313f6 0x18465fc86690cce) (w 0x2ec25fcc5651829 0x2caa601c325063a 0x225c6f5811d163e 0x193c60084cf1352)) (q (w 0x2ec471082e705c2 0x23b447f80eb17f2 0x24642d48c030fb2 0x27ec53188b10cce) (w 0xff451a4b1f8c22 0x132408684110826 0x9c52a86970996 0x273c5a986a70d52)))) (q (q (q (w 0x2d4e25180e91656 0x2d4c08e8133160d 0x166c45c881d1166 0x19a44fd861113c6) (w 0x2c7c33488af163e 0x22b44fd864f099e 0x21c418e87cf05c2 0x2c7c3348a630616)) (q (w 0x1252459ce2105ce 0xa841ee82f71426 0x2fe46614a138a82 0x278c53185a91166) (w 0x2c7c33489fb0c22 0x22ce2de850c8c23 0x13324f1c60f0a15 0xb9c32749fb88a6))) (q (q (w 0x172a583c61314c7 0x209a58fc5c703d2 0x362a5a9c091181e 0x353c600c00d000e) (w 0x301617381649807 0x228260accdd1821 0x9943ec4c178556 0x1f3c07788709837)) (q (w 0x2b8e1558ae29847 0x2362612c2ab05f5 0x308428748d9933a 0x30862b28a5b174e) (w 0x1c2d381fd0285 0x1de46db8011001a 0x308429086131746 0x85c5cf855915ca))))))))) (q (q (q (q (q (q (q (q (w 0x2e7e3088a968287 0x184c6618c2184ba 0x171c31a85a917f2 0x8e41d34c2b8b9a) (w 0x2bfc3a8852d0af2 0x261c4488a6f0de2 0x45c2808cb71586 0x37bc6618e0714a2)) (q (w 0x166c2e28db7020a 0x3804308858d0b52 0x8e661585650a8a 0x15943088a971985) (w 0x8e42e5825d1856 0x165c3838c2a9587 0x33ea11cc2391586 0x83a383c00503e6))) (q (q (w 0x184408882590e8a 0x1d742f5870703a6 0x2f1c2cd85c51902 0x158c7008c0f1a5a) (w 0xc740d18c2b0aca 0x184c18582e705c2 0x20ec3d245eb8472 0x2140458df90336)) (q (w 0x5045468b6701ae 0x40c5e3847b00ca 0x7bc5838d7f0e8a 0xc742b2861103a6) (w 0x8e418582e905c2 0x158c2d383db0b8a 0x17ac2cd8e011856 0xa46fc870e81af)))) (q (q (q (w 0x1940bf808316ce 0x2c1c5948745178e 0x30ac2b18e010c22 0x17ac10e830b063a) (w 0x35c00182390346 0x10142d3859b0b8a 0xa60a18c2b0472 0x3e43e98317102d)) (q (w 0x3c0048a8d00ea 0x233446288c90026 0xef41df843b010a 0x1ffa014c6110052) (w 0x184445888970f0e 0x15345a588948107 0x50613f8cbc81af 0x2b4c3cf82290ca1))) (q (q (w 0x1da444841438b52 0x2a5a11cc5d903df 0x82450842e995e6 0x129c07584928a9b) (w 0x105436182008ac7 0x1334110805d0842 0x1ca41a1833f131e 0x17743b6876b0d02)) (q (w 0x136c57c405d8266 0x88665782588403 0x268c1d189711655 0x183c24b433f8df6) (w 0x1a0637086548bd7 0x26ca31fcb5f0c7d 0x274c32a46c38c22 0x1c3e6428a6e8e0f))))) (q (q (q (q (w 0xbb617682e30bd1 0x2ca3b6c1251861 0x1d342aa478786ee 0x364c2008b310c4a) (w 0x184441288ef11fa 0x5ba2aac8f9115a 0x2ef4413479f8d0e 0x39441298c290a66)) (q (w 0xf14358483b8426 0xc7c6ce497193ce 0x2b0e51488f293a7 0x3402056c1e50159) (w 0x209c0408c110462 0x196447d88fd0636 0x79401288f10cbe 0x2be626a84fc95e7))) (q (q (w 0x2d2e31982eb0651 0x6fa1f2c37f07c9 0xf1402f80990d22 0x1a525dec19f004a) (w 0xacc25684a90be6 0x19e426786d109fa 0x88c0b081150ce6 0x1ccc1d1835505aa)) (q (w 0x25640588a330de2 0x2cf44b781070d4e 0x38c01788fb02e2 0x2094477811b064a) (w 0x51c19988771186 0xc7c456861103aa 0x2ba34ac085004a 0x23140cb807903ca)))) (q (q (q (w 0x1145de869501b6 0x13d203cc17511da 0x7940f680af081a 0x1a5406f80790066) (w 0x23b40ba88f1118a 0x1df2019cbbd008a 0x76447d407995c2 0x23c4462807f180e)) (q (w 0x126418f88ad0c22 0x2bc55288f70066 0x57a03fc04502ea 0x1a2c267819701b6) (w 0x2944b6873d09fa 0x126404b807f04ba 0x23b40ba88c50066 0xc7c4568611008a))) (q (q (w 0x5d40564033977a 0x92019c033008a 0xa6c3088c1d1566 0x129441383e502ea) (w 0x1160718033004a 0x17a426a8d931301 0x23ec4758bbf11fa 0xb8418e80a70c9e)) (q (w 0x46c24c8ab31696 0x1144b880050086 0x2744252882701ba 0x5d414d861111da) (w 0x17c012803307ca 0x1fe5598826808b 0x9e42e881b50aa9 0x1b3c31b843d0566)))))) (q (q (q (q (q (w 0x1a2408a86af0da2 0x88c0eb81950ce6 0xe9c1d182f705f2 0x23ec27e84ad0952) (w 0xb4c18e8611115a 0x1f405288270762 0x1ccc0b0815d099e 0x36c4b989eb0de2)) (q (w 0x41c35489590162 0x38c0178171078a 0x27c461882511de 0x5d40a3833310ee) (w 0x9401983e511da 0x2cca052c045010a 0x46c18c84990c22 0x133c03e80a3104e))) (q (q (w 0x23b40ba816102ba 0x114012803307ca 0x25c1e240a3814a 0xd42052c045004a) (w 0x36c04b89e700d2 0xf9402280a50146 0x3402019c0250066 0x16342c788fd0702)) (q (w 0x1a67288b48808b 0x209a051c11d02d9 0x163c02288fd1a5a 0x9ec65d40458b1a) (w 0x882052c20506ea 0x209c0e085610872 0x2b647888c5014a 0x2c61b98375104d)))) (q (q (q (w 0x23aa06dcbbb0281 0x23442bc40dd8daa 0x7c470988fc81bf 0x68c2db834d1a0a) (w 0x11427f82bd0c12 0x67c613850911ea 0x23f2022c2e7004a 0xf941c087fb16b2)) (q (w 0x7c4614415d904e 0x29e43a9825d0af2 0x231a0afc58f0f26 0x5740e085610872) (w 0x2b4456861111e2 0x22b2056c045004a 0x6741ba861102ba 0x58603988ac82bb))) (q (q (w 0x75e2c786590c7d 0x574413832102c1 0x941aa80ad10b2 0x181468240ad808a) (w 0x61c2bc415d91fa 0x57c1b4836b168e 0x1d4c03281d50b1e 0x23d427f815d0f26)) (q (w 0x11ac0328e451a7e 0x6742db833311de 0x2b40128611115a 0x1db43ea415d8642) (w 0x4e43fd817b11d6 0x23b422387ad06be 0x196432a89a302bf 0x30c20b0c877004a))))) (q (q (q (q (w 0x1f5443b874516d6 0xd34191811d0542 0x23f430289cd06a2 0x209c056802502c2) (w 0x22b20b0c04502ba 0x584308818788d6 0x9f4727416190b2 0x26346f882051736)) (q (w 0x2b40ae882702c2 0x9447888c5008a 0x2be43108592808b 0x261c39988eb09aa) (w 0x1e4c3b0858f0b86 0x2b647a88ed0cbe 0x1eb43fd8a150ae5 0x9ac13b8b4100ca))) (q (q (w 0x97401288c5115a 0x35345c987fa82bb 0x39e43d6817b02f2 0x195437d815d0762) (w 0x97402288fb0cbe 0x38ec23b415d91da 0x2b4476815d06aa 0x19544c386fb0f06)) (q (w 0x11447d865f004a 0x2a32056c8fd11ea 0x884042873f0e8a 0x2940b388270382) (w 0x941bc88f1118a 0xa84197811082bb 0xde443b87d50e96 0x3743fd4161804a)))) (q (q (q (w 0x1a1c0bc88ed1a9a 0x197c02f874502c2 0x197c0ae885911f6 0x16dc056804511f6) (w 0x4744da879e81bb 0x4e4516835110b2 0x79417588270102 0xde406e83b108ba)) (q (w 0x23ec32f802511e2 0x3762db80ad008a 0xcc2d781c104b1 0x1eb40b382050132) (w 0x97413b83550e2a 0x195435985a10df6 0x23c446288ed00be 0x2b447d865f004a))) (q (q (w 0x11406e88ad0b6e 0x57636982f8815b 0x23ec32f8d4d03b1 0x2b402280dd115a) (w 0x38640638826815b 0x1182063c50919da 0x17bc42280dd81a6 0x58615e86eb069e)) (q (w 0x23f4476805f07e9 0x940568045018e 0x33b411887f6808b 0x167461440c78466) (w 0x31c41381678382 0x584022821314a6 0x16dc01280ad0a12 0x6ac46986a0808b))))))) (q (q (q (q (q (q (w 0x1bd437b8b130ec2 0x184445685470e2a 0x163464e8a9111f6 0x231410985870b6a) (w 0x23cc2db802510ee 0x1a4472740ad808a 0x6fe04e81be84f3 0x110c5828c671665)) (q (w 0x261c3c186550df6 0x23bc30f88ed0cb2 0x7542e888c3104a 0x1eb2159c8ad0b1e) (w 0x9dc1a287fb1416 0x1acc38a8b410692 0x1bec15988fb0c3a 0x23c446288ad0caa))) (q (q (w 0xace47e8659004a 0xc7c1b5c7451709 0x23f4150865910ee 0xf94190861c87cb) (w 0x2b447a82790566 0xace0128161033a 0x214312874500f1 0x8842f8865f0a8e)) (q (w 0xc7c0f08d0511f6 0x23c401283790642 0x338203cc19d0b6e 0x18145288d05068a) (w 0x17c468243e5833a 0x25cc1d1862506aa 0x151c32a88910df6 0x184445683e511f6)))) (q (q (q (w 0x67405682b300f2 0x58402288f30b6e 0x2c2c1294079804a 0x81413c80ad84ae) (w 0x940b08079104e 0x29e44564079808a 0xd341aa83730c22 0x9e40128213057a)) (q (w 0x11403c875d04ba 0xace4c8879284f3 0x337c05643e58a5a 0x1e43ae821304f2) (w 0x11aa03cc045004a 0xfd642c82798cce 0x11de4e5817b0271 0x2d9c27ac11d1565))) (q (q (w 0xa4457988270aab 0x1d141bc83b10272 0x18dc1fa88ad08ee 0x19945b44561804a) (w 0x15840bc88ed0ff6 0x18dc01284770e8a 0x305223bc3f5115a 0x2b1c05c804503e2)) (q (w 0x941fa88ad06f2 0x21643d6826d0d0e 0x15866738c148173 0x197c2b080451585) (w 0xc8c18c89cb11f6 0x1a1c13680b90e8a 0x216443b84770f5a 0xfd445683790c6e))))) (q (q (q (q (w 0x305205cc8eb004a 0xfd611382311a02 0xec43d6817b0e89 0x1b8412e826d05f2) (w 0x216443b8655190e 0x9b605c88fd0cb2 0x393a23bc3191cdd 0x1a1c514456182f6)) (q (w 0xec409c825d0b3b 0x30522d0c8590ac2 0x21dc2d088f3008a 0x9405c88fd0cb2) (w 0x7c413645a188ee 0x15841d8426d8b42 0x23cc0228c150102 0xc6418f826d036a))) (q (q (w 0x9442c88f110ee 0x15866a58b3084db 0x23cc02288f904da 0x28422d0c0b911fa) (w 0x23ec190831b02be 0x19544d18c150b42 0x21dc0da88f3008a 0x23f432c885911e2)) (q (w 0xbe20afc0250172 0x57c2d0c7450d02 0x23f432c887704da 0x168443b415f8172) (w 0x11dc05c88fd0cb2 0x9b6012815f06ea 0x23cc022856111f1 0x11dc47d826d036a)))) (q (q (q (w 0x57c1ba80b10642 0x23f442c8877004a 0x23f432c81870172 0x1c5205cc8590172) (w 0x1e447c415f8426 0x135c47541878172 0x111c3d680330ff6 0x9b624c88ed09fa)) (q (w 0x45444882d50cf5 0xe8c1d3822304ea 0x23bc0a389870de2 0x158631b8333104a) (w 0x132422184510d5d 0x29bc52a84d70f42 0xd3c08e88eb11da 0x22444f582f50542))) (q (q (w 0x88c1b38275032a 0x1bc41d183a706aa 0x1fec461882511de 0x184445681870ac2) (w 0x18444c3802510ee 0x11460e58486830f 0x1eb417c80330e89 0x2d0413b86e10ff6)) (q (w 0x261c3788a970caa 0x1844456818711fa 0x5ec14d418790ee 0x23b473c8e3b0f5a) (w 0x317c102873e84ef 0xa843a2827711fa 0x21dc01282f505f2 0x22444f581870172)))))) (q (q (q (q (q (w 0xa6e4c3878311ea 0xa6c2b0c66511d9 0x28b46248ab68537 0x1e405c45a18762) (w 0x16d46ef850c80f3 0x29410983790162 0x371c35c4621918a 0xf144f3806d0136)) (q (w 0x16d45c78c3908a2 0x231405282130b6e 0x231405285b50a1a 0xa6c03c86210426) (w 0x61c01285b70172 0x15fc6e389a48b6b 0x345c036858b15da 0x52c5c781511872))) (q (q (w 0x2d4233dc213069a 0x21540a8867b0a1a 0x30440a582e50b6a 0x1e43108b8f069a) (w 0x16dc0c3829b0426 0x279a03cc0250172 0x2e3c61c8067090e 0x84c4d282530d5a)) (q (w 0x9405c82370666 0x16820a5c0790356 0x23b413b88fd141a 0x261c5b387830e8a) (w 0x9405c85b70ac2 0x61e08e814b11ea 0x23ec23b865f06d5 0x23c443b898d0642)))) (q (q (q (w 0xd44102834f0542 0x9de01280b9030e 0xb940e783211421 0x1fa14dc2051a0a) (w 0x1fe1a882050642 0x1d6456084bd11d5 0x163c2bd807f11f6 0x1d4c3b4829b11fa)) (q (w 0x261c3c988910f06 0x7c413b88f90ac2 0x61c1a783510542 0x9405c85b711e2) (w 0x23b203fc14b11ea 0x19644c387831c76 0x23d403f837911fa 0x235a03fc0250296))) (q (q (w 0x52e3fd88fd09ca 0x18443788ac51159 0xc94413418780fe 0x9405c8c11040a) (w 0x43e0d1810e84ef 0x9de2db857104ee 0x1794543877f08c1 0x9dc02286050eba)) (q (w 0x1fc30885b704da 0x1d1a022c0250ae2 0x9c425484ad06ce 0x1acc0ec83a304ea) (w 0x230c41288ef11f6 0x9b603f88ad0c22 0x137a13bc44f1a65 0xd9c33c82770886))))) (q (q (q (q (w 0x35141d1827504e2 0x23bc13680450faa 0x22b430888c3104a 0x61c39986f100fe) (w 0x45416a836a808b 0x35141d1827504e2 0x23bc02287fb0066 0x941998877104a)) (q (w 0x1bc403f88ad0c22 0x2c12022cadf0c6e 0x2f7c13a82770886 0x1eb401987d51a8a) (w 0x11447e814b088e 0x16dc461882511de 0x1fc456861100f2 0x23b43c186f10ae2))) (q (q (w 0x11603f8611130e 0x84c0a5ce5d04a5 0x22b402288f50356 0x2e403c807f0c22) (w 0x39446ed4045804a 0x2d3c3264079904e 0x84c569407f86fa 0x61e2028cc08173)) (q (w 0x23145258d4b155d 0x1acc456826d8512 0x9c6012804511ee 0x23da13ac66111d9) (w 0x9d4012804504da 0x9de29a85cc84db 0x10ec1be824f1975 0x169c2d4841b00f2)))) (q (q (q (w 0x231443282770b96 0x11447b8a890172 0x9c412e861f004a 0x7c4551407984ea) (w 0x1e4c37887530e2a 0x1e44798501130e 0x9c412e826d115a 0x23d447c88c504ea)) (q (w 0x9402288f70172 0x34b40fd85c880f3 0x7c410285790b1a 0x22b401288c50e2a) (w 0x1e4c3a989870de2 0x11447b83b30c22 0x9b612e83a683f7 0x14044c386f103f6))) (q (q (w 0x22b430888f511e6 0x7ee02288f70766 0xc742018481096d 0x2d4c4138613042e) (w 0x34fc2ac80db0a72 0x1e447d83b303f6 0x9447c88c50172 0x22b203cc04511ee)) (q (w 0xc6c2e68611141e 0x1a447d40b98356 0xc7405c87d480d3 0x23ec2ac853b00d2) (w 0x1a602288f710ee 0x97414486b31159 0x1dea05cc04511ee 0x7ee2e680db8a8a)))))))) (q (q (q (q (q (q (w 0x1a432b8d930172 0x1e447e804511ee 0x23f432b81fa80d3 0xa2472c40b98512) (w 0x11405c88f6842f 0x1140fd88f68173 0x1aca0fdc8fd0cae 0x2e445681fb04ba)) (q (w 0x34d405640b980f2 0x5c20fdc04511ee 0x14b42ec86d305e2 0x15144d189910ed2) (w 0x140432a87931122 0x84c47a85cd152e 0x18444568e5d03f6 0x23dc01288f910ee))) (q (q (w 0x23ec03488f3008a 0x81459342718172 0x85c14488f104eb 0x2e447d8271042f) (w 0x1a402288f7004a 0x23dc10b80248173 0x39343c94217808a 0x7c410988f50a02)) (q (w 0x11447b802503f6 0x23ec10b861111e6 0x22b472e88fd0be6 0x17cc47d82170c22) (w 0x1e447e80690172 0x337441d406991f2 0x84c02288f70a1a 0x1a601280690a1e)))) (q (q (q (w 0x1fc67185bd104d 0x143c2cd80250a1a 0x25da03cc04511ee 0x23ec03fc25d0a8a) (w 0x171a05cc5cb0b8e 0x2e203fc5cb00fe 0x22b430888270c26 0x23dc2cd864d0be2)) (q (w 0x22cc28741fb808a 0x209c1be81fa842f 0x23dc10b81fb804a 0x9403c820d008a) (w 0xde40c340798a1e 0x942cd80790766 0x1e602288f70a1e 0x364c32b805f1cad))) (q (q (w 0x23dc034877911f6 0x1e447e850d008a 0x9c62c08c14842f 0x85e10b80250a1e) (w 0x23ec6c986570c7d 0x2c45a283210b1a 0x23dc012821706aa 0x1e447e850d008a)) (q (w 0x23b426a88ea842f 0x23f42c68b5f0c86 0x2a9a13bc3550c22 0x23ec6958bbb0672) (w 0xa6c6c9807e8537 0x22b4308850d04ee 0x1fc2c08c1084ef 0x22b4308850f1b26))))) (q (q (q (q (w 0x1a403c821704ee 0xa6e012804511ee 0x34aa178cc110049 0xbc41068581154e) (w 0x1a410b82770a1e 0x1e414d88fb004a 0x9de02288f70a1a 0x143413b83391691)) (q (w 0xa6c47d804511ee 0xba430880da84ef 0x11447b88fb1b26 0x85c456861100f2) (w 0x143c138877880f3 0x143403c82e7004a 0x1e613b804511ee 0x209c18d886b11f5))) (q (q (w 0x1dea06dc54503da 0x34c419642179b26 0x173439f8c1503da 0x9c61bc82430766) (w 0x1d1213bca971159 0x2fec3438ac700be 0xa4c03c806910b2 0x23dc2e6825d149e)) (q (w 0x173412e8277008a 0x193214dc04511ee 0x1fc2f88d9313c2 0x23b464787fa85e3) (w 0x1854475864f178e 0x23bc2d4882706fa 0x23c446188c5104a 0xbc410b885911f2)))) (q (q (q (w 0x15140348025115a 0x156447d855b0aba 0xd9e02288f70536 0x156447d8545042d) (w 0xdae02288f70536 0x172c1b5859b04e1 0x1a402288f7004a 0xdae30a8aec84e3)) (q (w 0x364c227c77b11f5 0xa342e2882706d6 0x1514012836704e2 0xa6c2ac88fb0aba) (w 0x364a1b3c04511ee 0x171422785f115da 0x23ec2a2802504e2 0x11447b829b0ab2))) (q (q (w 0xbc42d3821684e3 0xd9c1ed8271115a 0x15742ad855911f6 0x23dc47888c5004a) (w 0x9c614d8545008a 0x23e447a82b30371 0x155c5308ad28567 0x26dc02c816e85e3)) (q (w 0x2b64078816c80b3 0x1b0402c808f0676 0x209c1698b4314fe 0x97412f85cb0b3e) (w 0x85c47d8565152e 0x230c41288ef115a 0x268c2b880250666 0x195436682f111d6)))))) (q (q (q (w 0x6d414d85450566 0x1e413888f310ee 0x11447b806910b2 0x23e2cf80da80b3) (w 0x23c2e58a610b0d 0x1dd436682f100b2 0x6d415989870caa 0xa6c2a2827111e6)) (q (w 0x216402288f710ee 0x1fe202cc07900d2 0x101466e8ab30b36 0x23f4121806900f3) (w 0x11447b80251cd6 0x33ea047c0590c22 0x166c10d800b00d6 0xde40478cc11822))) (q (q (w 0x39ac47e83b30486 0x9403480590c22 0x2a9202cc04511ee 0x198465140698526) (w 0x209c18f88ed1a9a 0xecc47d802506f2 0x31aa047c04511ee 0x11447b80db8b52)) (q (w 0x17a43bf8ce481e3 0xaf4306821795ee 0x1641bc80f1011e 0x33942f4408f804a) (w 0x279a078c77f057a 0x394465d8211037e 0x193c3bf80f1104e 0x271918a)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,810742502202146832),(17,10847144907794660253719),(18,12483739734),(20,1139547611097399488),(21,9187577560622870315190),(25,819741454113054806),(30,10330573020586223779857),(34,12214739030),(35,7416311777693990502540),(40,1085489020795371696),(44,16241836118),(46,284758249185828961997027688494),(47,1425561),(48,864791742359535663),(49,9335137998015349399721),(50,1425454),(52,16174817449),(54,914334090999971996),(56,1134986278518661213),(57,62126769537071),(58,576514084724989977),(59,13651113095330943262770),(60,9335137971623714734252),(63,8892393563416928616513),(64,1026919682966642856),(65,1441257446358351968),(71,139101174415446),(72,12886425686),(80,7084234324780115484736),(81,19194404886),(82,873804443132747949),(83,66799055198962212339302536),(86,8486322025807343861928),(88,869298644482064470),(89,869298093920854161),(90,1288183430961635347),(92,74962293209670425424609345),(98,139101979648157),(99,72544293992038858606633133),(100,1139547611231781084),(102,58639839069350577686372486),(107,157242646298646),(109,139104395731117),(110,14228807835),(111,576520133112774698),(112,534854175943384603354314457224),(120,9003105604188365086901),(122,8412557569709195894923),(125,127558852468871),(129,12215058583),(130,1026919683100868776),(135,9335174029561348718773),(136,8633923006042299809964),(137,563013731606028348),(138,2515266397298923014271456770277404),(139,1089970077414260850),(140,1042415336882693115867868577814),(143,8486186877131357364311),(144,9150454355904878149752),(147,576519582752784426),(149,126039482375448200147861563),(154,122407096840672632358789126),(155,19109680895795185690677187267669344262),(156,869297544030847121),(160,8892204445222357557421),(161,9335137998015013953709),(162,122406174435908355400884239),(165,788223404419317825),(166,1139539910891774106),(170,1089977224239718514),(171,9335174031210683146397),(174,1396146124343132175),(175,96722736412686121257926721),(176,133605830910133),(177,33853612676368513775452176),(178,1080962878159519856),(179,1040455770481967273),(185,1094500065857601704),(193,4462635250374772020399927075176592),(194,74962256293718159898493070),(195,1139547061408858300),(197,203417369329699),(198,68915671624570731549229206),(199,873792345753075846),(200,873796743799586950),(201,124804368777350),(202,14905419600110310195234),(203,873791246241448070),(204,873793445264703622),(205,873797843311214726),(212,107214464712872),(214,12214550551),(215,4722884455657577725994),(217,98967590600794),(220,108203104088588605979025455),(221,1468229558448218118),(223,96768768680071),(226,8966176081197418266670),(231,626472622208523650349258932396),(232,9335079425928473149594),(233,1035927981128999046),(235,563013732679901244),(236,576527280340926529),(243,594269253716565678909459382412),(247,3039360),(249,10470252679),(250,2170465435547780508135207559380998),(251,136901479989334),(253,76473228925131134346788950),(254,136904701657289),(255,307042983687456028022492430370),(256,8458366497383761163933457907425306),(257,76472970675220451356410024),(263,9597616150),(267,76473561196214090502463666),(268,139104396075057),(269,1053937981860438154),(270,1053944578930204810),(272,8412584591307429953678),(274,1139544311153205436),(284,576524531696156722),(285,76473450448188506404946088),(286,9298275989428407902297),(287,76473745663674068514472104),(288,1103507265045233832),(289,1139543762806513837),(290,216198623455821838),(291,68915893003518413156712602),(292,170436315504695),(296,56826413428426639160983694),(298,130872677099391716264697878),(304,576510785921441817),(306,34759975017706603029930001),(307,13577348635934796931113),(310,175933739761729),(312,5132053817914179601844601743573078),(313,1441222253865148433),(314,75264044855605821913292971),(315,105561706905648),(316,7583834159),(325,1134990677303369817),(330,132506654679185),(332,1080943082922696719),(334,76473450479738993235148974),(337,129206173704365),(339,1139547611097522349),(340,188572351553558),(342,4243161012903638163478),(343,623996742129952887596410413144),(344,13288718411),(349,8633945489401927565418),(351,576511335945879578),(356,9003105606937009897652),(357,1089973376620331187),(358,4722929486155488092219),(359,1089973376486105234),(360,9187564032778806100141),(367,1067480117562171565),(372,132506721452097),(374,133604757184693),(377,1288168044376326158),(405,9150666051479267508263),(407,136351657074840),(410,127008761110697),(412,1085466478122246230),(415,130873119857278283789377561),(419,138550948364315),(431,106114483200145),(432,1040432129505370247),(433,59822521789457141373682874577469112358),(440,70126220951324129169359015),(458,9298276039463570030770),(462,170436315242534),(463,842259452384034912),(473,139104932995265),(477,2028404386283927211470834052063238),(482,842259452384034902),(483,869295341987176495),(486,138555110088899),(489,6715299453201394581518),(491,16980418716),(492,9335169496821240537242),(497,1094478076094881946),(498,576517933821083686),(499,127008157278374),(500,111064164450439),(502,1288131757673406486),(503,1139547611231649980),(506,76473745415953549154984109),(512,123617277192009961460531234),(514,16980476085),(515,9150639005139001606187),(517,130302598029450),(522,1486246156249423882),(523,138546787590233),(525,128656552321162),(532,810742502202245148),(536,8154384215269987958920),(537,1080969473349263407),(538,18777373921608059592012769921887248418),(546,9298212957725321977899),(548,16624574905800796888285198),(552,127005338452103),(555,235304078811196),(557,1026919682631073959),(558,9335151511563211866289),(559,1558304301049856011),(560,14228807826),(561,16242073746),(562,563003285641371677),(565,70376328011823),(568,4192714342501109059614731114031183063327055906),(570,16617236399593237087901235419493253126),(571,106114416058454),(577,133605831155925),(579,96218677297287),(580,1139544861915488429),(582,108202698242201286385262615),(590,16913399937),(594,842269349196734606),(601,111829881506892948957519927),(602,12618090910408166268950),(604,16644776088),(605,819754099772031030),(609,102265051127866),(611,8707921672960638042284),(622,123315045737123898500644930),(625,1012665177679282903948303024157),(627,73450877464594764864536748),(628,2028478672963555933725056765018140),(629,6752197464743073595478),(632,837769592356388891),(634,12550840347),(635,133605831188693),(637,8892353066758370107560),(641,1139543209359564969),(642,132506923311277),(643,4722884429816101527578),(645,12618090910408166268998),(646,16242229475),(647,16242262243),(648,102265050841115),(651,2028404386284037923462673126735878),(658,14351864159359312551942),(661,68915892985504014513070252),(663,1135012665723912256),(664,7505115548279785466268318564147250),(667,76472970648196653763477643),(676,1135035756072149085),(677,1139535513248047272),(678,8670996634326321684648),(679,1139543212647915689),(682,102816484950038),(683,139104396075184),(689,1540297598853333017),(692,1117024664621465768),(693,98414881333303),(694,1117020816129196200),(695,1117024664621220008),(697,73449401725068867697614982),(698,63145347830456800377835441619514777626),(699,119305401016411),(712,111613115228333),(713,4722929496602325114972),(715,139104395698349),(716,684615869347332120),(718,43526052336527564245172271),(722,1558296054712582203),(725,111829881547431942942285874),(726,1040455771018895529),(727,8412557569709464420508),(728,66497856869815823421882521),(729,623996742093032377854448730280),(733,576527280341049432),(735,1080947480969617497),(736,1139543211641364653),(743,3837386676579804241942),(751,1139547609687883957),(753,128653061865561),(757,1932092074401251350),(758,837753100084912186),(762,702645111263797276),(764,34760233285634986286137366),(767,15053083660431359901748),(768,13724936101522781667380),(769,282270278373146871828672757766),(775,3514711),(776,1572993),(779,614090803520885369427733774424),(780,9297978721614217019446),(781,9298280542513911234761),(782,9298276039463032750258),(790,626456299680560257235109888134),(791,9335174030110165246157),(797,1099011914909302966),(802,68725248630813),(804,1139543211708489904),(810,3539072),(821,14351864145614343323654),(822,96218677321867),(823,14499438098204019736582),(824,130304678666394),(825,14315123789751604543522),(826,139104328958133),(827,15089733908562725388294),(828,15089887040847405711394),(830,1089954680828477532),(831,3514655),(833,1121528813870129327),(835,79170608947215),(838,163421989087055435124835434502),(841,3318037),(843,3449113),(844,3514649),(845,3547417),(846,93698687838172068329078806),(847,9335151511563211907253),(848,13577348635934797389872),(849,9335137998015349260457),(850,9335169527061702738093),(853,1441218405574500369),(855,14942313105852063088706),(856,846779546430816403),(857,8120705072),(858,9187564032778806075537),(859,3187015),(861,563016480385097815),(863,1080949682140356701),(865,3506368),(866,1067478468093370536),(869,211692274780913678),(873,3288653839),(875,70374851321870),(877,1090003058870198289),(880,3547447),(881,139102986444981),(882,32340979549720044529565710),(883,38689205305894383349358621),(886,1053939631262097546),(887,80273610948709),(892,1080969475564863632),(893,3547457),(894,1135039063197065312),(895,2028448957264014187361744988487686),(896,1135043453593067613),(897,1035908187906162790),(898,869295345477451872),(899,8590147598),(900,15052993570294320398402),(901,1080944184179867760),(903,576524531696025650),(904,3187019),(905,16376553667),(906,96721223748140282277789761),(907,869295344940548192),(908,8855491099955487432747),(909,869290946961080477),(910,1099011913835569335),(911,316947410253454002462005059606),(912,19940752691209069401735408180678549551),(914,10552627564842222018586),(915,2842911),(916,3514715),(918,2515266406971510306941989988876316),(919,1020159311159652016200616706113),(920,1116972981198831736),(924,3514721),(925,1053922586415644778),(927,1139516821147582617),(928,10552672603039532548143),(930,12215058455),(932,11585073225236054728730),(933,30239925411854),(935,199568944275503),(936,3416427),(937,3481963),(938,846779546229276694),(940,114852565094406983399596124),(941,9150454359204419666040),(942,15705358563),(944,3481969),(945,68725987041368),(946,3383667),(947,3416435),(948,3449203),(950,1288079524898250777),(951,6973711533059362496566),(953,8892357563211104788625),(955,76171182140359338062487722),(957,70376865300584),(959,1099011912359174291),(960,1288079527045980185),(962,5132066196407620016681475903127746),(963,869297544165040273),(964,1035913683047768091),(965,16175169641),(966,96768768655495),(967,576509136654090295),(968,1139544311153000629),(969,3473536),(970,1139544312226742453),(971,576493741612023834),(976,576514084724908058),(979,8670811988390934077609),(980,7158178974346951868550),(981,134156727894228),(995,684627416971264024),(996,72846340947973834312057026),(1013,102262702284858),(1014,20106946762928426961919654196513439778),(1015,12765561280206010277917),(1019,76171182131326297667141807),(1020,1053937981860438171),(1022,130872714015405558066536474),(1024,8412557571358731739286),(1025,8633913992795529773222),(1032,1116991675178483801),(1033,869297544366366874),(1035,819735405792378934),(1037,837749804301860922),(1039,864771402066083904),(1040,136351924822074),(1041,58639839069350577485013126),(1043,98967590600790),(1045,80273610948698),(1047,80273610948704),(1048,76473745659151227903459503),(1049,2629760),(1050,3383607),(1052,1085468127255666827),(1054,70374582861849),(1056,1288079527045947421),(1060,58639839069354977142194310),(1062,1135006073687965820),(1063,1139531660124684353),(1064,58337386208482036852465718),(1066,139102986346675),(1067,133605830647955),(1069,97315369525308),(1070,1085496717980688557),(1071,1058448728716075162),(1072,70373106638865),(1073,4612208489316584267835),(1074,1040455770549117094),(1075,1080963975791517750),(1078,96218408607793),(1087,127008761110663),(1096,3440768),(1101,8633913996643820191879),(1123,8412557569709665730702),(1127,8633918499143869104266),(1132,15839289450),(1140,1134987379708313724),(1169,1139539910891774108),(1178,9187564043226314096814),(1181,9150675058121249792105),(1187,69520134529876093897367686),(1194,783705507583754289),(1195,133603750527158),(1196,3383583),(1197,2629919),(1198,21542158358),(1199,138555110064257),(1200,2941231),(1201,1117019159009239136),(1202,132506990280809),(1203,1117024659184681049),(1204,157236270161942),(1205,1288165845353037846),(1206,238052857880624),(1209,3449209),(1210,4464621029226359300143),(1212,102261024579611),(1213,1693419988130340967),(1214,3383599),(1215,38689205305894383684870173),(1216,4722911482202741768280),(1217,102266796662930),(1218,2892063),(1219,3383424),(1220,38690090808156164995727385),(1221,70376865300568),(1222,73450656103665879947215002),(1223,1558296054712647739),(1224,3481959),(1225,4722884455657577693222),(1226,70376865202264),(1227,824254950418817166),(1228,123623216985055448723996682),(1229,38688024574640084908064806),(1230,15839617219),(1231,8633913992245169733770),(1232,100617059377294),(1233,3547423),(1234,1058448728514674830),(1235,11142297321521979711530),(1236,414381199000559638),(1237,1116971880479072353),(1238,1094478076094898346),(1239,9187573055923462799541),(1240,1080949679992873053),(1241,3506304),(1242,2351232),(1244,1288079527045980215),(1245,864770300876431424),(1246,157236270161934),(1247,131954281414720),(1248,8965991420966902775942),(1249,1693419988130209817),(1250,86749393237972751969910843),(1251,1022423230030520473),(1252,157233853964302),(1253,869297543963680892),(1254,139104596893867),(1255,30239120113686),(1256,846779546028187787),(1257,68915893012529460567990425),(1258,106390195055584518381174845),(1259,1044962122311065775),(1260,1139547611231568050),(1261,1139543212648317130),(1262,14832705692),(1263,851266649557827642),(1265,15827824379233628250182),(1266,1139513522008596634),(1267,80273610948694),(1268,2892097),(1269,3449143),(1270,157236001693722),(1271,3383643),(1272,1116991675178483841),(1273,21542158350),(1274,3416379),(1275,9150670534185087017089),(1276,9150638998538911440939),(1277,12765664862997775466522),(1278,16644055130),(1279,707150362641645626),(1280,3579082729848245289008),(1281,30239120113689),(1282,1040432131049119914),(1283,3481903),(1284,38688024574640084908032014),(1288,1026919682631098536),(1289,574474000299181216698546446358),(1290,1040428282691068039),(1291,16980418780),(1292,3449175),(1293,1292580927314640918),(1294,396364600662245398),(1295,3383639),(1296,73449401725068868234485894),(1297,1292563332980850710),(1298,1022419930287661190),(1299,74960522079073560222245021),(1301,7158178969948368552070),(1302,1139516820342284448),(1303,1040432131183337622),(1304,136351656386614),(1305,3416445),(1306,2028466291749516060052333485178886),(1307,14315123807345938333762),(1308,58639839069354977142349958),(1309,16980418748),(1310,68723839205405),(1311,133606032556210),(1312,1139516821147631770),(1313,846779546229497995),(1314,103366643826827),(1315,1094478076094660755),(1316,6899852479376994861102),(1318,1062978718233223343),(1319,132506721984657),(1320,1139547611231699122),(1321,1094504467595583658),(1322,3416411),(1323,1094503917571162290),(1324,98416693272631),(1325,1139547611231748312),(1326,1121524407836917846),(1327,16913465473),(1329,139104597278901),(1330,136351656714294),(1331,8855473083357954695207),(1332,1139543209829310624),(1333,126457260597382),(1334,396364600662237198),(1335,3408000),(1336,1044962120432017583),(1337,1040432130981970062),(1338,1035891143059628115),(1339,1089997560506671187),(1340,70373106745392),(1341,127005405601927),(1342,15503745190),(1343,117269494144196338226946082),(1344,1053905541636317280),(1345,10469769243),(1346,136354877939814),(1347,9335174029561080512725),(1348,102816149790859),(1349,216198623187353614),(1350,8590114830),(1351,16644964481),(1353,13557153863),(1354,16912711773),(1355,8590467120),(1356,129206173802669),(1357,235851083079706),(1358,4685689757393953524971057843757082),(1359,68915671624572380950904982),(1360,1441222253865197585),(1362,16174678185),(1364,131951059804250),(1365,563013731270271005),(1366,103366643761203),(1368,9335174031210683621558),(1369,12550840474),(1370,824254950485975175),(1372,842269349196906635),(1373,2028404384168011861222355525255174),(1374,1085497260689260609),(1375,1089977221353717857),(1380,29058351126),(1381,6272586602632224104499),(1382,129207784136843),(1383,1589841045326987352),(1384,72846525226238645563138087),(1385,1139543212648317098),(1386,837732759052410931),(1387,139102985822269),(1389,1932092624492609558),(1390,13651108582383788974135),(1393,34759864332735813171732502),(1394,15571148995),(1395,139104060407989),(1396,103915594293390),(1397,96218677321870),(1399,31131869222130632009891854),(1400,132506990731465),(1402,138548934877277),(1403,1139544860908855483),(1404,12987084357369814802520),(1405,896294946834407449),(1406,14020088508102268911676),(1407,3449191),(1408,9150670557827942875336),(1409,136352328163480),(1411,139104932823221),(1412,13872528070710125060121),(1414,1288079527045734425),(1415,106115020226720),(1416,74960522106096258303393944),(1417,1042418960044743255793500348454),(1418,1094477526070509718),(1419,1094477526070542490),(1420,869297544030929050),(1421,139104060383445),(1422,1035875196986581031),(1423,16175169705),(1424,136905573990569),(1425,819750799357165583),(1426,1441222253865295925),(1427,9187505475537081852076),(1428,8597218666330316988586),(1429,157236001456153),(1430,1094498968359362743),(1431,47832447205402),(1432,68727597850712),(1433,70375254491224),(1434,1139540462862344379),(1435,563003285842837578),(1436,1099011915513651410),(1437,1292566082363932698),(1438,30239925387278),(1439,238050106335258),(1441,122105197422654854925770786),(1442,1085497268072095913),(1444,136905372786864),(1446,13873392827809613414465),(1447,134702725243050),(1450,1139543211641249949),(1451,38689205310399632647012378),(1452,70377133318173),(1453,1099011914909311159),(1454,102816485294234),(1456,8590467132),(1457,8670987631525918793884),(1458,28723388481),(1459,8590147606),(1460,70374851321878),(1462,517946396431826966),(1463,157233317068817),(1464,576493191252230170),(1465,58034933374622454298820744),(1466,136905372278929),(1467,8486412110995305644166),(1468,23018520590),(1469,157234122432526),(1470,576509136654090262),(1471,216198623455789073),(1472,396364600662482970),(1473,70374851567638),(1474,70372435574806),(1475,14564352155),(1476,10201784459),(1477,576508584750628889),(1478,16617236416925606785221221818539524102),(1479,1058449279075868826),(1480,576529479565672540),(1482,133048558297105),(1483,76473487400254785128300658),(1484,1139544860908806301),(1485,7158129430352400441490),(1486,12684623937),(1487,12885434416),(1488,2515308503280075497729613917339700),(1489,136905372786861),(1490,103375185313602399407587400),(1491,136904701657257),(1492,1085463729074946190),(1493,73148904228073844054827122),(1494,70370489188366),(1495,770185909051547674),(1496,98967590600800),(1497,544983389170769934),(1498,12655605966224877092929),(1499,1085473625619144864),(1500,252561531298705554139634548742),(1501,1121528813870096557),(1503,14564352146),(1504,103366642786331),(1505,8929048384976507314290),(1506,8486322025257252274310),(1507,9335079443521531822237),(1508,71032915207958055708082318),(1509,103912439291952),(1510,508960090314432537),(1511,32039338462675541940101126),(1512,1103484725190959258),(1513,73753440915803519813378070),(1514,1085473625686147217),(1515,1094478076094881962),(1516,1139516821147566234),(1517,1089970623277113431),(1518,127558852821063),(1520,8670811988390866698375),(1521,9039931519648803373198),(1522,76473450479740094625972418),(1523,170436315242518),(1524,103370241644737440403423254),(1525,96768768655505),(1526,68723839295536),(1527,70729097265498520244568235),(1528,58639506973911307412193423),(1529,238046012424206),(1530,1040455772025577647),(1531,4722884447410435317786),(1532,16712081577),(1533,8560329705972183711912),(1534,8929061901822569136274),(1535,297140974714950986839901093940),(1536,68915929865478614002499726),(1537,596758131740044746872449204366),(1538,1080967825961844848),(1539,9187505488733100589209),(1540,1441222257891876923),(1541,9335169527061300076717),(1542,1139544860908806325),(1543,1139547609687875765),(1544,8929070911221921120426),(1545,576524531696156754),(1546,1089974476467519658),(1547,8855274888140710928435),(1548,842273746773524627),(1549,376368532102254262260781670417),(1551,8966176069101918019757),(1552,12886351937),(1553,7084369463005371957271),(1554,11437499272096353927190),(1555,1121529913046163637),(1556,1040428282691272873),(1558,139104597278893),(1559,851282596369686674),(1560,157233853972505),(1561,1094478076094898330),(1562,1121529911972421813),(1564,103366643761299),(1565,1139544862318100653),(1567,576514084724989981),(1570,995398333932773533),(1572,9335133471323024957615),(1573,132506990387373),(1574,7121262966551658831926),(1577,132506990256273),(1578,132506923147409),(1579,157236269916174),(1581,12987084355170791555159),(1583,1139516821147631786),(1584,157236001693710),(1586,4237315833064303522959802078134545244209348674),(1588,1121529913046376658),(1590,18943527341843943880276972752645275665),(1591,1094477525197996179),(1592,132506990420143),(1594,1103514961828012178),(1595,132506990272685),(1599,1053944573828915243),(1601,111829918476942290041921591),(1603,576487143736950822),(1604,9335043396577738563672),(1605,127008760782983),(1606,15532735039543343734888),(1608,1035927976296177703),(1610,1121528813870399654),(1613,1139547611231699156),(1614,9335174031210683580598),(1616,8929021365024385925136),(1618,1540279456911474743),(1619,175929444278319),(1620,702630267789516861),(1624,819738703655862298),(1625,564559297937638673671957897362),(1626,837768498281513018),(1627,8412526042313250930856),(1629,7158183480145401471146),(1630,7158183480145401471149),(1632,9335169527061367193780),(1633,864790096045736000),(1634,58035339234529919429312576),(1636,824256600088977543),(1638,1085464278965002382),(1639,102816283992218),(1640,136352328212647),(1642,1067455927970799786),(1643,1094503917571063974),(1644,1094503917638443174),(1646,12550840490),(1648,11745444009),(1649,76473487157030168680571050),(1651,76473708765660331235451051),(1652,6862977020473640075402),(1653,139104395583661),(1654,1139539913509134509),(1655,1139539913509036205),(1656,842269349196808334),(1657,837755298839748666),(1660,9297978721614351261750),(1661,8929070911221920907410),(1662,1090003060883603553),(1664,1139547611231781052),(1665,8486321992267675230262),(1666,9335151511563211866284),(1667,626471413208682846405227020459),(1670,1058470170803527855),(1671,129205167055017),(1673,73146875099735434166681735),(1674,9335133493863080435884),(1675,85772310036623),(1676,1040455770549117063),(1677,792729753027223687),(1678,96768768532615),(1679,1085496717980590253),(1680,130303873360038),(1682,128655344132265),(1685,1121528814205984944),(1687,1896078671618916402),(1690,136905372336297),(1691,1139544862318485692),(1692,9003105586046356045980),(1693,1139544860908757149),(1694,13355929156955920621615),(1695,1121523315976298665),(1698,6510092336),(1699,9150404799260976144438),(1700,74959009283906837427200087),(1701,10201538649),(1702,16644243545),(1705,1089954680358510679),(1709,128104850071694),(1711,12886450262),(1712,16711983256),(1715,14564303000),(1716,1441220608355999797),(1717,175928370536508),(1718,13208386729564038815782),(1721,8744810635517526139046),(1722,68915892985501815422681256),(1723,4929100957977402469016370397888576),(1725,869295345074798638),(1726,16175112368),(1728,9150666051479267508390),(1729,1040432130981437511),(1731,4746653355894328173782950527434919),(1735,1116991675178483832),(1736,1540364119910842390),(1738,9150670528137773056152),(1739,139104395591853),(1740,85772310077578),(1741,792729751416569992),(1742,68915893012529460567990440),(1743,846779546565165223),(1744,132502896615595),(1745,4722803382617142648891),(1746,9335137998014611202235),(1749,13651113095330339184727),(1750,626470506403817828721353949353),(1753,76171477310752275358351477),(1754,465521978805671028006778527883),(1755,124806650757288),(1756,103366643826731),(1757,8412557571359201657000),(1759,9298249016208954138736),(1760,12618090910408166268953),(1761,13872528070710125273191),(1762,8670843516337842946223),(1767,103367622207080622914215958),(1771,9298240006267967250602),(1772,601692661014597148005957599258),(1773,132506654736553),(1774,132506654875817),(1775,8671010152272834715817),(1777,1396179110363324438),(1778,1022419931495760042),(1779,136904432951468),(1780,136904432869548),(1781,1139513522210095258),(1782,810742502202212376),(1784,846779546028318867),(1785,70374851567630),(1788,10469466139),(1789,157240632238094),(1792,1974501),(1793,102264782405655),(1802,170430141227046),(1803,1288061932712206361),(1804,1139544311555645621),(1806,11806492730053185994799),(1814,16711983320),(1816,6936818045462236225706),(1819,563012083009732650),(1820,96768768688267),(1822,8633913992245169700999),(1825,8389140539),(1832,1085466478122491990),(1834,132506923163821),(1836,8892366571509669814442),(1838,11879317569),(1839,133605830836370),(1841,1085473625686270112),(1845,8658067542),(1849,96768768655375),(1853,132506654941360),(1861,576496490391199766)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2076580 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x394430588f11b59 0x39442e588c50c1a 0x164138860d104e 0x9c602288f7004a) (w 0x357a14dc61116c1 0xba2138c271011e 0x169c159c3db0ace 0x181430588fb00fe)) (q (w 0x23dc47888c50be2 0x22b43088059008a 0x2314159407f811e 0x1934327842f11e2) (w 0xbd46ed8b1c8567 0x195435986e104ba 0xacc23d85e90542 0x23ea159c8590c9e))) (q (q (w 0x18445ce82b317f2 0x21dc02288f700b2 0x209c03f808f115a 0x1fe41a6407f84e2) (w 0xaf41be81fb1bd6 0x9402c807f033e 0x2e203fc271011e 0x16a461d8d010be2)) (q (w 0x11447b807f0702 0x22b4308802500b2 0x11ec06e407f811e 0x23f47358b60811f) (w 0x23f205cc8ad00fe 0xd5405c40dd8c8a 0x2e40f680b08173 0x50402f40b9804a)))) (q (q (q (w 0x11447b88c508ee 0x18aa0fdc0250172 0x5b435489731a9a 0x1d141968ab3023a) (w 0x1fc47e8e6b03f6 0x7ee47d8545004a 0x376456807f01b9 0xcc3d688330d55)) (q (w 0x23f473580dd0ff6 0x2e12019c8ad00fe 0x2d0c5b38a8d028a 0x180a06ecd69074e) (w 0x1894029801f0bfa 0x5b40b882f705f2 0x1bd44ac883512e6 0x23bc3a280dd0de2))) (q (q (w 0xccc43b88c3104a 0x23f473580590ba2 0x23ec2a2802500fe 0xce47d8033115a) (w 0x96406ec0850e0d 0x4742d981610a66 0x32ec4c68213104e 0x7ec01980650282)) (q (w 0x39ac02c88f1118a 0x11447b807f11fa 0x5160f680b9004a 0x182430382d1104d) (w 0x13fc1f241fb918a 0x1640fd802b04e3 0x151403f88fd1cd6 0x21dc0da88f70aca))))) (q (q (q (q (w 0xae022814514ba 0x16443b839d0bcd 0x1d7432a86e10c62 0x39ac43b81b50056) (w 0x23dc2ac807f11fa 0xae022814514ba 0x3714413875d184d 0x156401580650282)) (q (w 0x23dc46281450aca 0x2e40128059008a 0xd34109875c8057 0x394415e8c27028b) (w 0x9c61388c2683f7 0x6d413883390b39 0x156452e81fb10b2 0x23f4735805910ee))) (q (q (w 0x2e42a2802500fe 0x11447b802b04ba 0xace0da8c8684e3 0xacc479850902c1) (w 0xaf41a6811103e2 0x8dc019828d104e 0x23f4735805910ee 0x9402288f700fe)) (q (w 0xac0f4825d0172 0xa2413b403384e2 0xac12e803300ca 0x23dc03f88fd1cd6) (w 0x1acc47d402b808a 0x2efa05cc8ad0067 0x26bc3048c350efe 0x3944144825d0172)))) (q (q (q (w 0x9402c804511ee 0x1fc47e8e6b1796 0x23dc14488ad04ba 0x9745e540b9808a) (w 0x1fc47e8e6b115a 0x9c602288f70512 0x2e413881fb0065 0x11447b8289115a)) (q (w 0xce12e802500b2 0x1fc47e8e6b1cb9 0x2c427388268173 0x2e44568293051a) (w 0x9402c804511ee 0x14245fd40b98066 0x7c415981fb91e6 0x2c441382bd069a))) (q (q (w 0x16443b8293051a 0x23dc03f88fd1cd6 0x9740158025008a 0x2c605c803310b2) (w 0xcc01581fb00b1 0x36e44d341fb8172 0xe9c378897d03f6 0x23f47358877033e)) (q (w 0x216412e802500fe 0x9c605888ad0066 0x1d0c3a686ab06c5 0x25f42008aff0de2) (w 0x269c4cd81d50d92 0x6d41a681f10102 0x39ac478882511de 0x23dc19c87ad04ba)))))) (q (q (q (q (q (w 0x14240ef853a84ef 0xac02c88f303f6 0x1a1c50441fb8172 0x39ac19c827706aa) (w 0x22b412e88f711fa 0xb9c1384277836a 0x1fc02c85d104ee 0x2e42b88025008a)) (q (w 0x216443b81fb0162 0x1dcc2ce40b18066 0x21640fd80b1057a 0x23c443b825d0066) (w 0x1fc47e8e6b00b2 0x96012804511ee 0xac02285cd11ed 0xdec65b4025804a))) (q (q (w 0x2140b7402b86fe 0x119c02b86fe8067 0x1e843f785a5017a 0x19fc0b7801d0e52) (w 0xfe40918b671366 0x127c38440459666 0x1dd45a640598936 0x12d443c407f8de2)) (q (w 0xec40f280808163 0x2f61d9888a8173 0x6411182db1575 0xe9c05a810b03b6) (w 0x2e4205ac171021a 0x28d424841fb8be6 0x9de1d5835084e3 0x2842159c5011825)))) (q (q (q (w 0x367c10982051a2a 0x592168c1bd1252 0x6f4168837d0702 0xb6e0de8c0485a3) (w 0x18441688b591299 0xdfc40483751176 0x237442442db85b6 0x257a174c2db038e)) (q (w 0x1c2a178c6110622 0x37c209ec13b027a 0x28f445d433985b6 0x2024128825d04f6) (w 0xce43858067040a 0xb6c0e382e9027a 0x2aaa128c2d1129a 0x22ec3bf894b1b7e))) (q (q (w 0x253418382eb0616 0x1c2c48484db1012 0x9446dd81651486 0xb444a681bd1252) (w 0xba409e880905b6 0x8bc0b241bd838e 0x946173825319c2 0x22ea168c211037a)) (q (w 0x94c12e8cb3152e 0xad4005892911ba 0xb6e0de8211060a 0xbc46598db517b1) (w 0xc1415a82db0c22 0x6f449488dd05a2 0x14aa168c2110016 0xad41608cb3014a))))) (q (q (q (q (w 0x52a16dc8dd1252 0xb6c45d81bd0c22 0xb7421181fe8297 0x15e42be86370bb2) (w 0x9bc29885010746 0x24e43b486fb0ea6 0x224432a8793152e 0x143c6dd8c8b03aa)) (q (w 0x7c410982051282 0x231c04a87bb0296 0xa844a48929107e 0xb44160870b056a) (w 0x252c16d88bb0c22 0x121a04ac1bd162a 0x25418a8165040a 0xb44160870b056a))) (q (q (w 0xc4c0b24095837a 0x19d40e7414b8612 0x6f404a8304839f 0x2d605a83a2812b) (w 0x14c34c867f0de2 0x2a344d9898716ce 0x1844493883f11b6 0x129c47b41bd9176)) (q (w 0x25407181bd837a 0x5943f1894b061a 0xc1c0de41ff8296 0x254071894b03fe) (w 0x5920a5c14b0fc6 0x52e0a5830b062a 0x52c10282510699 0x25604a830105fe)))) (q (q (q (w 0x52e28581ad0929 0x184452f8243151d 0x7fe1558b70837b 0x38c2020c1db0081) (w 0x76e13d820506ea 0x23e2128cbe50051 0x8542c5426f81f2 0x3a45c142d18832)) (q (w 0xba62a7855685b7 0x2692122c08b0489 0xbc6109825703be 0x345a17fc0ff09d5) (w 0xc240d9430181a2 0x54405343398626 0xcee0458a8a814f 0x4121b1c0e31519))) (q (q (w 0x18441b1436784fe 0x8e6280823886c7 0x10ea1b5ca811229 0x8ac10d439d8836) (w 0x2fa4456421b8152 0x241a211c8bd0457 0x201a227c90b00ee 0x16fc48c407780ee)) (q (w 0x176c229844e88cf 0x11de65488b0889f 0x2aa219c433152d 0x10cc049807b80f6) (w 0x1940bf80611cba 0xc4418a810501ea 0x127415a805f1ac2 0x26c17e825a8157))))))) (q (q (q (q (q (q (w 0x2ae05584338422 0xe8c3a0836d0f35 0x97437889a300f6 0x2a5c4c3865510c2) (w 0xad408280f502fe 0x1844032806100be 0x19c4625835080f7 0x41403d820b00ce)) (q (w 0x17c1888d61062a 0x19e15a80ab0866 0x247a03dc3171ac1 0xf1c48e891b1662) (w 0x2ae52f805f1a9a 0x76c161831100ca 0x15e42fb81f482ff 0x39c07282670c4a))) (q (q (w 0x2d9c3af87750ea6 0xdac4b189870f26 0x246c3ec8919122e 0xf1c465891d1222) (w 0x143c08e8d8100ca 0x302c1ec81bd0b1a 0x67417e8311030e 0x90c0ed805f06ea)) (q (w 0x412072c17f0586 0xad41bc8a3b061a 0x111c00a40e781ca 0x5fe07588ec802b) (w 0x24940dec2130b0d 0x1dd43b285d90a02 0x12c44908d7b0c4e 0x147428f853b078e)))) (q (q (q (w 0x2ec46c78db31bda 0xc3408281171b6e 0xa8452f82fd061e 0x39c07282b50586) (w 0x19841e340e58622 0x7d61448d7c81cf 0x24840fa85bb1251 0xf1c2588d7b13ae)) (q (w 0x24c448987dd0cc2 0xc4428d81a50a3a 0xea41a641f5861e 0xc1c0ed8d751422) (w 0x39c6bd41db861a 0xc341838bb11b1e 0x76c2e880aa81cf 0x2ae18880e503ea))) (q (q (w 0x246c30e84ff01bd 0x245c0f886fd0156 0xd341068307078e 0x7d40ed80e706ea) (w 0x1b2a055c31101ca 0x10c40d5808502fe 0x5f40f9804d162a 0x31144ee84f31b32)) (q (w 0x193466086510c16 0x89c11681f1148a 0x91c05c830f0fb2 0xdd41a6830d060e) (w 0x3940fa81db01ce 0x172c05540df8622 0x89c11683c701be 0x76c0738375069a))))) (q (q (q (q (w 0x2ae07281f50622 0x2ac33080df14bd 0x172c54740ab8622 0x8b4055891d078e) (w 0x39c1ba834d044e 0xc4407281f503b6 0x3940fa81db00ca 0x17c433089808157)) (q (w 0x1944267830f1a9a 0x13dc3d540df8c9a 0x76e1d48cb681cb 0xe341c3830d07ae) (w 0x76a06fc0df0716 0x147c1c58387061a 0xa1c00a816483b7 0xc341838cb70512))) (q (q (w 0x38e200ac0df0a3e 0x32220fac27b045a 0x103430b8013178e 0x7d421c84b91a9a) (w 0x147c330804902fa 0x8b412b85a90ad2 0x95c04c8a2d04f6 0xb7c116830f038e)) (q (w 0xc3400a827b1a42 0x26aa00ac0df03b6 0x8b44a582570132 0x12600a827b0b52) (w 0x1cf44d187811219 0x229454780df89fa 0x23ec26787e70156 0x1243288d4d002a)))) (q (q (q (w 0x1242e5830f0716 0xc34090404984f6 0x363a00ac049002a 0x126183830d0e36) (w 0x1f9c47d8d4d01bd 0x243426a804902ee 0x254c52f80ab114a 0x297c0224049802a)) (q (w 0x135442388e3125e 0x2ac452880d12a6 0x12600a890d0092 0x135459984a1104d) (w 0xc1c38d80df909a 0x37a090c065061a 0x297c0248307061a 0x224a06fc065002a))) (q (q (w 0x76e05580490942 0x11540ca869301b1 0xf408585fb0bfa 0x1f347018b090ac6) (w 0x4841af81770f4a 0x206444c821f028e 0x25cc50f873d0d36 0x13f439988930e6e)) (q (w 0x1f3201ec8a709aa 0xf43f9830f161a 0x13f4449873d1346 0x37c45384d503b6) (w 0x19400a8a5f0092 0x8241ca403d8156 0x88412b81c905fa 0x48613d81a50346)))))) (q (q (q (q (q (w 0x13543f287590fc1 0x8f425889670f06 0x4842e582af130e 0x7241168209061e) (w 0x12452f822104ae 0x9ec0d281a3002a 0x297c0428df283b7 0x172a0edc1db002a)) (q (w 0x76c01e41f585be 0x2cca01ec06501be 0x5452f830f1a9a 0x13fc71b890881bf) (w 0x219448785490b96 0x94c10481f105be 0x26ca0edc1c904f6 0x19fc188801514be))) (q (q (w 0x91e0758170847b 0xc3c133c8eb0fae 0xc4411b803d047a 0x8b42e582ae847b) (w 0x8f404282570242 0x37c0ed830f1a9a 0x54024803d14be 0x5613d82370622)) (q (w 0x12604289b516f5 0x265206fc64f123d 0x48648e89631a96 0x8840428df311fd) (w 0x246418781210392 0x225c0d281a3151e 0x48618880ab002a 0x297a0edc27b1999)))) (q (q (q (w 0x37cc44b423d9b2e 0x23fc0ed80850156 0x541888121047a 0xc3438b401584f6) (w 0x13544d44121802a 0xf40d941db88a6 0xc1c18682370622 0x25a200ac121002a)) (q (w 0x255419d403d82fe 0x98447641218f62 0x17c3ec889711fe 0x1941888a8f078e) (w 0x26ca0bfc0ab002a 0x19fc382828d047a 0x5fc18888ff007a 0x17c3ec80ab112e))) (q (q (w 0xa3411e403d802a 0xf41e380e70157 0x54032831102fe 0x198444b4015860e) (w 0x284201ec40713f2 0x95a073c1e11566 0x214412c417f84ea 0x181422e423d90f6)) (q (w 0x59432f8d8e84c3 0xb7e1e7841a855f 0xbf63d886610f7d 0x2c52122c1230489) (w 0x28fa183c039006e 0x2c5c11480e71b6e 0xc3617381e10586 0x23040b782010d4d))))) (q (q (q (q (w 0x27cc1d187f5115e 0xf04596430f8c22 0x30ca188c18f0326 0xc361618305061a) (w 0xcee3f18b2b11ed 0x22b445e85ab115d 0x25221afc8b9116e 0x8e445e439588d6)) (q (w 0x8e630888b9116e 0x338a1e3c2851bb5 0x147c36243cf8346 0xf665f9872287af) (w 0x1842203cabf0c21 0x18142f2440d802a 0x10ce1d980288863 0x387222ac65d1811))) (q (q (w 0x196c57c44a98cce 0x1862068060895b 0x6f2206c66304e5 0x380458040c7818e) (w 0x12e60d48c00837b 0x94203cc1a300f1 0x8bc1fa42518766 0x12f632c859287eb)) (q (w 0x2e3226dc6670745 0xee409b44df8772 0x76633481d8826f 0x2212272c6631625) (w 0x18441d2423d847a 0x217406344e78736 0x13ae32f85ba818f 0x18420fdc65703f5)))) (q (q (q (w 0xc6400340ab8156 0x2ed4249451f863e 0x85e1bc82168a57 0x14b61c0837d1b6d) (w 0x97473945318c9e 0xc640bb80b88a6b 0x153e1c387908a73 0x80e1bc8a3b0405)) (q (w 0x1586450865f1149 0x245448d836b07c9 0x1d9c2278a7687cb 0x128c3b1444f8e1e) (w 0x159e42a81048acb 0x5ba2b4cacf0959 0x26f22c9c4c90e4e 0x2e122cec35d138a))) (q (q (w 0x21ec3ec859f81d2 0x16960bb871a8b43 0x37ea2dac3830ae5 0x225a2ddcdf91676) (w 0x23fc43d87d905b6 0x16fe10480ac8b7b 0x17664cf820704b5 0xcc22edc0e916cd)) (q (w 0x135c02245f7802a 0x181e0998796808b 0x3261f782330191 0x346a30bc4b1109d) (w 0x7943d346218506 0xaf41b98d388c7f 0xbac1738d388c8b 0x183469d4657857a)))))))) (q (q (q (q (q (q (q (w 0xd9e14283668cb3 0x162a32ecbf104b5 0x2b6a2c2c58507ae 0x28ba32fc6df07ba) (w 0x13fc28685dd0542 0x3e444046638ba2 0x19a624087c88ccf 0x24604880150049)) (q (w 0x15d233ac5f10979 0x29bc303878314aa 0x22e22bac133130e 0x370c45f4607874e) (w 0x1dd454b88bb116e 0xd3233dc611130e 0x1442340c3510602 0x2b2439545119bf2))) (q (q (w 0x181459046878992 0x1aa44f58de28d13 0x1d2456b8c828d17 0x22f2348c76713ea) (w 0x13c443c46938746 0x17bc2b5881689e3 0x3c00988c5165a 0x18441e180090782)) (q (w 0x70c0f685408ad7 0x315c63087f08387 0x1a6e07c88888d2b 0x24e2355c67f16dd) (w 0x252448489410b56 0x2f0438746ad91ee 0x1a3a359c45317ee 0xfc06c81bb0d6e)))) (q (q (q (w 0x42c086846d05ae 0x2ecc35480c30d2e 0x43201fc4a702e2 0xfc354801b0d2e) (w 0x129c074874b02e2 0x30e1758a62807f 0x84c1e183bf0b15 0x186a0afc15f01b3)) (q (w 0xb9c11f42d78ba2 0x8fe1f786891c5a 0x13ea112c4ed0449 0x196c5c843bf9bba) (w 0xb9c1198bb088db 0x13ee681888289db 0x11d230dc0ad00bd 0xc2466143fd87fa))) (q (q (w 0x1a3e4e0885e88eb 0xf8a11fc0c9047d 0xdcc5eb43e386e6 0x1ae419081048d73) (w 0x1f3a360c605042e 0x265c040830900ea 0x1940e3848704b2 0x184403088b1115e)) (q (w 0x22b404b8015116a 0x182362c015103e 0xc2404046c9802a 0x2cac3e783130d9b) (w 0x195400a88b51346 0x121c04e82590c22 0x1b3e00a881f038e 0x1b3c00a8133115d))))) (q (q (q (q (w 0x192367c015111a 0x1b3e36786c98d92 0x207c364809d17c1 0x1b4600a88ad0d9e) (w 0x133c31c864b1181 0x15e405f858d17ee 0x1e4c20987530002 0x174c43f88b7035e)) (q (w 0x184417788bd0a1e 0x5c456881d1152 0x5445788b90666 0x60a05fc2d90be2) (w 0x11fc32b82e707aa 0x3324463846108f6 0xa8405f81838e3a 0x7c404e8015116a))) (q (q (w 0x17c40e38487040a 0x541618182817f 0x71c2438205013a 0x21fc0f7835e8307) (w 0x17c405f81830a1e 0x2fe00a88b50c22 0x143c43f82b3116d 0x5445c8611117a)) (q (w 0x2745f1818283df 0x2fc0f74183838e 0x22bc0c188bd08a6 0x1b2400a88ad116a) (w 0x207c36286cf0da2 0x2e7a05fc015115a 0x96412e8183802a 0x397412c41ef838e)))) (q (q (q (w 0xad419842b3838e 0xec182804303d6 0x11e408d403b802a 0x7ae39288f88237) (w 0xd4210dc6ed0435 0x36ac47742b58146 0x146428989011256 0x1246250849086bf)) (q (w 0x27ea227c44f14dd 0x162c1a8840f023a 0x1e6403a87b08a27 0x60a2e9c7ad0f5e) (w 0x18442e9806504d2 0x17da0c1c05f002a 0xfac0e18b03119e 0x70e02f8003002a))) (q (q (w 0xc0028183017d 0x60c04e81ee8307 0x60e0018005017e 0x147418281ed1b75) (w 0x26cc35585d283df 0x246c60d88ec8bef 0xfa231cc7b111fe 0xcc42b68cdd0b06)) (q (w 0x79a2b6c75d03da 0x171c09f814f02a6 0x160c2bf8b17135a 0x1400180150876) (w 0x24620a7c307012e 0x53a0a9c91d12ea 0x2c0c72f875d0ada 0x1400a82c300be)))))) (q (q (q (q (q (w 0x1fb20a7c183012e 0x236c41f822308e6 0x35ac54b86271292 0x195437d862b12ea) (w 0x2ccc21289870eea 0x23ec03a890c83cf 0xc00280bf03ce 0x1f8a0f3c0150c22)) (q (w 0x54c0f387e703b2 0x35340018005017e 0x24e40ec891482a7 0x2fc6a68153127a) (w 0x1f9a0a9c003000a 0x23ec4a7890d1b82 0x53c0a9806483cf 0x1094268816282a7))) (q (q (w 0x1f642858b3307be 0x1f94361860f1a9a 0x1f543ed87df0fa2 0x27c00a86110fae) (w 0x1fa0b1c5b70306 0x543088d4d130e 0x1fe0018005017e 0x23ec48680751239)) (q (w 0x18440a9816300fe 0x1fe02f814f002a 0xc002826d017d 0x1c8a0a7c6550df6) (w 0x17e46e782a1067e 0x252c3f188f71212 0x19fc15a41539292 0x1ce03986c306aa)))) (q (q (q (w 0xa5462a8cdd000d 0x353466b807302a6 0x38c21d81c30b06 0x21fc01d851d09fe) (w 0x7341f580fb06c2 0x54308806500fe 0x25c0018005017e 0x53c12c403b8306)) (q (w 0xec0e380150c22 0xc5c01dc183012e 0xd54106851280e7 0x1ab44a488f71212) (w 0x14341508ca716c2 0x195437d86c30e52 0x543088a6f0ece 0x10ea03fc0650586))) (q (q (w 0xf5420d8b73005a 0x1fc35a885d0ee6 0x2400a82c30a1a 0x25c0018005017e) (w 0xc2c003818300e6 0x3352016c03b062a 0x1fe14785cb045a 0x2a5c33f826b0675)) (q (w 0x1844667811d0d86 0xc00280bf002a 0xb40c1807f00e6 0x19418a830b000e) (w 0x1d448c402d8076 0x11ac3f188f71212 0x184401680fb0ab2 0xc00280bf002a))))) (q (q (q (q (w 0xb603280730076 0x183c71684991b81 0x1f745ad81170d86 0x14840d288f11206) (w 0x5401681a70a36 0xacc039803b062a 0x543088183012e 0xb60018005017e)) (q (w 0xb4674807b000d 0x79404e81c70006 0xc2c04e81c704b2 0x29fc2928b2a8077) (w 0x2c941dd8b2a80e7 0x236c493883f1142 0x239c039407b8fc6 0xd5c499884b0fd2))) (q (q (w 0x23405a407388aa 0x225c2f68e03151a 0x22643e6888f1032 0x194a03fc6550df6) (w 0xa42d4863300a2 0x3584003807f00e6 0x974131825f00f6 0x2d8454b8ca706aa)) (q (w 0x5c004830b062a 0x2440018005017e 0x1b0c33f8699062e 0x195437d803b00ca) (w 0xee01680150c22 0x344a028c60f0925 0x11fc08d4073800a 0x1fe001889a80f7)))) (q (q (q (w 0x397c06980cf0619 0xaea046c2c3165a 0x25e30886610cb6 0x3ee001809b128d) (w 0x71c102827f04a5 0x53e02d86028237 0x54e29d81ed1b01 0x17ec4c5846f0c79)) (q (w 0x1bc41d084010e12 0x170c2a889870f06 0x1cba0b1c9870ebe 0x60e3918a1f0df6) (w 0x161a0e1c0ff00e5 0x196c3ff41cd8eee 0xa562298ae284db 0xace22d8db71929))) (q (q (w 0x245215ac0e912d1 0x844539411f823e 0xc1e1d68d9c8577 0xc366be8319196d) (w 0x2ea219dc9d30761 0x5dc10283750d02 0xc3219dcd7d0676 0xc362e6833b03da)) (q (w 0x26d408e874502d9 0xcb4170881314be 0x17340f68015061a 0x12c42b4433b8c6e) (w 0xc3419d817c86c3 0x156413a80ac861b 0x35f400a830d1a6a 0x7b465b42758b9a))))))) (q (q (q (q (q (q (w 0xc366be8b0f176e 0x1dfc3548c8d1235 0x24745418a491862 0x297c11b887b0fb2) (w 0x17cc3bd433b8c6e 0x2da21b0c3610fca 0x1f9c444880d01d2 0x6ac4e7436186c2)) (q (w 0xcec07482530743 0xd8443d87d91506 0x16cc1758a150c8a 0x545938cb714be) (w 0x5ec3c385451afa 0x7b418683ab04ea 0x2ca219dc6370b9a 0xcec102832f0ab2))) (q (q (w 0xc3413a817b002a 0x262448e42758b9a 0x1cc219dc87b0fb2 0x375c3fb43618136) (w 0x2dfa0e6c213039a 0x17c3f243ad81d2 0xa8400a88870e96 0xeee43487bd0116)) (q (w 0x4e60bd813902a9 0x1f9448d84070b3d 0x5444383bb0272 0x101c48d41398542) (w 0x202c1bb875482f7 0x4e432a89a30eda 0x1f9400a888701d2 0x4e60bd890b00be)))) (q (q (q (w 0x54443826f16cd 0x4e4451817b0266 0x2e5c2e541399216 0x253c16983bb96ea) (w 0x97c13189c3022a 0x35145b0897304ba 0xccc5cc85f11122 0x202c267892b1086)) (q (w 0x252426a895109ae 0x184445e886908d6 0x184416d41158272 0x45608a88a30272) (w 0x100423683690bfd 0x10cc2e589510b1a 0x1264255825d04c6 0x2ccc6a28b61129e))) (q (q (w 0x252449588430cfa 0x184445e886908d6 0x1f9448581150272 0x2dd45d583ba822b) (w 0x25445a6894f0616 0x261c3b189730de2 0x4e445e86111122 0x184443483951216)) (q (w 0x23e212fc139117a 0x221c12f82639aa6 0x9a45cf4115822a 0x21a409c88bd0f7a) (w 0x22f208ac91b022a 0x45209cc65512da 0xcdc301411580be 0xbdc02982dd0032))))) (q (q (q (q (w 0x27244e1816d021a 0x6625888df01d2 0x541098c491821 0x24ac421847084bf) (w 0x2d9c19b82f684d3 0xcde32a86e101d2 0x269213ac28904e9 0x95a1b4c035005e)) (q (w 0x48c1b28115175e 0x228c4a8817b1016 0x2fb41d788bc872b 0x228c4a8839504ba) (w 0x228c405817b0092 0xe561098b4e8093 0x246c4e184b113a9 0x2c9c0aa894f0fca))) (q (q (w 0x1ccc1a0835d117a 0x1aa44ac89f512e6 0x5ec08a892d0d4e 0x22f41ae87968777) (w 0x11b6137816c88d7 0x11c614486db1941 0x11fe1cd891b022a 0x45422380b30f79)) (q (w 0x1e5c1aa83651016 0x273a059c91b02f6 0xcb40748d2b15a2 0x68c0ce85a50fca) (w 0x45419980330776 0x252423f8015110e 0x34ac19645138166 0x540d185a5045a)))) (q (q (q (w 0x146c1dd846c8a37 0x144c12c82570382 0x11fc00a8887022a 0xca059c0b31292) (w 0xe5c3748ae90cfe 0xd941d88b0f0682 0xccc059880b0092 0x2ce23f81150c6e)) (q (w 0xe5c0ce82290159 0x45402483b1161e 0x176c3f24049802a 0x5444381150b4a) (w 0x14e450187e48683 0x144e00a8887125a 0x144c1c281e1022d 0xcc12c82570356))) (q (q (w 0xccc02483410776 0x11fc08a863702f6 0x1260bd846b0166 0x45412e82890271) (w 0x104c636868c8167 0x37cc4f680f301ee 0x210c47c890b16ce 0x19fc11b892b11be)) (q (w 0x250c2bd81151366 0xd642e5858d0b36 0x2dc43cb82d50166 0x1e4c3a9804912a2) (w 0xcdc3f240b3952e 0x54443824302aa 0x25443cb80b3117a 0xe846b940b38092)))))) (q (q (q (q (q (w 0x45c3f2840501d2 0xa242ab850302aa 0x90c00a8887022a 0x1244a883330c22) (w 0x78c40140b38166 0x308445e4139833a 0xb5619b879683c7 0xe6c65080b30db5)) (q (w 0x78e48d811503c6 0x55418c8ce704ad 0xd5433f80330646 0x4540f187971366) (w 0x1f92019c04912a2 0x54443803305aa 0x19fc08481ea8067 0x11b444341559366))) (q (q (w 0x9a454b41eb862e 0x1f940f5894f1276 0xd5c4b9867f02aa 0x1243cb88911366) (w 0xcc45e80b31292 0x2f6c47c403382f6 0xca024c91b09fa 0x21444382590392)) (q (w 0x78c08a816f13da 0x228c48d8407136a 0x2004443403391f2 0x23e407580f90fca) (w 0xcc1028b6701c6 0x101c08a892d03e2 0x129467e40b39236 0x221c0428a9f1752)))) (q (q (q (w 0x19fc07180f902de 0x45449689b316ce 0x23e4059891b080e 0x2f0c5aa894882ab) (w 0x221c575868d088e 0x21402a87e512a2 0x3cc07b880b099e 0x37cc03a82cd01f2)) (q (w 0x242c5b380451b46 0x554451803311f2 0x24ac46f88430166 0x246c2038115046e) (w 0x228c099890a8067 0x221c1898bc280ab 0x55610782588167 0x9640bdc1ab05f1))) (q (q (w 0x27ac08a8a8d010a 0x246c203826f1122 0x22433b40b38166 0x4b409880591332) (w 0x1ef421f890b11f2 0xcc49588df1086 0x2a5c65041e39236 0x97408a81e3013e)) (q (w 0x101c05989b30cfe 0x11c445e41eb9236 0x16c408b4269822a 0x9be08a828302ea) (w 0x228c4a88bd11731 0xa1409984d5022e 0x1ef422389491216 0xd540a4880b04de))))) (q (q (q (q (w 0x2ccc267826914f2 0x454059825d03d6 0x246c019811d080e 0x19fc0f18b328167) (w 0x52648d84071366 0x78e2ef8617129d 0x1f940f184cf0091 0x261c39983550166)) (q (w 0x253a024c91b080e 0x5418d88870032 0x27ac33f8049117a 0x22444d989730d2e) (w 0x2cc3f2891b080e 0x12626a890a8033 0x246a0a4c91b0292 0x98c59941e38092))) (q (q (w 0x101c00c895103c6 0x2ffa00cc0b31236 0x190c1fc84ab084e 0x237c599867d0c82) (w 0x101c4c387830fca 0x12648d80491236 0x6416980b312a2 0x253c18d869283c7)) (q (w 0x1bc406184cf0cfa 0x101c00c81e3130e 0x88200cc0b31236 0x221c0f089c9010a) (w 0x78e08a892d002a 0x12c40f5c4cf109d 0x8863f2891b0cfa 0x3a44e4815d1a89)))) (q (q (q (w 0x8844a78315110e 0x27ac33f81e3117a 0x246c20388911366 0x6408b80b30fca) (w 0x101c4da81e282bb 0x45c05987e51236 0x167c44341e38032 0x23841a788490542)) (q (w 0x2c940244221822a 0x188411088a306ba 0x4544c381490de2 0x246c019811d080e) (w 0x6408b80b30fca 0x78c45e815d12a2 0x101c0f188bd173a 0xac45140199236))) (q (q (w 0x24b409281331016 0xcc117890b022a 0x152015c019033a 0xac08a8019197a) (w 0x1ef2015c03311c2 0x9fc13e8949172a 0x6608a80190056 0xae12b84370b15)) (q (w 0x3062019c2e1145d 0x8bc6f240498392 0xe6c3088e8a80ab 0x4561bc825e8167) (w 0xd3208bc39b0535 0x1560e4825300aa 0x72445582c10cb9 0x207a0a4c0150426))))))))) (q (q (q (q (q (q (q (q (w 0x1540658ab5159a 0x84c0a48a2f10be 0x4cc1ec4149802a 0x29ca0aec8af0846) (w 0x38c00a8611041e 0x22c2110ca2f03c7 0x54456825f8946 0x98c52b815c84c7)) (q (w 0x33c0718149111a 0x85440f80fd0f9e 0x21400a8a2f0442 0x22bc154842284c7) (w 0x2ce445687cf094e 0x284418582eb117e 0x3f4131825903ca 0x82410a881f019e))) (q (q (w 0x22340e488b50442 0x28bc07180150292 0x22fc25389948443 0x1f3c45685451bd2) (w 0x3fc67485410a86 0x8840018037005e 0x72400a8611145e 0x2bec53842218292)) (q (w 0xcc40f281ed04b2 0x8840e48015056e 0x2e2436842638212 0x5240e4826317fa) (w 0x187c0848015115a 0x214075815c8213 0xadc18a8cc319d2 0x88444681c90016)))) (q (q (q (w 0x42445f8149115a 0xc2c167415d802a 0x88408488bf02ba 0x22b412f80150292) (w 0x114c02e4109802a 0xc5c0a984ff115e 0x72445a82b706ce 0x884150888d0ae2)) (q (w 0x5442981490032 0x57418482ce82bb 0x4243e788ad0442 0x52600a88530292) (w 0x94c17083130a99 0x22d408487cf0292 0x5442982210392 0x34640f68d768213))) (q (q (w 0x5260e4801504a6 0x204661823114a5 0x142415c814903d2 0x72400a88b519b2) (w 0x5442981090442 0x7242e581528213 0x5442981090a1e 0x268c12388ac8293)) (q (w 0x57618b87cf0caa 0x5404286110292 0x4240e4824d1ae6 0x28720a4c01510a6) (w 0x22bc45881330942 0xc2c110c8bf115a 0x2040058bfd01c6 0xcd40a48259133e))))) (q (q (q (q (w 0xf740e488b5111a 0x214c084850f17ea 0x16b468e4149802a 0xd246dd81ef019a) (w 0x22ac0a48205068a 0x143c4eb81c9116a 0x33600a88530212 0x33140cd82e71045)) (q (w 0x52600a88ab0422 0x52444680e30441 0x3345178037066a 0x4242878bf507ba) (w 0x5520a4c01510a6 0x22d4308830b0102 0xcd451780e30392 0x214c084850f019a))) (q (q (w 0x78c066c149002a 0x54a0a4c01510a6 0x28bc170836702ba 0x29cc12980850292) (w 0x22d4308850f019a 0x5408488530392 0xb141b18a2e819b 0x33404e809b103e)) (q (w 0x12520a4c01510a6 0x89c37c41539b06 0x7240a4825914e6 0x2e220aac01510a6) (w 0x330c15c8a2f0612 0x29cc1138155050a 0x3340e4814904b2 0x2eca0aec01510a6)))) (q (q (q (w 0x267c38e88ad0896 0xc2445f87cf02ba 0xa14661830b05d6 0x29cc12c822702aa) (w 0x42442981c90292 0x2fa0a4c015019a 0x2c544638ab30196 0x21400a88b5133e)) (q (w 0x540f28474817f 0x964113810102ab 0x33405f800b0006 0x5240428a730392) (w 0x57600a810910a6 0x33451781e51aed 0x214c0e4825914e6 0x2fc001815d002a))) (q (q (w 0x52404280cd0212 0x2fe00a88530392 0x26cc4ca860f02a5 0x1f3c45f88ad094e) (w 0x28bc07181550616 0x9f41418cc30572 0x33400a88530c22 0x7245f540cd817e)) (q (w 0x5442980bf019a 0x3362f981d6817f 0xd42084c1390b99 0x543a2413987ae) (w 0x13442698a368293 0x1f9c1d987e282a7 0x1fa40aac6610cca 0x4ac00c415d8cb6)))))) (q (q (q (q (q (w 0x75e0268d9a8257 0x5410b82eb1b29 0xd2451d80a5164e 0x2eb20f1c3791976) (w 0x78c08e8085151e 0xde451d80a5164e 0x27020f1c0150e8a 0x93c0f18a410f1a)) (q (w 0x78e1bc8cbb0422 0xd24101860d042d 0xde451d80e703c2 0x39c0f1825881cf) (w 0x78e1bc80a51976 0x7be31b80a51396 0x1aa429389730c51 0x17c40b58b81139e))) (q (q (w 0x150c10b808511aa 0xef4073834904b2 0x240078d4911ca 0x4c1e183c10862) (w 0x18dc4e587d301de 0x540f78875004a 0x1ae40824009823a 0x1d2a0b5c34d19c2)) (q (w 0x96452080850542 0x1f4c0b580e70012 0xde451d86371396 0x260f7801510ea) (w 0x8144c68a590699 0x2400a8875033a 0x28ec00a802503de 0x1834683400986f2)))) (q (q (q (w 0xa0413d82030d72 0x261bc80090512 0x241bc81151a09 0x2a6c11e40e78512) (w 0x92c08e8a8f1366 0x2d3c309834f049a 0xa0410180e705ca 0x5401283790512)) (q (w 0x5f40f981d681cf 0x30c0a889dd0816 0xec455282031566 0x61c31b83791396) (w 0x305410981cf0422 0x2407380151062 0x8141e740c386f2 0x2600a80090186))) (q (q (w 0x1943328c910241 0x221453384488187 0x30e03280c30532 0x13410d808507a5) (w 0x113c061817913ba 0x1d140f880250032 0x199443d40c3802a 0x2fec06140e7910a)) (q (w 0x834287820b0486 0x2cd451d80b90be2 0x330419189cd0c62 0x290415081a3045a) (w 0xde41e78cfb000a 0x30e0ce8009002a 0x299a08ac15d0fb1 0x273c1ee81ab0a82))))) (q (q (q (q (w 0x55433284a31702 0x14ec6484121802a 0x39c09089cf0356 0x54012874516ce) (w 0x90c061811d00ca 0x18c4106850f0012 0x8b46608323139a 0xde400a83cf0346)) (q (w 0x2734302832e8187 0xfd45884121802a 0x68c1bc80150762 0x576004805e82ab) (w 0x7cc180804d0151 0x340411a83af13ba 0xcb41f7815102fa 0x55458c819d0346))) (q (q (w 0x30c0ae8121069a 0x1b02026c01506f2 0x34046828c9d0b02 0xde451d80150c0a) (w 0x80a054c3b3009a 0x30e026831b0642 0x486484866511fd 0x1aa40f889eb0d39)) (q (w 0x5460da81710d96 0x241448484eb1219 0x474267801917ee 0x2acc5478af7042e) (w 0x2c4403c82eb05c2 0x241bc8015004a 0x85a0aac0c31a9a 0xcea0aec60d057a)))) (q (q (q (w 0x324448a89190a8e 0x21e20b5ca8f123a 0x22143e581d7979a 0x5ac54782a1170a) (w 0x30c00480650e8a 0x1d143aa8015004a 0x540618a8f06f2 0x1f8c077888482d7)) (q (w 0x1a1402089a683df 0x22c5ec866f03e2 0x273c0a8811d00a6 0x124c05b83f70036) (w 0x183c085810d092a 0x1b7436f8a070d32 0x232c43d87d905f2 0xde46488915105a))) (q (q (w 0x940618d4d00ca 0x6e0a48009002a 0x26242a28a4f0ba5 0x1940da801b0cc2) (w 0x2400a802502d6 0x7b403c82028083 0x1043db40b7949e 0x13400480b70f7e)) (q (w 0x542020c16b0186 0xfc53641f38116 0x7cc49e803f8116 0x10404f817d028e) (w 0x35340aa806506f2 0x2400a80250186 0x2dc3cc40418292 0x1043ef81510116))))))) (q (q (q (q (q (q (w 0x5ac032804d06f2 0x21e2020c1490012 0x9453287cb00ea 0x10400a80c30036) (w 0x37742b381108037 0x13f444284cf1b4a 0x5c44ac8733088e 0xde451d87a31646)) (q (w 0x351c00d804d0012 0x544448661004a 0x75c01240418186 0x10405b88850f96) (w 0x21ec00a8009009a 0x10600a8745002a 0x44204fcddd0405 0x14fa05bc6a31426))) (q (q (w 0xa842f082f70cbe 0x5260888d05039e 0x160429e83dd16f9 0x52466c8c15030e) (w 0x7840f680b7151e 0x2de00a83790522 0x2dc54785550405 0x6c0208d4d0e8a)) (q (w 0x5401280090186 0x2dc1018079009a 0x240128d4d0e8a 0x6c00a80c3009a) (w 0xfc3d740b78082 0x994486403f80ea 0xfe01f81498f7e 0x1e6425a808b16f1)))) (q (q (q (w 0x19840a441518fae 0x51c31c8151007e 0x24012817d00ca 0x10400d8523002a) (w 0x640618d4d016e 0x6c026809f02ba 0x364201fc0150e8a 0x17da020c7d901de)) (q (w 0xfc0328745151e 0x2dc00480150186 0x9746438064807f 0x6c547832b0762) (w 0x160403c81f103ca 0x1ac1d880090dda 0x2c442028cdd1566 0xde401f80c3002a))) (q (q (w 0x31fa00dc04d0e7e 0xf41d987190cca 0xecc3dd403d80ca 0x1ec433086650f7e) (w 0xfe032803d16fe 0x13648b8665012d 0xf444b865b0889 0x1340fc82370c22)) (q (w 0x2ec432d884c807b 0xc8403cc31b00d7 0x18445db83b3012f 0x33740f28202813f) (w 0x27c52f83790762 0x304204fc611176e 0xde408783b104c2 0xf404f849d151e))))) (q (q (q (q (w 0x27e0f88611002a 0x2de308801b0939 0xf2061c08b0e95 0x196c49f4149816e) (w 0x196c3d84151922a 0xeac55682f682ab 0x7c401e861113d6 0x7c413b415d813e)) (q (w 0x1f0204fc09f0c22 0xdcc035415582aa 0x5b408e809e82d7 0xf601e815d0d52) (w 0x21ec532865b0179 0x1fa204fc611002a 0x2f652f86110646 0x2f432d83230fb1))) (q (q (w 0x9205ec61114be 0x52404f803d01f2 0x5aa01ec611002a 0x184204fc61106ea) (w 0x25840dc4115822a 0x196c4454149934e 0x576308801510f6 0xa34149807914bd)) (q (w 0x17c08a416b8c22 0x299411b80e902fb 0x5ac30880150766 0x184411b803e830f) (w 0x5ac14b825d0036 0x90201fc1870c22 0xfc24e416b8a42 0x31d400586ec830f)))) (q (q (q (w 0x5422e810f1822 0xb2a005c2610c22 0x2a3c130800b021e 0xfc11b8611002a) (w 0x2a9411d400b830e 0xfe00582e11476 0x1b8417b80ef0049 0x10c427f85790eae)) (q (w 0x163405b898301aa 0x39c02682a11a02 0x2a3c1918115002a 0x6c165410f8c22) (w 0xf400a803f021e 0xd0a01fc61105c2 0xf74158410f8246 0x16340a885cf0af6))) (q (q (w 0x172c3a98b490a8a 0xbdc0aa86dd149e 0x1d2c07480850116 0x57452f849d0c22) (w 0x13452f8323022a 0xa8401f86110016 0x16ec2b0400b807a 0x61e2888b2e807f)) (q (w 0x32d421482450f69 0x97414982970022 0x191c16441d78c22 0x75c6ed875d0b96) (w 0xecc61782cb13e2 0x541bc838d0716 0x2c171803d0c22 0x172c119806a83af)))))) (q (q (q (q (q (w 0x22c0aa829716ea 0x75c0f9c61114be 0x22920fcc00b05c6 0x542101c8970cc2) (w 0x1b941cb81b51776 0x57452f83550666 0x225c32d88a68417 0x2bbc07480bc841b)) (q (w 0x184404f8ddd02a2 0x57400582a1007a 0x5446ee806a813f 0x1b9410581b50712) (w 0x75c0ae809f041a 0xd54150861103f2 0x27e026800b05c6 0xb2c06a8de70861))) (q (q (w 0x12741bc838b185e 0xb8c3088015151e 0x1732005c00b013e 0x9b4407409f877e) (w 0x48c0aa8179017b 0x3a436589cf0116 0x18441d88323022a 0xf4106815d14be)) (q (w 0x280a06ac15d036a 0xc8c1a78115023a 0x297c005861101aa 0x1e206ac15d036a) (w 0x184406a8293051a 0xc6c04f407994be 0x184400a8559126a 0x6d40f986ca813f)))) (q (q (q (w 0x297c04f815100f2 0x4540748237007a 0x2cec70b40d582ba 0xe1410680bd0246) (w 0xd540ae861106e6 0x54403c811501aa 0x8dc01e8a5f013e 0x1e63088a5f0646)) (q (w 0x193a04fc5ef0031 0x27c41ed83870c2a 0x18441d985a90b4e 0x2b9c4f840bd942e) (w 0x35630883b3168a 0x68c0ce8a2714d1 0x3520aac3b3002a 0x15742ad80ab017a))) (q (q (w 0xf74542854114fa 0x1b2c53681ab036a 0x45401287451a9a 0x8dc17e808b00be) (w 0xecc00a8a65007a 0x1e205ec61100f2 0x27c206ac6110dc6 0x172c2d480d503da)) (q (w 0xecc05e8297149e 0x239205ec61100f2 0x27c206ac8cd0cc2 0x6d6308838b070e) (w 0x29945ea8179030d 0x61e30883b3002a 0x940c380c305f9 0x8dc08882030556))))) (q (q (q (q (w 0x5453281b50016 0x1e41d985d10486 0x263a061c1150c22 0x17c06141118e52) (w 0x6c30840c3846e 0x27c43068bd2830f 0x17c055874513fa 0xecc0c38203002a)) (q (w 0x8dc06180190c22 0x2f426780790016 0x1e4034861080f3 0x1e65f78c5e80d3) (w 0x2ae4508665112d 0x2f640486650ffd 0x2ec2061c2610031 0xa620b2c1650cca))) (q (q (w 0x22e04587b10cca 0x15e41db85b90e41 0x1b1c28a87510afa 0x187c4d385010292) (w 0x245433289388293 0x7b61b8853a83af 0x7b4034863108b9 0x54055814903ae)) (q (w 0x143c00c825d007a 0x2c03c806904c2 0xad203cc611046e 0x43a0a4c0e90d16) (w 0xaac6f186d913ea 0x26a4090410f81de 0x27641f7844b099e 0x2f40bc808a83af)))) (q (q (q (w 0x64155810f167a 0x2ac01280ef03ae 0xec41918115030e 0xf4308801500f2) (w 0x235203cc0690016 0x1e4026408b95ca 0x5403480e680f3 0x1e603c810f8c22)) (q (w 0x4520bccde714a1 0x1ba433f8e17063e 0x5e400c82ab067a 0xf40558165017a) (w 0xe2c1aa80690016 0x1e41c68379070e 0x2a3a005c10f0c22 0x1a7a005c00b00d2))) (q (q (w 0xe1c157403d8c1a 0x127203cc6110716 0x26a2005c0690016 0x142034c691099e) (w 0x141403540bd8896 0xc6c0b2406b8636 0x5e64ec8018821f 0xecc005832100d5)) (q (w 0x25c308406b8c22 0x1844190810e812f 0x320c088876a821f 0x64267812108a6) (w 0x168c2f886050ca2 0x2c073838b0912 0x6c0558015004a 0x43c0358611093a)))))))) (q (q (q (q (q (q (w 0xeb40be406b80d6 0x97400a8a65046e 0x7c42ab829705fa 0x12141ed842b0b12) (w 0x194406a8a3b1a6e 0x166c3088063036a 0x2c0358a5f151e 0x2c52f859b15e2)) (q (w 0x27f2031c06b151e 0x290452a811d0996 0x269c0b584c70d8e 0x133c12e828d0526) (w 0x8dc32885571a6e 0x166c308801514ca 0x2b4c0f88063150a 0x297c54789db081e))) (q (q (w 0xa72088c00b00d6 0x8dc308811106f2 0x1ac52f8a8f0016 0x297c174854a8223) (w 0x18440358a8f0016 0x1e544fb416b8222 0x444286816b0aae 0x2a3c52f859b00c6)) (q (w 0x2e308800b00d6 0x2c0328c71151d 0xa5400c40638c22 0x35342f480ef0406) (w 0x5453280250036 0x11ec4fe81150c22 0xa246be80d507b6 0xc6417582e10b4e)))) (q (q (q (w 0x19430885a913e2 0x39ec0318a8f0016 0x2c03286110512 0x27c4175864f151e) (w 0x1ae54780630b52 0x19400a8d871ae5 0x1ac0c386110016 0x19430882890aae)) (q (w 0x2a3c03185a90016 0x1945478289154a 0x35a031c6110016 0x20c4055406b8d16) (w 0x2c03285d10292 0x184400a83b301ce 0x27ac5f389d881ab 0xad44d486a90896))) (q (q (w 0xfbc26780b70156 0x45407480d50032 0xc8c1d9801501ce 0xecc090861100c6) (w 0x43a031c61100c6 0x18c055c38b0766 0x21401f40b78c22 0x784670825903e2)) (q (w 0xde41c6835500f2 0x2dc005806500c6 0x1924031403f8c22 0x155c547403f807e) (w 0xe2c01f8a17164e 0x2c032861100c6 0xa241408164807f 0xe2c0058065007e))))) (q (q (q (q (w 0xfe3088063070e 0x1e630883a900c5 0x1e454781090369 0xde401f800b00ca) (w 0x18c055861100c6 0xc342e6403f8c22 0x1e630e801880c7 0x62055c03f14bd)) (q (w 0x5472c40b78bce 0x184400580650512 0x19414480ab1692 0xfc24e86110016) (w 0x6c40db851681ab 0x39e01f849c81af 0x18ea087c63b0031 0x17243188205002a))) (q (q (w 0xa241168d2b0eba 0x82405580e70c22 0x44606a800b00ca 0x2146b681ab19d1) (w 0xaac36e874b1322 0x81410682071bc6 0x17242a28209009a 0xa241168d2b02a2)) (q (w 0x354191811501d2 0x574308800b00ca 0x62005c03f0156 0x2e073800b0222) (w 0x2c055803f012d 0x26d201fcb8b0017 0x37412d404d8016 0x2d8445f40978016)))) (q (q (q (w 0x2c61c8355002a 0x2ac67081d28157 0x25e0028523012e 0x28bc444804d13d9) (w 0x32c08e8097127a 0x22fa04bc8fb01a2 0xd341aa875b074a 0x27ac37882fb0542)) (q (w 0x2ae00586a912b2 0x83a065c85b04ad 0x22fc06580d18016 0x32e00583550eb6) (w 0x5445f8e5d04ad 0xb041a540d58016 0x26c04e8731012e 0xd4206ac0cb01aa))) (q (q (w 0x2ac0b640cb8196 0x47406a88890356 0x32c04b8b9b04ba 0xd8412d40ab91ca) (w 0x32c04b80ab090e 0x2ac07c88fa8157 0xd4c16088890197 0x66204bcce1012e)) (q (w 0x8bc5748e39013a 0x23945ae83511b1e 0x23ea06ac09719c2 0x2ac071818d0d36) (w 0x2e6c6708931045e 0x32a055c8e5012e 0x24c46dd888919c2 0x354055834d19c2)))))) (w 0x197 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,1026919682631073927),(4,139101174456495),(5,129),(6,1026919682631073931),(8,1026919682631073939),(10,1581239),(12,1982578),(13,16980123835),(17,10847144907794660253719),(18,1491030),(20,1139547611097399488),(21,1058470169058599082),(22,12550856839),(25,1040432131384664214),(29,16711606407),(30,9335147007963584536757),(31,47832447205401),(32,103372086485782395685101623),(34,316942876781625930257130602525),(35,7416311777693990502540),(36,8523238035801190350995),(38,287),(40,1932092624492707862),(42,69823841746828046554751146),(44,123314123386405015691821122),(46,284758249185828961997027688494),(47,1425561),(48,105565397712943),(49,8892199941072236175520),(50,1425454),(51,9298280512273448853643),(52,69291141014672179055864694146402041878),(53,6862891420187701469206),(54,914334090999971996),(56,1134986278518661213),(57,8929061901823173116039),(58,576514084724989977),(59,916146356987535491015058538524),(60,9298276030114096889970),(61,7859263322892843270280),(63,1053944579668435079),(64,1026919682966642856),(65,1441257446358351968),(69,15570853990),(70,133605830910135),(71,14832787611),(72,1523798),(74,1080966727188471920),(75,9150427329908933025912),(79,124258908258418),(80,7084234324780115484736),(81,19194404886),(82,873804443132747949),(83,8154168030943002083464),(84,1139547611231428795),(85,74960374527636220037783672),(86,8486322025807343861928),(88,103369872709855966212309014),(89,35738087776278),(90,3568508561318233504763846649992699362251292682),(91,134155586650226),(92,8412584595705812050080),(94,1932160244524965910),(95,127005874454574),(97,76473745650166568704155762),(98,139101979648157),(99,1058470169796796589),(100,1139547611231649965),(101,9150427329909067432056),(102,4612231017211802509372),(104,1171478),(106,9150427329908933083256),(107,2089335797133432116889645822042122),(108,129205704024239),(109,139104395731117),(111,1098999267974938720),(112,534854175943384603354314457224),(114,134156727894237),(120,9003105604188365086901),(122,8412557569709195894923),(125,1035930730847658123),(129,12215058583),(130,1026919683100868776),(132,8892384588107202551977),(135,1099002566376079474),(137,563013731606028348),(139,532540),(140,1042415336882693115867868577814),(141,8892172917275381571719),(143,1035911484024758359),(147,576519582752784426),(149,126035128894307208792604731),(154,122407096840672632358789126),(155,2332724718724998253256490438705158),(156,8744603470484691288218),(158,8855279414832968810608),(160,8892204445222357557421),(161,9335137998015013953709),(162,8486524694388450672815),(165,12618392664777339625542),(166,1139539910891774106),(167,282272998751415932072799461382),(169,117269494288334069109948482),(170,1139543209829310621),(171,9335174031210683146397),(175,11806974655902627397697),(176,133605830910133),(177,1427417853996285966247357308516076470810247202),(179,1040455770481967273),(185,1094500065857601704),(188,1139547609016713330),(189,170435509936150),(191,75264044855605821913292942),(193,103670111961453801492906049),(194,74962256293718159898493070),(197,203417369329699),(199,873792345753075846),(200,873796743799586950),(201,124804368777350),(202,14905419600110310195234),(203,873791246241448070),(204,873793445264703622),(205,873797843311214726),(212,107214464712872),(214,12214550551),(215,4722884455657577725994),(217,98967590600794),(220,108203104088588605979025455),(221,1468229558448218118),(222,1117025214578606280),(223,96768768680071),(225,8929061901823173140615),(226,8966176081197418266670),(230,9298240006267967332527),(231,76473708765688922161774764),(232,9335079425928473149594),(233,1035927981128999046),(236,544997683829080129),(237,37783175050993312379396118),(241,626471109280150005964858581144),(243,12618689972176029679704),(245,1139477232420061249),(247,8855256894083166822423),(250,8892371075659052998829),(251,136901479989334),(253,563016481593196636),(254,136904701657289),(255,4722884429266077171738),(256,8458366497383761163933457907425306),(268,139104396075057),(270,1053944578930204810),(274,1139544310683238557),(277,12618437700773613142038),(284,73148646198845036336513074),(287,1139547611231650008),(292,170436315504695),(296,76473745654670720771915970),(298,130872677099391716264697878),(307,157240364056590),(312,465522895143708307142464802077541291606022),(313,1441222253865148433),(314,72846414577305448010981467),(316,7583834159),(325,1134990677303369817),(337,129206173704365),(339,1139547611097522349),(342,4243161012903638163478),(345,75264524642111064458494120),(349,8523238035801190285451),(351,576511335945879578),(358,4722929486155488092219),(360,129207784300683),(363,9298280541962477576307),(365,576510784042360857),(367,128656485195914),(372,139104396075177),(374,133604757184693),(376,1058448728514699406),(377,1288168044376326158),(383,824242854582894678),(387,68915893012529460500824225),(391,623995229127724698075595489294),(392,73449143448125039587704966),(407,136351657074840),(412,100616857919578),(413,614073271218727798318469668902),(415,130873119857278283789377561),(419,138550948364315),(431,24832262245),(436,1058448728514551943),(437,1053968764360220768),(458,1103511113872875695),(462,1053954476279447690),(463,842259452384034912),(482,842259452384034902),(483,132506654728361),(486,138555110088899),(491,130304208887976),(497,1094480824873951386),(498,73148646198809851159380006),(499,127008157278374),(500,111064164450439),(502,1288131757673406486),(503,1139547611231649980),(510,16617236399591422518548664261655207942),(512,123617277192009961460531234),(514,16980476085),(518,1441218405574451217),(522,1486246156249423882),(523,138546787590233),(525,128656552321162),(537,139104932995288),(538,18777373921608059592012769921887248418),(552,127005338452103),(554,175930249584699),(555,235304078811196),(557,1026919682631073959),(558,9335151511563211866289),(559,1558304301049856011),(560,14228807826),(561,16242073746),(562,563003285641371677),(563,131951596798041),(571,864776898751496253),(577,133605831155925),(579,96218677297287),(582,108202698242201286385262615),(584,12618117935304398225478),(594,842269349196734606),(596,1441214007528095791),(598,1585335794821455960),(601,111829881506892948957519927),(602,12618090910408166268950),(604,8412526041763293757582),(605,819754099772031030),(606,563013732679901276),(609,102265051127866),(621,175929444278332),(622,123315045737123898500644930),(623,2028471242300489109506482273075206),(625,1012665177679282903948303024157),(626,1042418959786412277015595376678),(627,175926223011888),(628,2028478672963555933725056765018140),(629,66528037625944),(630,130304812843104),(632,102266795638811),(634,12550840347),(635,133605831188693),(637,8634112154473641828406),(641,1139543209359564969),(643,4722884429816101527578),(645,12618090910408166268998),(646,16242229475),(647,16242262243),(648,12483526683),(655,1026926829456531591),(661,626464155262989654142745059350),(662,1139535512979595432),(663,1135012665723912256),(664,9335151504415446753448),(666,96218407903247),(667,76472970648196653763477643),(676,1135035756072149085),(679,1139544311153041589),(683,139104396075184),(689,1540297598853333017),(690,563003285842878489),(693,133603750576315),(695,1117024664621220008),(697,73449401725068867697614982),(698,38690238395622304749420603),(699,119305401016411),(706,1058470170803470504),(712,111613115228333),(713,414381199000289294),(715,139104395698349),(716,684615869347332120),(718,73446855664506345747865614),(720,819738703655862322),(722,869290946961055897),(725,111829881547431942942285874),(727,8412557569709464420508),(730,76473524082046261934661766),(734,837769596450635872),(735,71032878224385271357874344),(736,1139543211641364653),(748,8633913992245639692430),(753,128653061865561),(757,1932092074401251350),(758,837753100084912186),(762,702645111263797276),(768,13724936101522781667380),(771,11806970155048624799792),(775,3514711),(780,9297978721614217019446),(781,8486322025807008301209),(784,96218610016391),(790,626456299680560257235109888134),(791,9335174030110165246157),(799,1058448729051619497),(802,9003105588795135139996),(810,3539072),(812,1139544311152943261),(814,7158142941151282643090),(817,111834013960417611940257874),(819,1035927976699158551),(820,72846340947973834647601346),(821,14351864145614343323654),(822,96218677321867),(823,14499438098204019736582),(824,130304678666394),(825,14315123789751604543522),(826,1103450635766685788),(827,15089733908562725388294),(828,15089887040847405711394),(829,9150666050927229567024),(831,3514655),(832,846779545692635279),(833,1121528813870129327),(835,414381199000289302),(836,1139547611231617193),(838,163421989087055435124835434502),(839,601709890642776143012215996550),(840,8458391268877788209022059355234330),(842,10552357351062059540494),(844,3514649),(848,13577348635934797389872),(850,9335169527061702738093),(854,111834567619477442948628530),(855,14942313105852063088706),(856,846779546430816403),(857,465521976776258930930501771351),(859,3187015),(860,1094480824873951402),(861,563016480385097815),(863,1080949682140356701),(870,8412539553661620387993),(873,3288653839),(875,70374851321870),(880,3547447),(883,38689205305894383349358621),(887,80273610948709),(893,3547457),(894,1135039063197065312),(896,1135043453593067613),(897,1035908187906162790),(900,15052993570294320398402),(903,576524531696025650),(904,3187019),(905,16376553667),(906,96721223748140282277789761),(909,869290946961080477),(910,1099011913835569335),(911,316947410253454002462005059606),(916,3514715),(918,2515266406971510306941989988876316),(920,1116972981198831736),(924,3514721),(925,1053922586415644778),(927,1139516821147582617),(930,12215058455),(935,199568944275503),(936,3416427),(937,3481963),(942,15705358563),(944,3481969),(945,68725987041368),(947,3416435),(948,3449203),(951,6973711533059362496566),(959,1099011912359174291),(960,1288079527045980185),(962,5132066196407620016681475903127746),(964,1035913683047768091),(965,16175169641),(967,576509136654090295),(969,3473536),(970,1139544312226742453),(976,576514084724908058),(980,7158178974346951868550),(981,134156727894228),(995,684627416971264024),(1013,102262702284858),(1022,130872714015405558066536474),(1024,8412557571358731739286),(1025,8633913992795529773222),(1032,1116991675178483801),(1035,819735405792378934),(1037,837749804301860922),(1040,136351924822074),(1043,98967590600790),(1045,80273610948698),(1047,80273610948704),(1050,3383607),(1052,1085468127255666827),(1054,70374582861849),(1056,1288079527045947421),(1062,1135006073687965820),(1067,133605830647955),(1071,1058448728716075162),(1073,4612208489316584267835),(1074,1040455770549117094),(1075,1080963975791517750),(1078,96218408607793),(1096,3440768),(1132,15839289450),(1140,1134987379708313724),(1169,1139539910891774108),(1195,133603750527158),(1196,3383583),(1197,2629919),(1198,21542158358),(1201,1117019159009239136),(1202,132506990280809),(1205,1288165845353037846),(1206,238052857880624),(1209,3449209),(1212,102261024579611),(1213,1693419988130340967),(1215,38689205305894383684870173),(1218,2892063),(1219,3383424),(1221,70376865300568),(1222,73450656103665879947215002),(1223,1558296054712647739),(1224,3481959),(1225,4722884455657577693222),(1226,70376865202264),(1228,123623216985055448723996682),(1230,15839617219),(1231,8633913992245169733770),(1232,100617059377294),(1233,3547423),(1234,1058448728514674830),(1238,1094478076094898346),(1239,9187573055923462799541),(1240,1080949679992873053),(1241,3506304),(1244,1288079527045980215),(1245,864770300876431424),(1246,157236270161934),(1247,131954281414720),(1248,8965991420966902775942),(1251,1022423230030520473),(1252,157233853964302),(1254,139104596893867),(1255,30239120113686),(1256,846779546028187787),(1261,1139543212648317130),(1262,14832705692),(1263,851266649557827642),(1265,15827824379233628250182),(1266,1139513522008596634),(1267,80273610948694),(1268,2892097),(1269,3449143),(1270,157236001693722),(1271,3383643),(1277,12765664862997775466522),(1279,707150362641645626),(1280,3579082729848245289008),(1282,1040432131049119914),(1288,1026919682631098536),(1291,16980418780),(1292,3449175),(1293,1292580927314640918),(1295,3383639),(1296,73449401725068868234485894),(1297,1292563332980850710),(1298,1022419930287661190),(1301,7158178969948368552070),(1303,1040432131183337622),(1304,136351656386614),(1305,3416445),(1307,14315123807345938333762),(1308,58639839069354977142349958),(1315,1094478076094660755),(1318,1062978718233223343),(1322,3416411),(1325,1139547611231748312),(1333,126457260597382),(1335,3408000),(1336,1044962120432017583),(1337,1040432130981970062),(1338,1035891143059628115),(1341,127005405601927),(1342,15503745190),(1345,10469769243),(1347,9335174029561080512725),(1348,102816149790859),(1350,8590114830),(1353,13557153863),(1354,16912711773),(1355,8590467120),(1356,129206173802669),(1358,4685689757393953524971057843757082),(1360,1441222253865197585),(1362,16174678185),(1364,131951059804250),(1368,9335174031210683621558),(1369,12550840474),(1372,842269349196906635),(1374,1085497260689260609),(1381,6272586602632224104499),(1385,1139543212648317098),(1386,837732759052410931),(1390,13651108582383788974135),(1395,139104060407989),(1396,103915594293390),(1397,96218677321870),(1400,132506990731465),(1402,138548934877277),(1406,14020088508102268911676),(1407,3449191),(1411,139104932823221),(1412,13872528070710125060121),(1415,106115020226720),(1418,1094477526070509718),(1421,139104060383445),(1423,16175169705),(1424,136905573990569),(1427,9187505475537081852076),(1429,157236001456153),(1431,47832447205402),(1432,68727597850712),(1433,70375254491224),(1435,563003285842837578),(1439,238050106335258),(1444,136905372786864),(1447,134702725243050),(1450,1139543211641249949),(1451,38689205310399632647012378),(1453,1099011914909311159),(1454,102816485294234),(1457,8670987631525918793884),(1458,28723388481),(1459,8590147606),(1462,517946396431826966),(1464,576493191252230170),(1467,8486412110995305644166),(1470,576509136654090262),(1472,396364600662482970),(1473,70374851567638),(1474,70372435574806),(1475,14564352155),(1476,10201784459),(1479,1058449279075868826),(1480,576529479565672540),(1488,2515308503280075497729613917339700),(1489,136905372786861),(1490,103375185313602399407587400),(1491,136904701657257),(1492,1085463729074946190),(1494,70370489188366),(1496,98967590600800),(1500,252561531298705554139634548742),(1506,8486322025257252274310),(1507,9335079443521531822237),(1508,71032915207958055708082318),(1511,32039338462675541940101126),(1518,127558852821063),(1522,76473450479740094625972418),(1530,1040455772025577647),(1531,4722884447410435317786),(1532,16712081577),(1537,596758131740044746872449204366),(1539,9187505488733100589209),(1542,1139544860908806325),(1543,1139547609687875765),(1545,576524531696156754),(1546,1089974476467519658),(1547,8855274888140710928435),(1548,842273746773524627),(1551,8966176069101918019757),(1553,7084369463005371957271),(1554,11437499272096353927190),(1556,1040428282691272873),(1558,139104597278893),(1562,1121529911972421813),(1567,576514084724989981),(1572,9335133471323024957615),(1574,7121262966551658831926),(1577,132506990256273),(1579,157236269916174),(1581,12987084355170791555159),(1584,157236001693710),(1586,4237315833064303522959802078134545244209348674),(1588,1121529913046376658),(1591,1094477525197996179),(1595,132506990272685),(1613,1139547611231699156),(1618,1540279456911474743),(1619,175929444278319),(1624,819738703655862298),(1626,837768498281513018),(1627,8412526042313250930856),(1629,7158183480145401471146),(1630,7158183480145401471149),(1632,9335169527061367193780),(1633,864790096045736000),(1634,58035339234529919429312576),(1639,102816283992218),(1640,136352328212647),(1644,1094503917638443174),(1646,12550840490),(1648,11745444009),(1652,6862977020473640075402),(1653,139104395583661),(1654,1139539913509134509),(1655,1139539913509036205),(1656,842269349196808334),(1657,837755298839748666),(1660,9297978721614351261750),(1664,1139547611231781052),(1670,1058470170803527855),(1671,129205167055017),(1679,1085496717980590253),(1680,130303873360038),(1682,128655344132265),(1687,1896078671618916402),(1694,13355929156955920621615),(1695,1121523315976298665),(1701,10201538649),(1702,16644243545),(1709,128104850071694),(1715,14564303000),(1718,13208386729564038815782),(1721,8744810635517526139046),(1728,9150666051479267508390),(1735,1116991675178483832),(1739,139104395591853),(1742,68915893012529460567990440),(1744,132502896615595),(1745,4722803382617142648891),(1749,13651113095330339184727),(1755,124806650757288),(1762,8670843516337842946223),(1771,9298240006267967250602),(1772,601692661014597148005957599258),(1773,132506654736553),(1775,8671010152272834715817),(1780,136904432869548),(1782,810742502202212376),(1784,846779546028318867),(1785,70374851567630),(1802,170430141227046),(1804,1139544311555645621),(1814,16711983320),(1820,96768768688267),(1822,8633913992245169700999),(1825,8389140539),(1834,132506923163821),(1838,11879317569),(1839,133605830836370),(1841,1085473625686270112),(1849,96768768655375)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2076580 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x197406580a519a1 0x25c06a80ab069a 0x31bc00c409791ca 0x32e0058a8c8157) (w 0x38c07c8c191111 0x25c12788fb01a2 0x35604d809d0e62 0x3765d189af0565)) (q (w 0x1fd4457800b187d 0xc9a073c8b1115a 0x19341188cbd00be 0x2a41e18db70a5a) (w 0x44604c805e8153 0x456141827d0971 0x92031c28900c5 0x2e42090c091011a))) (q (q (w 0x52600584d90b2a 0x620a8c37b1b6d 0xaf400c415d8572 0x5ae304801882cb) (w 0x620bec60d0031 0x17a400c41878bca 0x6c62848018831b 0x143a0dac9c10031)) (q (w 0x178400c41d78ba2 0x7ce00583a683db 0x620fcc00b09f9 0x182c00c42038c0a) (w 0x83600586268417 0x1892107c00b0c45 0x174423142178016 0x88600585c28437)))) (q (q (q (w 0x6211ac2c30031 0xb1400c423b858e 0x90600583a2847b 0x2cca121c5d10a19) (w 0x2c5c242458016 0x93e58a8018848f 0x1e3a12fc00b16ad 0x2c4c342618016)) (q (w 0x996005898a84c7 0x2242134c00b0ca9 0x2c537426d8016 0x9de00589b284df) (w 0x2dc2148c00b0f25 0x71400c42938016 0xa5627b8018838b 0x20f214bc00b16cd))) (q (q (w 0x2c63242998016 0xa763d580188537 0x264a154c4830031 0x291c00c42af8016) (w 0xace0058c128563 0x1a9215ac77f0031 0x2d6c00c42b78ba2 0xaf64d680188573)) (q (w 0x62160cd010031 0x174466042c3879a 0xb1e0058b08858b 0x62164c71d0031) (w 0x376400c42cb986a 0x307c00c42cf8016 0xb8670c801885ab 0x62171c3ef0031))))) (q (q (q (q (w 0x2ac400c42e79cbe 0x6be00581ae85d7 0x25fa17ec00b1b45 0x2c55043018016) (w 0xc9e00587a0861b 0x1c7a139c00b04e5 0x2c03a432b8016 0xcb6005850680eb)) (q (w 0x2652198c00b0dcd 0x2c22b43358016 0xcf60058b82866f 0x2a721a0c8570031) (w 0x15cc00c43438016 0xd2e51080188693 0x9521a9c00b0e29 0x263400c42558016))) (q (q (w 0x55e0ab801886c3 0xafa1b1c4e50031 0x255c00c42bf8016 0xdc6005896c86cf) (w 0x621c2c00b17ed 0x174460a417382e6 0xe260058a96870f 0x621c5cc9b0031)) (q (w 0x296c00c438d8e26 0x5860b08018872f 0xb6a0ffc00b03fd 0x2c05a42db8016) (w 0xe6e66c8018816b 0x1b5a19fc00b067d 0x2c09343a18016 0x3c60788018824f)))) (q (q (q (w 0x112176c2ed0031 0x2c62d40458016 0xe960058bac8747 0xb321d3c00b16f9) (w 0x39400c42cd8016 0x8e62e8823881cb 0x80600c800b0401 0xf92188c3110031)) (q (w 0x1c3a1d4c00b0ba2 0xc3c00c43ad8016 0xece6348018861f 0x621dbc5d10d59) (w 0x2c0af40c98192 0xeee2da801882bf 0x621dec54f0031 0x2c2ba43bf8cb2))) (q (q (w 0xf3e00585a0879b 0x621e9c00b1be5 0x15ac00c43d98c8a 0xfbe344801887cb) (w 0x32c21fac00b0b79 0x2c35943f78016 0x102e2ce8018880f 0x3972211c00b0c0d)) (q (w 0x89400c44278016 0xf8e1f18018844b 0xcea214c6b90031 0x17441af433b8016) (w 0x79e2e881e686bf 0x70a039c5d100e5 0x8fc00c41c38ba2 0x10ae3478018847f)))))) (q (q (q (q (q (w 0x60a0b1c00b02c5 0x23400c400b8016 0x60e2e881ce811b 0x1020e7c1e30031) (w 0x1e5400c40418ba2 0xf601e801883c7 0x6206ec0dd0031 0x48400c40a98152)) (q (w 0x48606a82f08033 0xd42218c35b022d 0x312221fc2b11456 0x1cf21bcc3791cc6) (w 0x28040fc825d0ffa 0x11261558246888b 0x113e47f84a11219 0x6b222bc2630de1))) (q (q (w 0xa42231c0e3145e 0x110c21a446b8ea6 0x45c122835709a2 0xaac11c44358712) (w 0x6e4438423990e2 0x225c26182448373 0x22dc0dc88b888db 0xb6e16d887a8373)) (q (w 0x9b2238c62f17c9 0x27ea23ac4b51432 0x4c40b7847f80ae 0x9141f881530cd6) (w 0x19fc23a80f301ee 0x632241c2770e52 0x1dbc5c744898542 0x129e0d881cc893b)))) (q (q (q (w 0x97414683891161 0x9cc27144b18b96 0x22fc3df805909ce 0x238c4978847101a) (w 0x98c12286f10942 0x2bc41ed8bc7083a 0x9412e828f051a 0x87c10585210b96)) (q (w 0x82e2588203099e 0x2232139c9910521 0xe04162428d822e 0x165c15b428f8346) (w 0xb1612288cc8523 0x9b41228a190081 0x12641628c07004a 0x2d5426784ef0866))) (q (q (w 0x16a40d282ef0582 0x114c1d640418722 0x22c41d18024858b 0x194426782630e66) (w 0xeb617783910b52 0xeb410b842712c9 0x19342f8826d12e6 0x1efa1c8c5a90722)) (q (w 0x9a437d8c53061a 0x33ac0328391117e 0x1060aa85a90082 0x55645287eb08d9) (w 0xcb2186c2071c71 0x109c2e5439186b6 0x81405643ad8b52 0x2364128441d833a))))) (q (q (q (q (w 0x16a40d285710286 0x1943c581b88287 0x22ac44683810282 0x16a41778143075a) (w 0x36c1368aff0486 0xa3c1aa828c8373 0x36c0dc85a9056e 0x20141c888b68373)) (q (w 0x10c40dc42518f12 0x19342f88238851b 0xcb40f8835515a6 0xa34457812903fe) (w 0x90c06d85a905de 0x50c03b41298372 0x16a432682b70be2 0x1dc1aa811680ef))) (q (q (w 0x1da412881290fea 0x90c0dc82ab04da 0xa4203bc0db0082 0x6f203bc077054e) (w 0x1dc4ee82c10416 0x193424284f30796 0x16a46cb822f0ca2 0xbd2020c2ef0082)) (q (w 0x206a011c2f70046 0x1de042882b137a 0x36e43783d310f1 0x13aa094c55f072d) (w 0x1d8411041438942 0x6e6254826b0dee 0x21e20dec5f10911 0x114c5d241ff80ea)))) (q (q (q (w 0x8e66ad84b88417 0x75a128c61910f5 0x15bc045428d8412 0x1a443f8408b8792) (w 0x133c67984d715ea 0x2fa147c26f070a 0x9e40f7406180c2 0x24720f7c2471846)) (q (w 0x17ac13b42918e02 0xade06c8dc4854f 0x9ba17ac6fb08a9 0x1cca196cafd1466) (w 0x27a41d1439184c6 0x12840ec43ad8482 0xf2e26782fc8793 0x285c42684d51205))) (q (q (w 0x69c0d28913099e 0x38b4408446d8342 0x6940d081a70932 0x6862368913048a) (w 0x9b450c8d4d0925 0x40401d802d0122 0x696067844b01c6 0x20ac15c833d1969)) (q (w 0x65c0c981990336 0x86c23e81a501fe 0x33c1e080e308c2 0xc0c3ae82e681ff) (w 0x17c04d843a8337 0x96a0d2c0ff1712 0x10640378a730336 0x2e2402f809b034a))))))) (q (q (q (q (q (q (w 0x3fe067821b01fe 0x66e1ee844b054d 0x2440d2c2bb00bd 0xf4453580930336) (w 0x349414f409388c2 0x72412c8207042a 0x5402f843914e6 0x19450d83ec8337)) (q (w 0x20e436641a78122 0x26c53981c904b2 0xf74225819b034e 0x10e40d2419b8342) (w 0xf4453580930336 0xdc08080e308c2 0x279a049c0ff019e 0x24c1ee844b054e))) (q (q (w 0x33c07180ff006e 0x3fe20b89528127 0xbc21d8583021d 0xda401a8487006e) (w 0x118423e810300be 0x24c06781070436 0xdc001839c806b 0x24c0838035005e)) (q (w 0xbe067846107aa 0x225c01ac33d11fd 0x9b41558d2e806f 0x1cec381881b0a02) (w 0x33e1ea84608127 0x4060d085a5196d 0x42081c1a107b5 0x68400640118342)))) (q (q (q (w 0x1e0d08006801b 0x2f920cdc1a10f09 0x68460341a58342 0x81e0d08bc6834f) (w 0x32da082c1a10209 0x6846ce42158342 0x7460d081d08437 0x16ba15cc1a11001)) (q (w 0x68450842bb8342 0xda60d085368607 0x3d21b0c1a106c1 0x68460140f58342) (w 0xf560d084b8873b 0x2c9a0b9c1a102e5 0x68405c43db8342 0x2060d080808173))) (q (q (w 0x116a0bfc1a102fd 0x68428f43ed8342 0x10660d08668882f 0x452183c1a1060d) (w 0x68406e41158342 0x116e0d0847081bb 0x172a0d0c1a10471 0x35c17c423989da)) (q (w 0x225c09183f681af 0x1c6c1d887ff06ea 0xc8c1908bb104f6 0x2b52091c0150636) (w 0x5443d803d06f2 0xde6068825a807b 0x93435081851229 0x2c3c48e891904ba))))) (q (q (q (q (w 0xde40f8857909fe 0xbe40d5803d0dfa 0xf3c4f5875f0ea2 0x3a4136826304de) (w 0x245c43d83190fb2 0x2e201ec123002a 0x2e613d82530452 0x2e40d58e150049)) (q (w 0xf45d8826d13d6 0x32a01ec01510f6 0x3a40f081e51ce6 0x21ec01e831f0fb2) (w 0x2a541e6403d802a 0x15e427f8d808173 0x245421481f10496 0xa0413d86a11762))) (q (q (w 0x48e48e891904ba 0xec40318d250471 0x35a01ec03d0512 0x91c14b89eb025e) (w 0x245420e889704da 0x87c43d89111196 0xc8c3ec80e91692 0xa2400a887b07b6)) (q (w 0x273c09988fe80c7 0x1f6407488030356 0x225c6928bb10632 0x5443d80410512) (w 0x9d447f40418012 0x9206bc041123e 0x151418c81ab0676 0x542e68bb11006)))) (q (q (q (w 0x35c1448aa500c6 0xd9405c88fe830b 0x61419785a50ffe 0x10448f80d7112e) (w 0x10600a8063122e 0xf6c39f8183039d 0xf3c0a783f680c7 0x28ac2bd8017082e)) (q (w 0x17cc15a8cbb03e2 0x1d444bd85f10bfa 0x1bf4136826f12e6 0xf6c48e8063123e) (w 0x10448c88cb119a 0x5448a8333122e 0x107401e83ab075e 0x5e01e8015075e))) (q (q (w 0x5dc2608745052d 0x6541b787ff09d2 0x1abc35e8023054a 0x2444465882d0842) (w 0x9b44f58523046e 0xe1a011c01510f6 0x154c011857b03e2 0x2cc410b83ff08de)) (q (w 0x25cc2f981fb019a 0x54137875104da 0x3a406540239232 0xc8c0bf87d9010a) (w 0x5443d8023123a 0x33469f891c8047 0x75c0118355060e 0x5c48c803d122e)))))) (q (q (q (q (q (w 0x8e02086fd123e 0xf8c12c81c11761 0x27b4630811d010a 0x233401180a5004a) (w 0x21ec13b867f002e 0xc6c0914023802a 0xf613d82811762 0x22409b8bdd054d)) (q (w 0x3e44f68c6100a6 0x110401e81d7004a 0x8843d8854507f6 0x1d44011825d050e) (w 0x98c137867f0ebe 0x21ec488882d04ee 0x5c48b8919002a 0x2600480410dfa))) (q (q (w 0x21ec01280f90069 0x112200bc897002a 0x2400b402381f2 0x124c22581788013) (w 0x9dc123860f0542 0x1d3c48c401781de 0x22c403285a91a7a 0x21ec00a8a711bd2)) (q (w 0x1f6427f8403002e 0x69c476838b0206 0x233431a84990902 0x10bc2c689170406) (w 0x19200bc2e30582 0x22c46b9835b0372 0x1ffc2c68897002a 0x21ec07c8246806b)))) (q (q (q (w 0x14cc0bc82a1006a 0x40c476829508f6 0x157c48c80c3040e 0x233400b85450ab2) (w 0xb8c160842f112e 0x42c1fe810c802f 0x3e41534035884a 0xc64080403d9186)) (q (w 0x7ca020c289063e 0x86c15b40638432 0xee41da82a68113 0xee41da84908173) (w 0xee41da803c8187 0x59c1f68d80807b 0x84c17582e119da 0x962066c1b1094e))) (q (q (w 0xaa414e40d7850a 0x30c18b88e28203 0x9dc075860f0fa2 0x21cc46588c30172) (w 0x14d40b8403d807a 0x2e637d89a303e6 0xd82061c341027d 0x112c6ad81a105da)) (q (w 0x183c1ee8ca50a82 0x964113827704c2 0x27b4438410b84b6 0x9a44d188ad00c2) (w 0xc7419283d4821b 0x33c408584a1117e 0x17c0308871115a 0x3e4086811d01a2))))) (q (q (q (q (w 0x1d43e7806110e2 0x34644688ad115e 0x21c407c833d115d 0x34606888ad00c2) (w 0x37c2085c37b0d61 0x4360858cc306fe 0xcb409384c10749 0x48c6ed88ba8247)) (q (w 0x7c412688ad01f2 0x434055835513be 0x26c0c98a25087e 0xccc4558085013a) (w 0x13fc11b80bf10e2 0x4360d888af1172 0x12b206bc1c101ad 0x12844f688c1130a))) (q (q (w 0x22c445688bf03c6 0xfac2a085590b8a 0xdec1a78349023a 0x96c12c8cc502ca) (w 0x8dc05f88711156 0x54205fc0d7115e 0x48e512843f19e2 0x22ac06b80bf0396)) (q (w 0x34445840bf821a 0x11ac2bc40d18396 0x277c575858f03e2 0x344512843f0246) (w 0x22ac08680bf1176 0x6c445c84ff0666 0x3460a88360817f 0x3a63ec80e9052d)))) (q (q (q (w 0x4360b6895b0481 0x74a04ac0951141 0xf52091c9a505e2 0x84c1788cf116ba) (w 0xde1228036824f 0x124a0a7c19d0b7d 0x2e4032415189be 0x78445781ad04f2)) (q (w 0x59e1348321062a 0x59e0b38bf91211 0x233448f834908ed 0x1c44a6417186aa) (w 0x66a038c763048a 0xf9c25b848117f2 0x80c1c683ef1ace 0xe2a0bbc32503c2))) (q (q (w 0x5dc3ae417f8552 0x21c20bbc3ef02fe 0x940e2811703de 0x694190831519c2) (w 0xc946b38203071a 0x5dc58d858107a2 0x1204171835502fe 0xfbc23c81790542)) (q (w 0x1f8c03a89188307 0x112c1508178830b 0x287c41a849305ee 0x1f2a0bcc0250e8a) (w 0x1bc40bc887b00ea 0x1f3a0bcc025194e 0x6140bc88b100ea 0x9044df4179804a)))))))) (q (q (q (q (q (q (q (w 0x56405782630de2 0x192c1aa839302b6 0x338468785810c9a 0x102418a817900ca) (w 0x6940f28183096e 0x359c1c6817f02ee 0x67c1f782030932 0xc841928167033a)) (q (w 0xfe01f87d8815f 0x59a0acc49904a1 0xa8419f415b8aee 0x91c1fa817784d2) (w 0x56c45887d901de 0xc94057832102b2 0x1fa20acc02502ce 0x940ac891f00ea))) (q (q (w 0x566057832502ce 0x1fa448f807502cd 0x56e05788fd064a 0x10d20acc31502b1) (w 0xf446089331096 0x247c453894d0516 0x22c4721889682f3 0x6160bc87630307)) (q (w 0x17b425188630f9d 0x5e40c28183004a 0x5e659085f117f2 0x1620c1c5650049) (w 0x91408984010292 0x1f6c3e287cf0fc6 0x2c842f881d50306 0x2fe401e84d5004a)))) (q (q (q (w 0xc941908159062a 0xfa089c16702b6 0x1f6443d88b102ee 0xc5401281790226) (w 0xc9419080af02b2 0x764460403f82ce 0x57a057c91f01fe 0x1284297411388ae)) (q (w 0x48401281131162 0x12b4057894c8227 0x9dc39c80250942 0x6ac4368170815f) (w 0x258c1b181170712 0x21ec4588919122a 0x48601f826d015e 0x163c1fc843d0535))) (q (q (w 0xa444a2894b0ec6 0x4844978953123a 0xfc089826f1466 0x109c12c4113807a) (w 0x2ba06ac8bf01aa 0x13fc43240af807e 0x70461481f10af2 0x1ec2090c9170dfa)) (q (w 0x97414181630882 0x1bf413787510242 0x244448f88b11232 0x48601e81d5105a) (w 0x1e742c7843d02c5 0x1ee43e087bf0f66 0x5264dd803d088e 0xf426984d11741))))) (q (q (q (q (w 0x5cc21b82f082b3 0x31e0b08d0d018e 0x14c09680211771 0x32c14b82a7093e) (w 0x56e01e845308ea 0x97444a83551979 0x23240f98455022e 0x57e48782690df6)) (q (w 0x3944e6853304b5 0xe5c11f8203010a 0xe2a0b1c15f0196 0x57c3ae8029150e) (w 0x9fc554415f915e 0x58c0af814f04fa 0x22bc0b381ad0366 0x53e24c805f063a))) (q (q (w 0xd2c1bd837f02e5 0x28cc28c829a82bf 0x163c21e826f097a 0xfe401f80dd08ce) (w 0x12642f18d4b1a9a 0xf426a839103f2 0x128c72187ce81bb 0x1d7404680190bda)) (q (w 0x4741674019802a 0x8d416a8ccf06aa 0x9a437d84550bda 0xc2c01f817309aa) (w 0x47c47941639a9a 0x58c05088ac823f 0x1ea200cc0150032 0x26141d1406780ce)))) (q (q (q (w 0x2b404c829e8143 0x1f40234167978a 0x562023c09902ea 0x8340fc84ad05b2) (w 0x25641f889730e66 0x27b45c08b2f0d52 0x252c442892700fb 0x56601e86768133)) (q (w 0x1cb20b8c03d1331 0xf451b4175807a 0x5e601e870882ef 0x19ba0c1c03d0cd5) (w 0xf426e4185807a 0x4d601e81348337 0x16205ac03d0169 0xf40224059807a))) (q (q (w 0x69601e868c808b 0x54a000c03d0001 0xf42414153807a 0xd601e80348373) (w 0x91a01ec2a1048d 0x10ea0dec265037a 0x242018c0390062 0xf1404840398666)) (q (w 0x18600a8060838b 0x73e63b82330281 0xc3a0e9c2731ad9 0x1420f0cae9010a) (w 0x99412382770baa 0x109426f405181de 0x914029802107e2 0x124c33f89c913da)))))) (q (q (q (q (q (w 0x7be13b860f01de 0x7ee10685d505ed 0x1cc182815d07a9 0xc0e38ce91342) (w 0x5764ac816c80e7 0x19ca0e3c95d03e5 0x135419541f38306 0x1f1c03a882a841b)) (q (w 0x85e417805f13ce 0xfc161801b07c9 0xa4a0d4c2050352 0xb940d4881b0266) (w 0x27c0c3882b0542 0x63c1e0819303e2 0x114c2c94187842e 0xdb408b418f89aa))) (q (q (w 0x6a660b88848327 0x85e113822f06a1 0x11640bc841302b1 0xafc19384cb003a) (w 0x1ca409283a1052e 0x474667417984ee 0x45608a82588433 0x223210dc3710e79)) (q (w 0x20210fc8af0266 0x20612c825b03ca 0x1502110c02d00fd 0xcf20efc1df03d2) (w 0xfc424a41e981f2 0x66e270819b00b2 0xa5a0f7c1ef04c1 0x841574227825a)))) (q (q (q (w 0xa8410c401f803e 0xbf416283850bda 0x1f643ea84f90fae 0x1f6414582030be2) (w 0xaac3e642299a9a 0x1f5c3ea82c5080e 0xaac16242398f96 0x17d2125c7d70faa)) (q (w 0x1d141c18687024a 0x1f6412585ed0472 0x114c6a683150f96 0x1f6427c87d50fae) (w 0x80c30982291bda 0x1f641458d4d0be2 0x1f54229898e824b 0x2acc09c864c8453))) (q (q (w 0x1ca411485ed03a2 0xa2c1c28277023a 0x35340928b210fb2 0x4e63ea87d70932) (w 0x2c845838c2d1bd9 0x744267813883a3 0x35343ec828b024a 0xf2c0e841398932)) (q (w 0x12643ec828b024a 0x8a63ea87cd1a9a 0x8e618583d70579 0x2a4559808f0595) (w 0x394296864d0472 0x23c11487d6811f 0x126459081d10272 0x35343ec828b024a))))) (q (q (q (q (w 0x56c00f8414824b 0x4b40b8815902d2 0x1f5c3ec87d50f8a 0x1640bb871100b6) (w 0x127c24d87db083e 0x13541c28453166e 0x9dc33f87d70fb2 0xcda02dc7d5024a)) (q (w 0x4b64c7835d0e52 0x1f3c0b180dd0031 0x9246674019802a 0x4743708ab302e6) (w 0x1f2c3a2829704d2 0x1f5416685ed0032 0xfc09287d90fae 0x17d200ccd4d00b6))) (q (q (w 0xc2c012405b8326 0x24451c802481bb 0x7144914125918a 0x18b209cc091029a) (w 0x24401281c501ea 0x135c0bc414d918a 0x4e42f1814d0bea 0x9425584af0076)) (q (w 0x209c47588ef104a 0x353400c84a301ba 0x71402d41638516 0x23140488067199e) (w 0x18dc0128015115a 0x9441381630076 0x642518d4d01ba 0x35342518025062a)))) (q (q (q (w 0x1e0400c405b8032 0x23b413b867f11fe 0xda431640dd80b6 0xec595811d1506) (w 0x19fc46680191a9a 0x37444b88ed04ee 0x864595416380b6 0xec18580671762)) (q (w 0x19fc06e889702c6 0x233400c8d4d04ee 0xc0a0b1c05b11da 0x4745658ccf1566) (w 0x91c44b82a101d2 0x58c43d80ef01ba 0x37602d88ed0032 0x47c153852905f1))) (q (q (w 0x13fc43d8ba701de 0x9a415986e1062a 0x23b400c88ff08a6 0x37459085f100b6) (w 0x23a02dc4991a9a 0x209c06480dd8406 0x9404883150616 0x8043798240823f)) (q (w 0xec0af85f506da 0x47400a88ad118a 0xc541858827199e 0xa2c0488025046a) (w 0x128c4758d4d023e 0x1d7208fc05b0032 0xd540418157002e 0x39413181170de2))))))) (q (q (q (q (q (q (w 0xc2c5d880c90406 0x16c00a88b1007e 0x247a00bc11f1a9a 0x22c400b80839c86) (w 0xb6c08f8897002a 0x47c47f8019112e 0x333c08e8298802f 0x6418582351762)) (q (w 0x16c01f811f11da 0x8fa0afc0171a9a 0xcfc45840dd81ba 0x58e476831b02ca) (w 0x3a408e803d199d 0x2ec401ec8ed01de 0x57c43d826902c6 0x646a6803f002e))) (q (q (w 0x5d200bc11f00b6 0x1440584019884a 0x9dc30781e70e8a 0x16e25a890c80a3) (w 0x1d8c12281eb11f9 0x23ec47688eb115a 0x2cac02980b48163 0x12d4115882904ce)) (q (w 0x5405880eb002e 0x183c33f8699002e 0xd7c13186f104ee 0x92074c26f0ece) (w 0x14600b80e900a2 0x14aa074c1eb0489 0x47e229832b099e 0x2c600a80170161)))) (q (q (q (w 0x20a448080b5115d 0x1a6433f86f100a6 0x98c065829700ea 0x5400b80eb04ee) (w 0x112c16440b18162 0x1df42b182c70be2 0x2d611a833f0e46 0x124c26480ed0269)) (q (w 0xd74300844d08e6 0x2d444b40ed85ba 0x19e40ca877101da 0x1ca40ee822305ba) (w 0x9941c481170c1e 0x5c47f8277066a 0x23b4488882d00a2 0x5405888b1123a))) (q (q (w 0x2d61de81728163 0x7ba076c1b1018d 0x7fc03a88291202 0x4d60588025002e) (w 0x2f613b80bd0379 0x4d448e887b01de 0x2c40128051002e 0x2c61bf836080a3)) (q (w 0x1d8c3f440d181a2 0x28640fd849281df 0x278a09ac97313d6 0x3a20afcb650372) (w 0x1f3c3ec87e7002e 0x1b4c70a40e980a2 0x1fa400b859882c7 0x1443ec805101d2))))) (q (q (q (q (w 0x5c23a87d681d3 0x5402887450faa 0x5c05e417181d2 0x1443e587d50fce) (w 0x3a400a874502e2 0x17044ee841880a3 0x15641858827029a 0xc5446280910866)) (q (w 0x86c0fc40e9804a 0x1fec03284d704d6 0x3a40a6812511ee 0x68c00b88eb0076) (w 0x23b40288025062a 0x1fea032c0910702 0x19c66781c508ca 0x14400b803b11da))) (q (q (w 0x23f44628091004a 0x1fec18a814c80cf 0xec26784d7181e 0x14400b88eb048a) (w 0x3a64768091004a 0x23f400b84ad11d9 0x3a447582770e72 0x14c212815081d3)) (q (w 0x91430783f10042 0x9dc1d382970196 0x11d4414890111fe 0x5c07480eb024b) (w 0x4e4032875c81d3 0x7dc046803b00ce 0x22b401280510122 0xc2c028403b81d2)))) (q (q (q (w 0xb24267803680cb 0x66a033c2030192 0x20a448088ff02b2 0x14c01b8347097e) (w 0x8414b84930182 0x32c13b860f092a 0x30411a8cce8183 0x474249844b00ce)) (q (w 0x5cc13b82970c1e 0x14418a801700ca 0x19e074803b01d6 0x30426783bf0a21) (w 0xa6209cc037052e 0x3ac00b813909ea 0x54601d80e9029b 0x3040b8c4cf0191))) (q (q (w 0xf443d4037806e 0x20a44808034807b 0x8401e8075048a 0x1a643078053092a) (w 0x19c13b82970196 0xfc0a88173006e 0x144074803b01d6 0x8344534035802e)) (q (w 0x5ec05c403b912a 0x10dc17883d480cf 0x8bc1a640c19a1a 0x81455c8253036a) (w 0x82c35b815281d3 0x914307850b07e2 0x1d401240eb84ee 0x7bc43c4075802a)))))) (q (q (q (q (q (w 0x9403a88291202 0x1d600b8035002a 0x1d1401280170249 0x32405a4151802a) (w 0x6c1fa8245099e 0x54401f8015002e 0xf40b940b580a2 0xfc03a83f5029a)) (q (w 0x54400a802500a2 0xec44b4035806a 0x5c07587d68077 0xd43ea87d90fb6) (w 0x117c0c1403d8a46 0x1f840a6c15300eb 0xa4285845b07be 0x1fa452a8a19099e))) (q (q (w 0x9b412280f301ee 0x144092876304de 0x1f643e987c50fb6 0x5c3ea87d708a6) (w 0xf601a803d0fbe 0x4c4266805702dd 0x268c22181530306 0x91407980f714aa)) (q (w 0x1f8c092826f04d2 0x5c3eb8453007a 0x1f543ec87c50fb6 0xbf43e6403d806a) (w 0x80c06484cf011e 0xd43eb87d90faa 0x3bc028803d007e 0xd43eb87d9002e)))) (q (q (q (w 0x2e1c4f240579bda 0x1fa406e82cb02ca 0x14401f87630272 0x1943e583010f86) (w 0x1f543eb8017007a 0x1943a280350fb2 0x14401e803f00ae 0x2d43f4403d806a)) (q (w 0xf43ec80170ec6 0x64200bc0350fae 0xae451780491572 0xb40e480b901c6) (w 0x9404888c5115a 0x2e40304035802e 0xf600b805f0392 0x198c040843917e9))) (q (q (w 0x114c01e80e30066 0xf600b805f0392 0x75c0c281890231 0x840dd81270e1a) (w 0x14c08e882107e6 0x26e41538227010a 0x28c407c8c6113da 0x148c00b805f007a)) (q (w 0x9dc33f826d04d2 0x113c229826f0ece 0x5c02f8269006a 0x22c40b183888043) (w 0x19fc63082690dc2 0xd4134403d84ee 0xf601e887a806b 0x9745fa828d1409))))) (q (q (q (q (w 0x20408283890872 0x7241898033145e 0xce00b805f00c2 0x3e443c80eb0079) (w 0xcc137876706be 0x17c01a812501c6 0x860108523002e 0x84019c317002d)) (q (w 0x2acc67883d4806b 0x14618e80168093 0x1441ea820904a9 0x9a4093821f09e2) (w 0xa5c08e8017064a 0x225202bc0cb010a 0xbec0c482ab02b6 0x1441ea85d90356))) (q (q (w 0xa5c13486e109e2 0x19601280cb010a 0x192047c97911fd 0x214024808f00ae) (w 0x17c14b80cb023a 0x8419280350a46 0x2f3c0b74057802e 0x1ca433f832713f6)) (q (w 0x127434a40b584ee 0x2d408e816909e2 0x3cc13b867f0ae2 0x3be07c881501ee) (w 0x1640a984110989 0x220c22f81590306 0x205443d849f01de 0x3e407980f7035a)))) (q (q (q (w 0xc941af80570916 0x1ca4010801700be 0x94137876704ee 0x3ac43d4021806a) (w 0xd7c09280f9035a 0x9413787670042 0xae2010c523006a 0xd600b809105fe)) (q (w 0x21bc07c811f0075 0x225441088a5111a 0x4d402d403b804a 0x21404040579432) (w 0x1154031890e80b7 0xab402b88af0dea 0x1aa202bc03901f2 0xaac22989b90232))) (q (q (w 0xe4518844f01f2 0x114c27f805c80c7 0x28c422780630556 0xe400b805f046e) (w 0x18e1e489088073 0x94c12d84370545 0x375c01541058412 0x164454c411f99de)) (q (w 0x1aa427f8118824f 0x3e422989b900ba 0x4ec085405d8556 0xd601a80248217) (w 0x5c18483130739 0xc2418982148233 0x3e46124135802e 0xc9418e8cb48273))))))))) (q (q (q (q (q (q (q (q (w 0x7946c7413b802e 0x54600b8309026a 0x276c4ce84370231 0xc2442641198b36) (w 0x79409a4163802e 0xce400b416382c6 0x1aec18b815082d3 0x54601a8169002e)) (q (w 0xc2409a81e51761 0xb4408c816302a2 0x17c01082431a3e 0x10141814119802e) (w 0x347c2cd8ad305d2 0x5c02f80210486 0x3fc07c81da826b 0x33e412f41519462))) (q (q (w 0x114c0a8813300ae 0x113c02b887882a3 0x347c01a803b02a2 0x17c010824305a2) (w 0x15e09a8119002e 0x21c2011c0231115 0x263c07c872b05ea 0x114c01184d503b6)) (q (w 0xb4468f80350047 0x5c02f80210486 0x54418e81b282a3 0x4d402b813b064a) (w 0x17c01082431a3e 0x21ea02bc119002e 0x4d647f889703d2 0xb4468f803500ae)))) (q (q (q (w 0x5c02f80210486 0x337406040578232 0x17c68f80570426 0x15e0108243002e) (w 0x47a08cc313002d 0x10dc1ea411f8412 0x5c18481190b0a 0x5460f48a308277)) (q (w 0x3cc07b88150169 0x54409982ad01f2 0x24340ec8908816b 0xec05a88af089e) (w 0x4ec16880350ae2 0x841218057023e 0x69205ac01700be 0x32c1f08131088e))) (q (q (w 0x183c24b8297044e 0x2064437827701f2 0x17c11b88a1113a 0x12ea098c453002e) (w 0x1a9a0b1c017064a 0x58c4dc80f900d2 0x4ec0998023063a 0x15c08f803508a6)) (q (w 0x17c010824305a2 0xb4401a8131002e 0x90c02b811f0276 0x2d400b805f0042) (w 0x21e40d680b28047 0x8c034c8af112a 0x90c02b811f0276 0x4d400b805f0042))))) (q (q (q (q (w 0x47c09d82d1006a 0x17c010824300ae 0x10c0534023802e 0xa7c0918c0d16c6) (w 0x67c5ae8b4f06fa 0x3040e6802b086e 0x4ec01182131a1a 0x5c02f8057023e)) (q (w 0x60a011c0210486 0x562015c0f301ee 0xc9c02c80f301ee 0x4b2021c0eb02b6) (w 0xc2400b405789aa 0xf54008807680b3 0x29e00b805f001a 0x2ce2a28d6d0a91))) (q (q (w 0x9dc33f8059014d 0x5c02f81190386 0x10c394845e816b 0x33ac49f40c184ee) (w 0x241453a889d00ae 0x8400b805f116e 0x251202bc0b50122 0x15140e989070d76)) (q (w 0x2ea404282f30b9a 0x31dc690822d0356 0x17c13f809119d6 0x8c13b867f002e) (w 0x15c00b80b5062e 0xd541ae80de80af 0xe1408b85f1099e 0x114c04787670bae)))) (q (q (q (w 0x225c1b588ff04de 0x8404880571162 0x28c5ae40578046 0x844336800d01c6) (w 0xd600b80350572 0x231413b867f039e 0x1cc410880968147 0xae407e84a1062e)) (q (w 0xae40718125002e 0x17c05180b58442 0x63c46440df802e 0x4740a08df111d2) (w 0x172c33882330b52 0x8145448257010a 0x88405180df04fe 0x2e2051c01700be))) (q (q (w 0x2e600b805f01c6 0x306408d8ab9105d 0x5c02f80b90572 0x405d822681bf) (w 0x16ac22f82b305b2 0xabc1f088ff08a6 0x1ca43b380df0356 0xdac13b826f04d2)) (q (w 0x22c44168917122a 0x15c19980a311da 0x15e011802105de 0x113a051c2850211) (w 0x9401d8a311372 0xa416b8b768177 0x9dc33f84990176 0x26c5e2806f001e)))))) (q (q (q (q (q (w 0xc00b805f0042 0x2a4c0a5400f80ae 0x26c5e2806f001e 0x9400b805f0006) (w 0x8413b860f00ae 0x5c18e80a68007 0x1a007c2770cfe 0x2ec192800f063a)) (q (w 0x9dc33f8057002e 0x140456e80da8053 0x3c011803b0846 0x98c3788bc5010a) (w 0x123c333826f0ece 0x49413b860f0296 0x28c056825d004a 0x87401080570052))) (q (q (w 0x5c02f80230006 0x2b9c05985c6801f 0x6ac018841b085a 0x28c0078e3d000e) (w 0x4941228667099e 0x9b457f80030052 0x8c010801700be 0x186a001c057004a)) (q (w 0xc0ce827f1b42 0x15c010801700be 0x3e25988fe8007 0x21ec1b5826f0ece) (w 0x8c0108003112e 0x122001c057004a 0x5b4065811d010a 0x1072014c2770cfe)))) (q (q (q (w 0x199c0ad403184fe 0x5da01dc837120a 0x89c0c181af0822 0x114c22f81f1003e) (w 0x251442380f918c2 0x94518844f012e 0xd7c13b87290cfe 0x200fc26f0ece)) (q (w 0x12ec2d5845f05a6 0x3cc07b88151106 0xa424581ad01f2 0x5c02f801f064a) (w 0x9dc3948333004a 0x126c24f826f0ece 0x220a000c0250942 0x6b40798815029a))) (q (q (w 0x1ca43078025194a 0x52c1ef83e1091e 0x4024c125048a 0xc4012835f0076) (w 0xc02b801700be 0x9bc3b382770c1e 0x9401e80230042 0x4cc060400180ae)) (q (w 0x241453a8937113a 0xc240534003906e 0x46411082770cfe 0x15e011801700be) (w 0x54c07980f700e9 0x2514423845305fa 0x1284410844f12d6 0x5c18b8091093e))))) (q (q (q (q (w 0xd7c13b87290cfe 0x1be011826f0ece 0x114c28085f10565 0x1c044868945185a) (w 0x57c4844075899e 0xd7c0a188bb107e 0x1d2051c26f0ece 0x1bc12280a3062e)) (q (w 0x5c048800300ae 0x4137876706be 0xd4a001c0210046 0x23144568035040a) (w 0x9dc33f82630de2 0x5c05a805e806b 0x1be18b809680af 0x1d610280170942))) (q (q (w 0x1ba053c0eb1209 0x81403a80a70146 0xd7c001803500ae 0x9bc3b3801700be) (w 0xe01180210002 0x258a01ac0b90609 0xd40d583a9062e 0x246447f85ab0542)) (q (w 0x23b44588917122a 0x1d9c13480170006 0x8c010800104de 0x14c21e81368007) (w 0x27b409c81b70bba 0xeda01ac2ab18c2 0x14e13787670352 0x241c44189b9113d)))) (q (q (q (w 0x117c40a802a80af 0x12cc17e833d02a6 0x14041af84530262 0x21e2015c0250076) (w 0xac4148895006a 0x1ca433f80570a02 0xd7c13486e104ee 0x9401d826f0ece)) (q (w 0x8c000800300a6 0x402984430042 0x600180230042 0x21ec1b5800f112d) (w 0x8413787670002 0x600180250046 0x5c07c83250051 0x15142468028801f))) (q (q (w 0x9b457f86351642 0x17c46d540298932 0x3c27d802910f2 0x1d9c00b805f003e) (w 0x126c24f802504de 0x9401d80010942 0x12401080030046 0x9dc307835f0076)) (q (w 0x8c010826f0ece 0x9401e8003004a 0x26e445340018006 0x97a001c90f1116) (w 0x21ec518855715ea 0x400a802508a6 0x7e6798686801f 0x114c00780f916da))))))) (q (q (q (q (q (q (w 0x14440008015004a 0x6b45b68894801f 0x224288800f10f2 0x1043418289078e) (w 0x3e0008015002e 0x13c4021847f07a5 0x9dc394887b10de 0x114c13787670316)) (q (w 0x27b40ad808e8043 0xd7c0c5802101f2 0x9dc137867f0ece 0xe2010c02508a6) (w 0x114c00b83310646 0x400a887b004a 0xc642d28c4c8047 0x5c43780230fe2))) (q (q (w 0x7a011c001002a 0xc7c65a401f8a22 0x17400f83190b4a 0x8dc00b802301f2) (w 0x400a802508a6 0x1b45e4843a803f 0x271c15d83730d02 0x73410980a51bbe)) (q (w 0x400b801b01b2 0x22540d6806a8047 0xa6000801510f2 0xc642d2831f0365) (w 0x5c011801f0052 0x3e00785710002 0x400fc319002d 0x113c19280648047)))) (q (q (q (w 0x5c01081ad024a 0x242918015004a 0xe1a010c001001e 0x400a8375040a) (w 0x8e01182ba8053 0xc641bb8303070d 0x400a80170046 0x70414088648047)) (q (w 0x75c01080290046 0x5c02f8001001e 0x6b4147887a801f 0x54012829701f2) (w 0x24a010c5110002 0x12ec229833d01de 0x3465a8011000e 0x169418f81b31762))) (q (q (w 0x5401280210632 0x5c02f800f0002 0xa418f8022800f 0x5c02f8001000e) (w 0x21bc02287f08003 0x6b443e881510f6 0x1444048829701f2 0x315a006c059000f)) (q (w 0xe8c39e89a300b6 0x17c0e48091114a 0x1fcc18b8897002e 0x3e00b88950986) (w 0xc4c0b9827f03e9 0x2032008c001002e 0x39c04888090792 0x38c0ae40218862))))) (q (q (q (q (w 0xd6c26d83430de2 0x4401087ff1232 0x39c288800d001e 0x5c18b801700be) (w 0x8f40cc400d800e 0x1fc161830d00f2 0x3954675827f0eba 0x3e000811902e6)) (q (w 0x201440481431019 0x1ffa010c0910862 0x55400780210862 0x16418b801700be) (w 0x39c0068007002e 0x20840ec8094801b 0x17c0308897114a 0x8f42314021802e))) (q (q (w 0x26c03b89bd0196 0x4142ec807f010a 0x5c02f81c90002 0x5ca011c2770cfe) (w 0x8400080230626 0x5c02f80590022 0x252008c017062e 0x2274452882109d6)) (q (w 0x1c2010c01700be 0x9f4118865101fe 0x1e2011c01700be 0xf5c11e875d0ca2) (w 0xc3412b81870412 0x21417e84cf0046 0x17c189817307a6 0x7ca014c001002e)))) (q (q (q (w 0x11c3d88087081a 0x247c06282250206 0x20b448888cd123a 0x1cc18981730052) (w 0xd541ae835706b2 0x21400e80e301e6 0x41e9833d022e 0x17c00780210122)) (q (w 0x7613186f1002e 0x243422784eb1211 0x3c048801d120a 0x17c006801100b2) (w 0x50c45d401d802e 0x7445888b7117e 0x5c02f8059001e 0x3e01980110122))) (q (q (w 0x229441080f90179 0x46048800110de 0xbf444584cf077d 0xcf401e80f9059a) (w 0x1a404880010022 0x13c2218270803b 0xe6c4cf888507ba 0x6840e080d70a82)) (q (w 0x21f404880010976 0xf5c12b4021902a 0x2ba45aa86510046 0x222c2678021033a) (w 0xb3417e860f1462 0xc9c04280f901ee 0xf4c19e803d04ee 0x5c02f80110266)))))) (q (q (q (q (q (w 0x46034801d0122 0x4aa00ec6e100cd 0x214222402186ba 0x254c148840b06ba) (w 0x4cc00b805f0002 0x268c01080028047 0x244000873d0e6a 0x222c499807c8007)) (q (w 0x2844dc4021895a 0x230443888bf09aa 0xd7409586a68053 0x451880ff1372) (w 0xac01080228057 0x4cc04880010006 0x42001c0910052 0x137a008c00d001e))) (q (q (w 0x329417c83f1004e 0x13840978835092a 0xeb408686f10016 0xe8a005c35d08aa) (w 0x1c8c39e8ca5097e 0x208407c807d003a 0x21bc4468899114a 0x5c02f8001112e)) (q (w 0x2741f440218122 0x15fc2c0859b02ce 0x81c07281e30eba 0x68c1df838f02fa) (w 0x5c02f8001033e 0x33ac28181728047 0x13ac44440278002 0x2640f480299102)))) (q (q (q (w 0xc011802702a2 0xd9c006801700be 0x4cc00880910002 0x24401e800f0042) (w 0x11a400c4003801e 0x125465283a307e2 0x2c00e87230e7a 0x6b444a890d089e)) (q (w 0x20a448088ff10f2 0x5c02f8003115e 0x3c00681470122 0x3e400e82688007) (w 0x5c02f886f111a 0x2e8c0b9400b8122 0x46000803f00a2 0xb3417e81711115))) (q (q (w 0x81c0d381288033 0x400b80c9018a 0x40f48018803b 0x8604188b08033) (w 0x644578e43121d 0x1440b9801d0042 0x2c01f83670122 0x4006800f0006)) (q (w 0x55c3ae810e803b 0xda011c0010406 0x8400c81ad029e 0x7402881730046) (w 0x3c001803f0016 0x40488017001a 0x1a005c01f0007 0x5ca003c003002a))))) (q (q (q (q (w 0x2c00385a5063e 0xc00b805f0002 0xc642d281728007 0xc42003c001002e) (w 0x20402a80fd0136 0x23411a802d049e 0x400b81c900b2 0x5f407885308017)) (q (w 0x36000816106fa 0x9fc1c0868104ad 0xf1c00682bb040a 0x268c420880c801f) (w 0x9a42278a310942 0x2a5400cc025048a 0xc007800b003b 0x72007c01700be))) (q (q (w 0xc005819f001a 0xca200ec01700be 0x5c02f80030016 0x17c0888114803f) (w 0x1afc00c4021802e 0x5c02f80030016 0x17c0e08021001e 0x7400f801d002e)) (q (w 0x132c59f872a801f 0x7e012844f1462 0x25cc265820f1219 0x7e4399873713de) (w 0x128455e401f803e 0x6342f8801f0522 0x10ec207841b019e 0x72c2a085c50a8a)))) (q (q (q (w 0x4741f5809d14f6 0x6c406889d10692 0x341bd83c3017e 0x940b081650216) (w 0xf1c00780030016 0x3600b805f0002 0x205c250811d00f9 0xd846f886ef1056)) (q (w 0x8141bf8451012e 0xf1c00680f502e6 0xc000800b004a 0x36007801700be) (w 0x15042b782df0875 0xd241f5809d0396 0x67c1bd808b13a2 0x400580cd0a46))) (q (q (w 0xdfc2288348803f 0x40458173040a 0x6fa00fc01f0a46 0x22ba010c3eb03be) (w 0xeec06a80af00c6 0x7c0e08a7d0042 0x2c012800f001a 0xc00b805f0002)) (q (w 0x67c0688160801b 0xc74006400f8002 0x2a40bf401f802e 0x401f80dd0406) (w 0x4741aa81e08047 0x18d40f68ccf069a 0xd4a013c2050002 0x12640fc873d0df6)))))))) (q (q (q (q (q (w 0xf0c0748533004e 0x5cc102845101ce 0x8c54a8001007e 0x5c02f8317003e) (w 0xeca013c003001a 0x5c08380e100f6 0xd04055402b8002 0x18cc080402d8002)) (q (w 0xb40c0804b0056 0x401f8173040a 0xae001801700be 0x7f401581110949) (w 0x5cc1028451004e 0xc02f8317003e 0x4006803f002e 0xe3426a8674803f))) (q (q (w 0x4f44ff88e90e76 0x4406684510692 0xc5c01180f50666 0xdfc6f88361040a) (w 0x1440b9801700be 0x3401f8003003e 0xae407d400d8002 0x634069802f027e)) (q (w 0x5943ae839510be 0x400b81a302c2 0xaf4093875c8023 0x7e1028001011a) (w 0x85c1178df1027d 0x81400f80fb015a 0x8e008800102e6 0x4046863f0eb9)))) (q (q (q (w 0x34c323818c804f 0x10ac0da8a4d0732 0x27421b8681032e 0xf0c3ae821305e2) (w 0x3ec0ce80110002 0x65a015c023004e 0x1e2016c00107ca 0xac405b8b1f0c8e)) (q (w 0xa140df802d0476 0xbe000802701f6 0x17c0cb81e5037d 0x32940144033802e) (w 0x183c27c89b10896 0x8ec13b8019013e 0x30c01783e50066 0x9c01280fb0056))) (q (q (w 0x17c00080110046 0x460068003002e 0xc00b802300bd 0x4008803f0047) (w 0xdec0a24011801a 0xa6000816102ca 0x9dc33f89ed10cd 0xc4056811d04fa)) (q (w 0xdfc00f8361004a 0x440148173040a 0x5c02f8003001a 0x289421540258002) (w 0xf0c3ae82f1013a 0x11742f8867a8057 0x524484402f84ba 0x2bac1a2802f0226))))) (q (q (q (q (w 0x274310825d050a 0x754173802d037e 0x3ec01580c7007e 0x340088025004e) (w 0x5c02f80010006 0x8ec1dd8078805b 0xac01680050026 0x9401f802701f6)) (q (w 0x3400880290002 0x1600b805f0006 0x3600080b102e5 0x21ec3ff804d1081) (w 0x17c47f80030016 0x4600288ed002e 0x47453d825d038d 0x22c41bd800f0692))) (q (q (w 0x2c43d80f9119a 0x5c02f80030002 0x3e008800511da 0x2ec41cf820508a1) (w 0x5c02f800f001a 0x3e00880050006 0x247406683bb0241 0x3c01f83c70042)) (q (w 0x5c02f800b0022 0x400288cd0006 0x3e013803c8017 0xc00b805f0046) (w 0x4600288ed0016 0xa8407c8a2313d9 0x121c1a6887b0356 0xe7c102837f003e)))) (q (q (q (w 0x23b40068bb1023a 0x5c02f80030052 0x17c0058011001e 0x144768003002e) (w 0xf640b5801c800b 0x2e00280030002 0x5c05283230585 0x62006c01b0002)) (q (w 0x540058173007e 0x400b805f001a 0xc002801b152a 0x600080ec8017) (w 0x1e00b831f000d 0x1c000800b0011 0x5c02f8003000a 0x418f80228003))) (w 0x5c02f8005000e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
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
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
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
  intro h15 h16 h31 h40 h55 h59 h61 h79 h92 h95 h103 h111 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u104 := (R u40 Z2011 40)
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u103 Z2416 103) 111) 127)
  have u109 := (R u127 (R u111 (R u103 Z2422 103) 111) 127)
  have u107 := (R u127 (R u111 (R u103 Z2425 103) 111) 127)
  have good : Claims4 f s2076580 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3953,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1046,(R u34 Z1815 34),Z2990⟩,⟨⟨(R Z296 u66 66),Z4044,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1213,(R u98 Z2154 98),Z3339⟩,⟨⟨(R (R Z560 u79 79) u107 107),(R Z4125 u109 109),(R (R Z560 u79 79) u107 107),(R (R Z560 u79 79) u107 107)⟩,(R u92 Z1375 92),Z2499,Z3633⟩,⟨(R (R Z827 u79 79) u112 112),Z1535,Z2733,Z3868⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3991,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1081 18),(R u34 Z1910 34),Z3085⟩,⟨⟨(R u40 Z363 40),Z4061,(R u40 Z363 40),(R u40 Z363 40)⟩,Z1235,Z2229,Z3452⟩,⟨⟨(R u15 Z620 15),Z4142,(R u15 Z620 15),(R u15 Z620 15)⟩,(R u92 Z1438 92),(R u98 (R u82 Z2587 82) 98),Z3722⟩,⟨(R u82 Z909 82),(R (R Z1628 u28 28) u31 31),Z2787,Z3900⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4010,(R Z164 u2 2),(R Z164 u2 2)⟩,(R Z1150 u31 31),(R u40 Z2027 40),(R Z3200 u61 61)⟩,⟨⟨(R u1 Z424 1),Z4078,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1273,Z2285,Z3517⟩,⟨⟨(R (R Z667 u79 79) u109 109),Z4158,(R (R Z667 u79 79) u109 109),(R (R Z667 u79 79) u109 109)⟩,(R (R Z1471 u31 31) u61 61),(R (R Z2645 u119 119) u123 123),Z3773⟩,⟨Z950,(R u98 (R u65 Z1694 65) 98),(R u40 Z2878 40),Z3917⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4027,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1185,(R (R Z2112 u107 107) u109 109),(R u63 Z3270 63)⟩,⟨⟨(R Z510 u66 66),Z4098,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u92 (R u82 Z1316 82) 92),Z2343,Z3579⟩,⟨Z720,Z1507,Z2682,Z3829⟩,⟨(R u92 (R u82 Z998 82) 92),Z1766,Z2947,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3957,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1053,(R u98 Z1840 98),Z2995⟩,⟨⟨(R u15 Z305 15),Z4048,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1217,Z2172,Z3366⟩,⟨⟨Z565,(R Z4129 u109 109),Z565,Z565⟩,(R u92 Z1423 92),Z2525,Z3641⟩,⟨(R u18 (R u1 Z838 1) 18),Z1540,(R (R Z2750 u119 119) u125 125),Z3876⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3997 u109 109),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1107 82),(R u40 (R u34 Z1918 34) 40),(R (R Z3095 u28 28) u59 59)⟩,⟨⟨(R Z402 u104 104),Z4065,(R Z402 u104 104),(R Z402 u104 104)⟩,Z1247,Z2235,Z3463⟩,⟨⟨Z628,Z4146,Z628,Z628⟩,(R u92 Z1442 92),Z2610,Z3739⟩,⟨(R u82 (R Z916 u66 66) 82),(R u92 Z1643 92),Z2794,Z3904⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4014,(R Z188 u66 66),(R Z188 u66 66)⟩,(R (R Z1155 u31 31) u55 55),(R u40 (R Z2034 u39 39) 40),Z3223⟩,⟨⟨(R u65 Z441 65),(R Z4084 u109 109),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1282,(R (R Z2299 u47 47) u61 61),Z3539⟩,⟨⟨Z681,Z4162,Z681,Z681⟩,Z1490,Z2654,Z3789⟩,⟨Z961,(R u98 Z1730 98),(R (R Z2907 u119 119) u128 128),Z3922⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4031,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1190,(R u34 Z2122 34),(R u63 Z3274 63)⟩,⟨⟨(R u15 Z518 15),Z4102,(R u15 Z518 15),(R u15 Z518 15)⟩,(R u92 (R u82 Z1328 82) 92),Z2351,Z3595⟩,⟨(R u15 Z735 15),Z1513,Z2695,Z3837⟩,⟨(R u82 Z1009 82),(R u103 Z1779 103),(R (R Z2961 u123 123) u125 125),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3981,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1063,Z1860,Z3003⟩,⟨⟨(R Z323 u39 39),Z4052,(R Z323 u39 39),(R Z323 u39 39)⟩,Z1225,(R (R Z2191 u47 47) u59 59),Z3417⟩,⟨⟨Z596,(R Z4133 u112 112),Z596,Z596⟩,(R u92 Z1427 92),Z2541,Z3661⟩,⟨(R u82 (R u65 Z864 65) 82),Z1546,Z2757,Z3883⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4002,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1115 82),(R u98 Z1949 98),(R u92 Z3112 92)⟩,⟨⟨Z406,(R Z4070 u112 112),Z406,Z406⟩,Z1259,Z2242,Z3488⟩,⟨⟨(R u15 Z633 15),Z4150,(R u15 Z633 15),(R u15 Z633 15)⟩,(R u92 Z1446 92),(R (R Z2620 u55 55) u59 59),Z3756⟩,⟨Z926,(R (R Z1656 u95 95) u128 128),Z2802,(R Z3909 u112 112)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4018,(R u1 Z195 1),(R u1 Z195 1)⟩,(R Z1176 u95 95),Z2070,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u65 Z449 65),Z4089,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1287,Z2330,Z3553⟩,⟨⟨Z701,Z4166,Z701,Z701⟩,(R (R Z1497 u95 95) u125 125),Z2664,Z3803⟩,⟨Z966,(R u98 Z1736 98),Z2912,Z3926⟩⟩,⟨⟨⟨Z244,Z4035,Z244,Z244⟩,Z1197,(R u34 Z2131 34),Z3321⟩,⟨⟨(R u15 Z524 15),(R Z4117 u107 107),(R u15 Z524 15),(R u15 Z524 15)⟩,Z1355,(R (R Z2376 u109 109) u112 112),Z3614⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),Z1525,Z2700,Z3849⟩,⟨Z1023,(R u40 (R u34 Z1800 34) 40),Z2965,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3985,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1070,(R u103 Z1894 103),Z3015⟩,⟨⟨(R u103 Z336 103),Z4057,(R u103 Z336 103),(R u103 Z336 103)⟩,Z1229,Z2223,Z3437⟩,⟨⟨(R u92 Z610 92),(R Z4137 u112 112),(R u92 Z610 92),(R u92 Z610 92)⟩,(R u92 Z1432 92),(R u34 (R u18 Z2561 18) 34),Z3704⟩,⟨(R u82 Z902 82),Z1552,Z2779,Z3895⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4006,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1130,(R u111 (R u103 Z2002 103) 111),Z3194⟩,⟨⟨(R u1 Z417 1),Z4074,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1265,(R (R Z2272 u107 107) u112 112),Z3496⟩,⟨⟨Z643,Z4154,Z643,Z643⟩,Z1455,(R (R Z2641 u119 119) u123 123),Z3762⟩,⟨Z938,(R u34 (R u1 Z1668 1) 34),Z2870,Z3913⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4023 u107 107),(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1180 u95 95) u119 119),Z2083,(R u63 Z3266 63)⟩,⟨⟨(R Z484 u2 2),Z4094,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u18 Z1297 18),Z2337,Z3574⟩,⟨Z713,Z1502,Z2678,Z3816⟩,⟨(R u18 Z974 18),(R u98 Z1742 98),(R (R Z2934 u59 59) u61 61),(R Z3931 u112 112)⟩⟩,⟨⟨⟨Z275,(R Z4040 u109 109),Z275,Z275⟩,Z1205,(R u98 Z2145 98),Z3328⟩,⟨⟨(R u15 Z531 15),(R Z4121 u107 107),(R u15 Z531 15),(R u15 Z531 15)⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),(R u40 Z2446 40),Z3618⟩,⟨Z817,Z1530,(R (R Z2722 u55 55) u61 61),Z3860⟩,⟨Z1038,(R u40 (R u34 Z1810 34) 40),Z2972,Z3948⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3954,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1048,(R u98 Z1827 98),Z2991⟩,⟨⟨(R Z298 u66 66),Z4045,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1214,(R u98 Z2157 98),Z3341⟩,⟨⟨(R (R Z561 u79 79) u107 107),(R Z4126 u109 109),(R (R Z561 u79 79) u107 107),(R (R Z561 u79 79) u107 107)⟩,Z1381,Z2511,Z3635⟩,⟨(R (R Z828 u79 79) u112 112),Z1536,Z2745,Z3873⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3992,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1087 18),(R u34 Z1911 34),(R Z3092 u59 59)⟩,⟨⟨Z380,Z4062,Z380,Z380⟩,Z1236,Z2230,Z3456⟩,⟨⟨(R u15 Z621 15),Z4143,(R u15 Z621 15),(R u15 Z621 15)⟩,(R u92 Z1439 92),Z2594,Z3724⟩,⟨(R u82 Z910 82),(R (R (R Z1629 u16 16) u28 28) u31 31),Z2788,Z3901⟩⟩,⟨⟨⟨Z172,Z4011,Z172,Z172⟩,(R (R Z1151 u31 31) u55 55),(R u40 Z2028 40),(R Z3201 u61 61)⟩,⟨⟨(R u1 Z426 1),(R Z4081 u107 107),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1274,Z2294,Z3525⟩,⟨⟨(R (R Z668 u79 79) u109 109),Z4159,(R (R Z668 u79 79) u109 109),(R (R Z668 u79 79) u109 109)⟩,(R (R Z1473 u31 31) u61 61),(R (R Z2646 u119 119) u123 123),Z3774⟩,⟨Z952,(R u98 (R u65 Z1695 65) 98),(R Z2881 u55 55),Z3918⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4028,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1187,(R (R Z2116 u107 107) u109 109),(R u63 Z3271 63)⟩,⟨⟨Z512,Z4099,Z512,Z512⟩,(R u82 Z1319 82),Z2344,Z3589⟩,⟨Z721,Z1509,Z2690,Z3830⟩,⟨(R u82 Z1000 82),(R Z1768 u39 39),Z2948,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3958,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1057,(R u98 Z1841 98),Z2997⟩,⟨⟨(R u15 Z308 15),Z4049,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1222,Z2174,Z3384⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4130 u109 109),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,(R u92 Z1424 92),Z2537,Z3642⟩,⟨(R u18 (R u1 Z840 1) 18),Z1541,(R (R Z2752 u119 119) u125 125),Z3880⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3998 u109 109),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1108 82),(R u98 Z1936 98),(R (R Z3096 u28 28) u59 59)⟩,⟨⟨(R Z403 u104 104),Z4066,(R Z403 u104 104),(R Z403 u104 104)⟩,Z1248,Z2236,Z3464⟩,⟨⟨(R u15 Z630 15),Z4147,(R u15 Z630 15),(R u15 Z630 15)⟩,(R u92 Z1443 92),(R (R Z2615 u55 55) u59 59),Z3741⟩,⟨Z917,(R u92 Z1644 92),Z2795,Z3905⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4015,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1156,Z2064,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u65 Z443 65),(R Z4085 u112 112),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1283,(R (R Z2300 u47 47) u61 61),Z3540⟩,⟨⟨(R Z694 u16 16),Z4163,(R Z694 u16 16),(R Z694 u16 16)⟩,(R Z1494 u95 95),Z2655,Z3799⟩,⟨Z962,(R u98 Z1731 98),(R (R (R Z2909 u104 104) u119 119) u128 128),Z3923⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4032,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1191,(R u34 Z2125 34),Z3317⟩,⟨⟨(R u15 Z519 15),(R (R Z4114 u107 107) u109 109),(R u15 Z519 15),(R u15 Z519 15)⟩,(R u92 (R u82 Z1329 82) 92),Z2354,Z3596⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),Z1515,Z2696,Z3840⟩,⟨(R u92 (R u82 Z1010 82) 92),(R u103 Z1791 103),(R Z2962 u123 123),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3982,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1064,Z1872,Z3004⟩,⟨⟨(R u103 Z330 103),(R Z4054 u107 107),(R u103 Z330 103),(R u103 Z330 103)⟩,Z1226,(R (R Z2193 u47 47) u59 59),Z3418⟩,⟨⟨(R u92 Z597 92),(R Z4134 u112 112),(R u92 Z597 92),(R u92 Z597 92)⟩,(R u92 Z1428 92),(R u34 (R u18 Z2551 18) 34),Z3670⟩,⟨(R u82 (R u65 Z866 65) 82),Z1547,Z2761,Z3884⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4003,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1120 82),(R u98 Z1950 98),(R u92 Z3113 92)⟩,⟨⟨(R u1 Z408 1),Z4071,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1260,Z2265,Z3491⟩,⟨⟨(R u15 Z634 15),Z4151,(R u15 Z634 15),(R u15 Z634 15)⟩,Z1447,Z2624,Z3758⟩,⟨Z934,Z1659,Z2804,Z3910⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4019,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1177 u95 95) u119 119),Z2076,(R Z3229 u128 128)⟩,⟨⟨(R u65 Z450 65),Z4090,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1288,Z2331,Z3559⟩,⟨⟨Z705,Z4167,Z705,Z705⟩,(R (R Z1499 u95 95) u125 125),Z2665,Z3806⟩,⟨Z967,(R u98 Z1737 98),Z2921,Z3927⟩⟩,⟨⟨⟨Z247,Z4036,Z247,Z247⟩,Z1199,(R u34 Z2134 34),Z3323⟩,⟨⟨(R u15 Z525 15),(R Z4118 u107 107),(R u15 Z525 15),(R u15 Z525 15)⟩,(R (R Z1362 u28 28) u31 31),(R (R Z2377 u109 109) u112 112),Z3615⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z1527,Z2706,Z3854⟩,⟨Z1025,(R u34 Z1801 34),Z2966,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3986,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1072,(R Z1903 u109 109),Z3016⟩,⟨⟨(R u103 Z342 103),Z4058,(R u103 Z342 103),(R u103 Z342 103)⟩,Z1230,Z2224,Z3439⟩,⟨⟨Z613,(R Z4138 u112 112),Z613,Z613⟩,(R u92 Z1433 92),(R u98 (R u82 Z2577 82) 98),Z3706⟩,⟨(R u82 Z903 82),Z1606,Z2781,Z3896⟩⟩,⟨⟨⟨Z139,Z4007,Z139,Z139⟩,Z1132,(R (R (R u103 Z2007 103) u104 104) u119 119),Z3196⟩,⟨⟨(R u1 Z420 1),Z4075,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1267,(R (R Z2274 u107 107) u112 112),Z3498⟩,⟨⟨Z650,Z4155,Z650,Z650⟩,Z1464,(R (R Z2642 u119 119) u123 123),Z3763⟩,⟨Z940,(R u34 (R u1 Z1669 1) 34),(R u40 Z2871 40),Z3914⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4024 u109 109),(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1181 u95 95) u119 119),Z2086,(R u63 Z3267 63)⟩,⟨⟨Z486,Z4095,Z486,Z486⟩,(R u18 Z1305 18),Z2339,Z3575⟩,⟨Z717,Z1503,Z2679,Z3817⟩,⟨(R u18 Z982 18),(R u98 (R Z1745 u66 66) 98),(R (R Z2935 u59 59) u61 61),Z3932⟩⟩,⟨⟨⟨Z276,(R Z4041 u112 112),Z276,Z276⟩,Z1210,(R u98 Z2148 98),Z3333⟩,⟨⟨Z532,(R Z4122 u107 107),Z532,Z532⟩,(R (R Z1367 u31 31) u59 59),Z2447,Z3619⟩,⟨Z820,Z1532,(R (R Z2724 u55 55) u61 61),Z3861⟩,⟨Z1039,(R u40 (R u34 Z1811 34) 40),Z2977,(R Z3950 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3955,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1051,(R u98 Z1828 98),Z2992⟩,⟨⟨Z300,Z4046,Z300,Z300⟩,Z1215,(R u98 Z2160 98),Z3352⟩,⟨⟨(R (R Z563 u79 79) u107 107),(R Z4127 u109 109),(R (R Z563 u79 79) u107 107),(R (R Z563 u79 79) u107 107)⟩,(R (R Z1393 u95 95) u123 123),Z2512,Z3637⟩,⟨(R u18 (R u1 Z833 1) 18),Z1538,(R (R Z2747 u119 119) u125 125),Z3874⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3995 u107 107),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1094 18),(R u40 (R u34 Z1916 34) 40),(R (R Z3093 u28 28) u59 59)⟩,⟨⟨Z382,Z4063,Z382,Z382⟩,Z1239,Z2231,Z3460⟩,⟨⟨(R u15 Z622 15),Z4144,(R u15 Z622 15),(R u15 Z622 15)⟩,(R u92 Z1440 92),Z2598,Z3733⟩,⟨(R u82 Z912 82),(R (R Z1630 u16 16) u31 31),Z2789,Z3902⟩⟩,⟨⟨⟨Z184,Z4012,Z184,Z184⟩,(R (R Z1153 u31 31) u55 55),(R u40 Z2029 40),Z3220⟩,⟨⟨(R u65 Z437 65),(R Z4082 u107 107),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1277,(R (R Z2297 u47 47) u61 61),Z3536⟩,⟨⟨(R (R Z670 u79 79) u109 109),Z4160,(R (R Z670 u79 79) u109 109),(R (R Z670 u79 79) u109 109)⟩,Z1478,Z2647,Z3786⟩,⟨Z953,(R u34 Z1719 34),Z2898,Z3920⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4029,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1188,Z2117,(R u63 Z3272 63)⟩,⟨⟨(R u15 Z513 15),Z4100,(R u15 Z513 15),(R u15 Z513 15)⟩,(R u82 Z1323 82),Z2345,Z3591⟩,⟨Z722,Z1510,Z2691,Z3833⟩,⟨(R u92 (R u82 Z1007 82) 92),(R Z1769 u39 39),(R (R Z2959 u123 123) u125 125),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3959,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1058,(R Z1850 u104 104),Z2998⟩,⟨⟨(R u15 Z314 15),Z4050,(R u15 Z314 15),(R u15 Z314 15)⟩,Z1223,Z2179,Z3385⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4131 u109 109),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,(R u92 Z1425 92),Z2538,Z3644⟩,⟨(R u82 (R u65 Z859 65) 82),Z1542,Z2753,Z3881⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3999 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1109 82),(R u98 Z1937 98),(R Z3097 u28 28)⟩,⟨⟨(R Z404 u104 104),(R Z4068 u107 107),(R Z404 u104 104),(R Z404 u104 104)⟩,Z1251,Z2240,Z3465⟩,⟨⟨(R u15 Z631 15),Z4148,(R u15 Z631 15),(R u15 Z631 15)⟩,(R u92 Z1444 92),(R (R Z2616 u55 55) u59 59),Z3745⟩,⟨Z922,Z1646,Z2799,(R Z3907 u107 107)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4016,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1158,Z2065,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u65 Z446 65),(R Z4086 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1285,(R (R Z2302 u47 47) u61 61),Z3543⟩,⟨⟨(R Z695 u16 16),Z4164,(R Z695 u16 16),(R Z695 u16 16)⟩,(R (R Z1495 u95 95) u125 125),Z2656,Z3800⟩,⟨Z963,(R u98 Z1732 98),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3924⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4033,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1192,(R u34 Z2126 34),Z3318⟩,⟨⟨Z521,(R (R Z4115 u107 107) u112 112),Z521,Z521⟩,(R u82 Z1332 82),Z2374,Z3602⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),Z1516,Z2697,Z3841⟩,⟨(R u92 (R u82 Z1011 82) 92),(R Z1796 u107 107),(R Z2963 u125 125),Z3942⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3983,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1065,(R Z1875 u39 39),Z3010⟩,⟨⟨Z332,(R Z4055 u109 109),Z332,Z332⟩,Z1227,(R (R Z2195 u47 47) u59 59),Z3432⟩,⟨⟨(R u92 Z603 92),(R Z4135 u112 112),(R u92 Z603 92),(R u92 Z603 92)⟩,(R u92 Z1429 92),(R u34 (R u18 Z2557 18) 34),Z3690⟩,⟨(R u18 (R Z900 u2 2) 18),Z1548,Z2767,Z3885⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4004,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1121 82),(R u111 (R u103 Z1995 103) 111),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u1 Z411 1),Z4072,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1262,Z2269,Z3493⟩,⟨⟨Z637,Z4152,Z637,Z637⟩,Z1452,Z2630,Z3759⟩,⟨Z935,(R u34 (R u1 Z1663 1) 34),Z2805,Z3911⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4020,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1178 u119 119),Z2077,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u65 Z452 65),Z4092,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1293 18),Z2332,Z3560⟩,⟨Z706,Z1500,Z2670,Z3808⟩,⟨Z970,(R u98 Z1739 98),Z2922,(R Z3929 u107 107)⟩⟩,⟨⟨⟨Z249,Z4037,Z249,Z249⟩,Z1200,(R u34 Z2135 34),Z3325⟩,⟨⟨(R u15 Z529 15),(R Z4119 u107 107),(R u15 Z529 15),(R u15 Z529 15)⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),(R (R Z2378 u109 109) u112 112),Z3616⟩,⟨Z814,Z1528,Z2710,Z3858⟩,⟨Z1027,(R u34 Z1802 34),Z2968,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3987,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1074,Z1905,Z3017⟩,⟨⟨(R u103 Z345 103),Z4059,(R u103 Z345 103),(R u103 Z345 103)⟩,Z1231,Z2226,Z3445⟩,⟨⟨Z618,(R Z4139 u112 112),Z618,Z618⟩,(R u92 Z1436 92),(R u98 (R u82 Z2583 82) 98),Z3716⟩,⟨(R u82 Z906 82),Z1621,Z2782,Z3898⟩⟩,⟨⟨⟨Z158,Z4008,Z158,Z158⟩,Z1135,(R u40 Z2025 40),(R Z3198 u61 61)⟩,⟨⟨(R u1 Z421 1),Z4076,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1268,Z2281,Z3505⟩,⟨⟨Z652,Z4156,Z652,Z652⟩,(R (R Z1469 u31 31) u61 61),(R Z2643 u119 119),Z3764⟩,⟨Z948,(R u98 (R u65 Z1689 65) 98),Z2872,Z3915⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4025 u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1182,Z2089,(R u63 Z3268 63)⟩,⟨⟨Z497,Z4096,Z497,Z497⟩,(R u18 Z1306 18),Z2341,Z3577⟩,⟨Z718,Z1504,Z2680,Z3823⟩,⟨(R u18 Z983 18),Z1746,(R (R Z2938 u59 59) u61 61),Z3933⟩⟩,⟨⟨⟨Z287,Z4042,Z287,Z287⟩,Z1211,(R u98 Z2151 98),Z3335⟩,⟨⟨Z541,(R Z4123 u107 107),Z541,Z541⟩,(R u92 Z1369 92),(R (R Z2458 u16 16) u47 47),Z3620⟩,⟨(R (R Z825 u79 79) u112 112),Z1533,(R (R Z2726 u55 55) u61 61),Z3864⟩,⟨Z1043,(R u40 (R u34 Z1812 34) 40),Z2978,(R Z3951 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3956,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1052,(R u98 Z1839 98),Z2994⟩,⟨⟨(R u15 Z302 15),Z4047,(R u15 Z302 15),(R u15 Z302 15)⟩,Z1216,(R u98 Z2163 98),Z3355⟩,⟨⟨(R (R Z564 u79 79) u107 107),(R Z4128 u109 109),(R (R Z564 u79 79) u107 107),(R (R Z564 u79 79) u107 107)⟩,(R u92 Z1421 92),Z2513,Z3639⟩,⟨(R u18 (R u1 Z836 1) 18),Z1539,(R (R Z2748 u119 119) u125 125),Z3875⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3996 u107 107),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1103 82),(R u40 (R u34 Z1917 34) 40),(R (R Z3094 u28 28) u59 59)⟩,⟨⟨(R Z401 u104 104),Z4064,(R Z401 u104 104),(R Z401 u104 104)⟩,Z1242,Z2233,Z3462⟩,⟨⟨Z624,Z4145,Z624,Z624⟩,(R u92 Z1441 92),Z2604,Z3735⟩,⟨(R u82 Z914 82),(R (R (R Z1631 u16 16) u28 28) u31 31),Z2793,Z3903⟩⟩,⟨⟨⟨Z185,Z4013,Z185,Z185⟩,(R (R Z1154 u31 31) u55 55),(R u40 Z2031 40),Z3221⟩,⟨⟨(R u65 Z440 65),(R Z4083 u109 109),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1280,(R Z2298 u47 47),Z3538⟩,⟨⟨Z671,Z4161,Z671,Z671⟩,Z1479,Z2652,Z3787⟩,⟨Z960,(R u34 (R Z1729 u2 2) 34),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3921⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4030,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1189,(R u34 Z2119 34),(R u63 Z3273 63)⟩,⟨⟨(R u15 Z517 15),Z4101,(R u15 Z517 15),(R u15 Z517 15)⟩,(R u92 (R u82 Z1325 82) 92),Z2349,Z3594⟩,⟨Z723,Z1512,Z2692,Z3835⟩,⟨(R u82 Z1008 82),(R u103 Z1778 103),(R (R Z2960 u123 123) u125 125),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3960,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1059,Z1852,Z3001⟩,⟨⟨(R u15 Z317 15),Z4051,(R u15 Z317 15),(R u15 Z317 15)⟩,Z1224,Z2185,Z3412⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4132 u109 109),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,(R u92 Z1426 92),Z2539,Z3651⟩,⟨(R u82 (R u65 Z862 65) 82),Z1545,Z2755,Z3882⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4000 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1113 82),(R u98 Z1948 98),Z3111⟩,⟨⟨(R Z405 u104 104),(R Z4069 u109 109),(R Z405 u104 104),(R Z405 u104 104)⟩,Z1256,Z2241,Z3467⟩,⟨⟨(R u15 Z632 15),Z4149,(R u15 Z632 15),(R u15 Z632 15)⟩,(R u92 Z1445 92),(R (R Z2619 u55 55) u59 59),Z3749⟩,⟨Z924,(R u92 Z1649 92),Z2800,(R Z3908 u109 109)⟩⟩,⟨⟨⟨Z194,Z4017,Z194,Z194⟩,Z1167,Z2067,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u65 Z447 65),Z4088,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1286,Z2329,Z3547⟩,⟨⟨Z700,Z4165,Z700,Z700⟩,(R (R Z1496 u95 95) u125 125),Z2657,Z3801⟩,⟨Z964,(R u98 Z1735 98),(R (R Z2911 u104 104) u128 128),Z3925⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4034,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1196,(R u34 Z2128 34),Z3319⟩,⟨⟨Z522,(R Z4116 u107 107),Z522,Z522⟩,Z1341,Z2375,Z3613⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),Z1520,Z2699,Z3848⟩,⟨(R u82 Z1012 82),Z1799,(R (R Z2964 u123 123) u125 125),Z3943⟩⟩⟩,⟨⟨⟨⟨Z88,Z3984,Z88,Z88⟩,Z1069,(R u103 Z1881 103),Z3013⟩,⟨⟨(R u103 Z333 103),(R Z4056 u112 112),(R u103 Z333 103),(R u103 Z333 103)⟩,Z1228,(R (R Z2196 u47 47) u59 59),Z3434⟩,⟨⟨(R u92 Z608 92),(R Z4136 u112 112),(R u92 Z608 92),(R u92 Z608 92)⟩,(R u92 Z1430 92),(R u34 (R u18 Z2560 18) 34),Z3691⟩,⟨(R u82 Z901 82),Z1551,Z2776,Z3886⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4005,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1129,(R u111 (R u103 Z1999 103) 111),Z3177⟩,⟨⟨(R u1 Z415 1),Z4073,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1264,(R (R Z2271 u107 107) u112 112),Z3495⟩,⟨⟨Z638,Z4153,Z638,Z638⟩,Z1453,Z2636,Z3760⟩,⟨Z937,(R u34 (R u1 Z1666 1) 34),Z2859,Z3912⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4021,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1179 u95 95) u119 119),Z2080,(R u63 Z3265 63)⟩,⟨⟨Z455,Z4093,Z455,Z455⟩,(R u18 Z1296 18),Z2333,Z3572⟩,⟨Z707,Z1501,Z2673,Z3809⟩,⟨(R u18 Z971 18),(R u98 Z1740 98),(R (R Z2933 u59 59) u61 61),(R Z3930 u109 109)⟩⟩,⟨⟨⟨Z261,(R Z4039 u107 107),Z261,Z261⟩,Z1202,(R u34 Z2137 34),Z3327⟩,⟨⟨(R u15 Z530 15),(R Z4120 u107 107),(R u15 Z530 15),(R u15 Z530 15)⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),(R (R Z2379 u109 109) u112 112),Z3617⟩,⟨Z815,Z1529,(R (R Z2721 u55 55) u61 61),Z3859⟩,⟨Z1037,(R u34 Z1803 34),Z2969,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3988,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1076,(R u40 (R u34 Z1906 34) 40),Z3071⟩,⟨⟨Z353,Z4060,Z353,Z353⟩,Z1234,Z2228,Z3449⟩,⟨⟨(R u15 Z619 15),(R Z4140 u112 112),(R u15 Z619 15),(R u15 Z619 15)⟩,(R u92 Z1437 92),(R u98 (R u82 Z2586 82) 98),Z3719⟩,⟨(R u82 Z907 82),(R (R (R Z1627 u16 16) u28 28) u31 31),Z2783,Z3899⟩⟩,⟨⟨⟨Z159,Z4009,Z159,Z159⟩,Z1141,(R u40 Z2026 40),(R Z3199 u61 61)⟩,⟨⟨(R u1 Z423 1),Z4077,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1271,Z2283,Z3506⟩,⟨⟨(R (R Z666 u79 79) u109 109),Z4157,(R (R Z666 u79 79) u109 109),(R (R Z666 u79 79) u109 109)⟩,(R (R Z1470 u31 31) u61 61),(R Z2644 u123 123),Z3765⟩,⟨Z949,(R u98 (R u65 Z1692 65) 98),(R u40 Z2875 40),Z3916⟩⟩,⟨⟨⟨Z218,Z4026,Z218,Z218⟩,Z1184,Z2100,(R u63 Z3269 63)⟩,⟨⟨Z498,Z4097,Z498,Z498⟩,(R u18 Z1308 18),Z2342,Z3578⟩,⟨Z719,Z1506,Z2681,Z3826⟩,⟨(R u82 Z997 82),Z1754,Z2946,Z3934⟩⟩,⟨⟨⟨Z288,Z4043,Z288,Z288⟩,Z1212,(R u98 Z2152 98),Z3337⟩,⟨⟨Z546,(R (R Z4124 u109 109) u112 112),Z546,Z546⟩,(R u92 Z1370 92),Z2488,Z3632⟩,⟨(R (R Z826 u79 79) u112 112),Z1534,Z2732,Z3866⟩,⟨Z1044,(R u34 Z1813 34),Z2989,(R Z3952 u112 112)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
