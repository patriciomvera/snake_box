import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2577496 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 136349106503696) (lf 548871) (lf 548871)) (lf 7315365933) (lf 5302198289) (lf 64329148555347)) (node (node (lf 96216999387275) (lf 16107044899) (lf 96216999387275) (lf 96216999387275)) (lf 4094107701) (lf 972895731106496662) (lf 14020102025498824900668)) (node (node (lf 7969822186296669536392) (lf 15436636262) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12550758555) (lf 53332555702301) (lf 3309875)) (node (node (lf 1482925) (lf 131957099724906) (lf 1482925) (lf 1482925)) (lf 118210990497927) (lf 1908841) (lf 3309929))) (node (node (node (lf 9597689991) (lf 126454038577176) (lf 9597689991) (lf 9597689991)) (lf 11142112670088899674150) (lf 50033618214931) (lf 68727329415221)) (node (node (lf 1187857) (lf 15369355310) (lf 1187857) (lf 1187857)) (lf 34638441930803) (lf 53332287234073) (lf 8658034801)) (node (node (lf 1286173) (lf 128656685744206) (lf 1286173) (lf 1286173)) (lf 1135011022027194524) (lf 9298167940976811278492) (lf 3195205)) (node (lf 100617059360903) (lf 13490512009) (lf 136905372803241) (lf 3482023))) (node (node (node (lf 1812062219) (lf 123155772080156) (lf 1812062219) (lf 1812062219)) (lf 62125695688745) (lf 7852433491) (lf 66528306077753)) (node (node (lf 5570453523) (lf 126456051843126) (lf 5570453523) (lf 5570453523)) (lf 100617260679318) (lf 136904298930377) (lf 3482023)) (node (node (lf 1261718) (lf 14630559834) (lf 1261718) (lf 1261718)) (lf 614467) (lf 1843420) (lf 3408215)) (node (lf 12416524455) (lf 120410416439435) (lf 1941613) (lf 3187075))) (node (node (node (lf 95117487743115) (lf 1597475) (lf 95117487743115) (lf 95117487743115)) (lf 1080961228892078224) (lf 9003002018649834406036) (lf 2072811)) (node (node (lf 12282159239) (lf 16107651184) (lf 12282159239) (lf 12282159239)) (lf 136901614297269) (lf 14832853195) (lf 3260709)) (node (node (lf 319523) (lf 15435874405) (lf 319523) (lf 319523)) (lf 1876173) (lf 1876195) (lf 3408225)) (node (lf 129204361732267) (lf 15906480269) (lf 132507057627309) (lf 85771570872336)))) (node (node (node (node (lf 1138823) (lf 10939990040) (lf 1138823) (lf 1138823)) (lf 11611234445) (lf 7584096333) (lf 1666395641519685682)) (node (node (lf 113809185431687) (lf 16644333688) (lf 113809185431687) (lf 113809185431687)) (lf 7852171285) (lf 1777753) (lf 16980549853)) (node (node (lf 50029725442059) (lf 16107724912) (lf 50029725442059) (lf 50029725442059)) (lf 8389107765) (lf 123709890977997) (lf 3506487)) (node (node (lf 1368103) (lf 133057014022256) (lf 1368103) (lf 1368103)) (lf 127008023044231) (lf 66527500754985) (lf 3441003))) (node (node (node (lf 10134610055) (lf 136349643374616) (lf 10134610055) (lf 10134610055)) (lf 97318524510375) (lf 102158438002440724053245970) (lf 112434676543674628493180980)) (node (node (lf 792713258540826760) (lf 133052584837166) (lf 792713258540826760) (lf 792713258540826760)) (lf 11437260579666835947558) (lf 123709622509781) (lf 1056881)) (node (node (lf 85837127663781805736280076) (lf 138552290541646) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 4228358201) (lf 6510338127) (lf 3162439)) (node (lf 6715398561535624495238) (lf 1663051) (lf 1925227) (lf 3473779))) (node (node (node (lf 5033385995) (lf 128653330300956) (lf 5033385995) (lf 5033385995)) (lf 3288702993) (lf 7852499029) (lf 13872528070710125199416)) (node (node (lf 116560313385109) (lf 136351656640566) (lf 116560313385109) (lf 116560313385109)) (lf 3825655849) (lf 9150593986187843240136) (lf 3211535)) (node (node (lf 18143888220177) (lf 131956025983066) (lf 18143888220177) (lf 18143888220177)) (lf 1663171) (lf 63229100089443) (lf 3539287)) (node (lf 11879653513) (lf 1679437) (lf 68726792478797) (lf 3416479))) (node (node (node (lf 95118293082253) (lf 14362001443) (lf 95118293082253) (lf 95118293082253)) (lf 63225610002451) (lf 52232775721031) (lf 1990875)) (node (node (lf 963870386017198214) (lf 13825065027) (lf 963870386017198214) (lf 963870386017198214)) (lf 136901614280857) (lf 1810525) (lf 3211559)) (node (node (lf 1368227) (lf 16108003440) (lf 1368227) (lf 1368227)) (lf 47834058006599) (lf 1892455) (lf 3539297)) (node (lf 129205167055019) (lf 12322848423038629232654) (lf 7584194665) (lf 12483428368)))) (node (node (node (node (lf 1597579) (lf 10201096216) (lf 1597579) (lf 1597579)) (lf 15906250925) (lf 6510157841) (lf 16309313715)) (node (node (lf 11745222795) (lf 12483674158) (lf 11745222795) (lf 11745222795)) (lf 16443154611) (lf 66526963769431) (lf 1056863)) (node (node (lf 14698127515) (lf 16644595832) (lf 14698127515) (lf 14698127515)) (lf 68723570810909) (lf 123709890928797) (lf 3350935)) (node (node (lf 56628540203047) (lf 138554706460786) (lf 56628540203047) (lf 56628540203047)) (lf 1646665) (lf 108807751456828358694338600) (lf 3178861))) (node (node (node (lf 13355901063) (lf 95667980976156) (lf 13355901063) (lf 13355901063)) (lf 792729753094504590) (lf 133605361377491) (lf 136905641320629)) (node (node (lf 96766755192968) (lf 12214362166) (lf 96766755192968) (lf 96766755192968)) (lf 101717107957927) (lf 136904298930391) (lf 3195139)) (node (node (lf 990878240020267148) (lf 15369683030) (lf 990878240020267148) (lf 990878240020267148)) (lf 3825606689) (lf 1843297) (lf 3440975)) (node (lf 1384489) (lf 50033081278475) (lf 1630362445917470794) (lf 3309941))) (node (node (node (lf 10403045515) (lf 138548935098396) (lf 10403045515) (lf 10403045515)) (lf 7583703057) (lf 16443416787) (lf 136905641238713)) (node (node (lf 47830433718279) (lf 13825949774) (lf 47830433718279) (lf 47830433718279)) (lf 66524279136281) (lf 9150593986187843141784) (lf 3244315)) (node (node (lf 53328528777233) (lf 15033213024) (lf 53328528777233) (lf 53328528777233)) (lf 11953940565911115726914) (lf 133606435250403) (lf 3391835)) (node (lf 15637749897) (lf 893005) (lf 110016382146554406048989228) (lf 3359103))) (node (node (node (lf 1171471) (lf 15033172003) (lf 1171471) (lf 1171471)) (lf 133602945179827) (lf 103366625961301253300994070) (lf 1794235)) (node (node (lf 48932092846103) (lf 14630469699) (lf 48932092846103) (lf 48932092846103)) (lf 1116994424628740248) (lf 53332555816989) (lf 3244331)) (node (node (lf 368681) (lf 16644874360) (lf 368681) (lf 368681)) (lf 47834057990151) (lf 1612345298024710182) (lf 3359079)) (node (lf 8633913990596238000266) (lf 13893189774) (lf 13577380161132188991536) (lf 117657408552976)))) (node (node (node (node (lf 2617368583) (lf 119856968712216) (lf 2617368583) (lf 2617368583)) (lf 26941189349415) (lf 63227757764691) (lf 68727597867123)) (node (node (lf 13892706439) (lf 117659421818926) (lf 13892706439) (lf 13892706439)) (lf 12685058197) (lf 66526426882073) (lf 8658067577)) (node (node (lf 12550627467) (lf 119860592590926) (lf 12550627467) (lf 12550627467)) (lf 103916399599773) (lf 139103053717661) (lf 3473729)) (node (lf 100617059377319) (lf 860233) (lf 132506789404841) (lf 3285391))) (node (node (node (lf 92919001391241) (lf 13087506460) (lf 92919001391241) (lf 92919001391241)) (lf 96218677297294) (lf 1089990970954113218) (lf 9150688575524852891828)) (node (node (lf 3422740499) (lf 119858981978166) (lf 3422740499) (lf 3422740499)) (lf 828762948696850582) (lf 136903762043033) (lf 3293443)) (node (node (lf 990895282651824268) (lf 133055269191766) (lf 990895282651824268) (lf 990895282651824268)) (lf 11806492702015035408416) (lf 6510288929) (lf 3162451)) (node (lf 3825606697) (lf 129206509478091) (lf 15906726115) (lf 3408249))) (node (node (node (lf 13624369291) (lf 12215148598) (lf 13624369291) (lf 13624369291)) (lf 132503030849681) (lf 14564368533) (lf 136905574121656)) (node (node (lf 10268893319) (lf 1523813) (lf 10268893319) (lf 10268893319)) (lf 8120639529) (lf 12765570287955625000986) (lf 3326241)) (node (node (lf 6509830169) (lf 131956428636256) (lf 6509830169) (lf 6509830169)) (lf 1679561) (lf 827491) (lf 3539291)) (node (lf 10994466657705893576714) (lf 15906480331) (lf 132507057873101) (lf 3473791))) (node (node (node (lf 43433863536651) (lf 15435874339) (lf 43433863536651) (lf 43433863536651)) (lf 1482805) (lf 119311441748119) (lf 68727329366077)) (node (node (lf 119309428007063) (lf 827459) (lf 119309428007063) (lf 119309428007063)) (lf 12685107355) (lf 68725718605853) (lf 3522863)) (node (node (lf 1482915) (lf 131956831289446) (lf 1482915) (lf 1482915)) (lf 98531217785703672605851654) (lf 1044962122311188646) (lf 3506535)) (node (lf 7315234859) (lf 7583948877) (lf 16175169712) (lf 126453501706256))))) (node (node (node (node (node (lf 548875) (lf 138548129792016) (lf 548875) (lf 548875)) (lf 7315234829) (lf 7584096335) (lf 64329148424243)) (node (node (lf 113809185431691) (lf 16107462768) (lf 113809185431691) (lf 113809185431691)) (lf 3825639445) (lf 118761685926038) (lf 14020102025498824769596)) (node (node (lf 972878684850667656) (lf 15704342595) (lf 972878684850667656) (lf 972878684850667656)) (lf 846779546229620890) (lf 68725987057693) (lf 3326259)) (node (node (lf 1876141) (lf 133056611369066) (lf 1876141) (lf 1876141)) (lf 127008023109831) (lf 66528037642343) (lf 3342697))) (node (node (node (lf 10134560903) (lf 128653061865496) (lf 10134560903) (lf 10134560903)) (lf 11142112670088899674126) (lf 63227757748243) (lf 68727597867093)) (node (node (lf 2214731791) (lf 126455514972206) (lf 2214731791) (lf 2214731791)) (lf 31339772796967) (lf 66526963769369) (lf 8658034785)) (node (node (lf 33537319477275) (lf 131955220676686) (lf 33537319477275) (lf 33537319477275)) (lf 516151) (lf 9298154428528259072156) (lf 3227973)) (node (lf 127005875364007) (lf 15638143177) (lf 8855486620552901755048) (lf 3359091))) (node (node (node (lf 2885804043) (lf 10469810204) (lf 2885804043) (lf 2885804043)) (lf 3288719377) (lf 6241853525) (lf 66528305946681)) (node (node (lf 15944596496403) (lf 128655075131446) (lf 15944596496403) (lf 15944596496403)) (lf 1515577) (lf 123709622395033) (lf 3514795)) (node (node (lf 1261710) (lf 15369715802) (lf 1261710) (lf 1261710)) (lf 680003) (lf 1843416) (lf 3424599)) (node (lf 11342766217) (lf 129206509461643) (lf 68727060930667) (lf 3219847))) (node (node (node (lf 112709673787531) (lf 1335363) (lf 112709673787531) (lf 112709673787531)) (lf 1466419) (lf 1761367) (lf 2072795)) (node (node (lf 14429642887) (lf 16241868914) (lf 14429642887) (lf 14429642887)) (lf 101717107875993) (lf 14832853147) (lf 3309861)) (node (node (lf 352291) (lf 15436914790) (lf 352291) (lf 352291)) (lf 1876181) (lf 1908965) (lf 3440993)) (node (lf 102815948431499) (lf 1695823) (lf 9298240007368016167084) (lf 10939924496)))) (node (node (node (node (lf 1335431) (lf 95667712540696) (lf 1335431) (lf 1335431)) (lf 15906218155) (lf 6510190609) (lf 1666395090623021106)) (node (node (lf 11745239183) (lf 16912449571) (lf 11745239183) (lf 11745239183)) (lf 12416622771) (lf 53332287348821) (lf 16980484317)) (node (node (lf 1270030489893355530) (lf 16241279043) (lf 1270030489893355530) (lf 1270030489893355530)) (lf 4094009373) (lf 139103322218715) (lf 3522871)) (node (node (lf 30239724216359) (lf 136355548954736) (lf 30239724216359) (lf 30239724216359)) (lf 7896134315035445444742) (lf 66528037642313) (lf 3457387))) (node (node (node (lf 11208351879) (lf 138548666662936) (lf 11208351879) (lf 11208351879)) (lf 97318524510351) (lf 102158438020455122562727954) (lf 112434676557187076642734132)) (node (node (lf 79724123619464) (lf 136351119769646) (lf 79724123619464) (lf 79724123619464)) (lf 11437260579666835947542) (lf 136903762043093) (lf 1056865)) (node (node (lf 86322065875085) (lf 119861129461846) (lf 86322065875085) (lf 86322065875085)) (lf 4094107697) (lf 6376087639) (lf 3211591)) (node (lf 8486285992611741450374) (lf 50033081294923) (lf 59930565173323) (lf 3506547))) (node (node (node (lf 5033517067) (lf 131951865233436) (lf 5033517067) (lf 5033517067)) (lf 7583703085) (lf 7852433429) (lf 13872528070710125068344)) (node (node (lf 116560313417877) (lf 138550679928886) (lf 116560313417877) (lf 116560313417877)) (lf 3825655833) (lf 8265118743802991411352) (lf 3277077)) (node (node (lf 2214830105) (lf 133055537627226) (lf 2214830105) (lf 2214830105)) (lf 1728707) (lf 106993846205060452603936802) (lf 3178841)) (node (lf 15637815465) (lf 630859) (lf 68726792478765) (lf 3441021))) (node (node (node (lf 112710479126669) (lf 14362632278) (lf 112710479126669) (lf 112710479126669)) (lf 11289650596080848748562) (lf 48934106488855) (lf 1990843)) (node (node (lf 1253401) (lf 13826023502) (lf 1253401) (lf 1253401)) (lf 136901614182553) (lf 53332555817045) (lf 3260711)) (node (node (lf 1400995) (lf 16241279077) (lf 1400995) (lf 1400995)) (lf 56630151028807) (lf 1612345848116297798) (lf 3162467)) (node (lf 129204361715851) (lf 113813078204559) (lf 62129722695729) (lf 9664225296)))) (node (node (node (node (lf 106663500660870) (lf 13087473688) (lf 106663500660870) (lf 106663500660870)) (lf 12684992653) (lf 7584096273) (lf 16309182643)) (node (node (lf 13892706443) (lf 11677491246) (lf 13892706443) (lf 13892706443)) (lf 12685090997) (lf 53332287348761) (lf 1056831)) (node (node (lf 102814874558603) (lf 16912449603) (lf 102814874558603) (lf 102814874558603)) (lf 68723570745373) (lf 139103322218701) (lf 3375425)) (node (node (lf 56628540137479) (lf 138555109113976) (lf 56628540137479) (lf 56628540137479)) (lf 598087) (lf 108807751488355205353373736) (lf 3244397))) (node (node (node (lf 13356032135) (lf 100066027552796) (lf 13356032135) (lf 13356032135)) (lf 96768768688294) (lf 981902380739748034) (lf 139104933028053)) (node (node (lf 96766755176584) (lf 13087719478) (lf 96766755176584) (lf 96766755176584)) (lf 101717107957911) (lf 123709622509721) (lf 3227907)) (node (node (lf 990895282651873428) (lf 126458199326806) (lf 990895282651873428) (lf 990895282651873428)) (lf 11806492702015303909424) (lf 6510321753) (lf 3457359)) (node (lf 3288670247) (lf 58829174300683) (lf 1630362445917470762) (lf 3342709))) (node (node (node (lf 11476787339) (lf 11677319203) (lf 11476787339) (lf 11476787339)) (lf 97318524526737) (lf 14295916693) (lf 136905641107641)) (node (node (lf 47832447000599) (lf 14362820694) (lf 47832447000599) (lf 47832447000599)) (lf 3825639449) (lf 9150593986187708924056) (lf 3326235)) (node (node (lf 6509830173) (lf 15369764960) (lf 6509830173) (lf 6509830173)) (lf 1646787) (lf 8634112179769926238370) (lf 3440987)) (node (lf 1400875) (lf 630797) (lf 110016824868412175078228012) (lf 3383707))) (node (node (node (lf 43431850270731) (lf 15033720928) (lf 43431850270731) (lf 43431850270731)) (lf 133603213631667) (lf 12617996333166656897046) (lf 1135040162709586106)) (node (node (lf 84628054252200188107210760) (lf 14631329882) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1116994424628641944) (lf 68725718605909) (lf 3309867)) (node (node (lf 10773348927599370633250) (lf 16912449637) (lf 10773348927599370633250) (lf 10773348927599370633250)) (lf 56630151012359) (lf 128108608413863) (lf 3408231)) (node (lf 8633913991695749628042) (lf 13893157006) (lf 132507057856689) (lf 119856431841296)))) (node (node (node (node (lf 4764852231) (lf 123155503644696) (lf 4764852231) (lf 4764852231)) (lf 26941189349391) (lf 63228026200147) (lf 66528306159701)) (node (node (lf 113811198697607) (lf 119858445107246) (lf 113811198697607) (lf 113811198697607)) (lf 16443220149) (lf 66526963769429) (lf 8658067569)) (node (node (lf 14698111115) (lf 123159127523406) (lf 14698111115) (lf 14698111115)) (lf 139100905971869) (lf 139103053652125) (lf 3522881)) (node (lf 127005338443943) (lf 7047028745) (lf 136904835915977) (lf 3375473))) (node (node (node (lf 900812294115631238) (lf 113260167282716) (lf 900812294115631238) (lf 900812294115631238)) (lf 1450033) (lf 1744981) (lf 9298262528114529304756)) (node (node (lf 5570224147) (lf 123157516910646) (lf 5570224147) (lf 5570224147)) (lf 101167352135846) (lf 136904298930389) (lf 3326211)) (node (node (lf 10403111055) (lf 136353804124246) (lf 10403111055) (lf 10403111055)) (lf 11806492700915523780640) (lf 106390194929471084095537184) (lf 3293523)) (node (lf 7046832169) (lf 113813212455051) (lf 15906726059) (lf 3424633))) (node (node (node (lf 13624500363) (lf 1523747) (lf 13624500363) (lf 13624500363)) (lf 132503030833297) (lf 16443482325) (lf 136905573990584)) (node (node (lf 12282175639) (lf 1876154) (lf 12282175639) (lf 12282175639)) (lf 8120639513) (lf 12765570287955624935450) (lf 3178789)) (node (node (lf 6509830161) (lf 133055940280416) (lf 6509830161) (lf 6509830161)) (lf 1745097) (lf 860261) (lf 3244381)) (node (lf 10994736873683535806474) (lf 13758980237) (lf 132507057873069) (lf 3506559))) (node (node (node (lf 43433863536647) (lf 15436374118) (lf 43433863536647) (lf 43433863536647)) (lf 3825639475) (lf 119311441649815) (lf 68727329235005)) (node (node (lf 828746454143238280) (lf 1597541) (lf 828746454143238280) (lf 828746454143238280)) (lf 102816351084699) (lf 68725987057749) (lf 3162419)) (node (node (lf 1417385) (lf 133056342933606) (lf 1417385) (lf 1417385)) (lf 118211393167559) (lf 1044962122311188646) (lf 3178857)) (node (lf 4094042157) (lf 5302231057) (lf 16175136944) (lf 128652524994576))))) (node (node (node (node (node (lf 548883) (lf 85772107743256) (lf 548883) (lf 548883)) (lf 11879686315) (lf 6510206993) (lf 1666395641519816786)) (node (node (lf 9731956871) (lf 16241279011) (lf 9731956871) (lf 9731956871)) (lf 7852204085) (lf 118761685827734) (lf 14020102025498287898684)) (node (node (lf 1269787) (lf 15705071722) (lf 1269787) (lf 1269787)) (lf 1548349) (lf 105181121517887267174711324) (lf 3359031)) (node (node (lf 1876149) (lf 136355146301546) (lf 1876149) (lf 1876149)) (lf 118211393151111) (lf 62129454243881) (lf 3359083))) (node (node (node (lf 11208302727) (lf 131951596797976) (lf 11208302727) (lf 11208302727)) (lf 11142112670088899641358) (lf 63228026183699) (lf 68727597867061)) (node (node (lf 3288473615) (lf 128654538260526) (lf 3288473615) (lf 3288473615)) (lf 31339772796951) (lf 103972048106303450790821912) (lf 1056889)) (node (node (lf 51129505521691) (lf 133054732320846) (lf 51129505521691) (lf 51129505521691)) (lf 516143) (lf 6510338139) (lf 3293509)) (node (lf 127005338427527) (lf 14564270217) (lf 9150634525732254580904) (lf 3391859))) (node (node (node (lf 5033287691) (lf 15369207836) (lf 5033287691) (lf 5033287691)) (lf 7583703087) (lf 7852466261) (lf 66527500640313)) (node (node (lf 10182981059645553156114) (lf 131953610063926) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 3825655861) (lf 136904298930329) (lf 3547567)) (node (node (lf 1228942) (lf 126458467762266) (lf 1228942) (lf 1228942)) (lf 811075) (lf 15101296856) (lf 3473751)) (node (lf 15637749927) (lf 8634004080183119200394) (lf 62129722712141) (lf 3375485))) (node (node (node (lf 95118293049483) (lf 1597603) (lf 95118293049483) (lf 95118293049483)) (lf 63225610018867) (lf 52232775721043) (lf 2072763)) (node (node (lf 14429905047) (lf 16644522104) (lf 14429905047) (lf 14429905047)) (lf 136901614297257) (lf 14698569883) (lf 3326245)) (node (node (lf 417827) (lf 15705350250) (lf 417827) (lf 417827)) (lf 1026937276964864194) (lf 1941733) (lf 3490145)) (node (lf 129205167038635) (lf 5302214727) (lf 9298226494919463764140) (lf 95667175669776)))) (node (node (node (node (lf 1597575) (lf 100065759117336) (lf 1597575) (lf 1597575)) (lf 12685025453) (lf 7583932433) (lf 16443662563)) (node (node (lf 13892722831) (lf 16912769148) (lf 13892722831) (lf 13892722831)) (lf 12685058227) (lf 66526426882133) (lf 139104664527069)) (node (node (lf 10537361547) (lf 16241942642) (lf 10537361547) (lf 10537361547)) (lf 8389107757) (lf 123709890977949) (lf 3326265)) (node (node (lf 30239321546759) (lf 138554572243056) (lf 30239321546759) (lf 30239321546759)) (lf 8486430125394151096454) (lf 66528037642281) (lf 3506539))) (node (node (node (lf 13355835527) (lf 10469269532) (lf 13355835527) (lf 13355835527)) (lf 97318524477583) (lf 120410953392339) (lf 139104933028083)) (node (node (lf 792713258540826760) (lf 138550143057966) (lf 792713258540826760) (lf 792713258540826760)) (lf 11437260579666835849238) (lf 119311441764505) (lf 3162371)) (node (node (lf 121506572230805) (lf 123159664394326) (lf 121506572230805) (lf 121506572230805)) (lf 4094107681) (lf 6376087631) (lf 3162443)) (node (lf 8486322021408760414342) (lf 58829979623499) (lf 59930565173291) (lf 3539315))) (node (node (node (lf 9597722763) (lf 133051376877596) (lf 9597722763) (lf 9597722763)) (lf 3288670225) (lf 14564368595) (lf 13872528070709319761976)) (node (node (lf 1237015) (lf 1523779) (lf 1237015) (lf 1237015)) (lf 8120639543) (lf 9150593986187843240088) (lf 3375385)) (node (node (lf 53328528777241) (lf 136354072559706) (lf 53328528777241) (lf 53328528777241)) (lf 1859779) (lf 106994141352965631956762658) (lf 3211609)) (node (lf 12416524425) (lf 7315497035) (lf 68727060930637) (lf 3473789))) (node (node (node (lf 918828891648401546) (lf 14630469667) (lf 918828891648401546) (lf 918828891648401546)) (lf 11289920812058490978322) (lf 47834326425623) (lf 1925339)) (node (node (lf 48929945346069) (lf 14362001475) (lf 48929945346069) (lf 48929945346069)) (lf 833265998702641304) (lf 53332555817037) (lf 3326247)) (node (node (lf 1466531) (lf 16242221170) (lf 1466531) (lf 1466531)) (lf 56630687899719) (lf 1612345848116297766) (lf 3309923)) (node (lf 8633913991695816810658) (lf 13893189830) (lf 7584194609) (lf 13087408144)))) (node (node (node (node (lf 1105927) (lf 113259898847256) (lf 1105927) (lf 1105927)) (lf 15906349229) (lf 1728595) (lf 1099011914909499570)) (node (node (lf 113811198697611) (lf 13087653934) (lf 113811198697611) (lf 113811198697611)) (lf 12416622741) (lf 66526426882121) (lf 778303)) (node (node (lf 120407060603019) (lf 16913031292) (lf 120407060603019) (lf 120407060603019)) (lf 11658900734476825231388) (lf 123709890863261) (lf 3408193)) (node (lf 88858040197222780681601030) (lf 7047028807) (lf 136905372803303) (lf 3309933))) (node (node (node (lf 7305658333200028598407) (lf 12483526684) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 96768768688270) (lf 1089988771796639938) (lf 139104933028021)) (node (node (lf 1543675923) (lf 113261912113206) (lf 1543675923) (lf 1543675923)) (lf 101717107859607) (lf 136903762043081) (lf 3260675)) (node (node (lf 990895282651873420) (lf 128657222615126) (lf 990895282651873420) (lf 990895282651873420)) (lf 11806492702015303909408) (lf 53332555800609) (lf 3490127)) (node (lf 3825541159) (lf 99740291179273090748661770) (lf 1630362445917274154) (lf 3252619))) (node (node (node (lf 13624270987) (lf 11678277678) (lf 13624270987) (lf 13624270987)) (lf 132503030849709) (lf 14832836821) (lf 136904835801273)) (node (node (lf 47832446984211) (lf 14631256154) (lf 47832446984211) (lf 47832446984211)) (lf 8120639541) (lf 1794139) (lf 3490077)) (node (node (lf 2214797329) (lf 126458870415456) (lf 2214797329) (lf 2214797329)) (lf 1679555) (lf 8929260084949279064226) (lf 3473755)) (node (lf 58827026571307) (lf 7315496973) (lf 110016824881924623227781164) (lf 3408255))) (node (node (node (lf 43431850270727) (lf 1335397) (lf 43431850270727) (lf 43431850270727)) (lf 1089971177462849698) (lf 12617996333166656798742) (lf 2072701)) (node (node (lf 84628054252200188107194376) (lf 15033172035) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1116994424494424216) (lf 68725718605901) (lf 3359023)) (node (node (lf 1384611) (lf 16913309820) (lf 1384611) (lf 1384611)) (lf 56630687883271) (lf 127558852821190) (lf 3424615)) (node (lf 1417261) (lf 113813011087502) (lf 16175169768) (lf 123154966773776)))) (node (node (node (node (lf 4764917767) (lf 10201374744) (lf 4764917767) (lf 4764917767)) (lf 26941189316623) (lf 63227623530515) (lf 66528306159669)) (node (node (lf 13892968591) (lf 123156980039726) (lf 13892968591) (lf 13892968591)) (lf 16443154581) (lf 53332287332377) (lf 8658067553)) (node (node (lf 14698373275) (lf 15369617486) (lf 14698373275) (lf 14698373275)) (lf 139100905906333) (lf 9298167940976811344076) (lf 3547567)) (node (lf 100616656707719) (lf 14564270279) (lf 136904835915945) (lf 3441009))) (node (node (node (lf 900812294652502150) (lf 117658213859356) (lf 900812294652502150) (lf 900812294652502150)) (lf 3288719405) (lf 5973385299) (lf 2039929)) (node (node (lf 3422773267) (lf 12214640694) (lf 3422773267) (lf 3422773267)) (lf 101167352135830) (lf 123709622493337) (lf 3350935)) (node (node (lf 10335993998) (lf 138552827412566) (lf 10335993998) (lf 10335993998)) (lf 1597507) (lf 15101296856) (lf 3342675)) (node (lf 7046897705) (lf 120410282221707) (lf 130307900137643) (lf 3449251))) (node (node (node (lf 7453250302387237781643) (lf 1523875) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 132503030800529) (lf 14832803989) (lf 136904768684216)) (node (node (lf 14429659287) (lf 15436562534) (lf 14429659287) (lf 14429659287)) (lf 94300641405253634983526424) (lf 12765570287405265141786) (lf 3195173)) (node (node (lf 10625756950164750401552) (lf 136354475212896) (lf 10625756950164750401552) (lf 10625756950164750401552)) (lf 1876169) (lf 893029) (lf 3318163)) (node (lf 102816082665643) (lf 15906611405) (lf 139104396091597) (lf 3539327))) (node (node (node (lf 9961593089371192508422) (lf 15704342563) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 4094074931) (lf 118211661586583) (lf 68726792364093)) (node (node (lf 972861642219094152) (lf 1876163) (lf 972861642219094152) (lf 972861642219094152)) (lf 12550824107) (lf 53332555767837) (lf 3195187)) (node (node (lf 1482921) (lf 136354877866086) (lf 1482921) (lf 1482921)) (lf 127007486189767) (lf 127558852591782) (lf 3211625)) (node (lf 3288702989) (lf 6510207049) (lf 132506990739632) (lf 131951059927056))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 10200834072) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12684992683) (lf 7583948817) (lf 1666395641519816754)) (node (node (lf 96216999387271) (lf 16241680498) (lf 96216999387271) (lf 96216999387271)) (lf 7852236853) (lf 118211594469526) (lf 16980549869)) (node (node (lf 50029725442067) (lf 16107044931) (lf 50029725442067) (lf 50029725442067)) (lf 4094074909) (lf 123709890978005) (lf 3424567)) (node (node (lf 1026919682631073954) (lf 138554169589866) (lf 1026919682631073954) (lf 1026919682631073954)) (lf 127007486173319) (lf 66527500755017) (lf 3391851))) (node (node (node (lf 13355786375) (lf 133051108442136) (lf 13355786375) (lf 13355786375)) (lf 11142112669538808283150) (lf 102157552558725185994768402) (lf 112434528969722038816768052)) (node (node (lf 3288473609) (lf 131953073193006) (lf 3288473609) (lf 3288473609)) (lf 30239992635415) (lf 103972048137830297449857048) (lf 8657969249)) (node (node (lf 85837127663781805736280084) (lf 136353267253326) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 4228309039) (lf 6510338135) (lf 3342661)) (node (lf 127005875298439) (lf 15638012041) (lf 9150666052578913616040) (lf 3424627))) (node (node (node (lf 2885902347) (lf 126454307012636) (lf 2885902347) (lf 2885902347)) (lf 62125695688721) (lf 5973385237) (lf 13872528070710125199448)) (node (node (lf 99516339658901) (lf 133053121708086) (lf 99516339658901) (lf 99516339658901)) (lf 66524279136309) (lf 136903761928345) (lf 3383707)) (node (node (lf 10335993998) (lf 128657491050586) (lf 10335993998) (lf 10335993998)) (lf 1630403) (lf 1859683) (lf 3490135)) (node (lf 12416589993) (lf 8634058123378647646346) (lf 62129722712109) (lf 3391869))) (node (node (node (lf 112710479093899) (lf 13825761358) (lf 112710479093899) (lf 112710479093899)) (lf 63225475784723) (lf 48934106587207) (lf 1990891)) (node (node (lf 118209782145159) (lf 16912957564) (lf 118209782145159) (lf 118209782145159)) (lf 136901614297241) (lf 990912328639266970) (lf 3162407)) (node (node (lf 811043) (lf 16107044965) (lf 811043) (lf 811043)) (lf 1630279) (lf 2007269) (lf 3514795)) (node (lf 102816082649227) (lf 43435743043599) (lf 1974385) (lf 100065222246416)))) (node (node (node (node (lf 1335435) (lf 12483493912) (lf 1335435) (lf 1335435)) (lf 11879686285) (lf 7584096329) (lf 16309313747)) (node (node (lf 113811198713999) (lf 100067235512366) (lf 113811198713999) (lf 113811198713999)) (lf 12148170901) (lf 53332287348809) (lf 1139544861982818492)) (node (node (lf 12550643867) (lf 16643981379) (lf 12550643867) (lf 12550643867)) (lf 8389107741) (lf 139103322218709) (lf 3277117)) (node (node (lf 56628540153895) (lf 136355683172466) (lf 56628540153895) (lf 56628540153895)) (lf 8486466154191170060422) (lf 108807456308923179341512744) (lf 3539307))) (node (node (node (lf 11208417415) (lf 10940022812) (lf 11208417415) (lf 11208417415)) (lf 96218744414351) (lf 133605092925651) (lf 136905641320661)) (node (node (lf 96766755192972) (lf 12483739702) (lf 96766755192972) (lf 96766755192972)) (lf 11437260579116744491030) (lf 123709622509769) (lf 3187075)) (node (node (lf 846763051944411276) (lf 14362124374) (lf 846763051944411276) (lf 846763051944411276)) (lf 4094042145) (lf 6376054863) (lf 3408207)) (node (lf 8486322024707295297670) (lf 58829979639883) (lf 58830516477995) (lf 3277173))) (node (node (node (lf 10403029131) (lf 136349911810076) (lf 10403029131) (lf 10403029131)) (lf 7583703081) (lf 14832804051) (lf 136905641238745)) (node (node (lf 47830433718291) (lf 1597626) (lf 47830433718291) (lf 47830433718291)) (lf 66524279136297) (lf 9150562459341049888920) (lf 3522841)) (node (node (lf 2214830097) (lf 138553095848026) (lf 2214830097) (lf 2214830097)) (lf 598083) (lf 106994141370980030466244642) (lf 3359067)) (node (lf 15637881001) (lf 761933) (lf 68727060930605) (lf 3539325))) (node (node (node (lf 918828892453707914) (lf 14631067738) (lf 918828892453707914) (lf 918828892453707914)) (lf 102816619602099) (lf 12617996333166656897094) (lf 1925307)) (node (node (lf 48930482233367) (lf 14362894422) (lf 48930482233367) (lf 48930482233367)) (lf 1116994424628740264) (lf 68725987057755) (lf 3162411)) (node (node (lf 1859747) (lf 16643981413) (lf 1859747) (lf 1859747)) (lf 56630687948871) (lf 1612345848116068390) (lf 3342691)) (node (lf 8633859947400709554314) (lf 113813011087502) (lf 7584161841) (lf 113259361976336)))) (node (node (node (node (lf 1543626759) (lf 117657945423896) (lf 1543626759) (lf 1543626759)) (lf 1433647) (lf 50033618231379) (lf 2007157)) (node (node (lf 11745222791) (lf 113261375242286) (lf 11745222791) (lf 11745222791)) (lf 16443187381) (lf 48934106505241) (lf 210015311609918)) (node (node (lf 120409073885339) (lf 117661569302606) (lf 120409073885339) (lf 120409073885339)) (lf 103916399665309) (lf 139103322218653) (lf 3440961)) (node (lf 88859811120682653817520134) (lf 729161) (lf 132506789404873) (lf 3342701))) (node (node (node (lf 84122371432583) (lf 10469531676) (lf 84122371432583) (lf 84122371432583)) (lf 96768768655502) (lf 1089990970819895490) (lf 136905641074869)) (node (node (lf 1812127763) (lf 117659958689846) (lf 1812127763) (lf 1812127763)) (lf 100617327796375) (lf 119311441666201) (lf 3285391)) (node (node (lf 8117414155484147122316) (lf 131955757547606) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 11806492702015303843872) (lf 6510321697) (lf 3539279)) (node (lf 7046766631) (lf 120410416455883) (lf 1630361895557480490) (lf 3375481))) (node (node (node (lf 11476885643) (lf 12214255651) (lf 11476885643) (lf 11476885643)) (lf 132503030849705) (lf 16443449557) (lf 136905574121688)) (node (node (lf 47832446984199) (lf 15033909344) (lf 47832446984199) (lf 47832446984199)) (lf 3825541145) (lf 12765570287955625001034) (lf 3522845)) (node (node (lf 53328528744465) (lf 128657893703776) (lf 53328528744465) (lf 53328528744465)) (lf 1745091) (lf 8929278099347788546210) (lf 3490139)) (node (lf 58827026554891) (lf 14832738507) (lf 139104396091627) (lf 3441023))) (node (node (node (lf 43433863553039) (lf 1876131) (lf 43433863553039) (lf 43433863553039)) (lf 1089973376486105250) (lf 12617996332616565440534) (lf 68727329366109)) (node (node (lf 119307280507017) (lf 15033983072) (lf 119307280507017) (lf 119307280507017)) (lf 12685107379) (lf 51133398229021) (lf 3457327)) (node (node (lf 1417379) (lf 128658296356966) (lf 1417379) (lf 1417379)) (lf 98530627489893313900199942) (lf 127558852821158) (lf 3457383)) (node (lf 4094009387) (lf 6510207053) (lf 132506990739632) (lf 15369109520)))) (node (node (node (node (lf 4765048839) (lf 15369175064) (lf 4765048839) (lf 4765048839)) (lf 25841409253391) (lf 63228026216531) (lf 68727329415253)) (node (node (lf 7600842263877932630150) (lf 11677769774) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 1499191) (lf 66526963769417) (lf 1056893)) (node (node (lf 981886983818403978) (lf 126457662455886) (lf 981886983818403978) (lf 981886983818403978)) (lf 851282596235411612) (lf 9298167940976811344028) (lf 3178821)) (node (lf 127005875314855) (lf 15638012103) (lf 136905372803273) (lf 3457393))) (node (node (node (lf 1138699) (lf 119857237147676) (lf 1138699) (lf 1138699)) (lf 3288719401) (lf 6241820755) (lf 66528306077785)) (node (node (lf 5570256915) (lf 15369420854) (lf 5570256915) (lf 5570256915)) (lf 101167352037526) (lf 136903762026649) (lf 3449251)) (node (node (lf 10335993998) (lf 123159932829786) (lf 10335993998) (lf 10335993998)) (lf 581699) (lf 15101296856) (lf 3359063)) (node (lf 11879653543) (lf 129207314800843) (lf 1062978719843958954) (lf 3539321))) (node (node (node (lf 86321394720907) (lf 548899) (lf 86321394720907) (lf 86321394720907)) (lf 797232803100295312) (lf 16443416725) (lf 2072819)) (node (node (lf 118209782161559) (lf 15704997994) (lf 118209782161559) (lf 118209782161559)) (lf 101717107974297) (lf 121510733439131) (lf 3227941)) (node (node (lf 1335331) (lf 138553498501216) (lf 1335331) (lf 1335331)) (lf 1745101) (lf 958565) (lf 3375457)) (node (lf 96218878664843) (lf 14832738445) (lf 139104396091565) (lf 83572547584016))) (node (node (node (lf 9731956875) (lf 15704809578) (lf 9731956875) (lf 9731956875)) (lf 7852171315) (lf 118761685926086) (lf 14020102025498824900700)) (node (node (lf 972878684850667668) (lf 15435874371) (lf 972878684850667668) (lf 972878684850667668)) (lf 12550824091) (lf 68725987057741) (lf 3277107)) (node (node (lf 1876137) (lf 138553901154406) (lf 1876137) (lf 1876137)) (lf 127008023060679) (lf 127008761233574) (lf 3228009)) (node (lf 7315267629) (lf 7583948873) (lf 1990771) (lf 133050571571216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f924cac55d0ba5 0x249a4cbc251048a 0x26664c5895d0806 0x266e19f83450ad5) (w 0x26760b081670ad9 0xfc23b8c7d30ee1 0x128c410499f80a6 0x268e3e987129343)) (q (w 0x262c4ac84a31049 0x269e04783f0934b 0x255238dc6c50e35 0x1eea4d0c97d1342) (w 0x26ae38b89a98f7a 0x1e763dd87bd0f39 0xce24d6c02907e5 0x12dc1b249af84a2))) (q (q (w 0x1bd63e986f49363 0xc944d9c323111d 0x26de3de8762936b 0x160c32349b98f76) (w 0x1b1c3e886969377 0x26fe3e987d0937b 0x1eda4e0c6970ebe 0x104c3fc49c38ee2)) (q (w 0x1d7437149c592f2 0xd444e3c1730e4a 0x272e36087769393 0x70415e49cd8ae2) (w 0x26fe4df87b6939f 0x274e4dd89d18d2e 0xfb24eac7b70c91 0xe0c1f649d786ce)))) (q (q (q (w 0x276e0e285a693b3 0xfc24eec05107e1 0x1ed43c949df8772 0x8e22e9c5d30dbe) (w 0x64411046df83d2 0x278e122833893c3 0x27964a484f11095 0xfca4f3c7db0d2d)) (q (w 0x62416049e986ce 0x27b606c814493d7 0x24aa4f7c323115d 0x24fa4f8c5250a4e) (w 0x27c64f8892d0a56 0x1fe24f9c3251121 0x1bea4fac7f10706 0x3940a346fb8f82))) (q (q (w 0x27e616682a893ef 0x17c24fdc3bb07d9 0xf2120c2410b1a 0x1e742f849fd804a) (w 0x1a642e185830c9a 0x27fe2eb85f48f3b 0x15da500c50b0a81 0x130c2a14a038346)) (q (w 0x1f1c3e48760940b 0x28262628542940f 0x502505c0dd0289 0x283e44c8a0d81ba) (w 0x50406d80dd116d 0x284e04e89169423 0x4a50ac09d0285 0x22d250bc8ef10d6))))) (q (q (q (q (w 0x4a50cc88f013a 0x22cc42c8a1b8122 0x286c4564a1d911e 0x1d9250dc88d122a) (w 0x1e8439947658ece 0x1cd63b387348e67 0x1c52383c6bf0e0d 0xcdc50fc7c70f92)) (q (w 0x45608a80129443 0x1d7c511c7d30e9d 0x289e35588d6944b 0x24fa514c69f12bd) (w 0x45446a4a2b8d56 0x4a08ac8cf10ba 0x44c437c8f310de 0x24f208ac115022e))) (q (q (w 0x4a08bc94f0a56 0x4a516c88d122a 0x4a439c87311ee 0x43442ec8cf10ba) (w 0x1f5e3eb8696945f 0xd94518c5130a81 0x28ce2a184c3097a 0x143e289850f06c9)) (q (w 0x28ca256c4ad1361 0x24624d8c8f31286 0x24aa51ac89b013a 0x246251bc52d0a5e) (w 0x1bda51cc86f0126 0x1c641128a3b8d82 0x21cc049891a947b 0x22dc29588b8947f)))) (q (q (q (w 0x24c429589429483 0x21de43b80129487 0x46c0094a4586ca 0x1c163e98704948f) (w 0x1c4a524c9ab0c95 0x1c22382c2ad0e0a 0x1ef43a146c38d86 0x292e3e9873e8e13)) (q (w 0x21640094a4d8f6e 0x1e843ec48599166 0x1bde34b86f7149f 0x1b1437c4a51844a) (w 0x1be638487308d8b 0x294e45b82cd1275 0x232252ac1a30581 0x295e45d88b70922))) (q (q (w 0x1f1a52cca4b0ebd 0x268c39f4a5b8f92 0x22ec166895c8e7f 0x297e04e814694bb) (w 0x464530c0930285 0x26c628589b094c7 0x4a532c09d0469 0x1adc37f4a678232)) (q (w 0x61a136c6e104da 0xd4235bc93110d6 0x22340c34a698e3e 0x1af4372488d92ea) (w 0xa0c4e346bd82e6 0x2440a1428386a2 0x21ac4778a668dcb 0x235c29388d290d7)))))) (q (q (q (q (q (w 0x5a40b682c0938f 0x47408c886e94cf 0x29b6048814694d7 0xd2c2434a6f8232) (w 0xc8c42c4a71868e 0x174c0b94a738232 0x1d463e487508ba7 0x29de26c8a758e82)) (q (w 0xfca53cc50f0a79 0x1dd42b74a7b8706 0x29fe352893a94fb 0x1502540c62d0cad) (w 0x1afc53e4a838a1e 0x24dc2ca893294fb 0x2a1e2ee85f8950b 0x2a2635586a512b9))) (q (q (w 0x1502545c9cb0e89 0x2741f88a8d87ae 0x2a461a3838e951f 0xfb41a483d706c9) (w 0x68c11c4a938a82 0x2a5e20f8944952b 0x268c3e84a9992f6 0xc3c3e8c697066e)) (q (w 0x20c418788ac9347 0x212418789869537 0xd1c1a6857e953b 0x2a862c1856e953f) (w 0x2a8e42a88950025 0x29c4533ca670025 0x117409680ca954b 0x23ac4338012954f)))) (q (q (q (w 0x2aa62a4895690cf 0x8d2555c28f0195 0x5a40d54aad83ce 0x1f6e3b387da8357) (w 0x2abe2b185670cb1 0x1e7a558c3a30bf5 0x124445546c18d82 0x13e449f479f9132)) (q (w 0x1e12559c84112be 0x2ad63db87858fa6 0x17ea55bc38707e5 0x5f41784ab98b02) (w 0x90c19c42f185e6 0x90c51e833885e7 0x1e9a51ec6950d22 0x1f4c3d147a78f7a))) (q (q (w 0x1f4e2e085f88f47 0x97a55dc38507e5 0x28f43f94abd838e 0x246451a808d0322) (w 0x2afe03885290a4a 0x2b061a3834907d9 0x2b0e3418a1f0669 0x1932562c1911479)) (q (w 0x1afc3e54ac78f6e 0x4a35fc7bb0d06 0x15942f247bb81c6 0x2b2e01883f29593) (w 0x19fc566ca5b0f71 0x14b449f4acf8c92 0x1f043564ad19236 0x5cc00386db15a7))))) (q (q (q (q (w 0x1fa256ac1d503ae 0x1e9256bc8d1011a 0x1e8c3db4ad98f92 0x2b762e085f495b7) (w 0x1e963d287c90ee5 0x1a56fc60b0ae2 0x50a356c6af0d5a 0x186430446af8222)) (q (w 0x2b8e10281f095c3 0x2b9616582cd1051 0x2b4429285291231 0x2b9e30c868295a3) (w 0x51a574c0991575 0x2741f84aeb819a 0x2bbe04c83f095db 0x1552578c1910ae1))) (q (q (w 0x5122aac16f0ac2 0xefc1f84af38132 0x2bde166833895eb 0x248a57cc9b90c99) (w 0x160c5634afb8826 0x2bfe2c1864c95fb 0x50a580c2cd1221 0x18e2581c05700a6)) (q (w 0x1e843c54b0588ae 0x81c1068234960f 0x2c2e0df82349613 0x17d23c3c7c90f0d) (w 0x149451c4b0d8b2e 0x2b441f18099147e 0x2c4611d85fa961f 0x2c4e4aa85251289)))) (q (q (q (w 0x1ce638f87c10e71 0x1cb258ac5810ad5 0x1864494472d8f82 0x26404e8aa2962f) (w 0x27b604c89ec9633 0x26be34a8691135d 0x2c6e45382430ff9 0x2c6a58ec217048a)) (q (w 0x1a4457f4b1b932e 0x2c7e2e1868495ff 0x1212590c02f0289 0x14f2591c4af06f6) (w 0x1dd2592c44d089e 0x3940a047758f7a 0x273e4e781aa8f7b 0x121a593c50906c9))) (q (q (w 0xd92594c02f0066 0x72c2d24b2b88aa 0xd92596c5f50bf2 0xc7a597c4a9095e) (w 0xe14243431f841a 0x2cce26083649663 0xbd259ac2630581 0x2a345974b3782f6)) (q (w 0x2cee4e1856c9673 0x18ea59ec44f06c9 0x2cfe32b865d052e 0x192a5a0c507164d) (w 0x150a5a1c6190932 0x2d1e2848b45965e 0x16d25a4c1eb0471 0xd1c1f64b4b960e))))))) (q (q (q (q (q (q (w 0x2d3e04683ee969b 0x285a5a8c09d07e9 0xb025a9c86f0a56 0x20240094b55939e) (w 0x12c42a148099026 0x2474296894296af 0x1b1c3e2868496b3 0x1c569871e8d8f)) (q (w 0x14b44a64ad386a2 0x11e42a14b5b924e 0x5d60ba801296bb 0x2d7e437852d10cd) (w 0x2d8632b8567167d 0x22d25b1c07f0285 0x20625b2c8b90a5a 0xb025b3c8150a5a))) (q (q (w 0x133c2a14b6984e6 0x245a5b5c35906be 0x2db651b89190a56 0x24725b7c5810cb1) (w 0x285a5b8c9310a5e 0x150a5b9c8670a5e 0x14bc4754b758982 0x141c284836511de)) (q (w 0x14bc49a4b778a82 0x14bc4914b799242 0x14ac46a4b7b926e 0x14ac4a24b7d91a6) (w 0x14ac44d4b7f9266 0x14ac40c4b819132 0x13e43424b83902e 0x25225c2c6910b86)))) (q (q (q (w 0x154a5c3c9370a56 0xe741c545538ac2 0x147c1af85209713 0x14861df83ec8a3f) (w 0x192a136c26d02e5 0x18644dfc697137e 0x27064e0853a9717 0x135c5c6c7510fa9)) (q (w 0x1a742778b8f8d2e 0xec45694b918a4a 0x12c424143ab8756 0x1a7c18783349727) (w 0x1a945248334972b 0x17961ee85e49493 0x1b1e26b86c70e9d 0x1d3e23e847b08c1))) (q (q (w 0xf25cbc5c30b61 0x734013c0270742 0xe862ca85fa839b 0x2e66210841715a5) (w 0x2e6e26184bd06c9 0xce4326823b1571 0x12ec5994b9d85b6 0x17d410885e49667)) (q (w 0x1e843aa4b9f8bf6 0x1e2e2db84d70f16 0xe0c24347a1875e 0x2e8e27784da9743) (w 0x2772585cb0b0471 0x289429d49dd80b2 0x1d9c3d54ba589b2 0x5125d3c7570c0a))))) (q (q (q (q (w 0x1fc09e4ba9811a 0x1b0e36187469757 0x14ea5d6c4050fc9 0x229a3a1c743136e) (w 0x43441849b78806 0x16642bb4baf829a 0xff41a84bb1833e 0x6fc0d54bb38e4e)) (q (w 0x1a5c3ed8746976b 0x2ede3ea86968fb7 0x2eda5dcc5031381 0x19fc5ddc7c70f92) (w 0x2efe27789c0977b 0x1f1e3e387c90fa9 0x1dda393c72706a1 0x160c2b58697149e))) (q (q (w 0x24c0a34777914e 0x1f5650f86848f93 0x1a1250fc7670e8d 0x1c2a3e3c6970f8e) (w 0xaac3ee870b8e3a 0x21545234a4f8d2e 0xc42414a47912a 0x5644e04bc188fe)) (q (w 0x2f16244853c9787 0x2f1e5e0838d08fd 0xe3a5e4c08d0fc9 0x14f21c7c3ed15de) (w 0x150444e4bcb8962 0xaf401781aa979b 0xf7429e4bcf8576 0x2f4e1ee854097a3)))) (q (q (q (w 0xd443b587c10e3d 0x1dae2c1856a8e3f 0x2f563b1870908e5 0x16742bb81c10cb9) (w 0x2f660cf857697af 0x1c8c1a84bdb8b3a 0x2f7604683f08e47 0x15d42bb80330715)) (q (w 0x15d44ed857e97bf 0x2f862ca865693b7 0x2f8e44a88550f75 0xe3a5f2c65f1159) (w 0x12242a14be78772 0x2fae274854097d3 0x15125f6c1c50b45 0x37c2694bef89d2))) (q (q (w 0xd425f8c47f090e 0x1f6434b47258e4a 0x15c40db85928fb3 0x56c5e44bf38ad6) (w 0x51404280129793 0x20c43f2810d0f76 0x21540a9815b141e 0xd423ddc463112a)) (q (w 0x12fc32d47398e72 0x1d5e3b3875690ab 0x1d9c2fa87791629 0x274c45347478e8e) (w 0x1dde3bb88a297eb 0x26d25facbf51145 0x4744f94bf781ca 0x1a5c5c684d897f3)))))) (q (q (q (q (q (w 0x150422a8542971b 0x2ff61c1847e97f7 0x5025ffc5950be9 0x6242b64c01820a) (w 0x301602881449807 0xb2c19c4c078282 0x15561a685549813 0x154a4fec1c313f9)) (q (w 0x5b413b455382de 0x6a60b481a884ef 0x10ca0d7c169035d 0x159c31c44338696) (w 0x18ee2b3863a8c73 0xe2a2abc16f0aad 0x5b413a438b868e 0x10de1a5843684eb))) (q (q (w 0x7c20f6c16b03d9 0x5ac0f741f182d6 0x10d61a5843483df 0x6b221cc34b0871) (w 0xd1c1c641ad82d2 0x7ce0b581f2871b 0xf121e3c349078d 0x158c2d143c58692)) (q (w 0x169e2b185a68b47 0x16922f1c5650bc5 0x24c58c45a58ac6 0x2c162b38b049633) (w 0x2e22571c16b15c5 0x1a844dd4b89868e 0x163e2ad858e9377 0xed2314c55f0c51)))) (q (q (q (w 0x58c0ed43b58682 0x16462ad859083b7 0x18aa2c9c55b0b25 0x157c313462b8abe) (w 0x9ae0b2826a8c4f 0x17520cac1610329 0x15742e845d58aba 0x10ae1a1842a8ba3)) (q (w 0x10a2213c343084d 0x58c0ec44298686 0x65e0b0819683b3 0xdda1bcc33f06f1) (w 0x59c2a64377867e 0x152e0b3854a8a9b 0x2d222a7c1670a9d 0x14945d14b498122))) (q (q (w 0x90635082409747 0x2b524fcc32313f1 0xd041d54ad582c6 0x2efe2928bbe8757) (w 0x2e925ccc3431731 0xd645494ba58a4a 0x268e34f89a29527 0x1a35cc6b9000d)) (q (w 0x1ac400346bb8d76 0x1ace35980068d63 0x5ca003c6b5000d 0x1b740b946b58db6) (w 0x1b7637081728db7 0xd420b9c6e302e5 0x1f7434b43518e42 0x1b563b386d48d2f))))) (q (q (q (q (w 0x1b5a367c71d0d9d 0x1f0439446d78e3a 0x1b8e3e086e68dc3 0x1bf2373c7c10ddd) (w 0x1f0c35846ef8f86 0x1b6e3e186da8d63 0x1dfa1a8c7c306a1 0x1ed435946fd8f6a)) (q (w 0x1c763da87228d67 0x1a375c7990dd5 0x1e6436e40078f32 0x1c863ae873a8dbb) (w 0x1c9235cc75d0d71 0x1c4436947238eba 0x1b6638886d88da7 0x1c0a376c7110dd9))) (q (q (w 0x1c4438647038e22 0x1aee38886ba8e1b 0x4a0b4c1690025 0x5bc009417982f2) (w 0x57e0af801282df 0x4a0b5c16b0025 0x5dc009416d82da 0x1c46431801282ef)) (q (w 0x4a392c8750025 0x221c009472990f6 0x1d7644180128e77 0x4a3b3c82f0025) (w 0x21fc009477f9112 0x4e3f180128f33 0x61a005c00b030d 0x21940c3400f801e)))) (q (q (q (w 0x15361a2854c830f 0x153a2a5c3450a95 0x15642a6454f868a 0x152e2ac854a8a9b) (w 0x21da2a7c5590a9d 0xd342a947b591fa 0x155e2b085568aa7 0x57a0b7c34d02dd)) (q (w 0xcf4388415f90c2 0x1c9647d87248e23 0x1ca20c3c8fd030d 0x243439d47299202) (w 0x1d76484875c8e77 0x1dfa3b3c8390ecd 0x24143cc477f9222 0x4e3f680128f33))) (q (q (w 0x2a4a3e0c69d177d 0x2a2c2b547c386c2 0x125424687228fbb 0x20be3a8872e8fc7) (w 0x8440bd85a50bf5 0x219659688639592 0x22544508bfb06c9 0x1a04195864890eb)) (q (w 0x1b0452d87b70be2 0x21de3ec8bb7137a 0x2242012c0250355 0x2c0b6487b8cd6) (w 0x14542a0487f801e 0x221e51888ac9107 0x2e3a444c751176d 0xe5c4e44a93875e)))))))) (q (q (q (q (q (q (q (w 0x2efe56689ba971f 0x302e2c385891391 0x50c0a0802901d1 0xaec0708bb4981b) (w 0x26f43894c0f857a 0x304e28485409823 0x29363258a4d08e5 0xfa260ac3b7071d)) (q (w 0x177459646f98df2 0x306653a84dc982f 0xf1a60dc1050285 0xfcc1f68c1d80aa) (w 0x17ec1088ac8983f 0x2c1c3ec4c218bea 0x308e45288a7172e 0x2b4a612c30d0d79))) (q (q (w 0x5ba613c37106d2 0x1f5419b4c2981c2 0x4d414c80c88fab 0x14c0f742998262) (w 0x304660883389857 0x2e62616c14b1729 0x26ac3264c2f87fe 0x8ec2c089ab8672)) (q (w 0x1cf2618c5f90bea 0x2c551473d8d76 0x6242be4c33801e 0x21d261ac3670b02) (w 0x27ca61bc8ad1462 0x170c3e34c398cd6 0x2e7a3e3c8a5114e 0x8ec3ea4c3b8b2a)))) (q (q (q (w 0x16542fa85fb0b82 0x30f62e188a68fab 0x20c261fc5f5114d 0xe242434c418222) (w 0x311652d86829887 0x135a623c4250755 0x1c6c19a482f905e 0x29360698a4c9893)) (q (w 0x312e2e183af0d8d 0x15ac26b87570ef1 0x2242626c3af06de 0x31464528c4f8cde) (w 0x3142622cc45176d 0x315633f8c538b86 0x135c30285ab0cfd 0x288c3d185ab94b6))) (q (q (w 0x315e30c87b70f72 0xcea62cc73307d1 0xfca62dc7cf0e36 0x1540048c5d9522) (w 0xe3c630c3c718bf 0x31960708aa298c7 0x228a633cb190285 0x34c2394c6997be)) (q (w 0x31a62c08c6898d7 0x2932636c02b02d1 0x1afc3254a4d85a2 0x1afe30c84f9061e) (w 0x163a637c3690755 0x1d1236dc6db0efa 0x152423785b1160e 0x31c620f83af06de))))) (q (q (q (q (w 0x31ce004809318b9 0x2e5a63ac0850289 0x18642a489bb156a 0x31de0708144956b) (w 0x51263ccacb0289 0x17344e44c7b819a 0x3340a04c7d8b9e 0x120a640c10518ff)) (q (w 0x28845c24c83882a 0x1a0a510c695061e 0x2e9c26b4b859536 0x32165fb8140974f) (w 0x31a2643c4db020a 0x315c5d386470a92 0x19bc4528557075e 0x225444c841f1122))) (q (q (w 0x2e9e4548619112e 0x31542c08b9f114d 0x288c4d487c50c8e 0x13a433a88a10ea6) (w 0x313c45283af190e 0x226c44b84e9174e 0x22a430c85430912 0x121a62ac8ab10f6)) (q (w 0x31542a04c57805a 0x2e2a443c875110e 0x3156259880b05b6 0x12242a084e9174d) (w 0x22a44558c5510f6 0x221c61b848910f6 0x1752443c5431136 0x2e9e2db85b103f2)))) (q (q (q (w 0x10a2619c8a11865 0xf9426b44298e72 0x2edc384875108de 0x6f42c747398fae) (w 0x18044df8647186f 0x2e9c3eb89a90a92 0xd4438e877d0f26 0x1e1c1d78a930836)) (q (w 0x107c39c4ba7976e 0x31a606e848298ab 0x321e28c851b06c9 0x32260828071027d) (w 0x2a4c645c41518d1 0x323e35e8796991b 0x11ca648c6651121 0x2e9a649c4dd1902))) (q (q (w 0xcd25d3c3fd07ee 0x32444564c9582b2 0x32662e1867e992f 0x11fa3ddc7bb1015) (w 0x32761bf8c9b886e 0x19fc34182010ba1 0x198445686190ba3 0x227c1fb871d0f26)) (q (w 0x127c5db8a5b1126 0x323445288ab0936 0x12243cf84a31016 0x22b264fc8ab0806) (w 0x160456e4ca18cc2 0x1864323867f15bb 0x296c3eb89a91942 0x172c0b94ca3976e)))))) (q (q (q (q (q (w 0x19fc3418281037a 0x18645c587230c8e 0x22945498ba70836 0x327c1fe83f71946) (w 0x1f5c5db89a914b6 0x22ac4298893113e 0x1eea5d3c403114e 0x13bc64b47bb82b2)) (q (w 0xdfc2ba4ba7974e 0x323433388a4993f 0x22a424484a31016 0x328e1cf85f4991b) (w 0x1e7a652c6671151 0x32364558ba7191a 0x1eee64687bb1381 0xdc423a801707d1))) (q (q (w 0x16dc1b7854c994f 0x1ab4020804707d2 0x1c8c534876d194e 0x1cd426d83fd07ee) (w 0x279c38487510f0e 0x22941d787d7176e 0x1ce42108417194a 0x224c44f87bb1132)) (q (w 0x1ce66468ba710a6 0x191c32682850c51 0x1ce42778be48c53 0x226a39ccba71152) (w 0x2ec21547bb8cc6 0xf12215c46f08ea 0xff43914ba787b2 0x191c61b864a97cb)))) (q (q (q (w 0x1c743ad8504986f 0x181406084268a0b 0x39c62144278c0e 0x1bf637e87928eb7) (w 0x1932621c6bd0f05 0x281c29d4c8d85b2 0x2242653c683194b 0x32ae44d8ca98ce2)) (q (w 0x174639187950ba1 0x1cf239cc7391955 0x181430384270182 0x15c401f863f0326) (w 0xd9c551888f0ad6 0x120c23f8bc101be 0x124424488531126 0x64e251880b0936))) (q (q (w 0x3262213c03f0d59 0x4740a0473d8c32 0x15fc1cf85769933 0x2f565ea853a995b) (w 0xd92657c3890909 0xe8c4ff43818702 0x32ce38983389963 0x2e125e6c7391799)) (q (w 0x18645e684e90a1a 0x1ce444e88ab1152 0x2e165db8a5b115a 0x226c20f8beb1525) (w 0x227462788a5170a 0x2e1645488990e72 0x2e1265ac36f08dd 0x19bc4524b8590f6))))) (q (q (q (q (w 0x32e62578542996f 0xd6c64e4887910e 0x32ee257853c993b 0x32f61ac85971841) (w 0x21d45e68509110d 0x1ce444e8b8507c6 0x1ce444e8b851972 0x12341b883aa910f)) (q (w 0x504066847308ee 0x136426b8105020e 0x1f5c5db87090ea2 0x22ac429889f083e) (w 0x32e444c4b858722 0x142c418889b170a 0x1504274850f0a2e 0x227444388a1112a))) (q (q (w 0x221c32f88a90e72 0x221e13982ba8e73 0x1f925c2c39f167d 0x2f8c405807f02ae) (w 0x22640a08a0f0286 0x2f362eb8bfe941f 0x2a8a65fc66d1135 0x5040a1802900fe)) (q (w 0x15d401981a89983 0xa2c13b4cc38aee 0x69c662c2c1057e 0x122432d4cc781c2) (w 0xce2665c2c31993 0x17642fa4ccd8586 0x33462cf8364999f 0x334e25a84ab06c9)))) (q (q (q (w 0x15d2233c4670c09 0x166c64f4cd58b36 0x32be0738cae993f 0x335e2ba839d17bd) (w 0x336626384bf06c9 0x2f8466dc45b167d 0x167c59f4cdd8b2a 0x109c5344cdf86b6)) (q (w 0x18d41708658884f 0x1ad437381d899c3 0x1f5c3d3860499c7 0x2cca673c54919cb) (w 0x71c2fd4ce99826 0x33b62c0856e99d7 0x30ca677c2e10cb5 0x17d42dc85db17ae))) (q (q (w 0x16545f08b3f0c6e 0x227439c89b71142 0x1364640847699e3 0x1d5c50f841f06de) (w 0x33ce4548cab13ce 0x105426c81051981 0x229c3f28cdf178e 0x228444a8403080a)) (q (w 0x279c3ab873907c6 0x13bc4518cf31132 0x22746788cab115a 0x33c6172865c9983) (w 0x71c32e4cf38b3a 0x33d62eb85a10bee 0x330267bc58113fd 0xd7c43a4cc18cc2))))))) (q (q (q (q (q (q (w 0x150c6604cf986b6 0x33ee2878bca9983 0xdac02385c915a5 0x15ac2db85b106e6) (w 0x26dc2ca88a30a92 0x1d5c3ba87871746 0x1f5c5db841b084a 0x224c44f8a9313ce)) (q (w 0xebc454873910a6 0x160465584ef114a 0x17042e18c3e86d7 0x1f1432b86170cfe) (w 0x13bc4528739137a 0x2274456836b1956 0x19fa1b5cc911982 0x1f145f78a930c02))) (q (q (w 0xebc45489bd1846 0x229c2e1836b1956 0x2cfc2ca8cc1114a 0xdac67c87391142) (w 0x326c44c49b7915a 0x2d8261fc36706de 0x1dd461f856b0b02 0x26dc45185490fae)) (q (w 0x330445288a909aa 0xdac67c87391956 0x107c5f78a92936f 0x2294655836b1152) (w 0x327467d4cfd9982 0x13544508cfd1132 0xdac4db8cab112a 0x1bf42ea4cfb8e72)))) (q (q (q (w 0xf442f481f917e6 0x15ac2d885b70732 0x1f5c5db87750f0e 0x33ec4518549187e) (w 0xdac67c89b70cea 0x227c66088a5075e 0x32ac26a87390c7a 0x106c623436b9152)) (q (w 0x187c05e83aa8dfb 0x2f637e86050c16 0x12e440581590f81 0x1ce42778c551132) (w 0x32ac44e836b0912 0x56429d49b79152 0x311e20f8cb4987f 0x26f43af8c3f1139))) (q (q (w 0x325a61fc4b91016 0x187c38f49b7936e 0x98c30586090a96 0x34c1b4888f057a) (w 0x311c239846f019a 0x279c3eb8a1f0f4e 0x1224449889f0caa 0x22544508b330792)) (q (w 0x226420f84c51016 0xdac39c89b70962 0x2f238fccab1152 0x135c26c80d106d2) (w 0x1d5c3d3847308de 0x107c4f387d7143e 0xeac60084dc817b 0x33406780d106d2))))) (q (q (q (q (w 0x1d5c279847308de 0x151c4f380bd143e 0xf8c429889f19ae 0x131440588950912) (w 0x26dc2588899083e 0x32ac454836b0e72 0x311a05ec5a90e3e 0x2f465040d18fb6)) (q (w 0x12c444c80d11146 0x32ac1b58489136e 0x324a05ec7391152 0xebc4f38a1f0eae) (w 0x226420f80bd114a 0xdac24489b70962 0x2f639c88a91956 0x330a1b5c63119dd))) (q (q (w 0x96c2fe471f97ae 0x26de4e5856a8e73 0x275a05ec87b0179 0x2340a149d78752) (w 0x11cc64084d898ab 0x107c4f38a1f0eae 0x283a649c8991903 0xfc2620c14d1882)) (q (w 0xd941db8c979792 0xcbc2f844bf897e 0xcbe45387c70b86 0x15d2650c6170cb1) (w 0x2f8c0a24cb58706 0x283c3f28baf011a 0x12e440587c102ae 0x225c649848908c6)))) (q (q (q (w 0x31525d7c489017a 0x20c43f28cc18222 0x12fa677c14d02ae 0x2254677880b098e) (w 0x270405e88971142 0x22a44568baf1136 0xe3a25fc89d0912 0x30fa263c3ed073a)) (q (w 0x12244548c930912 0x15aa25fc4bf0f76 0x1eee1b388a30a92 0x11fa5d7c3ed13b2) (w 0x1eee20a8bfd0f76 0x31445d783a91722 0x1dd42c080bd112e 0x196a61fc8a90fae))) (q (q (w 0x26b42424c518c6e 0x30fc45649ad870a 0x17d462988a6987f 0x26f43e2867f0b82) (w 0x22b461f86570c2e 0xea43dd84d6987f 0x324461f47bb975e 0x314e2f78338987f)) (q (w 0x2272649c45106c9 0xed261fc4bf187e 0xf2c1daca690e5a 0x124449889f0b52) (w 0x16842ca81aa8e5b 0x229c32e82bf19f7 0x1f94447841305ce 0x2dc356808d01ae)))))) (q (q (q (q (q (w 0x2bbc1b38477019a 0x214c44983ed07e2 0xeb453480bd112e 0x224c44f872d114a) (w 0x287c245848f017a 0xea464084931016 0x1d5c26b84d90092 0x2264454841f13ce)) (q (w 0xeb625f889d187e 0x1cb605e8521112d 0x16043ba83b7175d 0x327c65a87d706ca) (w 0x10b439688a50aae 0x225444c8bfd0706 0x2f444b88a91142 0x30fe2498c6a8e5b))) (q (q (w 0x1c7a635c3ad197d 0x1af238fc65d05ce 0x7ec3108c9f849e 0x10242f8867f0e4e) (w 0x165445387c70b86 0x124c405871f0b02 0x224c44f848f0916 0x26f43cd87c510a6)) (q (w 0x165419747c7914a 0x33bc405871f0b02 0x2f444b87c71382 0x22b445289bd0f36) (w 0x1cb463585570cc6 0x12fc454889d112a 0x30f2197c3ad1136 0x185c1af867f1842)))) (q (q (q (w 0x22944508657167e 0xf04551471f915a 0x1c7a396c9ad175e 0x229439685810cc6) (w 0x1f5c3e287751152 0x225c44c866d137a 0x119a3e3c89b017a 0x2f2419b89c10cf2)) (q (w 0x16c42e085f90476 0xfb41f983a91846 0x1c7c2c0856b06ce 0x152405e8897115a) (w 0x1dd44de87c50e26 0x2edc3c387d70f4e 0x19b433188a9114a 0xcbc44d88a30f8e))) (q (q (w 0xcbe25f889d075a 0xeb631082650c0d 0x11cc237801d06f1 0x119e5f1848486f3) (w 0x12fe33f83d10ba1 0x17461ad837b1935 0xfcc02a802b1545 0x155c1c1857f13b2)) (q (w 0x2f444b8895189e 0x32a4640889a8e3f 0x1e7c45488990f8f 0x1c7e197889d0e3e) (w 0xdda429c9b90a75 0x15b41a8801f0e56 0x160c20784090c36 0x227c453877717ea))))) (q (q (q (q (w 0x1dd445180bd1126 0x105424347778fae 0xea402a84d717c6 0x325a4dcc3ed07e6) (w 0x2cb42e085b10752 0x1ddc45089b906f6 0x152405e88971382 0x2edc3c389e70eae)) (q (w 0x1dde23188ab1146 0x1eec31f8c8b0c09 0x1ddc24484a31016 0x152405e88971136) (w 0x1e9c3ba89e70eae 0x22a445588a30fae 0xf0425684668eef 0x228444a83ed076e))) (q (q (w 0x119e2318c411016 0x119c1c28a47141d 0x118c05e88971382 0x181431f872c88cf) (w 0x119c2448193082a 0x2f444b877709aa 0x1f5c3d387750a92 0x64e45488ab1146)) (q (w 0x64c44c879f0f8d 0x1caa0c9c8a9114a 0x1c7c0c9446786a2 0x64e197889d189e) (w 0x15b2197c24b193d 0x15aa38fc589031e 0x6a2395c5e906ce 0x1ec4313472d8056)))) (q (q (q (w 0xf5c59547778e46 0x64e43d81928f77 0x1f1e14384450eed 0x19fa4dcc3c307e1) (w 0x17d23e3c6850f8e 0x16544ec8a0f87b2 0x2cae1ac8be6948f 0xe0c4ec8c1d07e5)) (q (w 0xd641af84c8967f 0x2ebe02c81428993 0xf644314bc987ea 0x2f8e4ee814290c7) (w 0x2cb2507ca0f1841 0xe7c610486390c6 0xd643348667183e 0x30762eb85f897cf))) (q (q (w 0x193259ec3d71679 0x1bfc13549d193a2 0x1ec639187b09847 0x15aa61ec5951969) (w 0x104c4534c418732 0x64c2778caa989f 0xfca0c9c89d115a 0x113421b4c6b811a)) (q (w 0x64e64881929903 0x322e2ba83a313b5 0x1eaa648c7b70c8d 0xd9c6354c97943e) (w 0x1674175865c993f 0x32ae1be8cd49953 0x193265fc1bf0351 0x26f44d4871318a6))))))))) (q (q (q (q (q (q (q (q (w 0x107c2394c538fae 0x33be20f846e99ab 0x2b762b58add0b61 0x29225fac61917e9) (w 0x15040c94cfd8c32 0x2bf64de8afc99ff 0xe74680cb1907e5 0x33fc28a88750a86)) (q (w 0x33fe05e88970326 0x340e26b8a7508ed 0x2fd23edc7db19dd 0x12c41c188ab165a) (w 0x228405e88970326 0x1f6c44c4bf58912 0x1f0c1ee836717ea 0x1504244852306b2))) (q (q (w 0x225c0c98cf90a86 0x33fc456889b017a 0x1f6e27083ec8f87 0x64c2848875073a) (w 0x15043e180bd112e 0x1f0e0c985430326 0x1f0e3e1887b1151 0x2a0a43acb190289)) (q (w 0x19843e14bf58982 0x228454187c299ff 0x307a682c193112a 0x34141ac8d07873a) (w 0x2f605e889719fe 0xd641ce8cb1183d 0x9ac38187269963 0x1a3634686568e07)))) (q (q (q (w 0x28040c980bd0a85 0x196a05ec1930f86 0x116c1b241938c6a 0x33fe355889c8f87) (w 0x3416456869f0179 0x22545facbf50a85 0x22aa44accff1142 0x2f444a80bd0d4a)) (q (w 0xf742fa40bd9a0a 0x115c31d489586ca 0x341614d865899ff 0x329a684c2770575) (w 0x36c0a24ca78a06 0x1074150826a9a17 0x1bec2a586050c0e 0x31f435e86b50ede))) (q (q (w 0xe8c0e585a68543 0x18943118c7c9a1b 0x16342c582a09a1f 0x191c4dd83130622) (w 0x1a0c39e867f0c96 0x1d7c3d186930c32 0x1d8c4d4876114b6 0xc4624988988543)) (q (w 0x22d2189c02f02d1 0xe142424d11880a 0x1ad437381da9a27 0x345e20188b49a2b) (w 0x7f41e984470505 0x7f609481270372 0x1f9a141c4b30909 0x286404583d3880a))))) (q (q (q (q (w 0xb6c4644447911e 0x346602b816a9433 0x231268dc30f1195 0x163463e4d179a2e) (w 0x43442c4d1d8b16 0x348604a83f09a3f 0x348e16a83090669 0xc2419a82850d05)) (q (w 0x145428883649a4b 0x34a61e885d49a4f 0x34ae11e823f02e5 0x9c0e681d10cb9) (w 0x22fc0078858839b 0x144c68d88329a5b 0x18643024d1b8a2a 0xac1168cbe9a5f))) (q (q (w 0x34b60058d2c997f 0x8d2043c087046d 0x2541fa4d3184aa 0x34d622684329a67) (w 0x34de58581ad0471 0x29da69cc5411175 0x2c9a53bccef083e 0x2b8c11c4b2788aa)) (q (w 0x333c5994d3b846e 0x34fe0cd85769a7b 0x50a6a0c5bb0bf1 0x2741f94d43821e) (w 0x2b1e5258ac69a8b 0x289629d8a2509ad 0x1be61b786f9188d 0x306620f8c19188d)))) (q (q (q (w 0x29d626e8a7508dd 0x13426a3c11910b1 0x18a2266c4cd06b6 0x22fc69644d18f62) (w 0x2bc0e480268c53 0x160c4d547b18156 0x270c2b749ab848a 0x270e16d85830c9a)) (q (w 0x1212696c1c50359 0x2cb26a4c145005a 0x1a744e04d4b87ba 0x4cc109806c9a9b) (w 0x336c32b42138262 0x1e963d2860499b7 0x12126a7c29104e9 0x9542fc4d518626))) (q (q (w 0x355636282229aa7 0x1212382c7050671 0xe145988d579902 0x27c407188729663) (w 0x5140a1811d0232 0x15c69d4d5991ae 0xe0c69b4d5b8472 0x50c02c805716a2)) (q (w 0x357e1ce838c9abb 0x1fd26b0c4870906 0x68c15f4d63880e 0x5ac0b482389acb) (w 0xd1c1a48b509acf 0x1c16165870496a3 0x21ba5e4c0931791 0x2c3c0a24d6981c6)))))) (q (q (q (q (q (w 0xe0c5e48d691ad7 0x6a2568c9f115a2 0x35b62ba857f038a 0x35aa6b7c3d907e1) (w 0x27c4165881901ba 0x50c53588d49ae3 0x11ec5d44abf957e 0x2afc0ac88189ae7)) (q (w 0x35c46b580e301ba 0x2b44589893f13e2 0x27c40728d6a957f 0x27c455f88b893e3) (w 0x2afe071814493e3 0x27c42928b0f1ab1 0x26be0aa89ae93e3 0x31da568c11b10e5))) (q (q (w 0x19c446b4b0f8132 0x26455b4b1393e2 0x35ae1c1857e9ab3 0x50a6b8c3670ae1) (w 0x47442e4d758236 0x19c44e34d778286 0xe0c6b649c793e2 0x24c04c885c9af3)) (q (w 0x14a446889f10ce2 0x14a64f886711626 0x51408d80e31aed 0x27c44e385290286) (w 0x70413b82bc8a53 0x271e66281ab02fa 0x1fa24f8cd57090d 0x2abc4b84b13848e)))) (q (q (q (w 0xcfc23383769aef 0x119e122870486ef 0x18226bdc5810ad9 0x1b141104d7d95b2) (w 0x158c65a89629aff 0x9146044d818ac2 0x15942fa89689813 0x1e1c3b94d838ac6)) (q (w 0x357a6c2c5710b6e 0x357e2438483005a 0x33126bdcd7b0cb1 0x15fa6c3c9c70056) (w 0x19226c4c02b005a 0x104c3ae4d8b8c32 0x363e0708a169b1b 0x51a6c8c00901d1))) (q (q (w 0x3840b64d939b1e 0x15fa6cac2bf0576 0x6444aa4d978aae 0x30841cf83f29b33) (w 0x36762ca85769b37 0x1a5434880d30e09 0x364437470582aa 0x36862a185289b3f)) (q (w 0x36846d1c8831735 0x5126d2c8f30a52 0x1bd41128da780e2 0x53c18783370e26) (w 0x253c6cf8da5107e 0x1a4438288191466 0x23cc52185290d2a 0x367c0a246f58a56))))) (q (q (q (q (w 0x2b2c4374da5811a 0x1fcc0468ba916da 0x1bd62958b6d0dea 0x2c41f981d1004d) (w 0x2e1c0468da50bf6 0x8ec12182450fe6 0x1bd62958b6d0dea 0x6445bf8d5916a5)) (q (w 0x2c8237acb6d0dea 0x22e46ca886f0132 0x14ac4798b6d0dea 0x36a62a485b28deb) (w 0x2d4a6d5cbf50a51 0x18644a74dad81c2 0x2df26d8c94b1b5f 0x14ac0a08db394d6))) (q (q (w 0x2db46d681450132 0x50404c8db29b6b 0x2df26d9cb6d028a 0x19ac6cb4db78cde) (w 0x36dc4378b7d070e 0x1c140c4819116fe 0x90c6d98d9f1706 0x290429588f316da)) (q (w 0x1ec41f743879b6a 0xbc459983d707be 0x2346d285430a82 0x290c29483870fe6) (w 0x1bd429588f316da 0x150429442f19b6a 0x1bd60c48b34870f 0x2a42382c3d7078d)))) (q (q (q (w 0xe745484a41873e 0x2df60498bae966b 0x2dfe04983f116da 0x50a178cb6d05e2) (w 0xc44374d97821a 0x5140a183f313ba 0xbc451b852b146a 0xbec16042f196da)) (q (w 0x30c0934a378472 0x152430340c3820e 0x36962cf85f49b3f 0x23446d9c4070fd1) (w 0x1bde37b82269b6b 0x22ea528c19114a1 0xc3c4204d999b32 0x36ee201895f1b73))) (q (q (w 0x5026dec4031239 0x1aa44c64dbf821e 0x370e12285f09b83 0x37160ec86b90de5) (w 0x25b4007800b0e75 0x3c005885c9b8f 0x25c0a24dc991b6 0x22426e6c0d91b97)) (q (w 0x5a41194dcf864e 0x61c007800b02d6 0x374e2488ba49ba3 0x8d4119805118d9) (w 0x2e9620f8ba498db 0x23446eac4050fd1 0x37661d788de9baf 0x9d6181866b04e9))))))) (q (q (q (q (q (q (w 0x137e26f844f086d 0x53c27c8c5b163d 0x9546364c5b861e 0x377601581449bb7) (w 0x377e048809702f1 0x8dc0ef809702d5 0x5026f0c2550466 0x214c3254de381b6)) (q (w 0x379e656838a9bcb 0x7060e381c10465 0x374e349841f1ba5 0x34ea6f4c9cd0ea9) (w 0x24926f5c23903c2 0x177c6a94ded880a 0x37c604b81469bdf 0x225a6f9c4051139))) (q (q (w 0x28740a14bad975a 0xc940a080db01b2 0x37346a34df58646 0x37d419189b5115e) (w 0x2bee2028afa9bef 0x37e627784f110a1 0x23843f4841311ad 0x37f608c8dd69bf7)) (q (w 0x37f4009840510cd 0x235c08c88729bfb 0x380620987e89bff 0x342c6fb4e0391c2) (w 0x381e6f788e09c0b 0x2452704c4070eb9 0x243424486bf0cca 0x19ac065876701fa)))) (q (q (q (w 0xd5c535810f0076 0x5dc3bf885d06a6 0x381404b80910116 0xb7c6fa82c30d26) (w 0x37dc06d82e305ce 0x1afc33288ac9c17 0x33e406580fd0912 0x22a441888ab0586)) (q (w 0x383e3ad8d5e9c1b 0x1f945b48e0d1be5 0x84042802b112e 0x36c16f86930132) (w 0x2fe444d8df705ce 0x27cc08781191546 0x381470583251bea 0x37ce04b8aa497f3))) (q (q (w 0xc9461980db1b95 0x61c6e4811914ce 0xb8c16f8df517f2 0x47a171cdf701b6) (w 0x3940a244318862 0x2fe60728aa494cf 0x25226fac4031075 0x20126fbc9190806)) (q (w 0x2062702c84f0946 0x2fe2705c94d0946 0x2382602c0e5180a 0x30140a04e0d9b6a) (w 0x2272708c0e5180b 0x27ca627c7e5189e 0x384e0728e111b96 0x385646b84f11069))))) (q (q (q (q (w 0x2a0a70bc5d70bed 0x2d1270cc543095e 0x384c4f74e1b9106 0x22c04880129c27) (w 0xcc6ab4e1d812e 0x100c3fe4e1f9652 0x388e0718df09c43 0xd9c62ccc590ea9)) (q (w 0x2a945394e2589ae 0x38a60d082c09c4f 0x85c04b83231439 0x50c0718a72943b) (w 0x512539ca1d028a 0x5026f9c0e51be6 0x29cc0728df30232 0xc946194a739c26))) (q (q (w 0x37ce17c81409867 0xc0c08c8e1f1549 0x26d415880e51be6 0x384c335867114e6) (w 0x1fc0428aa48563 0x355c7074df381ca 0x4745528099005a 0xac45b481410232)) (q (w 0x384c53989b501ca 0x29cc4da80e5028a 0xc045398c848563 0x51a158ce130562) (w 0xfa2539c0e3005a 0x1fca417c695105e 0x2002642c919080a 0x253a707c927080a)))) (q (q (q (w 0x387e6fc883f0a06 0x2492715c4051231 0x302c4bf4b17962e 0x156c30c861d1116) (w 0x38be30c89829c5b 0x38c640186190ffd 0x38ce34a86931bc9 0x22624f8c66b13e1)) (q (w 0x335271ac8b7064e 0x152446047438e86 0x1a5462c84da9c6f 0x1a543498bd498b3) (w 0x38e6180823897ab 0x203271dc1190285 0x28740a14e3d8646 0x3a40a04e3f936a))) (q (q (w 0x390e20f8bd49c83 0x351c0a2802f1c71 0x26d450e8323136a 0xbc36f4a1d9c7e) (w 0x246c6b189589c7f 0x391620287f09ac7 0x2bee57d8e210fdd 0xc8c45c4d639ac6)) (q (w 0x391e19188ca9c43 0x148a724c3230fcd 0x2aca725c35906b6 0x392c2a04ab39c3e) (w 0x2f162748bc49c9b 0x393e6c481a5046d 0x3946014802f046d 0x16fe2df86670aa9)))))) (q (q (q (q (q (w 0x196432d83a317d9 0xd6c5f6865c9ca7 0x2fb6729863b08ae 0x6e414083cf171d) (w 0x17c4340867f03f6 0x160c2f84b8f8d36 0x17da72bc2451cab 0x16842fd4e598b2a)) (q (w 0x397612b85fa9cb7 0x18d434782930cb1 0x39861d784da9cbf 0x169a3d2c7a50ad5) (w 0x19540e78e638746 0x399e2ce85769ccb 0x1ad2526c4991499 0xf5c60f46fb8df6))) (q (q (w 0x28a2734c38f1522 0xc743474a298d56 0xb2c6084e6b990e 0x1f62736c1590d56) (w 0x340a4e6c549139a 0x1e7c44e4e6f883e 0x239424c880e8f3f 0x202424c877e9ce3)) (q (w 0x85610a85f89ce7 0x25c07081a10069 0x39d60b48d94806b 0x39de24884991035) (w 0x39dc414849312b9 0x24b425188169cef 0x39ee1d48aec9cf3 0x24ea73ec11b02d1)))) (q (q (q (w 0xaea73cce771cf2 0x2a9450b4e7f8522 0x14241de84e69d03 0x255c2498822877b) (w 0x209c249895a9d07 0x3a1e20188249d0b 0x3572744c0530465 0x3a2411b4d5d812a)) (q (w 0x3a2e5cd85429d13 0x107c66a8c970c15 0x72c0e28236992f 0x27dc08c8e809d1b) (w 0xd646cd4e8f81ca 0xd641e383f09b37 0x2ab60488aac9d23 0x3a4e244865d1cf1))) (q (q (w 0x137274ac3231169 0x1a541d785491bd2 0x37a433789049bd3 0x2434394841f06de) (w 0x23ac6a3866b0346 0x5a450b832316a2 0x41408c8a6b1c4e 0xc8c45b4e278312)) (q (w 0x3a6628685409d2f 0x2c9a74dc5151d15 0x2d9445b8e9d895e 0x22fc45983e30a5e) (w 0x36442c4e9f8a52 0xd641af84ca9d43 0x155e1a685569d47 0xc4a178c46305e1))))) (q (q (q (q (w 0x11e469a43138696 0x17962b285e49d4b 0x1eea6c7c0e51b1d 0xd2c59e47bb8692) (w 0x3a8606d8ea0967b 0x2c7a573c69915cd 0x14ac66a4b1f8d36 0x3a9e06c8c7499ab)) (q (w 0x311a754c0e71c51 0xd7466f4c478a5a 0x348e34c8d2299bf 0x395a6c9c9f71b25) (w 0x1aac64a4e578d42 0x1afe34c86be992b 0x1dda214c3430851 0xd041da47778abe))) (q (q (w 0x34629680d0876b 0x37126aec0091ab9 0xc8c6044dc582c6 0x394e5578e529813) (w 0x274a735c1831cd5 0x1a645c549d38d42 0x1e8629687a09717 0x288260ac3591829)) (q (w 0x1a7c5614a218d36 0x31f62ae8c7c9587 0x29d260cc52d1831 0x14ac6814a758a56) (w 0x34762ad8d1c9a07 0x343a692c69f1a49 0x156c6054d0f8aba 0x270e35289c29817)))) (q (q (q (w 0x39b262dc6a918b5 0x186c7164e6d8646 0x119e19284669c5b 0x2f0a4d5c3251355) (w 0x14bc6264bc38d56 0x21de34c8876989b 0x2e72618c6a51861 0x61c43f4b9d8d4a)) (q (w 0x30fe2938c3e90ff 0x1742677c52b19dd 0x19c44f84eab896a 0x1cf6350873c93e3) (w 0x2a4a604c6a91811 0x14ac53b4a938a5a 0x1be629786f894ef 0x39ba62dc25118b5))) (q (q (w 0x14bc6384e6f8a56 0x119e354846698e3 0x1f524d5c6a91355 0xa462b47d58d56) (w 0x3ab60d08cc498af 0x2baa757c30f1585 0x8044e44aeb80e2 0x3ac62a4856c9393)) (q (w 0x34b2759c009023d 0x200a2b9c0330ae6 0x20ea75ac929080a 0x7c275bc7e1080a) (w 0x3ae61198e890416 0x150a75dc3591591 0xdbc2b74ebd9666 0x374e2778dd29d7f)))))))) (q (q (q (q (q (q (q (w 0x3b062b185650bed 0x3b0e494836f12fd 0xafa762c38d0909 0x3aec2d24ec78052) (w 0x1a543498ca68b4b 0x3a467488a90994f 0x16c1f84ebb9a8a 0x31b602b8c6c9d93)) (q (w 0x169e2bb8cad0b4d 0x3b2e3fc8407123d 0x11d2766c405124d 0x1a4c1b78583158e) (w 0x1eec2a04ac78d2a 0x25fc2c189929d9f 0x36366c68e1c9da3 0x1642769c08b0289))) (q (q (w 0x13c0554ed59886 0x165432c4ed796c6 0x3946c389f69db3 0xdd41b68b989db7) (w 0x3b7e0d081689dbb 0x3846b34ee19b2a 0x3b9620f8a749dc7 0xaf2773c09b1595)) (q (w 0x263a774c6590522 0x1dfa775c97b0b06 0x3bb64b8800b001e 0x3b826f3cde70afd) (w 0x363c5384eef96a2 0x24b2778c00d142e 0x256c779c93f19aa 0x24e430c893c9deb)))) (q (q (q (w 0x3be65768de69def 0xaf277dc3af0b6d 0x128c7194efd8562 0x214e429864c9dff) (w 0x8ca780c5df0bf1 0xe9c01e4f0383c2 0x1cec6e98a2c9e0b 0x3c1e06f82bc9ba7)) (q (w 0x2cba784c41f0c09 0x18644ba4f0b8a2a 0x371a786c97112da 0x3c3bf8a2d0c32) (w 0x2492787cf0d0016 0x2624788c7ff080e 0x2c007816e9e27 0x9bc43f4f158ac2))) (q (q (w 0x3c66228863a9e2f 0x3c6e4c686191311 0x3c7642684f91295 0x12c78fc1f719c5) (w 0x1b743874f2182c6 0x3c8e30c88c88e1f 0x131a792c5490ed5 0x8ac1f844c7969a)) (q (w 0x2d362c186488457 0xc0a793c2590469 0x14ea794c31704de 0x103c68742a18542) (w 0x3cae01882be9a1f 0xbc0ce8f170579 0x3cb619787269e2f 0x3352797c3f90e4d))))) (q (q (q (q (w 0xac7634f318932 0x9cc137863a9d8f 0x3cce0d082388c77 0x3132089c1131e51) (w 0x8a42fd4c4d883e 0x16962d285fa9e53 0x2b9a79ac1a30575 0x2b9a5ddc6991776)) (q (w 0x17ea503c53b140e 0x33fc32e4f378b32 0x359279dc6591e73 0x16c77c4f3d81ca) (w 0x379c04e8a951a76 0x3be62ab8cc70346 0x3cfe17082e51e29 0x3d0664d84511781))) (q (q (w 0x3d0e4f3873507d1 0xfc47a2c0931011 0x2e0c25787bb15de 0x20227a3c81f16ce) (w 0x131c1f983c10132 0x3d2640b852f102a 0x35641c18f4507e5 0xd941be87da9e8b)) (q (w 0x3d145c185070a12 0xdf62948813103e 0xdf46d0839d1e91 0x204c40f850706ca) (w 0x14a21bec5290a12 0x204c40f837d168e 0xdf47a3854286fb 0x2cbc6d0437d8a52)))) (q (q (q (w 0x14a440f8b670a12 0x205429788171026 0x38c404437d86fa 0x2d1e07088088fb7) (w 0x2c40f800f1011 0x2c3cc4b83903e 0x5aa7a2c965001e 0x2c4334f478016)) (q (w 0x22d27a4c91d001e 0x2f27a5c91f0322 0x15246264f4d93e6 0x158c2b285f4989b) (w 0x19627a8c00f1e9f 0x15244a24f538c5a 0x246c1d7893e9eab 0x3d662ca8cc29eaf))) (q (q (w 0x27027adc0771249 0x203c7aec6a30946 0x209a7afc52911ae 0x3d76294895b1eba) (w 0x1d9c43984f110dd 0x3c00588729ec3 0x1d9c0a880129ec7 0x3d9e007800b1ecb)) (q (w 0x3da60a8814d0fbd 0x2401581f10469 0x3db600780129ed7 0x1ca27b1c9531ec5) (w 0x3dbe4b1800f0016 0x25f26bfcd7f0d2d 0x2b4a7b8c8c90322 0x25c11c4f73879e)))))) (q (q (q (q (q (w 0x3dde01481409eeb 0x2a227bcc245066d 0x195a7bdca290c6a 0x262a7bec5670ac6) (w 0x2e6a7bfc6a90d4a 0x24c441e851511de 0xb346084f818966 0x3e0e5568ee09823)) (q (w 0x3c9a7c2ce891b29 0x60459b4f878116 0x3e2627d8722966f 0x1eca612c3091849) (w 0x10c0ed4f8b865e 0x13fc27d87269f1b 0xa147c586269f1f 0x3e4661286809f17))) (q (q (w 0x3e361108f8d0449 0x342227fc4ff1f11 0x640cb4f898bfe 0x350a0cbc2210446) (w 0xb1c35e4f938116 0x43c62a42c7859e 0x3e5e05f84289f2b 0x19062f886410d01)) (q (w 0x65e35a86e3032d 0x3cfa371c6fb04d5 0x22455b41e183c2 0x1bee04581428113) (w 0x8d255bcb070b65 0x36246f34f3f812a 0x3e6e0868b629f33 0xb027cec3c10625)))) (q (q (q (w 0x329a6c9cd93045e 0x131432d4ca7829a 0x399e0cd8e669f3f 0x3e8658387d30b65) (w 0x3e8e12b82550d6d 0x24da7d2c8831d15 0x1ecc3134fa78806 0x3eae0828a5e9f53)) (q (w 0x351273dce7b1745 0x8e469b8fad8066 0x3ec611d8e509f5f 0x245a63dcc7b0559) (w 0x101448b4fb3880e 0x165e2cb85fa9f6b 0x1502696c02b1a59 0x11043154fb78a2e))) (q (q (w 0x3ee603882348c57 0x4e27ddc76f0a95 0x198c5b6445988b2 0x3efe3508b4c9f7b) (w 0x15b42b883950b25 0x3f0e2ec8bfe9f83 0x17e455883dd06c9 0x3f1e65e83649f8b)) (q (w 0x3af27e4c4ef0d05 0x3af27e5c5410a12 0x3f3e2a08fcd8a2a 0x2fac5734fd1907a) (w 0x181c315860a9fa7 0x152c30e86068c57 0x16427eac76d02e6 0x7ec10085f10732))))) (q (q (q (q (w 0x3f1622a8fc48b23 0x2eac7ebc085142d 0x1d342524fd9827a 0x178466844a586a2) (w 0x5b23a6c5f90bf6 0x359415d8e891ca2 0xa445f64cd18346 0x15243054fdb9ca6)) (q (w 0x3a240f882329fbb 0x168c1d1865a9fbf 0x2f627f0cce10c6a 0x323c2ea4bd9839e) (w 0x3f8e11d8c1c991f 0x16da3cbc7970ba9 0x3f962a48bb70f0e 0x3f9e35e87831f81))) (q (q (w 0xa3614682930575 0x300a7f4c0db1da5 0x6646844c038b02 0x213430c88509fd7) (w 0x3fbe16688329fdb 0x2b82766c4911d99 0x1f0445c4ff1883e 0x264c277894c9fe7)) (q (w 0x2bde1218af69feb 0x14ea7fbc0490769 0xd0c23b4ecd9d9a 0x93419c4ff9867e) (w 0x3ff611d8e5a9ff7 0x262218ac70f0629 0xc3c41d470f8806 0x40061b78af09fff)))) (q (q (q (w 0x8e2801c25d1cb5 0x185c76c409b8136 0x14ec2488800a00b 0x140c75a4ecd9d9a) (w 0x402676690079d6e 0x1ffa01dc3a70075 0x15f21d3c925080a 0x116c31d500b8b3a)) (q (w 0x26f438982f288b7 0x14ec2778e2aa01b 0x1f9c16587de9c57 0x31162778c44a01f) (w 0x94e0ee82530469 0x28665728a191019 0x202a7f9cff31195 0x9143e85011864a))) (q (q (w 0x61c0078f46a027 0x18d4174865a9e8f 0x405e0df8cc2a02b 0x273280cc36719dd) (w 0x3ada80dc19106de 0x1f9a766cecd09e2 0x90c80ec801059a 0x2e9a80fc337066a)) (q (w 0x22722dec05b0b7a 0xc945514ba7864a 0x22a462388a2a043 0x32a811c89b112e) (w 0xebc5d140cb88be 0x200c27787f2a04b 0x2632814c405204f 0x1c9a815c84b061e))))))) (q (q (q (q (q (q (w 0x240a280c50109fa 0x40b61a188f11526 0x2eea817c6ab1259 0x67c6845031861e) (w 0x157c2ad86469a13 0x40d60df85f6a067 0xce40c482c3057d 0x165432e5037844a)) (q (w 0xd341a38574a073 0x40f62ab8576a077 0x2edc3a883cb09b5 0x1a409a503f89da) (w 0xe601c80aaa083 0x410e19a89e32055 0x3db2822cc251f1d 0xc748204f6d8016))) (q (q (w 0x411e06380faa083 0x4ce063831b0265 0x3fda824c6351db1 0xd1c6b64ff78796) (w 0x3c1a825c34d001a 0x3e3a826c2df04e2 0x122466a504f87fa 0x1a941228c10a0a3)) (q (w 0x415612e8f36a0a7 0x404a142c2850d01 0x1b4408550138d52 0x56c3f046b38d66) (w 0x100c47046d182a6 0x136c37e84d8a0af 0xba4318865a8dfb 0x416e0c88ebea0b3)))) (q (q (q (w 0x1aac16684910c99 0x417e1b78570a0bb 0x4f2830c0110e51 0x418e06c813d810a) (w 0x213a58acb150cb9 0xb344934fef9fde 0xb347765065916a 0x2c3b350678c52)) (q (w 0x415c4685069801e 0x41b60868baaa0d7 0x41be007800b0eb9 0x251a012c1c30049) (w 0x3c020e1c98709de 0x18c476c5071841a 0x41d62018866a0e7 0x1fc030825b015d))) (q (q (w 0x41e62ee8bfea0ef 0x2b7e1b7854915bd 0x3d1a83dc3671ad9 0x6447584205840a) (w 0x26045a68984a0fb 0x2d34472507f92ee 0x416a840c8dd11c2 0x2ee475b50838b06)) (q (w 0x2c4c47050859d6a 0x263420388029627 0x2c43750879252 0x25a48375089801e) (w 0x422e1b78978a0df 0x423640a84a3124d 0x2392844c9432111 0x128c3ef508f8946))))) (q (q (q (q (w 0x14ec84684051002 0x64e1708192a11b 0x1f827b6c7f71ed9 0x3da67b4880502ae) (w 0x42465c1814d20d1 0x424e41584a31325 0x3ad2847d08f101d 0x424a84ac53b09de)) (q (w 0x425e84a908d09de 0x42445c1814d1089 0x24ec77b86829707 0x11740645091927a) (w 0x132a064c12f026a 0x17a432341358c6e 0x11763eb89a9177a 0xf3c4d4844909a1))) (q (q (w 0x1f5c2c189d3081e 0xcc6b044d19382 0x38aa84cc2bf090e 0x425c813894f1c16) (w 0x1840564e0ba11a 0x38ae645848480c3 0x42364c68b8b1311 0x38ae1c18d811c55)) (q (w 0x2ff464e8f9d13b1 0xe0c6c08c8b13b6 0x1c9a7cec5a70ad2 0x425e204840f093a) (w 0x271a715c5691c55 0x426e2428cc50066 0x15d2684c17d1a11 0x42344c5509d8ac6)))) (q (q (q (w 0x1ff471889baa11b 0x12124e2c801138a 0x2c5aa509f8706 0x2c0b450a190fe) (w 0x2352851c00f030e 0x11ec5c44e159c2a 0x104c3fb50a58062 0x1864277845ca14f)) (q (w 0x20a441288271032 0x184c241445d9056 0x2f3a854c0df1e0e 0x170c71750ab84ee) (w 0x42b62e18bbc9c5f 0x24da834c84520d1 0x24d2857c8250926 0x43453050b19d06))) (q (q (w 0x203c24988d2a167 0x4347638e74a16b 0x2bea85bc141028a 0x38473a50b98126) (w 0x1fc6ba50b7a16e 0x39d40d38d949aeb 0x42f60708c74a177 0x299a85fc61913a5)) (q (w 0x14408f50c19be6 0x502861c141028a 0x361c0a250c5821a 0x43267cd885ca18f) (w 0x1cec6c7874310dd 0x3d6c3ff50cb819a 0x3c160e88f049eb7 0x2f9a065c29d0195)))))) (q (q (q (q (q (w 0x39477e4be78cbe 0x1f6e06e87da9dfb 0x3bc25a3c0db168d 0x118c7474ef18022) (w 0x30561aa8c149d1f 0x3ba2595c3551655 0x1aa44f14ee985c2 0x39563508e5493c7)) (q (w 0x3b52179c32505e5 0x58c6714ed58ab6 0x3c7e0b18f1e99c7 0x294257bc32515ed) (w 0xc9c8294a51864e 0x323e2ae8c8ea0a7 0x1642608c3231821 0x60c3a6417182e2))) (q (q (w 0x1d3634e8c448b23 0x406a3a1c5250e85 0x2abc5f64c458a5e 0x3d0e2968f4297db) (w 0x40227edcaaf1fb5 0xc944f145278a4e 0x3f2634e8fc893c7 0x2bda730c52d1cc1)) (q (w 0x14ac64b4af78d4a 0x30463528c108a57 0x164264bcec11f89 0x14943a6459184b6) (w 0x1d361938c448a4b 0x2c5a37ec52d0df9 0x31167198e31080a 0x27127e2c0e102d5)))) (q (q (q (w 0x24c0b649c58826 0x27164d489c4a013 0xcfc4858cef11d9 0x315c0168d56a037) (w 0x43361058f469aaf 0x3d8450b8ba50e75 0x464082853114d6 0x1447638aa4974b)) (q (w 0x433e0728141028a 0x16aa868c5c312ad 0x23422d5c75115b2 0x3ecc49b50d386de) (w 0x16545884fb38fe2 0x43567cd88729623 0x133a86bc5490a55 0x234a86cc54317f6))) (q (q (w 0x13e441a50db9ce2 0x15427350dd91aa 0x27445c58ed0a1bf 0x144422c853e9da3) (w 0x257c5598bba88b3 0x3a2a288c95d12b6 0x2512745c5410a12 0x438623a8cd506de)) (q (w 0x2dac2a18d0721b1 0x3fe67fc88ec9a0f 0x169a871c1691bcd 0x124446b50e58346) (w 0x1c61150e791a6 0x27447688eea800f 0x24cc24c88209847 0x43a630c882a9da3))))) (q (q (q (q (w 0x2a7e0d18a9f19a1 0x202c4188619194d 0x22a405e88ad113a 0x16962d285f8994f) (w 0x4232875c0951371 0x124449e4c239846 0x13444bf50ed92be 0x43c610a85a4a1df)) (q (w 0x1694879c1c51fbd 0x214c46b50f58bf6 0x7c1bb485391ca 0x24474743778ada) (w 0xac415f8ee10342 0x43de2318ef101ca 0x43e61a3835717e1 0x3c3c32485831edd))) (q (q (w 0x12c67150fba0de 0x43fe1388efca1fb 0x16fa702ce051081 0x5f47f5422b8456) (w 0x31f663e8b8e8b7f 0x35ac71581c51f39 0x10c462b4e2b996a 0x5140288e8100a2)) (q (w 0x10c623180e50282 0x320a7cece0910cd 0x14247e34c838912 0x21ca7e3c66d0a0e) (w 0x25e27f5c75d20ea 0x12444ac50759d96 0x2392880c98b126e 0x1bd42b85103a1ce)))) (q (q (q (w 0x121420a83670c16 0x140c15046f58906 0x441615890ce8543 0x43e2883c1dd1e8d) (w 0x1f5a87cc3530696 0x152437a49c5938a 0x237485f88e28deb 0x3a22884c8e711c2)) (q (w 0x160c6c5510b8332 0x424c4d287b7104e 0x308c4de84a31342 0x443616d89aa9b17) (w 0x19c422e82db1845 0x313a22ec5311cf2 0x329a627c531064a 0x313c7cd83251536))) (q (q (w 0x1174653d0210a62 0x209a22ec5311cf2 0x20944158821217e 0x11744f98c2305b6) (w 0x38ea22ec5311cf2 0x2b9c4134c238122 0x38ee16d83291056 0x38725d2c10f1749)) (q (w 0x564404510f82b6 0x444688781430232 0x11740a180911b19 0x363408e8ba49b1b) (w 0x117488885311cf2 0x209c30c89ba88bb 0x1edc412882b1042 0xa8486488349377)))))))))) (q (q (q (q (q (q (q (w 0x233442d88e31bf6 0x39e447388e111b2 0x26ea150c45d0a62 0x26ee6c589bd05b6) (w 0xa8615085311cf2 0xa846c6c159101d 0x273c5b442a188ba 0x19ac150445d84e6)) (q (w 0x2da633488d4939f 0xb6c2c1885309de 0x239c47088dd101e 0x244c87748538a62) (w 0x3a4674883f2a227 0x39e415089cf10a5 0x19ac6c649cf8a62 0xa8615089cf222b))) (q (q (w 0x43dc80884a3194d 0x14c44dd49cf8542 0x208c2e18b8e9377 0x26944cd899d103a) (w 0x128c24d89a12126 0x1f143ba86450c86 0x1f5c6c589bb0f36 0x273c3378531137a)) (q (w 0x423c4dd46438cd6 0x363442949a1a20a 0xb6c57e4853a11e 0x26824ddc9451032) (w 0xa8632182a110a6 0x408408c8bab189d 0x38740a2464381b6 0x214e32180db0826)))) (q (q (q (w 0x36c4d0ca6f0eb9 0x190e150864310a6 0x214e06d910f0289 0x273e5d590b9028d) (w 0x28b25c7c325114d 0x313e39d8729217e 0x313c08c8bab1389 0x271632182a101b6)) (q (w 0x313e3e086711291 0x56c4258f9b0ff9 0x1d744c68c4f02a6 0x1f424e2c643138a) (w 0x3e3c27f8c251a56 0x43c6f14c4f9382 0x362e06f8e80994f 0x242c4bd8f2d1ca9))) (q (q (w 0x18647178409110a 0x38be24f849b0abe 0x160c43bc5c310ed 0x260a796c933126a) (w 0x1cf243bceeb10ee 0xce483f832f1f1e 0x15641318f070586 0x18143048167068a)) (q (w 0x37c241841510ee 0x12246918e2f1e5a 0x1e6c389849f0922 0x2b644de87c50f6e) (w 0x37c37a4877976e 0x25fc4c890ed130e 0x1224298866f10ee 0x1f5c3ba8bb715b2))))) (q (q (q (q (w 0x105467346f58a72 0x19bc06f84831302 0x25e478d89892202 0x190c4e284890dea) (w 0x190e33582a10a62 0x1bd632189f32211 0x124446980df2135 0x190c15086f50912)) (q (w 0x36c7698e008deb 0x32947e4487791c2 0x21dc37a49c589de 0x37ea37ac2a10c86) (w 0x27cc652c0db1da6 0x395c46e4ce78a62 0x1edc81991130cfa 0x26f480989c10f36))) (q (q (w 0x343c72a467d8bfe 0x160c4cd899d13a6 0x1f5c3ba89bd0f36 0x1fe47cd87289a1f) (w 0x2346854dfb908e 0x343c49488031c03 0x343e57e82d90806 0x19f40a9815b1bf6)) (q (w 0x1bd46738f4d048a 0x2da233ec2a10c86 0xcc46874b698f82 0x1fe2198c15b15fa) (w 0xcc60ad83311fd2 0x2da4489897321dd 0x339c2ff867d0662 0xcc615086430dea)))) (q (q (q (w 0x19f63e086691291 0x212c3fe8f9b0eb9 0x263433e815302b6 0x190c1508ce70662) (w 0xb8c85443318dea 0xafc1978ccc8cfb 0x10242ac81890e4e 0x266c4ce856b1542)) (q (w 0x237429c8d230b06 0x26f43eb87130eea 0x12141b3849f0936 0x124446980df0912) (w 0x62430982c096d3 0x25fc3eb87751542 0x120c242836716d2 0x1244469867d01be))) (q (q (w 0x190c37a83310912 0xa8632188e10542 0x2d446b343318cca 0x36c5378a168c87) (w 0x43dc29884911cf2 0x1bd642991108cfb 0x62411c805b02d5 0x351457683671386)) (q (w 0x380c045840311a2 0x329446e88cf101e 0x270e19889f30a62 0x27cc4e18877211d) (w 0x308c3ae48778662 0x21dc4708325114e 0x270e046814690ef 0x4645b4c10f0ecd)))))) (q (q (q (q (q (w 0x333608c875c994b 0x26ec50f8cd511c5 0x20442684ce793ce 0x23744d582db103a) (w 0x39e43318ce70bfe 0x19d429880e511a6 0xcc443b80bd0542 0x2722673c0db019a)) (q (w 0x267416c82d50aba 0x278c72b84091336 0x404c389879b0eea 0x27262c189bd0fae) (w 0x1f7a4e7cce7139d 0x56c0ac8de316c6 0x186c4e949cf939e 0x27242ae849b09a2))) (q (q (w 0x1dd42078e571336 0x160c4de87d70f36 0x1ca405e86751393 0x339e43b89cf0542) (w 0x343e0ac8de31011 0x234a4e7c9cf19ce 0x339e24484910906 0x2f433a89c911b9)) (q (w 0x272615088770662 0x20126fdcd8f1549 0x514717c10d01b6 0x2724775c15902a6) (w 0x20224e7c9cf00a2 0x100c56b4f2d81b6 0x564796814502b6 0x272619889c9139e)))) (q (q (q (w 0x2724198c33111c1 0x13446a2891e9393 0x3fe423a8cd506ce 0x100c3db8a1f2066) (w 0x26ea268c9bd13ce 0x234c33a84d10cc6 0x33406d8e790cca 0x14c4048814713ee)) (q (w 0x13464e488770542 0x26ee4e085311c29 0x1af43e882011ca9 0xb542248727065e) (w 0x267457e89d305b2 0x1dd43cd85831336 0x26f43db90330fae 0x124453388d2933b))) (q (q (w 0x464086811b1376 0x103c4ce49bb80a2 0x26ea4cec9c10812 0x2022268c4d110ee) (w 0x128c46989bb9b16 0x199446e899d0922 0xa8626888770542 0x5d40bc80eb05e9)) (q (w 0x118c87c89bb1cea 0x27243728d0e89a3 0x56440248778542 0x214e429810d02a6) (w 0x272437ac6f510b9 0x2724150887710a6 0x1d7408c88e08543 0xa86150833090a7))))) (q (q (q (q (w 0x262c2098b631001 0xcc6150877f0542 0x27da142c2850669 0x320c26c48778122) (w 0x26764f387571382 0xa8447281190661 0x1dfa150c2a10efe 0x3e6c3bf43318232)) (q (w 0x205c1928b9c9377 0x26a41b384751132 0x1d8c1f9871b1496 0x39e429d87690ebe) (w 0x24c0a380cd01b6 0x296481149c98a62 0x14c43cf88990a76 0x36c7ec8e448f3f))) (q (q (w 0x27042488e79122e 0x14c44e4879f064a 0x272604989e88f3f 0x34450f883b19de) (w 0x2134192849113ce 0x13c44188847107a 0x51c06d8818939f 0x438252cc093173a)) (q (w 0x287c52c891918fe 0x12444f387130f6e 0x24ac4a58325137a 0x19ac3cf89cf1136) (w 0xc945d6479f8dca 0x4de22f813694b3 0x26f43af86652129 0xa84859879e94cf)))) (q (q (q (w 0x296652c8a66975b 0x44c58582551ea1 0x29640f38091155a 0x378c73c8f9b175a) (w 0x296629882a10f3e 0x4032533c36f1249 0x9548444bad864a 0x2445568b0b0226)) (q (w 0x2eb444d4b0b83ce 0x20643f982db1616 0x1e7c7cd8de314b2 0x1134762479f8542) (w 0x357c1adc43706b6 0x21dc072809308ba 0x1e7e3cf845d93ee 0x29660b281670c15))) (q (q (w 0x181c21283d10e05 0x3bdc18485ab177a 0x1e9c5db909121da 0x23b44de87c50fae) (w 0x267a381c939125e 0x204793499f80b6 0x20fc55990309617 0x15243814c83929e)) (q (w 0x357e3e08a2c8e07 0x24e449a84ef0e05 0x126c24f90ed1266 0xa7c381cd5f0922) (w 0x107c7ee4d5f8a62 0x13443328d5e9b17 0x19bc3cf90210a62 0x22c71d8c449abf))))))) (q (q (w 0x1d840a38a5f14b6 0x28b2622c53b2196 0x19f46f18c4509de 0x19f66af879f0cca) (w 0x1994381c5310e05 0xa7c3cf866f0cfa 0x19ac3cf853109a2 0xb642c38c4e8cfb)) (w 0x18645c58d230c8e 0x26f438987d71352 0x188b 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,163424407602926079720237907974),(5,1026919682631073927),(7,1026919682631073931),(9,79174099320848),(18,126455515504777),(19,109412682498185),(26,891813343278465159),(28,761192459397087372),(29,1049431081818857606),(48,6494033116405420875912),(67,792729752825897095),(68,127007485730951),(77,932341341542989959),(94,95663820357678),(97,703177750965524787600633831443),(100,6936786505969716887692),(101,16442949781),(104,316947410474810426097557692478),(137,6899906541816393212043),(138,86322065752154),(139,1135026967227105375),(153,9335043392731394293913),(154,616568194535689516738900566168),(155,74054823978158554413744268),(158,84672462856327),(175,9262120995),(180,106663836205190),(181,106664104640646),(182,106664641511558),(183,15234842758),(184,911232676960712175905661231149),(185,14905419600110310195234),(186,106663970422918),(187,106664238858374),(188,106664775729286),(195,107214464712872),(201,1139547609419407541),(202,10846928735012546469894),(203,3367551376800435427685103380448792050972033058),(212,819750800968704134),(213,1035923583082487942),(214,1035927981128999046),(215,1035927981531652230),(224,101716571013289),(225,9298212975316300472413),(230,1121515067826962569),(236,1342097980676988938),(237,1342130966025822218),(240,75264303263144142135746731),(246,1053944579064430763),(247,1053937981860438154),(248,1053944578930204810),(249,1053944579064422538),(254,25942769225122153478127861994331950864809295323162),(258,1026919682966642856),(265,66498447057536491931697290),(266,132503836164269),(277,71335294362919492103053487),(288,13577348635934796931113),(297,842269349196734606),(309,1378131176279400466),(310,282280554021248159845097685010),(314,6936818044912748806298),(315,133053390684339),(321,1013428126947156118),(322,7708107969703015804585300550131744),(326,103916131229862),(332,8117522241875204046988),(336,614090803521052000414520320094),(344,14429921343),(355,123617129618052973334986786),(369,12416393279),(376,14630510679),(377,11806492698715896414225),(392,7895990143215137570841),(393,116009685147786),(394,307039355139001662269479469084),(399,851282596235452572),(407,15089945614031377539106),(408,1116995522328051832),(424,14499591248083033849922),(429,599232500292500700298273276038),(437,1121529912375042229),(443,487301631484064890391735115939970007236679),(444,6937391252185562137352696987500616),(446,121506236194840),(448,68916704772860842610278535),(451,1802335),(453,963883583378350214),(454,1035941177416278150),(455,8486466158039662133442),(464,136905372786864),(467,1089984369185931361),(469,2028466290842674116885172300431366),(470,13651153627726985224245),(474,262473514573395310948597170186),(478,8302021236950171861131),(482,1053955576194228362),(483,1053962173263995018),(489,819734303528837174),(531,2819502548305685706285523610517510),(532,282280555275775397087943393298),(533,6937420966373282454330931436748870),(536,1094492919434764444),(537,119861130461395),(538,133055269994707),(539,133055538430163),(540,133055538446547),(547,819733753772818478),(556,1013427026764472460),(557,9298262516566905512115),(558,569518312461386149184693952646),(563,34154183757651457591156758),(594,2434136767347830231678982132613144),(598,8412692696941886718105),(607,517250467903347459517702984790224400875586),(611,1035947225669820618),(612,1117015867454570701),(614,1117015867454570648),(616,9150593985086250631302),(623,133055739748507),(639,122408351372412926619615298),(640,123314123386407213708361757),(642,2515266406971510306941989988876316),(647,9335079445721964413122),(648,41875712504037242514240564064210632764),(655,1135030266232520860),(656,129207314800838),(658,4612208489316584243260),(659,58491143595836943550005854831098126368),(660,1835103),(661,34760233285634986286137366),(677,194620672491619),(678,194621209362531),(679,194621209395299),(681,15705358563),(682,16242229475),(683,16242262243),(697,128106460790951),(711,13282160193960348811304),(712,9187564032778806075537),(713,13282196226605859799080),(715,132506654941360),(721,1080992019110232232),(722,623996742093032377854448730280),(723,9150666051479267508390),(725,69288605738238080202272175032671887442),(734,130305953980587),(735,8929061902373466005673),(744,8929206035155875651785),(745,2515288693821595256373964144181282),(746,13429788193594314162220),(753,1135039063399415980),(754,1135037413930541228),(787,13724918087124272185396),(788,819754099772031030),(789,921139219441970303187357696050),(796,1117027414004367540),(797,9298262511619103187123),(800,63145794043468081231188187460934246448),(801,932341339663712390),(830,22655840261084124625340487567388978805626523836448),(838,9335174027911947329752),(843,237503102304318),(854,14351864145614343323654),(855,14698127502),(856,14499438098204019736582),(857,19948530528354027813552134),(858,14315123789751604543522),(859,963869287847886934),(860,14942159955973048975366),(861,15089733908562725388294),(862,15089887040847405711394),(863,37783396492986990253768733),(864,3481969),(865,2810167),(866,3547439),(867,2596457946921700691196017059119164),(871,3547417),(872,85771571437601),(873,3350811),(874,3514653),(875,3547421),(876,3350817),(877,2271889873848535090615370251567138),(878,14794739135668052885538),(879,1058448728514674830),(880,3187015),(881,247604330274331943912413085714),(882,11745312907),(883,3186987),(885,3285287),(886,3350823),(887,3219763),(890,6752296536787781427233),(891,38689094494803009225408526),(892,284757342233196325944452268046),(893,11745312913),(894,57491443542417847953778846112267059206),(897,12656157515223363279811605058732754732373328910295325091479584),(898,1053963823470960778),(899,3449143),(900,3449175),(901,3547447),(902,3350841),(903,1090003058870198351),(904,9262121027),(909,3547457),(910,14647165200672710262850),(911,13208413748962376736809),(912,3318099),(913,14942313105852063088706),(914,9262121061),(915,15052993570294320398402),(916,126453099315302),(917,13208765035231608365154),(918,819750800968704143),(921,3481935),(922,3514703),(924,1085497268139040913),(925,133050169081970),(926,114852565094406983399596124),(927,2810177),(929,2596433184796295188168745448374294),(931,12655551931824233791558),(934,316947410622438421332469669935),(935,73752592532275843088703636),(936,3416411),(939,3514715),(941,1040449725516931207),(942,131950657454192),(946,3514721),(947,85771169087516),(949,13208413754460270772294),(952,3383655),(954,3449191),(955,297140974714950986839901093940),(959,136348703965304),(962,3383659),(963,3416427),(965,264948790558054204299589271594),(971,15053101672080754704428),(972,128652122570858),(974,309521583996834513706558095408),(975,22655840261084124625340489078767645791189239316512),(976,32342381650910976496230442),(977,3383667),(978,35063091988392191936053318),(979,3449203),(984,896299898462388364),(986,15369060486),(989,1026942225639629000),(990,14429905050),(992,4612122917624927993888),(993,9039931538342447481026),(995,4237315833064303522959802078134545244209348674),(996,113809789468811),(1000,4722789855323505426464),(1001,16174678125),(1002,5050916748228279694518374726336544),(1003,230906032537662),(1004,233105055793214),(1005,118207634554904),(1006,1544791853705740358),(1009,122408203798455938494070850),(1028,83572145831960),(1047,227808473316528056540720521230),(1065,131951798304880),(1066,1121530461929537689),(1068,100064820248630),(1070,12483379334),(1073,623996742093032377857938645192),(1074,623996742093032377857938653384),(1075,113258959781966),(1077,963873134997454934),(1079,119856029548634),(1081,123154564431968),(1082,13892763694),(1083,968374536943911051),(1085,16308879406),(1087,1026919683100868776),(1089,15101173917),(1091,1094477526137757862),(1092,190773858123838),(1094,1135006073687965820),(1098,72846340947973834312057026),(1226,13429788191944845393964),(1227,95667176218673),(1228,1117024664017289336),(1229,196819561537603),(1230,35726045065102131811438679019443453978),(1231,13892935819),(1232,8855279424728237916272),(1233,4612109390880442679325),(1234,9150666047626010296409),(1235,113813010899089),(1236,3449209),(1237,36574175471422334782791712),(1238,118761685901447),(1239,11806425166162566520849),(1240,1139534415615172698),(1241,100067235586094),(1242,12215238719),(1243,1914087023150121030),(1244,129206508961931),(1245,1116979028982546552),(1246,227057741840446),(1247,38690090862203211029659704),(1248,38689205319407381657403424),(1249,113809789468817),(1250,2596457949339663019896917323120672),(1251,73148498426729119146492038),(1252,13892673607),(1253,3481959),(1254,316947410622438425180156444710),(1255,2698703264360151076309050358641620542728937563),(1256,38690090808160015501213752),(1257,36574286196931022201487422),(1258,15200693644017212915768),(1259,13892149319),(1260,127008023109834),(1261,74962256293719262832951494),(1262,13892804747),(1263,129206509478030),(1264,91277699689437103546294314),(1265,1441214006924009504),(1266,8855419025868775497821),(1267,235304079048766),(1268,13892698183),(1269,100617260548135),(1270,13892788359),(1271,12483739711),(1272,118210789073046),(1273,12483674175),(1274,7637848342013284106256),(1275,118209782169742),(1276,1396182408629731366),(1277,113813212414091),(1278,109962371203209),(1279,139104396075240),(1280,16980386011),(1281,1044962122311065775),(1282,15101141145),(1283,21270183533375360128731592733323919392),(1284,16711950489),(1285,14429659278),(1286,14429667481),(1287,1135039612953886923),(1288,84672663699510),(1289,963866537121988686),(1290,13892968602),(1291,117657006293078),(1292,136351656902713),(1293,1134985730172354606),(1294,12550848575),(1295,3514711),(1296,309519165923780305768411299869),(1297,3383643),(1298,2596388618048186549767876863672352),(1299,15033909377),(1300,16913268865),(1301,123159933100122),(1302,138547727220860),(1303,102265118744710),(1304,16980385997),(1305,1139536065151385753),(1306,981863339888590894),(1307,56524034363536096271450254),(1308,981863342841479246),(1309,3481903),(1310,28714054462873773724016654),(1311,1008884940605751374),(1312,1049465171377447046),(1313,125908712865887),(1314,7822338331541016494214),(1315,9187564043225576104141),(1316,36574286084318489246892064),(1317,3383639),(1318,316949224343168704206558650393),(1319,38689094494807957900247062),(1320,38689426680315922522431502),(1321,1117010367546572857),(1322,1040432131183337622),(1323,9150593984536427307062),(1324,203417369329699),(1325,3416445),(1326,1117015865104793657),(1327,113811198787734),(1328,13892796555),(1329,13893066891),(1330,113811266068650),(1331,8929151935877737013319),(1332,14315123807345938333762),(1333,102814740168794),(1334,96217603424395),(1335,102816082477195),(1336,14430003350),(1337,118210855911559),(1338,27506309415048039130251290),(1339,34760011924706101771681818),(1340,9335079445721628868802),(1341,127008023109774),(1342,1896072624640409638),(1343,136353804197974),(1344,1139547611231748312),(1345,1139536065151434946),(1346,9187528005075795230806),(1347,139104395829424),(1348,16644833409),(1349,2941271),(1350,15101173963),(1351,123708951339183),(1352,1035945575462789254),(1353,38689574245281106435366974),(1354,1040432130981970062),(1355,8486484121853924925523),(1356,8929260079443331440723),(1357,1135002774078464046),(1358,1135035759427665981),(1359,1040432681274704047),(1360,13208413754460270542886),(1361,95666773737518),(1362,968374535266058374),(1363,121508115734677),(1364,8634085096041432768608),(1365,116560246309013),(1366,102816149790859),(1367,16711983288),(1368,132505715417264),(1369,1135030266030686301),(1370,309521584070648513799190675530),(1371,1914089222441812010),(1372,16174678121),(1373,118211392684167),(1374,833263249520951440),(1375,14429569159),(1376,1695939),(1377,37783211921947516931080224),(1378,255044362147287244147764895758),(1379,2454451367623817491130021256298518),(1380,1135037413930401964),(1381,113809588076679),(1382,3121529),(1383,316950433453554850310979813432),(1384,1008926723457204320),(1385,2028448957264014187361744988487686),(1386,2170465435547780508135207559380998),(1387,102264178589712),(1388,3416435),(1389,3088755),(1390,896376796195283413657660768326),(1391,284758551601733291994249576486),(1392,13651153631026661179442),(1393,1053944579265749130),(1394,136349642858551),(1395,14020088512500852293692),(1396,14430101639),(1397,10334953487),(1398,13893189807),(1399,13893189767),(1400,13208332681418425950255),(1401,13892763783),(1402,129207314800782),(1403,11806461172968749006865),(1404,13023977843318680387640),(1405,131955220938849),(1406,316949224232528776009641082936),(1407,113643491664804369251631160),(1408,136352528539703),(1409,1400971),(1410,1117027414004408500),(1411,3481963),(1412,103915594293390),(1413,1085463728873414795),(1414,132506990731465),(1415,13893034119),(1416,136905372786737),(1417,1080966174814380079),(1418,108208048306936699987705926),(1419,9298248997517256466510),(1420,13892706350),(1421,131953073455153),(1422,131951059410991),(1423,14020088508102268911676),(1424,11208343687),(1425,1013428127551529110),(1426,15101239507),(1427,68917073748282960992862402),(1428,118211594215559),(1429,1058472370632253645),(1430,9150670557827942875336),(1431,8412728726839155589314),(1432,8929206034605582499975),(1433,9187505493132019597506),(1434,1035947225669755014),(1435,136351858401432),(1436,8412728726839155581122),(1437,1697914241036337190),(1438,1026942225236975816),(1439,8634116677871190270156),(1440,8412728729038447247554),(1441,930969599781064652067789275161),(1442,1026944424528675010),(1443,100615448510488),(1444,129204361674891),(1445,1914089222441615402),(1446,113643749955257346237980728),(1447,113813011087505),(1448,13893132463),(1449,981902375773061215),(1450,8486326530506415587462),(1451,16711950551),(1452,125908712800351),(1453,1117012568180719711),(1454,123709488259223),(1455,981897977726550111),(1456,9298280542513307254996),(1457,10335953035),(1458,981897980679020598),(1459,981897978665754648),(1460,842258351731556380),(1461,1117016417008984216),(1462,119861130412127),(1463,136905573728361),(1464,125908444364895),(1465,963883579217068127),(1466,16711950537),(1467,68917073739273012220854367),(1468,1053959974374162527),(1469,1080981572138434655),(1470,13893197963),(1471,981902380403613791),(1472,981902378188660782),(1473,54408008319310178454085665),(1474,623997044361353740367232049351),(1475,1080983771698561119),(1476,977398780709625990),(1477,37783396492988639521259576),(1478,38689094629935189986885658),(1479,131953073193023),(1480,4612122917624525439038),(1481,1121520016703504534),(1482,11806479191216153165853),(1483,13356005721448725102666),(1484,2028466291749516060052333485178886),(1485,8412728726838417309849),(1486,931027632500050764523706253337),(1487,9298244509318241878237),(1488,1040449725517127830),(1489,12765709902292852490266),(1490,40213568967682161034796541220286562336),(1491,123156980039743),(1492,13892763793),(1493,84672462856331),(1494,4722789852024097996817),(1495,13624262795),(1496,1085494518957400233),(1497,123314123386402266375880770),(1498,1035925232752582790),(1499,228707009282110),(1500,316950432568012044583183843357),(1501,37783396492988639789695036),(1502,38690238436163497690366014),(1503,14056963983500848717912),(1504,118761685926023),(1505,3579091739248066805785),(1506,15100256345),(1507,69521204589670402503540930),(1508,13893157003),(1509,136904298954967),(1510,1139547611097555175),(1511,8486331036855090659496),(1512,130307229155533),(1513,15906644173),(1514,240188176162233725026115518486),(1515,1121523315976634537),(1516,1040455771153162409),(1517,1121523315976364201),(1518,13893189777),(1519,70126220951341723301773506),(1520,1121530463808970968),(1521,13892698251),(1522,122407429021691294494851138),(1523,133606837706953),(1524,1843289),(1525,1843293),(1526,623997044361407791257462669479),(1527,15101263965),(1528,614085967264501865862003212471),(1529,7302553858654636807934968194465862),(1530,1139547610225057986),(1531,118209178165311),(1532,118209782038662),(1533,1843413),(1534,1040450275608510671),(1535,136905372827879),(1536,1228827),(1537,1612416770911297634),(1538,118209782136966),(1539,1228939),(1540,11806425144171730042905),(1541,2454431560583041301546289728946210),(1542,117659959247000),(1543,8486331036855090684078),(1544,544987235649716256),(1545,15101288653),(1546,1035948325181448397),(1547,76473708761179824573751496),(1548,284757342233196325944452268058),(1549,1163291),(1550,139104396075184),(1551,1053962173465329862),(1552,1135039612953886924),(1553,12550791307),(1554,15089999657227509891106),(1555,16617114724944771795730637837180223498),(1556,124806851911818),(1557,1053937981860438159),(1558,11806479191216153141273),(1559,18777373906753686220839840057850413062),(1560,72846488039968136269070368),(1561,810743601982406719),(1562,127000640020519),(1563,7627077366491404415415201427030088),(1564,16308879423),(1565,76171514199766513923948765),(1566,9187564043226314367183),(1567,12618009843415447429145),(1568,1612345298024734790),(1569,13318999609771288756258),(1570,95792390635011332842170414120691683479763120174678048),(1571,103367400792108542938767439),(1572,15975456862673662574624),(1573,21270183513565901537836806884918157372),(1574,284758551638698843234070356047),(1575,95792390400829006431555617486457697283283303553843232),(1576,1121515068766748853),(1577,316949224232488240312714985504),(1578,13892796561),(1579,118211594018951),(1580,227808473205825071900833038350),(1581,37783101309053011734274065),(1582,8486466158039527440518),(1583,8486466158039729242251),(1584,579425459663930110101102878920),(1585,579425459663930110101102854338),(1586,824254399454986286),(1587,13892796462),(1588,118761685926041),(1589,13893157009),(1590,873795096478441611),(1591,16617195862012337906097615151594356742),(1592,284758853980834210783664201807),(1593,1035945575932559499),(1594,10067517575),(1595,12282085511),(1596,13892698247),(1597,11437620870935627620390),(1598,2329668603827925542803029412029136331589442111276283396130),(1599,1261591),(1600,133055538471123),(1601,5111721883150033895344932672716862),(1602,981897978128900186),(1603,9335079443521531822237),(1604,10066550799),(1605,74962256293719262833090758),(1606,13872528070709319761961),(1607,307042983687456028022492430370),(1608,15200693644017212915800),(1609,9039931532844889342146),(1610,11806353090426855424025),(1611,1085489020795371696),(1612,14698373270),(1613,8929206035155875692742),(1614,8929264583050610270409),(1615,13892722759),(1616,136904768422005),(1617,132506990485703),(1618,102814740168732),(1619,102816619405465),(1620,1121523315305160857),(1621,1121523315976560841),(1622,127008761258150),(1623,1040450275608289415),(1624,9335137988668561154249),(1625,15200693611577592905760),(1626,1044962122311327951),(1627,102816015007790),(1628,15101255881),(1629,123709823836361),(1630,1135039612953878729),(1631,100067437764751),(1632,120410416062609),(1633,8560329705972183711912),(1634,1089973376687325334),(1635,1089998115900416135),(1636,136905573728345),(1637,136905572950073),(1638,1080966725309087856),(1639,132506923630797),(1640,8523269561548874842287),(1641,9187505488733838868674),(1642,12618090910408166268950),(1643,70126220951343373106135234),(1644,9187505488733100589209),(1645,76171514204269013838307544),(1646,623997044361412295409798979800),(1647,9298280542513911234761),(1648,1139547610493149365),(1649,30225064158939170161885194),(1650,38689906390261073732845630),(1651,7748470262960195641433),(1652,9187505493132153921730),(1653,132506721919145),(1654,1612416766616059942),(1655,12618090910408166268998),(1656,1121523865061089449),(1657,1121523315305275561),(1658,9335174030111171870889),(1659,139104396075113),(1660,123709353738286),(1661,9187564044322335940742),(1662,309521584070535899066608844832),(1663,1135041812513890484),(1664,13893156910),(1665,27808651550416138681237526),(1666,1121523863249158325),(1667,74962034905763282190721176),(1668,8929264565456276480169),(1669,12282175630),(1670,1117024664621359281),(1671,6752201961195606646817),(1672,927841585306451985),(1673,972895730904776839),(1674,262473513392650549699564290058),(1675,1080977172481187894),(1676,106664104779910),(1677,8302030241399103266870),(1678,2535600816102142132265419658395682),(1679,819741454247182390),(1680,113813010899083),(1681,11806479223652149010464),(1682,114859759342597480827494432),(1683,8412728729037172129949),(1684,1639378441600868396),(1685,14905419600110645796898),(1686,1049465169229701263),(1687,13651153631026661310546),(1688,1085463729074946190),(1689,932356186829086859),(1690,119861331804371),(1691,8486322025257252274310),(1692,120958493655094),(1693,8633913992245169733770),(1694,616566986015765833424005963970),(1695,1044962122311000233),(1696,132506923172011),(1697,12550643854),(1698,13893157039),(1699,842273196279382070),(1700,118761685434503),(1701,74962293182703810289180872),(1702,37782510954696409776373792),(1703,134706416238771),(1704,7969961822627082592394),(1705,132506990272685),(1706,15975159617400802197518),(1707,8929206034601757237383),(1708,15503843463),(1709,8633913992245169840270),(1710,968387731553378443),(1712,8486470663288824971398),(1713,131956429406352),(1714,1040432681274695830),(1715,873794544507895942),(1716,981902926401323098),(1717,1040455773166624934),(1718,8523413684433464967302),(1719,130306021105806),(1720,1612398074918617126),(1721,977399330532548753),(1722,14698029195),(1723,15369437304),(1724,69823804979453883109982342),(1725,108208048433037489554079782),(1726,1878064824006098994),(1727,38689094494803559316799526),(1728,125908511481958),(1729,1876080),(1730,32342566145363964701524006),(1731,73148498426729119146492047),(1732,127008760782983),(1733,111829881547431942942285874),(1734,102264782725153),(1735,100615448510550),(1736,963870386017198219),(1737,453139858034552657618440110166),(1738,873799495061913738),(1739,10537255051),(1740,8486511180284925698087),(1741,9298244509316563935374),(1742,1121528813870399654),(1743,13651113095330943262770),(1744,1769567),(1745,8412728726837745918105),(1746,136905372827849),(1747,1228815),(1748,13355960682703672369194),(1749,1139547610224803935),(1750,8043744287073070301279),(1751,9298140864396686942298),(1752,9298249004114326233178),(1753,102264245985359),(1754,113262181089393),(1755,129207247749215),(1756,1008892086827352125),(1757,9298167905235635920957),(1758,125907906732129),(1759,12550643862),(1760,138554572284028),(1761,13577380161132188991535),(1762,19948973322278186973741062),(1763,1089970077414260850),(1764,102266662387880),(1765,11745280135),(1766,11745304711),(1767,102266258841655),(1768,8412526042313250930856),(1769,343044837802482794684281066441420742852634),(1770,102264245854287),(1771,113262181089377),(1772,1053944573493633099),(1773,8892204438074592411803),(1774,11208409223),(1775,106664776032399),(1776,1085474174569652390),(1777,12282183833),(1778,2596448045819348736855267885908000),(1779,8523413693231168536710),(1780,19109822912278910582534009236425588762),(1781,6862977020473640075402),(1782,1089984367172526097),(1783,139104395583661),(1784,96217603424391),(1785,118209782096015),(1786,927827292729384988),(1787,1080983771161567322),(1788,1134992874514653275),(1789,968374534460719190),(1790,927826745054249057),(1791,123155705282656),(1792,113811735650449),(1793,131953878761569),(1794,9150593952648576835612),(1795,1139512972051587184),(1796,1080939785864470545),(1797,479159448337125967234458777065634606596128),(1798,131955221282960),(1799,1117005966950203489),(1800,14429905030),(1801,14429929535),(1802,1008926175781945437),(1803,1139543212648366256),(1804,1139536065151557826),(1805,1026944424528593053),(1806,11745222672),(1807,1135026963334570077),(1808,119858981978175),(1809,118209245298823),(1810,492728548786953075409384194062),(1811,56523739179596072250032191),(1812,824256600088952967),(1813,74962330121229603585056975),(1814,5111736709112615321188628100038700),(1815,6752206471942394576920),(1816,9298248963432396005392),(1817,299616551934913580619765579808),(1818,963870387493060671),(1819,8486321992267675230262),(1820,842269348727054478),(1822,100065759191064),(1823,8670811983991209574535),(1824,963870386151424134),(1825,2332717292596215017449750677159958),(1827,138550679928895),(1828,100065222320144),(1829,1135028616763613340),(1830,1135030815786868892),(1831,1040455770549117063),(1832,96768768532615),(1833,9187577558973266985127),(1834,13577348635934797389872),(1835,13577348635934797389871),(1836,1121528814205984944),(1837,136905372336297),(1838,132506721837225),(1839,9335174027362191507637),(1840,12765628834750780792858),(1841,1117024664621359272),(1842,131957033476281),(1843,1121523315976298665),(1844,4746653366473757432138642799214726),(1845,76473561164692741804105885),(1846,436900844592824345),(1847,34760011924705551143452694),(1848,1116994972370542679),(1849,9150269683578593550423),(1850,873799495061684358),(1851,1117015863091470423),(1852,1117015867252736089),(1853,104579721136910600143331354),(1854,986394982230483078),(1855,1103483076057931942),(1856,824241204443005014),(1857,8634085116382599127127),(1858,8929233021562488823895),(1859,1080947479962837016),(1860,96768768655499),(1861,1026944424797028505),(1862,128104850071694),(1863,968376736503939206),(1864,579425459663930110096941596806),(1865,8560298174177856389209),(1866,113261912113215),(1867,117659958689855),(1868,15101288605),(1869,8412728729036769173657),(1870,68917073748282960992985282),(1871,8154438261760695328822),(1872,84122774093878),(1873,1008925627905581208),(1874,119861331779735),(1875,10268844167),(1876,968374537145409671),(1877,9187568539678377894089),(1878,8929061901823173116039),(1879,37783211921947516662448157),(1880,13208386729564038815782),(1881,981886983818403975),(1882,1135020365459718241),(1883,927827294809759772),(1884,8744810635517526139046),(1885,4746653365566915461932287771361414),(1886,1121521666641985730),(1887,13208337187767973437478),(1888,16175112368),(1889,9298194954321929101383),(1891,101167351849095),(1892,113810930253963),(1893,1035941173657477222),(1894,479158782871113348119044920772067567788064),(1895,1026944424662884552),(1896,8486466127797655748697),(1897,11745280145),(1898,297137347494716228791800496162),(1899,79724123611272),(1900,1121530463808970936),(1901,73148498557335158211854490),(1902,2089335804690251633263741172465674),(1903,873798944769237130),(1904,873799495061987466),(1905,7158160955548516860042),(1906,34759975017706604842237978),(1907,113811198763143),(1908,1121523862846480534),(1909,6752206466994592817185),(1910,1116991675178483832),(1911,932346290217803914),(1912,13087727702),(1913,846818694760842776950768074774),(1914,846824135148410040490903928854),(1915,9298249001915302977622),(1916,73148646203360735290384559),(1917,13355924648408021327914),(1918,118209782366271),(1919,299616551934913566875400273945),(1920,139104395591853),(1921,1058442681200779430),(1922,128103306305670),(1923,968375087236792473),(1924,13651113095330339184727),(1925,68917073748281861346967709),(1926,1135043461781430389),(1927,76171477310752275358351477),(1928,1089984369185931377),(1929,1090003065044598898),(1930,124806650757288),(1931,68915671629080378624761991),(1932,1135041812513841332),(1933,9298249016208954138736),(1934,8929206002164486258781),(1935,30225396227355194209665034),(1936,30225912776724953459679272),(1937,9150404784419448447030),(1938,108203325485551235583762502),(1940,1085495065290563751),(1941,896317493198766215),(1942,824241754198818840),(1943,123314603015258981706301506),(1944,103367622207080622914215958),(1945,824254950485901447),(1946,1040432681274720431),(1947,132506654736553),(1948,76171514217785310546690228),(1949,9298280542513306992820),(1950,1040449723772100783),(1951,932341891634380939),(1952,74055635657431192826331271),(1953,38688983890914605919617038),(1954,1053941280395296874),(1955,1026919682631098536),(1956,927840490828922958),(1957,8486430115490425069607),(1958,102266259095598),(1959,1974501),(1961,1139547611231748280),(1962,8486484121854260568154),(1963,8265123242997524987979),(1964,75264524642109965081100456),(1965,8929151952371149299727),(1966,599230684468377668925912498208),(1967,67706708771828323725066272),(1968,8265123215511814979677),(1969,1008905284121591904),(1970,5756032745219017154593),(1971,564555065922452715531917860897),(1972,702645114417979425),(1973,70729023428980979902242951),(1974,810742502202146832),(1975,1035926881885814886),(1976,9150620988537844391975),(1977,2028471242602572963435951522136070),(1978,96218677297287),(1979,10335936647),(1980,96718788444594050401951776),(1981,134705208270977),(1982,16711983320),(1983,16644964481),(1984,8302030247994227081244),(1985,7158178974896976429231),(1986,7158165463547868733606),(1987,132502896590993),(1988,6863017558368784269427),(1989,2434178864865948503441732438204450),(1990,747805852612919969107342098470),(1991,123315045737123898500644930),(1992,8296446401013628528566847202983970),(1993,102816082534545),(1994,113812004118673),(1995,282280555275775397087943393307),(1996,8523413693231168536719),(1997,10537279627),(1998,1080977169528700945),(1999,1121530462734844057),(2000,15680817926927519858730),(2001,8892294512816187367510),(2002,1026944423119003801),(2003,1080981564823355471),(2004,15053083660431359901748),(2005,113811198754843),(2006,113811198894215),(2007,8486434619096563007630),(2008,96217401974833),(2009,1080981572138696790),(2010,963883576465211409),(2011,16980385949),(2012,96768768688143),(2013,224307486441571),(2014,139102583898207),(2015,13872496542763753201720),(2016,891425031574052344718489354278),(2017,1121528814138876109),(2018,873798944500670602),(2019,623994626103886146435678953666),(2021,1121521666642108610),(2022,9187505493132287951005),(2023,1121521666641903773),(2024,75264044999735854603354140),(2025,14020538874663015440444),(2026,549957784193497929607120731413282958934050),(2027,963850044447998038),(2029,623997044361407791257462661287),(2031,8633913992795529773222),(2032,626472924366146514227314466984),(2033,139104396075057),(2034,316947410622438425180424880170),(2035,487304290122605574901487157182466651111458),(2037,1080987069696786566),(2038,9298248970029465772060),(2039,1116992773615460380),(2040,111830250545370408986271794),(2041,623987672972052396215984635936),(2042,9298276025712023183453),(2043,32040223946947669726396443),(2044,1540348726613663766),(2045,96718788214907169595981841),(2046,136905372278833),(2047,927827293534535741),(2048,108202661326189092844003375),(2049,136905372278929),(2050,1121528813870055541),(2051,9298086840444423774301),(2052,932351787507245190),(2053,1121523314097201318),(2055,819738704729284624),(2056,95667712679960),(2057,4169387533112218869792),(2058,1139547609419391129),(2059,70126220951324129169359015),(2060,12618469225971206258775),(2061,12618662935181008764995),(2062,1116992772810154000),(2063,6490985146439458115533167367938080),(2064,95666773737535),(2066,104576695564622343550132250),(2067,9298140877039728304144),(2068,9298140877039728304207),(2069,1135039057962598461),(2070,70730203804383279225266238),(2071,123159664664662),(2073,1693423836756484184),(2074,1085497268139008167),(2075,53175245572228331539950776126208737294),(2076,1121528813870317752),(2077,15571148995),(2078,1089999768255258790),(2079,38689205319406831163392026),(2080,9335043388333347782801),(2081,6490995067489639504845258354974752),(2082,2535548817784198423396314847182882),(2083,6789217056979600720008),(2084,9335174030110903173301),(2085,127006680727726),(2086,1094492919233421465),(2087,123315045737123898500702274),(2088,12618550290764498919446),(2089,4464621024276342235168),(2090,132506654679185),(2091,131953878376527),(2092,1121529912375025817),(2093,108202698242195238399959087),(2094,13872496536165609562167),(2095,13208332681419566997542),(2096,126456924520550),(2097,84672664182919),(2098,1117005969499996217),(2099,9150404814659709632569),(2100,810742502202245148),(2101,131955221282913),(2102,86321730297995),(2103,1080962878159519856),(2104,139104395698349),(2105,9187573055923462537397),(2106,1080990368231719014),(2107,132502762168459),(2108,1139547611097522381),(2109,8523413675636834746439),(2110,108203104088588605979025455),(2112,931005871798895159291025457208),(2113,886401642303803698614343491631),(2114,41874860429884020549925411667864698912),(2115,1135039061318303868),(2117,8855473044873370263623),(2118,5111781311528573523746344162279480),(2119,1116994972370608217),(2120,7707939646129764596837884078243900),(2121,9298275989428407902297),(2123,123314603015266129202921497),(2124,69521167673662056447795350),(2126,127008962789574),(2127,1040450275608486038),(2128,569521333595312034896233693334),(2129,1026919682631073959),(2130,119310837670039),(2131,125903745982561),(2133,599232499111769452597506064552),(2134,316950433269073898224575283262),(2135,8855401009271242760281),(2136,8634085150470546735193),(2137,13892821131),(2138,963872585040011353),(2139,873799495061840010),(2141,1040438178900009098),(2142,12282110087),(2144,14429905041),(2145,119859250954390),(2146,10537320587),(2147,8929260061856581927062),(2148,102265118662790),(2150,1067478468093370536),(2151,14429913271),(2152,8634085101539662078048),(2153,927843784732631111),(2154,1008892637925654624),(2155,284758551601751309691830812694),(2156,1117016417008943256),(2157,1117010367815549017),(2158,981886983818158173),(2159,8117553796209653702795),(2160,6937153602757642903437406078885910),(2161,69823804974949734531809414),(2162,74962256293718160435437736),(2163,1008923976758403161),(2164,9297843626821280489496),(2165,129206509232267),(2166,9298167937122211668057),(2168,623996742093032377855321178280),(2169,70730757467960454830981289),(2170,5111781311226121239389141825085612),(2171,968376736504209471),(2172,1117015867320197303),(2173,4192883143160590263317100614335748457022562360),(2174,30225912736189258144243752),(2175,1094492919233421375),(2176,9150666047630171045977),(2177,1117015867253014617),(2178,14429904959),(2179,8412557569709665771688),(2181,824255500577480843),(2182,36574175471422334178689049),(2183,96216864792609),(2186,133600864116769)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577496,get4 s2577496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19f633e879f10dd 0x237c2e08f1f1b51 0x92433085f50676 0x18742c085891816) (w 0x239c325864d0fd2 0x1c6c58387b71f36 0x385427684ef05b6 0x1d243a28a4b09d6)) (q (w 0x36c2398bd5101e 0x440c0a3841f019a 0x85c43b809111a6 0x233442d88dd11c6) (w 0xfc29889f311b2 0x11d4533897a8f3f 0x3944e34a4b99aa 0x11cc4428edc94cf))) (q (q (w 0x33544bd8cd508ea 0x357c06689c69abf 0x287c4d484ed2066 0xfc4f387d71382) (w 0x35826d4c8d30922 0x299c6d4435b86b6 0x36a6150867d0f3e 0x40cc6af80cd14d9)) (q (w 0x270450f89a909da 0x124401f89e70fae 0xb647fd4d5f91a6 0x1e7c43b8d5e9c77) (w 0x1e7e6d482a10cfa 0x27cc3e0865f11cd 0x36a646984911abf 0x2d526afc67d1abd)))) (q (q (q (w 0x36a40728ce70c26 0x1e7c6af867d0f3e 0x339e60b83648c27 0x8dc6f082571e8d) (w 0x185413882b70472 0xb6c77f84150c2e 0x440c066880f17aa 0x24453680db11a6)) (q (w 0x236c008853110ee 0xea469088d097ab 0x120c20a8b911526 0x3d7c244910301be) (w 0x239c2778bd50f82 0x197c2a9853111be 0x1e7c33e82a10c26 0x442a309c79f0cce))) (q (q (w 0x1f04473479f84ae 0xca47194bd58922 0x186427789c50653 0x2cb24e2c8e311ce) (w 0xfb41ac836107b2 0x323435e4d21983e 0x339a646c61d1c5a 0x184c42e4d5f86be)) (q (w 0x66411946138cfa 0x176c6a94da984ae 0x19f430988d48bb7 0x24e4622893c8c27) (w 0x11cc7fc893310d2 0x242c4428c4e8cfb 0x313e43b84d0988b 0x19f26a9c6710c25))))) (q (q (q (q (w 0x10544e380cd01ca 0x279c50f8f4d09ce 0x13a44de87b72066 0xe44622467d9382) (w 0x191c43182d90c32 0x283c2c0856313a2 0x40cc33e88e71a46 0x26f43db87130542)) (q (w 0x27cc7a686130cda 0x37c847467d9aa6 0x19f424888d3138e 0xca4503467d9aa6) (w 0x351486943298c32 0x234c2c08a410ad6 0x98c2738efd141e 0x1e8c3028607082a))) (q (q (w 0xb6c32587b70ee2 0x15242748de3101e 0x239c46f86190652 0xca633688dd11c6) (w 0x17d47c785c11f21 0x5942c08399068a 0x2b843238ce505b2 0x1e9c3e286191716)) (q (w 0x26f43db90330fae 0x13a4273841511c6 0x18644714a079382 0x281c50785810c8e) (w 0xca433689bd0f6e 0xa843098d530cfa 0xfc404a8a2c940f 0x43d40fa8c8c95c3)))) (q (q (q (w 0x3ad41fe82590e4e 0x33942248ae11252 0x222c4b984e7082a 0x25fc4c385491226) (w 0xf3c27489bd0f6e 0x191c646879695c3 0x16c42db858103f2 0xf3c57083a9141e)) (q (w 0x27042a487b70f0e 0x26444c389bd176e 0x25cc4bf888b1226 0x179c3368329140e) (w 0xa843098d530cfa 0x124462788d28653 0x19f429883291aa6 0xca433186128653))) (q (q (w 0x29b452f83c48653 0x39424143c5819a 0x184c33483288cfb 0x285a309c1190653) (w 0x1e5e082886f1ba6 0x1c0c4a581151905 0x184c26885310f2e 0x4561948531053e)) (q (w 0x19ca309c9c511a9 0x3941ad4115822a 0x1e5e4ee90848e07 0x474445c11b10b9) (w 0x271608d8dfa92e7 0x45619489730229 0x2f5446a49738cde 0x184e4b9861311a6)))))) (q (q (q (q (q (w 0x281e309897314cd 0x281c570d0eb0e05 0x234a309c1150c26 0x25cc309849114ce) (w 0x184c24888d315c2 0x25cc42e8973022a 0x2e9208ac1150cda 0xca4298811909a2)) (q (w 0x25ce2688a168c27 0x124419485310232 0x184e194811d0c26 0x1d7c69987711ae1) (w 0x152429d8dfd0312 0x237c70a8b0b0472 0x14c44f988dd11c6 0x1dc602b805100b2))) (q (q (w 0x273c5858aed1d99 0x16415088d311aa 0xca4309811f00ae 0x281e4ee835a939f) (w 0x27043af89cf01ca 0xca408f8771137a 0xca451786130542 0x281c4b947718c26)) (q (w 0x1244469853101ca 0x184c1948771139f 0x45433181150cc2 0x184e23189c4822b) (w 0x387a3b8c66b0229 0x38524e2ca2d021a 0x197c4e24a07821a 0x27cc46a89c10f82)))) (q (q (q (w 0x37f24e2c8d30922 0x217402b8b0b13ba 0x45419482a1138a 0x281c26849c58ee2) (w 0xca408280e5133a 0x23544f98531138a 0x43fc6e44a078ee2 0x1e5e086879694cf)) (q (w 0x2b86446904d2125 0x39446a84ef1339 0x376c533879715c2 0x134402b879f1616) (w 0x271487c8329020a 0x454503865f0a62 0x45433487710542 0x56c0ac87de822b))) (q (q (w 0x343c06d8b630653 0x1dc608a84d18282 0x1e5e08c815316d1 0x219a4cec0511dd5) (w 0x3440098f2d1752 0x21bc39d815b02b2 0x26743cb89cf0e52 0x363c74049c5822a)) (q (w 0x1e5c4f9899d138a 0x1e624e2c771022a 0xdbc1f483af0cce 0x1ccc038808d10ce) (w 0x4c79687d9028a 0x1ca4437815b02b2 0x1e5c4ce89f312e6 0x4544e287710a62))))) (q (q (q (q (w 0x27160a9876692e7 0x25cc268899d0222 0x152477d4973822a 0x1dc44ce86f4939f) (w 0x335208ac973022a 0x51c06680db1cf2 0x14c449d8e0f0126 0x1bd422e8eda8deb)) (q (w 0x25344c787d70e12 0x45445583250efe 0x1bd633588e488bb 0x1dfc5b1811508ba) (w 0x1994472445d822a 0x1dc63a184ef1326 0x39e43b886f5131d 0x29b449d80cd01b6))) (q (q (w 0x14c43bf845d10ee 0x117608a894d09a2 0x1174268c67111c9 0x12c4657445d822a) (w 0x35645b646f58a52 0x19a466346f58dea 0x38486386f5023a 0x4740708dcb0cd2)) (q (w 0x246d68af28deb 0x1bd637a877196da 0x1bd407384b11a91 0x3840a046f58a52) (w 0xedc59946f58dea 0x19a46ee8cc492e7 0x2c9421a499d81c2 0x38464c899c940f)))) (q (q (q (w 0x119423487a4933b 0x8e40e3910688cb 0x13944fb4469846e 0xc3c67e44e59652) (w 0x22b454d8cfc94cf 0x155c2bf4ae19152 0x1dc64ce87709617 0x2f04242842f0701)) (q (w 0xe060068529165e 0x10be3b880e715e5 0x2da63b880e70289 0x25244a3879d129d) (w 0x24a43ce8922974b 0x2e965d2852d1242 0x2f564a2852d123d 0x2d9c24482db1749))) (q (q (w 0x14a40168283090a 0x21ec58e865f028a 0x2d6c85e877101ce 0x372c4ce8bd50dea) (w 0x10be3b880e7085e 0x10bc43dcd5716d1 0x10be3b880e7133a 0x2e964a4852d1245)) (q (w 0x512217c667085d 0x26742178bd59aae 0x17f2217c77101ce 0x428455e81cf17a6) (w 0xa0c59b8271217a 0xac160802d1d8e 0x14a4073838116d2 0x25c21787710dea))))))) (q (q (q (q (q (q (w 0xf1c57741cf96d2 0xa0e004836116b2 0xe0658b852d1b61 0x267414181cf17a9) (w 0x21ec333877101ce 0x73e3b880e7133a 0x12a421b860f0afd 0x69c3ad8caf0712)) (q (w 0x14a44ce8771039e 0xa0e08d8a60839f 0x219a217c09d0c85 0x183e0e78d8f0a5e) (w 0x234a321c11b0dc9 0x1d6e17886f58cd6 0x1d6a3b8c47b07d9 0x14a243dc66901ca))) (q (q (w 0x301c740499d94f2 0x19a40e7887b05e2 0x174625785d090f7 0x122455a83a9098d) (w 0xd2c1a3847e94f3 0x24ec2978926956b 0x1ca453c873a962f 0x28b43ae877f0f32)) (q (w 0xb0406d82f494f3 0x5d40b4816d1cea 0x29e429e4b3782f2 0x19b40e782830a52) (w 0x2efa53cc87b0cc6 0x19fc2c1854908ca 0x1ca439d86190b86 0x1d7450b877f0f32)))) (q (q (q (w 0xfc40498691145a 0x19b453c84e909c2 0x1196331887b039e 0x39453cc6130281) (w 0x11960e7846516d3 0x3832503ca070a51 0x2dcc08d8b630ce2 0x73c5b48465039e)) (q (w 0x2da6338885c88cb 0x3af25dfc1cf0506 0x4408d8a07077a 0x73c5b8852916e6) (w 0x281e5df846510f6 0x12142168b850719 0x3942588d611efa 0x198c2328bbf140e))) (q (q (w 0xe3643d81cf0a52 0x73c50b442d96fe 0x10b61c682f1085a 0x10b407281cf1549) (w 0x16457689c688cb 0x119404989f71d1e 0x21ec0e7842d01ca 0x10b43818b6c885b)) (q (w 0xe360e7887b071a 0x10b625484af19cd 0x11964318563141d 0x1c0e610856310c9) (w 0x1c0a216c4b10859 0x34841bd8b2d07ba 0x18612d806090c7 0xefc23283a3141d))))) (q (q (q (q (w 0x14f45998865898e 0x29041f6834909c2 0x198c3368c210ac6 0xe3429481cf182a) (w 0x21ee33288d289c3 0x3082503c4e105e2 0x34845208a9106b2 0x1afe16d86be9523)) (q (w 0x150c26383c316a5 0xe3429481cf1522 0x2d4a1e1ca0709c2 0x73c59984c70776) (w 0xbc44778a430a52 0x39a2548c3c309c2 0x73c548853d19be 0x23bc3ad838d0a52))) (q (q (w 0xf0c50384e105e2 0x1d6c5958ebc8eb7 0xbc452188ef0786 0x29e21e1c52909c2) (w 0x2672270c0e5039e 0x10b62948f4f085a 0x2bb41f8900916a9 0x2cbc59683d90eb7)) (q (w 0x2c8c7a781cf0962 0x118c778852901ca 0x1d6a4cec38d0786 0x267429e8483167a) (w 0x3947788b231e9e 0xe340e783c308c6 0x1d6e7de83c38a52 0x1c0a4cec30f1491)))) (q (q (q (w 0x15042848b9f0746 0x281e5b88b6d0a52 0x2c9c0a080110c1d 0x281c260838709c6) (w 0x14a41c6875b0cda 0x138e1e18b7116da 0x150a307c01116e5 0x1384271c52909c6)) (q (w 0x253c296892889c3 0x12bc6a58b2e8eb7 0x2d641c38da10962 0x14a41c68ef109c2) (w 0xe3627184630786 0x25ca1e1d09d1915 0x14474044e18692 0x341c6f180db028a))) (q (q (w 0x2efc1788529039e 0x25ce04989b889c7 0x138c4dcc66f11a5 0x2d4a271cbbf05e2) (w 0x13043dd83f10126 0x73c2a1854109c6 0x138e2948bbf1486 0x155c2a18b890785)) (q (w 0x2db41c686690cda 0x2dd429481cf09c6 0xe1c284850706ca 0x183c5b88b6d0a52) (w 0x15021e1c1cf09c6 0x183c1e186631f8e 0x14a42718b6d16e2 0x35aa1c6c38d039e)))))) (q (q (q (q (q (w 0xf0e1c18d5102de 0xe3407281cf1809 0x20ec296883e839f 0x138e5ec8d08871b) (w 0x2cfc1ec8cbf0bf1 0x141e4ec8d6b14f6 0x14b61a483b9165d 0x2cb41a385d9165d)) (q (w 0x12bc29689d907da 0x141c715460f8a7a 0x24441b245078aae 0x281e25884af12e2) (w 0x259487d8acd0e79 0x25a44ba896d12e2 0x29e60c2817f0306 0x2e6c32582d106f9))) (q (q (w 0x2a4629486910912 0xe742908cbd10c9 0x27641eb8b3e90cb 0x2764596486390c6) (w 0x2b3a552c3d707ba 0x299c4bf4acd8d22 0x2672533c97b108e 0xe0634a875b0702)) (q (w 0x2676006801116bd 0x2634815814b19f9 0x1f7a567c989104a 0x38c63a4b23829e) (w 0x12243338380967b 0x14a42598b6705a2 0x52c5ad81cf16ca 0xe0629484b316ce)))) (q (q (q (w 0x2d4e0e78e9f1169 0x2d7e187814b1491 0x1a544ba8f0d108a 0x1d9c30c8b5e96cb) (w 0x34008890d122a 0x122434a8b65164e 0x19a4294850d0a16 0x281c259837d05a2)) (q (w 0x142629484a90a12 0x1a54348902d11d1 0x347458f887c96bf 0x2d946188ba496cb) (w 0x189431183dd16be 0x1c5452d86851492 0x26a4326830f09d2 0x1a540a58b950e2e))) (q (q (w 0x1d6c5978515071a 0x12245ac899d0a1e 0x14245ad82d10d22 0x2d4c29484b306fa) (w 0xe342878381070e 0x2d644ce8b2f0a2a 0xe1c5a985090a52 0xe1e13289f88703)) (q (w 0x3b4a1c0c3811b41 0x2d042a0438d81ba 0x26765b88b768eb7 0xe061c08b6d0a52) (w 0x2052524c52f1251 0x5543f04b598932 0x24c08f4b5b8296 0x349c3b883f10282))))) (q (q (q (q (w 0x19ac29485430f76 0x2ea43fb47719582 0x307c3ce847b04a2 0x36044b28f4f20de) (w 0x6140bf818306c2 0x14a42a184890ee2 0x14a42a184b31432 0x22b23b8c381039e)) (q (w 0x2bb40a5897f221a 0x12cc3dd837d13b2 0x263442885430912 0x24544ba88631a4e) (w 0x1dc61c085290ee2 0x12cc1be8a191859 0x2c7c3e7871b0a86 0x349c4c5884f061e))) (q (q (w 0x25c44c9898510c6 0x73c29486950ee2 0x197c27483811582 0x252a3b8c5290a82) (w 0x38c478d898318b6 0x2b323cecfed0c32 0x212442385c30b06 0x1e74561830f2056)) (q (w 0x2343d8479d8d2a 0x2d6c3ce4acd969e 0x13a429183df159a 0x52c4d5479d86fa) (w 0x21444c6897f115a 0xdf40e78a190f3a 0x218c3dd8d2715da 0x150424484b30a0e)))) (q (q (q (w 0x73c294854317f6 0x141e3b883811582 0x524123c2471441 0x213c56688ab1002) (w 0x349c1ef898b15da 0x2cbc43187bb06fa 0x26142a185410966 0x14a4283894d1326)) (q (w 0x29e2283c3811582 0x13a41be82d11e9e 0x2cfc2a185410966 0x141c1b08971117e) (w 0xe040e785290d22 0xe146b345078ee2 0x73c04e8d451aba 0x2a0c294479d9582))) (q (q (w 0x218e28383811582 0xb440c88b3b0c99 0x12cc3ce837d1142 0x160c2a185410912) (w 0x10b44b189690a92 0x22fc4b2896d167e 0x141c431836112e2 0x73c29486910ee2)) (q (w 0x2012216c3811582 0x55441245079646 0x55456247718ffa 0x20a4400897d1156) (w 0x200c75787e08f3b 0x2b3a431c6951c62 0x20d45338ae1221a 0x2a943378b5b0d2a)))))))) (q (q (q (q (q (q (q (w 0x14a4330837d1a4e 0x286433383811582 0x2cbc2448541039e 0x23457689d91582) (w 0x12cc1c0852d07e2 0x1e7446448a18a52 0x12cc0e78a191142 0x2340388aed13b2)) (q (w 0xe04294852d07e2 0x2346b983f28a5b 0x1e744d787f68f3b 0x258c57f87bf0e36) (w 0x207c8378cb505a2 0x158c4b888bf1e9e 0x6142b0817f0306 0x368424484b30a5a))) (q (q (w 0xe0421681cf0a52 0x14a45938540885b 0x368421683811582 0x22fc28485408a5b) (w 0x73c2948da10a5a 0x241e3442d885a 0x2bbc0498a168a13 0x14a42a087bb07e2)) (q (w 0xbc45218da10702 0x2b043ad452d885a 0xe0629683810a52 0x1f2c4d482cd0c95) (w 0x19a44b68f0d0e7a 0x3d3c336896912ca 0x22fc4b884890d22 0x26c44ba84e9039e)))) (q (q (q (w 0x10b41b184cf0a82 0x14b426a85291b42 0x5d42d343818702 0x32e45b6442d82d2) (w 0x14a2296c5290702 0x341a3adc3811972 0x28143ad88d30cde 0x14b417883810a52)) (q (w 0x40ac78d86828a5b 0x1864561479d931a 0x292449e47bf861e 0x2c4107806e8f97) (w 0x14bc492406f8156 0x2a445a9452f9272 0x1fde1ae835906a6 0x2de2450c6690a59))) (q (q (w 0x17d45bd873d0cda 0x1ee452d867f0b82 0x228429786190fee 0x36842a083a309d2) (w 0x14b41c085290d22 0x28043ad87cb162e 0x2c7a297c52d0a52 0x2bfc53347b9861e)) (q (w 0x150c28588648f97 0x14b41c085290a82 0x4a3adc75b0a5e 0x1f2c3ce47f782aa) (w 0x62452d89a90af2 0xce451e87150e2e 0x2d6c58d886315c2 0x3514038808d0aae))))) (q (q (q (q (w 0xe8c1ce83f30a42 0xe0434a86910912 0x22843ad852f0a5a 0x14a428684e90a86) (w 0x73c50c84d10a5a 0x14a42a0837d0a5a 0x1486331852c89a3 0xe042908a0509a1)) (q (w 0xbb455743818a52 0x335a268c18502fe 0x1ee447345218b2a 0x14b641a88df11c2) (w 0x24d449b87b91279 0x6fc72d452f907a 0x15e67ac85950aee 0xe3c61d8247170d))) (q (q (w 0x36ac08b89351256 0x1fc40a48aed1702 0x1eec59983df159a 0x20f4262837d0982) (w 0x290c4778b6d1f9a 0x150c25882f10a82 0x267208bc3810a52 0xe042a184c10962)) (q (w 0x13445a041498a52 0x13042a081cf048f 0xe042948543098a 0x45c0a48ac1022e) (w 0x150c2588db6822f 0x45e08b85290702 0x45c0a48ac1048d 0x150c2a084c1098a)))) (q (q (q (w 0x45e0e785290702 0x35220a4c1e71a6d 0x24241b241cf81c6 0x4645b1424792d2) (w 0xdf65ad850685e3 0xe06407814b1069 0x253a283c1171379 0x14a64c389291cc2)) (q (w 0x257a348c8891cc1 0x3c1405546959d6a 0x246c0ad87ee8e2f 0x1e760ad87f28eb7) (w 0x26323e5c15b0ff5 0x73c42e48638806 0x10143f4866b1f36 0x150c46b88d10a3e))) (q (q (w 0x22220e7c66b0cbe 0x20fa432ce61022e 0x208a444c8190296 0x304445748a182b2) (w 0x239464b823b0862 0x349c25983810962 0x45c33588db095e 0x1c6c7098b948863)) (q (w 0xb6c218852d0f9e 0x23944078381106a 0x12c425984af1a4e 0x239c46d866709d2) (w 0x2842218c66b0cbe 0x45c47284d31822 0x504071816c89a7 0x185420287e91f36)))))) (q (q (q (q (q (w 0x134c61d864f0aa6 0x105451184db020a 0x118c29d8a250ebe 0xebc22a848909d2) (w 0x10c446b88e70d3e 0x199c32f8b9f11be 0x19ac46d8c970476 0x3a9c42e44d3822e)) (q (w 0x56c06e87e920da 0x134c82b452d9b1a 0x147446b83590a5a 0x73c22a84310a3e) (w 0x19ac32f88d111aa 0x10c620188d6839f 0x73e33588cf039d 0x1fd2269c7cb12ad))) (q (q (w 0xca6194881b02aa 0x1bda28ec15910e5 0x255a296c1170322 0x1a4608b891b0d22) (w 0x312a37bc5a119e1 0x3e6c3cc47cb822e 0x258e1738f068f9f 0x2e5a4ced0d112b1)) (q (w 0x1a9449349af875e 0x26f6352894c9363 0x255a508c23b1d81 0x96411b48a19142) (w 0x28f60a787f29443 0x2fd2521c2450665 0x12bc2874a499efa 0x1f4608b87d094cf)))) (q (q (q (w 0x29e634f86a51325 0x53c40482f10fbd 0x2d8c5ad4a918296 0x2a4440287670232) (w 0x514042837c9523 0x24a2548ca9101c6 0x12cc2a14aa59ffe 0x150c2598a90958b)) (q (w 0x2b3e1928f78959b 0x2312570c69f129d 0x2b3c5ca88250596 0x6443f34aff861e) (w 0x6940434b178ff2 0x96c12e8dc8810f 0x121420a8e2484bb 0x2832241c1170906))) (q (q (w 0x3e6c4044b23821e 0x234421888e09677 0x2d3e0cd900a8863 0x37024cec99d12bd) (w 0x79c0b54b538d3e 0x113c22a8bc696bf 0x25e40c888c496cb 0x1f5e08b87d692f3)) (q (w 0x2e325b3c1171821 0x3a9415e4b6d822e 0x2f1c5b2843696e3 0x3c2c64e4b65839e) (w 0x45c6f24b739a4e 0x11be08b846e96ef 0x136a29dc1170a75 0x45c26c44db822e))))) (q (q (q (q (w 0x135e08b84d689b3 0x11da23ac11708e9 0x45c2394477822e 0x137608b84dc88e7) (w 0xfa2238c11708e1 0x45c4d143e9822e 0x1b1e08b86c69347 0x2e2a4e0c1171381)) (q (w 0x45c5274b79822e 0x26fe08b89be949f 0x2eda34bc1170d2d 0x45c4f34b7b822e) (w 0x1f6608b87d893cf 0x10aa526c1171499 0x45c05e442b822e 0x1e2e08b878a817b))) (q (q (w 0x27321bcc11706f1 0x45c67249cd822e 0x2e0608b8bc296ff 0x274a5c2c1171cd9) (w 0x45c5de49d3822e 0x2e2e08b8f4c970f 0x3f925c6c1171775 0x45c6a64ba5822e)) (q (w 0x2eee08b8d7e976f 0x40fa528c11714a1 0x45c8294bbd822e 0x2f0e08b9012977f) (w 0x423257ec11715f9 0x45c8564bd5822e 0x144608b8510980b 0x382a608c11721c1)))) (q (q (q (w 0x45c4e84c21822e 0x2ee608b8bb893a3 0x16aa616c1171ff1 0x45c08a45ab822e) (w 0x2eb608b8bac822b 0xa82525c1171495 0x45c62942a1822e 0x289608b8a249863)) (q (w 0x3ce208bc11708b9 0x396476c85950bbe 0x31160148f3288bb 0xfec03980751731) (w 0x1ce1b783af07d2 0x31821fdc59f0d19 0x1a362fc838f07b2 0x312e1ee8bff071d))) (q (q (w 0x313e77785730471 0x2f2629cb4116c9 0x316e0388077046a 0x243434f8bf51321) (w 0x287c23a4c7592da 0x322e34f893c9907 0x3b0c4bf87dd08dd 0x131c7a784e08fbb)) (q (w 0x2dc430a44e18962 0x2dc634f89748c2b 0x3caa646c69f1229 0x243824c998066) (w 0x239a382ce69071e 0x32be63a869f0cd6 0x14f265ccc750cbe 0xac0d64ce59682))))))) (q (q (q (q (q (q (w 0x33962708ce49a13 0x343e1198d2d0469 0x2dca696c0291aad 0x12843934b738a1a) (w 0xa5c1764d49893a 0x8ec66880bc9a9b 0xcdc56783350586 0x3594018838a99a3)) (q (w 0x33cc1728b4f0982 0x2d3e02890ba8717 0x344a679cc970a85 0x167c6494d1381ce) (w 0x2132649c65d0cb6 0x354e4c88d51861e 0x355e1708e7f1db1 0xa126b0c1b50441))) (q (q (w 0xa167c786bd184a 0x2f826b8c5df1b8d 0x8441d04d738c66 0x96c6e3421197fe) (w 0x36060de8ed49aff 0x35840cb4da18be2 0x1c6c3629036832f 0x41b4753873a9ac3)) (q (w 0x21403f873a9b57 0x56c6d587fe9b5b 0x5644138153109a 0x36de7cd873a9b63) (w 0x1ffc6d88dc181b2 0x54c0ad8827109a 0x36439d4db182b2 0x376e1f689249ba7)))) (q (q (q (w 0x256a6eec36708e9 0x37966d88de18a82 0x3f26fdc0911a61 0x1f12553c53f154e) (w 0x3a6c4264dfd8a0e 0x256c486896d029e 0x36aa6d8c7ff1b62 0x4644714dab9b82)) (q (w 0x3a9c39d8db116c6 0x15026d8cde51b62 0x36b46a14dc199e6 0x1ffc0a5884d11c6) (w 0x36c66d8882702aa 0x379602f810d0261 0x282a5e1c3251785 0x14f44ad4e0b811a))) (q (q (w 0x2b3a709c4031c1f 0x6cc6124e25861e 0x3b82716c339066a 0x38c617180db14de) (w 0x3512719cedf057d 0x9fc3714e4586ce 0x15fa371c60b0c0a 0x38e40a34e6d8346)) (q (w 0x1ce20080729cff 0x10060fc827f19c5 0x2db2740d1051439 0x33ac32e4e9f883e) (w 0x3abe20f84dc9d4b 0x3ad62ca8d3d17c1 0x12c42a083d71895 0x29e46468b330982))))) (q (q (q (q (w 0x312e5148b5316e2 0x1524473866f130d 0x107c4bf85810fba 0xf745708bff0bea) (w 0x13042448caf164e 0x323459984b11916 0x28a45a98b7114f2 0x1a7c51485411896)) (q (w 0x195467d8d948d3f 0xfcc50783bb0132 0x28a23eecd4507da 0x2f234fc69f0a86) (w 0x2c6b34a29844a 0x1aac7b14a79801e 0xdec3338c1e95c3 0x142c289850f0ba2))) (q (q (w 0x2a2429e8f4f0ba3 0x14f2593cab50d3e 0x2b822e8cf7d0ba2 0x2d4e2ef86571ef6) (w 0x2dc66ae809d1a75 0x1744625c665144d 0x2c9e5938ab50d3e 0x322e35586a912b1)) (q (w 0x322c55a8a491efd 0x322a524cb270d3e 0x41c45704b278a86 0x32be330869e991b) (w 0x1a7a646c2931919 0x41c412f4d5d9896 0x5fc0c18ae09d83 0x1aac47b4ae1830a)))) (q (q (q (w 0x29242588d5c9d8b 0x8b432f8b0a9d9b 0x41c4582868e9617 0x2c2c12f865f0302) (w 0x17742fc85f50b32 0xd941c18a7b0c1e 0x3d3c5608ce70a1e 0x2a247bf84a9095e)) (q (w 0x292634f8a491d9a 0x2a22766c6a5131d 0x19940f84ed58a86 0x30ac7644edb933e) (w 0x3d1a615caed03de 0x2caa175c2eb05d2 0x2cae6d2836517fe 0x318a675c5a119d5))) (q (q (w 0xe842fd85dd0b3e 0x318e5608c1d0bf2 0x1c12646cc8d0d3d 0x17cc328868f0cc2) (w 0x318c560859f0b2a 0x19445a985f48ca3 0x33ac34f8a49191a 0xfec6d247059daa)) (q (w 0x3d3c382853d0a1e 0xfee34f8ed51582 0x1972382c6ab12b5 0x14f46254b538be6) (w 0x317c33083c707ae 0x2d4c6d28bff071e 0x1a7c5608c6307f6 0xf5e5938ed51492)))))) (q (q (q (q (q (w 0xf5c1fdc6630d3d 0x3dfc2608c8a87af 0x2d4e3528984964f 0x1a7c59383fb1961) (w 0x1a943bf4c4b87ae 0x312c5608a82991b 0x33ae34f8a891e9e 0x2b041c7907906c9)) (q (w 0x8b481e4da58976 0x115c76c8abd0cbe 0x2ffc10885dd06ca 0xfc46318595179a) (w 0x369476283fb071e 0xf5c6258f4f19d6 0x91a22bc69f1492 0xd545fa42478d52))) (q (q (w 0x12ec123836119d7 0x115c7bf8c8b1b4b 0x115e62583d70d3e 0x12ec123836117e9) (w 0x1684760868e9d8b 0x177463185f50c9e 0xfec1eb8a490d3e 0x31866af8c609d83)) (q (w 0x2cd453a80311f55 0x107c2448d4506ce 0x1c1632f870514eb 0x3dfc4b88caf18c1) (w 0xfec6258a490d3e 0x318635284570692 0x115c43d83a914e9 0x29d6524869f07ae)))) (q (q (q (w 0x29d451a8c4f1a89 0x85c332865515c6 0x32e46318ec10bea 0x292462f83fb07c6) (w 0x1a7c6578c4b0f76 0x31841eb8b3307b2 0x238251ac4570692 0x1aa434f8a350cca)) (q (w 0x3b0251ac6a91b06 0x32bc62f83c70e0a 0x2b848178a2b0f76 0x1a7c6308a351916) (w 0xfec62583d71492 0x2eba382c4570752 0x2ffc2ee83c700aa 0x1a7c5448c8b179a))) (q (q (w 0xfee382845707f6 0x15041fd470597f6 0x144c7a782469457 0x1c14515869f0f76) (w 0xf5c625845707f6 0x1a7c5938ec4848f 0xf5e6458f7f1582 0x143c32b839f183d)) (q (w 0x14f47be86890a26 0x19847bf8c8b07ae 0xe7e560869f0cc6 0x1a7c3328543144d) (w 0x2cd428484c687af 0xfee5608c1f19a6 0x2f7222bc5411ab9 0xf5c65884570f76))))) (q (q (q (q (w 0x91c331839f1e9e 0x17043a342478d3e 0x15241b78c71188e 0x115e21284dc873f) (w 0x1426347864f0bf5 0x35744828b3316a5 0x23ac59989b08d13 0x3b32382cd5d048e)) (q (w 0x2404599474798ea 0x289e6ae86a512fa 0x28ae00680111919 0x357251ac5952075) (w 0xe8c66b4a4997f6 0x91c5188365165e 0x3d3c5158a491aba 0xe7c53f4a318d3e))) (q (q (w 0x339c1ac84af144e 0x2d4c2ab89bd1462 0x1a7c33086631e9e 0x35743a38a490912) (w 0x91e51582471362 0x28d4479839f20c1 0x2ccc344800d11de 0x12c43a384890e0a)) (q (w 0x3d3c6758d5d048e 0x1a7c12386610cc6 0x90c40042479aba 0x1a7c32f8246873f) (w 0x2c9c6d28f7e848f 0x91e34f8d5d048e 0x1a2637c8c891831 0x1ab234fcab511dd)))) (q (q (q (w 0x91c1eb46f98082 0xf5e81d8bde848f 0x4400947058b2a 0x2f5c67a85568e8f) (w 0x16424d8c5a11502 0x16462ef8e6b0c66 0x3d224ded0710d1d 0x2f8431a89b10422)) (q (w 0x17746558a44944f 0x2ffc78a800f0016 0x159c31a8a270422 0x35cc2ca903b1362) (w 0x141c659400b97c2 0x17d434386568acf 0x15ac4eb85b08d0f 0x1f5c5bd87750f0e))) (q (q (w 0x371c2a48dd11866 0x17cc7a28f6f0cbe 0x91c2e085df0bae 0x1a1c2d085811e9e) (w 0x16843328dc893af 0x113c6344a278d0e 0x18cc32d868f05da 0x317c1dd89f706ca)) (q (w 0x5dc04989dd07e2 0x1a1c2d0859f1e9e 0xbb64eb8a2720e2 0x28ae46e8a51115d) (w 0x15ac0c88549118d 0x2e144104a318ade 0x230a524c9551182 0x28c62b781911462))))))))) (q (q (q (q (q (q (q (q (w 0x1994515807118f1 0x8ec12389b5017a 0x289c17685f904aa 0x19446074a7593ae) (w 0x26b412a90710cc6 0x199413b4a7f8bf2 0x197c1768a7514fe 0xbb634389d7144e)) (q (w 0x1f224ebc41f09b1 0x1d3c0bc8a2793ba 0x198c3458c63183e 0x17741b285f3052a) (w 0x196c2eb8f4f0b3e 0x175e34382ed0c6a 0x29241b387751461 0x2e2c04683f30fae))) (q (q (w 0x198411d8b7104be 0x26b40d685d70bf2 0x160412386510ba2 0x27bc80a81810b42) (w 0x196c149866305c2 0x199434382ed0c6a 0x107c23b42ed8cbe 0x2b0400582ec8ba3)) (q (w 0xbb64da80bc8017 0x2eb22ebc0e11989 0x1994468465182aa 0xdb42b5400b8016) (w 0x1a1e50f847686db 0x159a3a7cdfd0d01 0x35f45bd4a31848a 0x29d612387d09493)))) (q (q (q (w 0x234c33289a31279 0x2a06624869694ff 0x285a544cf931079 0x285a570cea71f36) (w 0x205c4698ea705e2 0x2d8c7eb42f18296 0xbc441e88d31a86 0x2d2e5a587d8964f)) (q (w 0x20f4469810f164d 0x56c49642f185e2 0x1502593c2f10fe2 0x3e9441e4b539f02) (w 0x2c9c0aa814f102e 0x24c447782f10fe2 0x4845a9854285e3 0x285c0498fb496a7))) (q (q (w 0x5040a187f101b2 0x2b865a9892d15c2 0x2b86570810f11a5 0xbba5a9c4ef0a75) (w 0x3412177c653052e 0x2b8440b4b718526 0x2f367d183a0975f 0x2f7e32b8d4d0cb9)) (q (w 0x1d3a607cb070fb1 0x8ca3a7c5c30d36 0x50a619c2351a12 0x2942624cea710d6) (w 0x294c5bc4a51848e 0x20f2625c9391276 0x312c7e784c515fe 0xbc447785430912))))) (q (q (q (q (w 0x1a5c38d88991262 0x91c37a85e71c6a 0x2efc5fa893a8deb 0xbc447786f5127a) (w 0x1bd644c8931116e 0x38945c28baf1079 0x1a9c44c82f1048a 0x21ec49e86970e36)) (q (w 0x22dc37a892d0d4e 0xb2c5d746a79c6a 0xbc44d18567107a 0x1aa451846f5916e) (w 0x2ebe05c826c95ff 0x3a5c625c2470a0d 0x13fc7e7892c989f 0x17c441e81730732))) (q (q (w 0x1a04195830f061a 0x170c32d8617180a 0x21a449789b9126a 0x91c49888ed11de) (w 0xb2452982c31d2e 0x1f143cd88b7058a 0x24aa62fc93d189e 0x13144968b530ce2)) (q (w 0x234c49e8c5f0912 0x205c529824705e2 0x313c3af88b70596 0x3b4a627c8d30cca) (w 0x1f5c38382ad019a 0x1c4c19c82510fe2 0x91c74b8c4f05e2 0x91c28388b70d4e)))) (q (q (q (w 0x3346df4c4f9d2e 0x31865f5852e98bf 0x20f449e85030a5d 0x2e0684b8b808a5f) (w 0x92c5c0840f0509 0xb2c5c28e2d049e 0x14bc2e18ae1102e 0x21a4497887b127a)) (q (w 0x179c45b82f111da 0x16a474b8247189e 0x2a22142c7c50e26 0xbc440b82cb172a) (w 0x3a5c35388d3116e 0x179c5708c608a5f 0x1f1438985a90a5e 0x14be49e8285125a))) (q (q (w 0xcdc529830f1fa1 0x14bc3f882510672 0x24c417888ef127a 0x24b43898e97048e) (w 0x141c4698665050a 0x24d2142ce97048e 0xa1646982850cde 0x1b6a297c5970a1d)) (q (w 0x21ac18145978376 0x2dc414585fb0452 0x1a9e5e6893a8453 0x15d401986590452) (w 0x8a649d85950aee 0xfc2353c2970d4d 0x335c2fd8a0f197e 0x234c11486a72072)))))) (q (q (q (q (q (w 0x16542bb887b11de 0x19bc14289371276 0x8ec5b3422991a6 0x1b6e45b86a785e2) (w 0x3a5c529850713a9 0x17ec2c0886b8c7a 0x1a6477b86db1263 0x24f414289370452)) (q (w 0x24c449b422990f6 0x1a9c49e8699050a 0x3f02353c87b116e 0x181c3c186db8546) (w 0x272c3d382c9184a 0x1f643eb85670fa2 0x21a449789350a92 0x8ec337893305e2))) (q (q (w 0x24dc72d8c329263 0xecc50949d5850a 0x9a411b81730d72 0x7c0c4818f0b96) (w 0x9e42b685b30c0e 0x272c58387a70ad6 0x1f643eb85810d6e 0x17ec72d8549174a)) (q (w 0x74c0f481dd126a 0x91c74b893113aa 0x22dc4768869125e 0xa1449b88d31272) (w 0x8a4499887b127a 0x1f6200fc6a71276 0x7a449a85491f42 0x24dc46989d503a6)))) (q (q (q (w 0x3a5c1238933050a 0x63e49e86191276 0x19e42d88f210b65 0x159c3e88b070592) (w 0x19bc49a85490fb2 0x91c74b818f0476 0x8a4499801f0c42 0xbc4497887b127a)) (q (w 0x85c49c88d3116e 0x63e3378556803f 0x26fa00fc8d3003e 0x33fc81c422985a2) (w 0x3bdc43543b39db2 0x7c71a86f48d4f 0x41f4542893a8deb 0xa1445b85810d4e))) (q (q (w 0x1f644e588991272 0x1bd200fc01f1c6a 0x24f400f85fb0476 0x24dc4dc893510f6) (w 0x41426d401f850a 0x1a9e28387b6850b 0x2d2a00fc247003d 0x19ac00f46f5875e)) (q (w 0x91c34b401f91a6 0xc6418b8dd090d7 0x107c1d784dc90f7 0x22de45c88b51186) (w 0x1c9a498ca1d115d 0x2e724dcc48b091e 0x3cba4eac7130f6e 0x320c4f34a1387fe))))) (q (q (q (q (w 0x502542c36f14a7 0x25c55f4a899a3e 0x2b8630c8b86957f 0x1eea5a5cb9908dd) (w 0xfc41f98b81873a 0x15045c085429733 0x314a5c0c3f107e6 0x26825d2cbcb0962)) (q (w 0x83483749a18342 0x70614982330382 0x11a2344c3af0d11 0x24247194bcb812e) (w 0x26845e54bcd94de 0x1d744b48bcd04de 0x362454a4bcb94de 0x26845e582c0979b))) (q (q (w 0x384556875c9343 0x41bc0e38bcb9342 0x8e40408260989f 0xc0a040c1e71d12) (w 0xa40bc81e700a2 0xa4c4d082b31212 0x2060be808098a7 0x314c0408fc50471)) (q (w 0x268415a8909189e 0x70409d83028103 0xacc15a896908d2 0x2040ee81811342) (w 0xadc66683028103 0x2444d08c450472 0x7064d08c450eba 0x8341308b631dc5)))) (q (q (q (w 0xaec0cc8bcb045a 0x24240e082f705f2 0x3f12040c0811342 0x2684484808103ce) (w 0x1dd42448b148103 0xdbc2a487d7150a 0xbde5cc85428383 0xbe64c384f91091)) (q (w 0x23924d0cc0f0b6d 0x2345c04b15859a 0x150c2618ece9703 0x91411044c397ba) (w 0x303e34d89e69797 0xd041a285b11205 0x313e1d185a2988b 0x263a595c5d91655))) (q (q (w 0x1b7a629c6991972 0x31860f48235037e 0x200a63ac2cb0559 0x2ce11d82430166) (w 0x36a4119825510fd 0x414432d4c7984de 0x1994338863b10de 0xacc06687d70e12)) (q (w 0x9cc39d816d06ae 0x32261238d8f1907 0x219c70482fd18f1 0xc948108b191c3a) (w 0x91c64187b5056e 0xbf411c47b59b1e 0x32268108c889907 0x1ed464482b71905))))))) (q (q (q (q (q (q (w 0x247c6c589168f6b 0x320e48c89251242 0x24fa554caa912a9 0x32264ad892d0a56) (w 0x3c6421a844d0cb5 0x323624987de9917 0x1ed22e8c36f0ba1 0x79c63c47b581c2)) (q (w 0x252c6cf8946995f 0x116c09b863a9967 0xc6403280c8826f 0x21fc3da811901b6) (w 0x2abc1398f3b0b42 0x270231dc26f0566 0x1f5c3848ef51ed2 0x2264721889a9973))) (q (q (w 0x2e9c5ad83251152 0x2acc5b18cb92022 0xadc65780cd0ce2 0x91c072811901b6) (w 0x1ed425d8b5b84e6 0x18ec24482b3155e 0x228c86b889a8977 0x32e64548899114a)) (q (w 0x32fe3fc8a850fe1 0x33365428a9908e5 0x20f417882431345 0x320c65f8ccd127a) (w 0xc943eb87090f4e 0x2d8c1de87dd1972 0x91c00883650996 0x1340a143bd8912)))) (q (q (q (w 0x18ec25d83bc8fbb 0x46406d80cd04c6 0xadc657859f1916 0x19bc07280091482) (w 0xecc5578f3b0f6a 0xef613982b304de 0x12ee5938a7f1079 0x3a140e08a990c11)) (q (w 0x1e9c64184bb1d06 0xc4225dc2470fae 0xc468088ba7064a 0x98c11d8b5b0976) (w 0xadc65780db019a 0x2abc3da866f01ca 0x185c139826f0766 0x18ee15983bd0cb6))) (q (q (w 0x2f425d8b870165 0x17e45ad85c10622 0x36c78280cd04c6 0x185c15b8caf048e) (w 0x196c338863b1566 0x2abc3ee866f077a 0xecc5208bc90232 0xacc1398f3b0012)) (q (w 0x2ce3da80e504de 0x19618c8065026d 0x116c032853d0165 0x168443f83bd0cb6) (w 0x2abc13782731e76 0x19943da81190566 0x256c5548c8880cb 0x91c19289e68167))))) (q (q (q (q (w 0x25644ce8dc2826f 0x42bc4ac43b3848e 0x116e53187b4877b 0x1e9c6418ccd1f4d) (w 0xc9409b87d7143e 0x2ce1238cb90166 0x16041de84030765 0x1e6c6418e930cca)) (q (w 0x2f43eb85070f4e 0x155c6f380b30622 0x39400480cd048e 0x1ed4032845b01b6) (w 0x98c13982b3056e 0x2ce3da81190dca 0x101c2b585490ff5 0x30441b787451396))) (q (q (w 0x246486b8920877b 0xef67658f11077a 0x12ee304841f1965 0x3cea304cc111231) (w 0x193c2a1463b8cca 0x9bc15980b30c76 0x12241de40b384e6 0x18ec2c080b30cb6)) (q (w 0x1ed408c8b6304de 0x9cc06682b308b6 0xc940e040b384c6 0x2044c088a71246) (w 0x2d8c83a82470166 0x19422d87b50232 0x2d8c78980cd0566 0x1ed4032845b0232)))) (q (q (q (w 0x155c0048de704e6 0xadc3da80e508b6 0x116c5b18fb304e6 0x1ed408c80e500ca) (w 0x10da032c6710cde 0x2ce640865b08a2 0x24b20e0c30f0fc1 0xace4ad893f1d3e)) (q (w 0x23aa1dec6a316ed 0xe646c044519582 0x18ee170907288b7 0x9c4318861506d5) (w 0x7d46e4436b85c2 0x246c48dea83eb 0x242230ac1a31bce 0x34c23a464f946a))) (q (q (w 0x28723eec4930f6b 0x3b9c0a247e1853e 0x27450a805910ba 0x15ce2b985fa90ff) (w 0x1f8657687e110fd 0x26cc3f0829f1d29 0x21d23f0c29f064e 0x2244447811918ca)) (q (w 0xc943f0889718ce 0x1f863f0893090ff 0x2745a890eb1dc5 0x5144ee8ee2911f) (w 0x1f8404e8b510286 0x68451b489190fe 0x1f8446888eb1ace 0x225e0a3889110fe)))))) (q (q (q (q (q (w 0x224444b809710cd 0x234443f8a6f10fe 0x308c46848979122 0x1f8444b80e110ce) (w 0x2cd23f0c89110fe 0x6647ef447b88f6 0xd241fa487f9ba2 0x314c4c843f5868e)) (q (w 0x1504658850e9123 0x225e7a785431402 0xafa4c0cab10a79 0x28c44c4499d80ca) (w 0x28de2d08e5c9367 0x14ea4c0c98106c9 0x267415d4a418922 0x29fe04c8146933b))) (q (q (w 0x25c558c0e1028d 0x674172899c95db 0x2c9e2b290cc833b 0x281a59ac24511c1) (w 0x38bc5a34a078952 0x2b3e3548ace96b7 0x37ea5bbc01118d9 0xc9c4f04bc983be)) (q (w 0x2d4e34e8b5293c3 0x1f82629c4050fc1 0x20bc3f04c5998b2 0x4563518114905f) (w 0x3892351ca351d69 0x1a645a14c6d8d52 0x2f2e1928bca9687 0x38ea505ca0b1891)))) (q (q (q (w 0x3d3c5cf46a58d4a 0x2cb67a78b2c973f 0xe3a5e3cab5178d 0x40ec66b438f9582) (w 0x32267be8cda9893 0x1f82563cac70fc1 0x1a6c3e54c8b8806 0x32be1ac8d4a8f97)) (q (w 0x324a0c3c18714f1 0x156c2cb4a798696 0x324e6f487e08b2f 0x3012659c09d1d75) (w 0x1a745dc469b8d36 0x2d9655a8b649773 0x3342284c5dd0a11 0xc9480f46a98d52))) (q (q (w 0x32e61929042980b 0x3582618c6ab1861 0x91c19b4cd1864a 0x11ee018847a99af) (w 0x2bf208ac63d0229 0xc9c2964afd8d42 0x32be1b08cae8a5b 0x2b8222ec18108b9)) (q (w 0xb847f04ae18d32 0x148651a852099b7 0x502673c0d91be1 0x3342394ceb8222) (w 0x33fe24883bc99eb 0xef2682c23d0b2d 0x362453d43bd85a2 0x2fac7304d099af2))))) (q (q (q (q (w 0x353602680c89a97 0x19626aec1891339 0x349436e4c4f989e 0x401c4e04d5f847e) (w 0x2b6425d8a989ac3 0x363446b44bb9492 0x2be657c8b529ae7 0x23920dfc1bf1e6d)) (q (w 0x6a26bec80f05b6 0x40d42bb41bf837e 0x334c6784d818b32 0x2fc21e842899e3) (w 0x2c5658a88ae817f 0x360e46282cd1315 0x239a6c6c4ef1251 0x264a6cfc835061e))) (q (q (w 0x363448c4da596ce 0x370e60585969b1b 0xce26f4c36f08dd 0x1c9c0b9832f05ae) (w 0xed26f5c4a50e46 0x1b843bd43b58796 0x3b3c2a1477b86f2 0x2cb26f8ce4d17ba)) (q (w 0x1f0c29e4cbb9976 0x333c3518d3d16ea 0x98c52a46a38b2a 0x17fc2a385550c16) (w 0x1f0e7a78fa48aab 0x248a5bacf1d1321 0x115444a4ccfa116 0x23040698820912b)))) (q (q (q (w 0x1fd26fdcde908e6 0x1b463688841029e 0x23144608e551191 0x382658d87d09bfb) (w 0x7f2712d04f0a75 0x1a2c5cf41fd872e 0x107c526468b8bea 0x38b61738f9e949b)) (q (w 0x107c67780f108ed 0x38d612385669c5f 0x3f271dc36f1e49 0x143a721c103052a) (w 0x397628b88451072 0x135a741c49913a9 0xb2c40c4e93879e 0x3a5e71d87289d2b))) (q (q (w 0x91c19a8acf1b05 0x3aee58385b09d6b 0x2512760c7330fb1 0x25344a3892b1c76) (w 0xfcc02a83c29c77 0x15aa762c9ad13b2 0x28cc4ae437786ee 0x24440a581531052)) (q (w 0x56c4004ec992e2 0x13c46424ecb92ba 0x2012642c9c11d6e 0x17fc66f4ecd85b6) (w 0x34c60ee8d3099bf 0x2ffc2c08c4d0ff1 0x1f1457388010bea 0x135c3638a230b82)))))))) (q (q (q (q (q (q (q (w 0xebc33587ff083e 0x19ac3ff4c4d8fe2 0x31343fe87cb083e 0x1fa43f290f70fe2) (w 0x91c27c83251c92 0xf442d84c4d861e 0x6d42b643cb8796 0xd7c5954e49837a)) (q (w 0x1a7634e8b869657 0x3b3e40281531035 0x3b3c0ac814b1081 0x237c2a488dc9dab) (w 0x38de71b88c29dbb 0x1daa76fc09d1f5d 0x349c2a0476b8726 0x3e1c6e68d189dc7))) (q (q (w 0x1e0c2c94d198df6 0x3bae39a83e89dcf 0x1f5c2d787752001 0xdbc76083e90a5a) (w 0x11c1b98ad28b5f 0xe4c212841b1df6 0x152473083e90796 0x2c1c39983af1526)) (q (w 0x2b4e4f387570fb2 0xb1c4e8846b0559 0x272c2b6854f0ede 0xb1e34b870b0fb2) (w 0x1ca2235c9e91399 0x29bc0a2854f812e 0x3b0646e83251146 0x1aba01dc1d10075)))) (q (q (q (w 0x2b720e8c1111eee 0x1f4c58e4add960e 0x38453f4eef8476 0x3bde16d8afc9deb) (w 0x211a232c46507e1 0x36ba77fc97f061e 0x36be3058607083e 0x25044b58f09125d)) (q (w 0x200a782c55f0ab2 0x3c1e3f988011fe2 0x2b2a25dc4bb16f5 0x2c6c2b34acb8052) (w 0x3c2607082c09637 0x1fd2789ca1f08e5 0x1f8434b4f19975a 0x411a78dc24707c6))) (q (q (w 0x2540a442df85be 0x27ec53c41498012 0x17253ccaaf08fe 0x27741dd8063133e) (w 0xf7c5cd43bb8106 0x2d6a1efc5430a82 0x37c6b24b5b82b2 0x3c763358d9e81bf)) (q (w 0x188c4df84430cfd 0x1c4c1998c250e4e 0x17c42c585070f8a 0x31f2221c5070f36) (w 0x191616a82d90c8a 0x2b8263ec0e10ecd 0x17a47c84f218bd2 0x3e3c0de882d1086))))) (q (q (q (q (w 0x20dc42186470b16 0x141c3e287b70c32 0x213a2c5c5330d42 0x213c2c5853316f2) (w 0x9f47ea458b9082 0x19245a6858d1a3a 0x19142e786190d42 0x1f143d385cd0e46)) (q (w 0x1f5c5c68ae10f36 0x20dc41688430a0e 0x1edc30c869b0d42 0x1a8424d849f0a0e) (w 0x19162c58841109e 0x19142838f211921 0x213c30c86a10b16 0x106c336883e8b17))) (q (q (w 0x1af43b7854b16fe 0x2b8414085cf1a3a 0x20dc4168843171a 0x186434d88490d42) (w 0x1a843258647037a 0x1a84353861913a6 0x173e2c58be9109e 0x162e2e78beb0b15)) (q (w 0x173e7668b431009 0x1dfa322c08d14f5 0x55c00946a7821a 0x36720abc0e30fb6) (w 0x2aea3b7d0a31e2a 0x1cb66b58d790e5a 0x29ea416c5a11d49 0x1afc4554843813a)))) (q (q (q (w 0x22aa35fc8311016 0x288c2ca87c515ce 0x13e43e584d7114e 0x22944188a9b075e) (w 0x39fc66348ab8cea 0x39b46f3802d0062 0x19ac4634abb8346 0x23825a6c32313de)) (q (w 0x1a0c1618d7d200a 0x1c6c3e2833b0f72 0xe0477d878f0f0a 0x79c46f883521ba) (w 0x3c7411d8a9503a6 0x36c0b78e890122 0x1f8434984d501c2 0x19d40d185570a8e))) (q (q (w 0x1e143088a548f0b 0x19bc47146118aae 0x2d3430885510f0b 0x1e3e61c88a88c23) (w 0x1e3a308c3250c22 0x9c452a478f864a 0x2f340188bd91e8e 0xf8c6f386151932)) (q (w 0x158c73681a30fc2 0xac479e42719406 0x295414582048c2b 0xb40188bd9046e) (w 0x18546f38c99179a 0x68c7368a030ac6 0xf8c5a686110f1e 0x185455d46118fc2)))))) (q (q (q (q (q (w 0x229a3dcc7e107c6 0x22ac3e583d7197a 0x226420f83e3114a 0x19d454d883109f2) (w 0x17fc3dc89f30cde 0x229e3f083250c22 0xf8c2bf8c991bcd 0x12cc35f48ab8fc2)) (q (w 0x120c44e84890962 0x13e43f083af18a6 0x1f9465b83251062 0x69c74780711be6) (w 0x229c15880e5057e 0x17fc19287b913e6 0x63c4f944838c22 0x63e30885ff0906))) (q (q (w 0x8ec47281e10465 0x1c6c3db833b1686 0x107c2aa87ad0f46 0x367c4698381101e) (w 0x30a417182c30d26 0x19d42ff85571692 0x1b7c04b816e83c3 0x18545a48d9503c2)) (q (w 0xd342ab818f0346 0x24c430885ff0906 0x28744f7418f8646 0x120e2ab87b883c3) (w 0x34ea2aac66f0cd6 0x1fa2308c16f012e 0x284c03a88e11442 0x1acc369837107d2)))) (q (q (q (w 0x1cd43ab8e610216 0x3bec20b84210f1a 0x24454a81d30f42 0x9c42a38611007e) (w 0x1f8446f8483075e 0x233446c885b0346 0x9c203ac61511a6 0x331c0b7410b8aa2)) (q (w 0x1d45a4810b0f72 0x4840d186150aaa 0x42e33789f280eb 0x1a4c5d383111449) (w 0x3345f4847284e3 0x9c2188c10f0282 0x1c241888ba702b2 0x226420f84d70ea6))) (q (q (w 0xebc192880b13e6 0x30e44548e810fc2 0x378c192810b114a 0x1d603a89f3021e) (w 0x63a085cdbf13e5 0x319203ac1e100ea 0x378c0a08299009a 0x22740878cf91a86)) (q (w 0x2172138c32513e6 0x50c3728311812e 0x154604b8c768843 0x1084308c10d10ba) (w 0x13a427782710aaa 0x1d60c781e100ea 0xc443088ab110b9 0x27bc30886e513de))))) (q (q (q (q (w 0xc4608786e4831f 0x13bc2aac54110e5 0x107c1d78d0309d2 0x363c39d879906de) (w 0x5043f080cd01c2 0xc44087866b0cde 0x28740c74611831e 0x18442a78d428c2b)) (q (w 0x1d40c786150622 0xda41b88426831f 0x3340708e6f0e52 0x30c341861f1d82) (w 0x1d6451186d70f8a 0x1b1c26b814b0b92 0x38c427c83af1042 0x211c4bd89771532))) (q (q (w 0x258443c89011dfe 0x1a4c26a893311fe 0x43dc0c780750fc2 0xc46337866b0cea) (w 0xda64178aeb1a05 0x29bc0a380970e75 0x172424b8776884f 0x1a14341847505b6)) (q (w 0x1c6c52d87090676 0x1a4c39b872f0e62 0x2c24190827900e6 0x8ec3ff82b70606) (w 0x79c5568b630472 0x334070873b0122 0x105c4b58885084e 0xebc1b48343083e)))) (q (q (q (w 0x13e4335818f0cea 0xc441b7814b061e 0x2dbc2b740738fc2 0x62415a8617130a) (w 0x296c11c868315ce 0x1d0404881e71396 0x38423b87990e8a 0x1f841b78693019a)) (q (w 0x51c04b8798884f 0x260c20f842714de 0xc44337866b00e6 0xcea039c30f09f2) (w 0x30c3718e49049a 0x1b5c4e587a7189a 0x1d543a98f870e36 0x2040e981f90eb2))) (q (q (w 0x1f2c3c584d70d8e 0xc3c27c83230d26 0x1f841d785490296 0x8cc60185f68187) (w 0x42440c48d7a884f 0x296c14682930536 0xcec13787150606 0x1704213823b1f46)) (q (w 0x1a4c4e58b070b62 0xa4e87b89390a92 0x62435683731b09 0x188411986b519c6) (w 0x1a0c11d824d0212 0x1d543e6833b1cc2 0xc9434982930e32 0x21a4476892f061e))))))) (q (q (q (q (w 0xc4433589390a92 0x13e42038081075e 0x19bc33a90f7126a 0x3f146c944278fc2) (w 0xcea2a7c1e705fa 0xa4c21387190492 0xc3c188866b0d26 0x204477854f075e)) (q (w 0x43dc49a84f9080e 0xa4e3f0866f0cea 0x3bec2d885cb19c5 0x16042b687730f0e) (w 0x9bc0c4830316e2 0x3b847d1899d007e 0xb4c16b8f831276 0x20414982c305b6))) (q (q (w 0x15240a58325080e 0x30c21287e1075e 0x24bc434866f126a 0x153c33589390622) (w 0x38c440b90f711de 0x30e87b88ef0fe2 0x208c20f83af06d1 0x2012149c7e1104e)) (q (w 0x31f2149c29309f2 0x2fca19dc1410dca 0x1e043c38775135e 0xfa4391872f0e62) (w 0x1a2403884970932 0x13cc27a8549028e 0xebc1b7841f06d2 0x1cc19d44278fc2)))) (w 0x63c3f0836f0526 0x378c188866f0cd6 0xe7 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,163424407602926079720237907974),(5,1139547611097399374),(7,1026919682631073931),(9,79174099320848),(15,14362787926),(18,126455515504777),(19,109412682498185),(26,891813343278465159),(28,761192459397087372),(29,128102769434758),(48,8892109845987662585992),(50,1121499123834839191),(55,7526974223339490459784),(57,463044889506033640963557744703),(58,127001982361663),(64,1080966727188471920),(67,1040428282691068039),(68,127007485730951),(77,932341341542989959),(89,1121529362753675448),(94,11677450286),(95,282280555386464868729455443995),(97,31074416515755439491977625034281181213),(100,6936786505969716887692),(101,16442949781),(104,316947410474810426097557692478),(111,8523364137141049614489),(133,95668048937023),(137,6899906541816393212043),(138,1035928528602734689),(139,74961887142624318423302241),(153,9335043392731394293913),(154,616568194535689516738900566168),(155,3506223),(158,84672462856327),(164,8486434621845811880075),(171,7932780074412939157537),(175,9262120995),(180,106663836205190),(181,106664104640646),(182,106664641511558),(183,15234842758),(184,911232676960712175905661231149),(185,14905419600110310195234),(186,106663970422918),(187,106664238858374),(188,106664775729286),(195,8412526041763293757582),(199,788216254841970751),(201,1139547609419407541),(202,10846928735012546469894),(203,3367551376800435435113348226649338853659590690),(206,1121499123834757255),(212,819750800968704134),(213,1035923583082487942),(214,1035927981128999046),(215,1035927981531652230),(223,8892371075109162901638),(224,702640715096104976),(225,9298212975316300472413),(230,1121515067826962569),(231,1094496220117393614),(232,14698127495),(236,1342097980676988938),(237,1342130966025822218),(240,1491007),(246,1053944579064430763),(247,1053937981860438154),(248,1053944578930204810),(249,1053944579064422538),(250,102266662354989),(254,3166841946426044110890936057734487742502641690),(258,1026919682966642856),(264,136905372786861),(265,66498447057536491931697290),(266,132503836164269),(276,38690090862199910749888537),(277,71335294362919492103053487),(288,13577348635934796931113),(291,129),(297,842269349196734606),(302,1085469776858718353),(309,1378131176279400466),(310,282280554021248159845097685010),(312,8117391646832060006463),(314,6936818044912748806298),(315,133053390684339),(321,14698537099),(322,1558330689396105290),(326,103916131229862),(332,8117522241875204046988),(336,74962256289190918019350625),(344,14429921343),(345,4908897787115657044932762364526618),(355,95792025181537141922588882546873236413758416766681122),(367,6752323568832181616776),(369,12416393279),(373,9187505471138766872729),(374,12215238702),(375,1103501218134016168),(376,14362001441),(377,11806492698715896414225),(379,1026944424931352718),(380,9298212941231439978587),(392,56524034363513552725827647),(393,116009685147786),(394,307039355139001662269479469084),(399,851282596235452572),(404,123155504037921),(407,15089945614031377539106),(408,1116995522328051832),(424,14499591248083033849922),(429,73148498570861901555875974),(436,381313340751447540807611498559),(437,9187573047676252905653),(438,13208337187768711700553),(443,59485062437019639940397353020015870024),(444,846849518089030855946956030024),(446,85772108693537),(448,102265051611169),(451,11437526324480443850790),(453,616563963332200838486138675369),(454,118209245290641),(455,1035945575932575944),(463,1116971880478548015),(464,136905372786864),(467,1089984369185931361),(469,2028466290842674116885172300431366),(470,13651153627726985224245),(473,911200040096166724809433808943),(474,32040223946947669726396426),(477,113813211979915),(478,299616551934913580619228512281),(481,69823436044572409723961478),(482,8633995072432229269527),(483,1053962173263995018),(485,199018786078797),(489,819734303528837174),(491,8560329705974331457736),(495,1026944423118971021),(500,1504245711217672206),(506,13893132430),(509,616564870211096047189250138316),(512,289710916110942006585965477898),(528,12483682458),(531,1717361570478530721170360724664267818513457177),(532,282280555275775397087943393298),(533,846853145309220565352855535686),(534,74962256293718161173332102),(535,113811198656646),(536,131956429406394),(537,119861130461395),(538,133055269994707),(539,133055538430163),(540,133055538446547),(545,11693407059937574635498351071363684942477246398498),(547,819733753772818478),(552,1597518),(555,12765664862996902658067),(556,1013427026764472460),(557,36271648864092855810228258),(558,75264561580636857687212205),(562,623996742093032377856529334414),(563,34154183757651457591156758),(564,68915671633582329186009230),(565,512550097853628208801517125670),(567,1540279456911474758),(568,12617969311018801217558),(569,1540279456911474710),(570,1540279456911376406),(571,1540278906820018198),(573,126458401448087),(577,8929278100994103042111),(594,2434136767347830231678982132613144),(598,8412692696941886718105),(605,40213893525859268897552254628077748274),(607,517250467903347459517702984790224400875586),(609,1026944423991386257),(611,1035947225669820618),(612,1117015867454570701),(614,1117015867454570648),(616,136904567079064),(617,1053965467771551777),(619,1558296054712647754),(620,1558296054712647706),(621,1558296054712582170),(622,1558295504352788506),(623,133055739748507),(624,75264524637605818181296335),(625,8929264587446643253417),(626,8080642278821190549639),(639,122408351372412926619615298),(640,123314123386407213708361757),(642,2515266406971510306941989988876316),(643,27717009470),(644,626472924402994984521878175920),(647,9335079445721964413122),(648,5111781311527983705351631355232316),(654,1008882191826165785),(655,1135030266232520860),(656,75264524642109967430238414),(658,4612208489316584243260),(659,58491143595836943550005854831098126368),(660,856730678146176996341057290266),(661,34760233285634986286137366),(662,4722830383870988599310),(663,626470506182456906985476997296),(669,12987084341976316444704),(677,194620672491619),(678,194621209362531),(680,12282355847),(681,15705358563),(682,120955541176416),(683,16242262243),(691,576494840922374176),(697,1085476923818508455),(700,9187564043226314096814),(709,74959156763271189135605788),(711,13282160193960348811304),(712,626472924402904899882799308945),(713,13282196226605859799080),(715,277330306866150144393750085666),(721,1080992019110232232),(722,623996742093032377854448730280),(723,9150666051479267508390),(725,8458081755156015649691427482067026),(727,2596413379568870830008062401961998),(734,130305953980587),(735,8929061902373466005673),(743,930978063257944152151251673116),(744,103367400792108542871592982),(745,2515288693821595256373964144181282),(746,13429788193594314162220),(747,1089973376687325319),(749,132506923163821),(753,1135039063399415980),(754,1135037413930541228),(772,6937153602761000305435512970862614),(775,614091105937177056826095231183),(777,986406528176316550),(787,13724918087124272185396),(788,819754099772031030),(789,921139219441970303187357696050),(796,1117027414004367540),(797,9187573055923462529205),(800,63145794043468081231188187460934246448),(801,14698274955),(802,127008023109777),(807,136904701403248),(808,576491541783322641),(830,118761685926071),(835,1932092074401251350),(837,132506856521949),(838,4888640139939716502281388394299568),(840,4746638506656493238599231621021722),(842,1135030265225281660),(843,28992077886),(845,4612208498113751253054),(846,4612208495364301094974),(847,14497112150),(849,75264524660127115457077442),(850,11806461176816637050897),(851,1116979029653635192),(852,792351447766887042227961823264),(854,14351864145614343323654),(855,14698127502),(856,14499438098204019736582),(857,19948530528354027813552134),(858,14315123789751604543522),(859,963869287847886934),(860,14942159955973048975366),(861,15089733908562725388294),(862,15089887040847405711394),(864,3481969),(865,2810167),(866,3547439),(871,3547417),(872,123155772473377),(874,3514653),(875,3547421),(876,3350817),(877,59822521210098784730594229708680224808),(878,14794739135668052885538),(879,1058448728514674830),(880,3187015),(882,11745312907),(883,3186987),(885,3285287),(886,3350823),(887,3219763),(890,38689611206323248063561770),(891,1121528812863414441),(892,117570471080877648846643206),(893,11745312913),(894,57491443542417847953778846112267059206),(897,76171477306278366437540040),(898,75264524642109967228846280),(899,3449143),(900,3449175),(901,3547447),(902,3350841),(903,1090003058870198351),(904,9262121027),(907,8596867365216134987910),(909,3547457),(910,14647165200672710262850),(911,13208413748962376736809),(912,3318099),(913,14942313105852063088706),(914,9262121061),(915,15052993570294320398402),(916,126453099315302),(917,13208765035231608365154),(918,69823804979453883109982376),(921,3481935),(922,3514703),(924,1085497268139040913),(925,133050169081970),(926,114852565094406983399596124),(927,2810177),(929,2596433184796295188168745448374294),(931,107212048482320),(934,316947410622438421332469669935),(935,4612208498113751007292),(936,3416411),(939,3514715),(941,1008919575892967457),(942,131950657454192),(946,3514721),(947,85771169087516),(949,13208413754460270772297),(951,75264524642111064458494120),(952,1080947483117223969),(954,3449191),(955,297140974714950986839901093940),(957,893896075285153764909821575240),(959,136348703965304),(962,16242270322),(963,3416427),(967,11677876287),(971,842258351462817825),(972,128652122570858),(974,981863890114265121),(975,1085468127255666827),(978,35063091988392191936053318),(979,3449203),(984,896299898462388364),(986,12617969311017995788313),(989,1026942225639629000),(990,14429905050),(991,309521584070553913464849694749),(992,4612122917624927993888),(993,1085491218274820249),(995,4237315833064303522959802078134545244209348674),(996,113809789468811),(999,1053928634199359594),(1000,576494841190809632),(1001,16174678125),(1002,5050916748228279694518374726336544),(1003,28186771518),(1004,28455206974),(1005,118207634554904),(1006,12618009843414642122777),(1008,639039),(1009,122408203798455938494070850),(1019,648594221636526105),(1028,83572145831960),(1046,136905372663977),(1057,127008023109807),(1065,131951798304880),(1066,1121530461929537689),(1068,100064820248630),(1070,12483379334),(1073,1135039055814991951),(1074,38689574245281106233901082),(1075,113258959781966),(1077,3539006),(1079,119856029548634),(1081,123154564431968),(1082,13892763694),(1083,968374536943911051),(1085,68915745429563624255717533),(1087,579424854020289055635369484460),(1089,15101173917),(1091,1094477526137757862),(1092,981870490875019297),(1093,120409006760070),(1094,1135006073687965820),(1095,1058459724167897239),(1096,1135040162104877170),(1098,72846340947973834647601346),(1099,1139543211977072834),(1104,1053965468308422689),(1109,69823804974937639165935679),(1115,7018293144695921571928420030791706),(1176,12214329398),(1201,1121514516997619865),(1209,15772278923),(1212,8855473083357954695207),(1216,596756016009297068013580206256),(1226,13429788191944845393964),(1227,95667176218673),(1228,1117024664017289336),(1229,196819561537603),(1230,1121499123901980838),(1231,13892935819),(1232,4722848421910810181674),(1233,562984041503260701),(1234,9150666047626010296409),(1235,113813010899089),(1236,3449209),(1237,36574175471422334782791712),(1238,118761685901447),(1239,109412398870107956041179215),(1240,9335174030110903435433),(1241,599235519286180858117442887712),(1242,12215238719),(1243,1914087023150121030),(1244,123314123386405015691821122),(1245,1116979028982546552),(1246,9335151512113102160045),(1247,4722911482202137542712),(1248,4722803382616941117472),(1249,113809789468817),(1250,702637417165496353),(1251,73148498426729119146492038),(1252,13892673607),(1253,3481959),(1254,38689869460746876463071270),(1255,109412029908202684592807978),(1256,4722911475605067776056),(1257,4464634545523806371902),(1258,124528251295934270583078937),(1259,12765664863547799822362),(1260,127008023109834),(1261,74962256293719262832951494),(1262,13892804747),(1263,129206509478030),(1264,11142297321521979711530),(1265,1441214006924009504),(1266,8855419025868775497821),(1267,28723642430),(1268,13892698183),(1269,100617260548135),(1270,13892788359),(1271,12483739711),(1272,118210789073046),(1273,12483674175),(1274,7637848342013284106256),(1275,118209782169742),(1276,1396182408629731366),(1277,113813212414091),(1278,109962371203209),(1279,139104396075240),(1280,16980386011),(1281,1044962122311065775),(1282,15101141145),(1283,1013429227600052344),(1284,16711950489),(1285,842257252689756246),(1286,14429667481),(1287,1135039612953886923),(1288,16175112241),(1289,15053052125886106165314),(1290,13892968602),(1291,117657006293078),(1292,136351656902713),(1293,1134985730172354606),(1294,12550848575),(1295,3514711),(1297,3383643),(1299,13892763787),(1300,11142617080943813640206),(1301,69520097636362101646024718),(1302,138547727220860),(1303,102265118744710),(1304,4722875423716157022240),(1305,1139536065151385753),(1306,136905372786883),(1307,136905372328105),(1308,981863342841479246),(1309,3481903),(1310,981863889644036125),(1311,1008884940605751374),(1312,106390195037559124419862560),(1313,96718788444594050402025519),(1314,7822338331541016494214),(1315,9187564043225576104141),(1316,4722888963653842223154),(1317,846824135369716858559388114966),(1318,316949224343263281998092230681),(1319,4722645736836559159318),(1320,463901001410535438),(1321,4722762847470307754006),(1322,1040432131183337622),(1323,9150593984536427307062),(1324,203417369329699),(1325,3416445),(1326,1117015865104793657),(1327,113811198787734),(1328,13892796555),(1329,13893066891),(1330,113811266068650),(1331,76472970819354333613318338),(1332,14315123807345938333762),(1333,102814740168794),(1334,96217603424395),(1335,102816082477195),(1336,14430003350),(1337,118210855911559),(1338,34088887386144),(1339,34760011924706101771681818),(1340,616566985314712985882693402763),(1341,127008023109774),(1342,1896072624640409638),(1343,113809789468807),(1344,576494841190875168),(1345,1139536065151434946),(1346,38689426653311919024750614),(1347,139104395829424),(1348,819741453911638070),(1349,2941271),(1350,15101173963),(1351,123708951339183),(1352,968376734692081697),(1353,38689574245281106435366974),(1354,1040432130981970062),(1355,8486484121853924925523),(1357,1135002774078464046),(1358,1135035759427665981),(1359,1040432681274704047),(1360,13208413754460270542886),(1361,95666773737518),(1362,1135020366264647741),(1363,68010047157495888950247560),(1364,8634112177563386011744),(1365,116560246309013),(1366,102816149790859),(1367,16711983288),(1369,1135030266030686301),(1370,14497276099),(1371,1914089222441812010),(1372,16174678121),(1373,73148535500378296238399663),(1374,833263249520951440),(1375,14429839495),(1376,1695939),(1377,37783211921947516931080224),(1378,15101255833),(1379,299615645461891783584133873686),(1380,1135037413930401964),(1381,13892771975),(1382,1013428126208983073),(1383,1441214007192444960),(1384,1008926723457204320),(1385,1427404240375257292179721552501433272480579598),(1386,2170465435547780508135207559380998),(1387,102264178589712),(1388,3416435),(1389,3088755),(1390,1052357241145241328294950420550),(1391,284758551601733291994249576486),(1392,4612231017211466842174),(1393,1053944579265749130),(1394,136349642858551),(1395,14020088512500852293692),(1396,14430101639),(1397,10334953487),(1398,100617059254407),(1399,13893189767),(1400,13208332681418425950255),(1401,13892763783),(1402,129207314800782),(1403,11806461172968749006865),(1404,2596457950851078562343034607304736),(1405,131955220938849),(1406,4464621029226359275576),(1407,508940846511808544),(1408,136352528539703),(1409,1400971),(1410,1117027414004408500),(1411,3481963),(1412,103915594293390),(1413,76473192207292168823758991),(1414,132506990731465),(1415,13893034119),(1416,136905372786737),(1417,1080966174814380079),(1418,136351925583929),(1419,8486322008206566809616),(1420,13892706350),(1421,72541969292404120653070368),(1422,131951059410991),(1423,14020088508102268911676),(1424,11208343687),(1425,118210050629785),(1426,15101239507),(1427,130304208887976),(1428,118211594215559),(1429,616566986015747811327707029698),(1430,1117025214578606280),(1431,8412728726839155589314),(1432,8929206034605582499975),(1433,9187505493132019597506),(1434,131953877983279),(1435,1116999372497830022),(1436,8412728726839155581122),(1437,707148714112761880),(1438,14429593735),(1439,8634116677871190270156),(1440,8412728729038447247554),(1442,1026944424528675010),(1443,100615448510488),(1444,129204361674891),(1445,465522895143708307142464802077541291606022),(1447,8523269561548874670223),(1448,13893132463),(1449,12987070831177367224352),(1450,8486326530506415587462),(1451,16711950551),(1452,7600743172038122463310),(1453,6752206471939576045596),(1454,123709488259223),(1455,873801143792525446),(1456,9298280542513307254996),(1457,10335953035),(1458,69521389070625237620080840),(1459,66524144861216),(1460,14697971846),(1461,1117016417008984216),(1462,4722780864068645797914),(1465,599232802892935526924194168989),(1466,9298249004116675018845),(1467,96768768565387),(1468,4612231017210124419128),(1469,27918336062),(1470,13893197963),(1471,4722888963654916128830),(1472,125359426756753),(1473,54408008319310178454085665),(1474,53330005327897),(1475,4722929496601989447742),(1476,977398780709625990),(1477,12483674158),(1478,4612231017210392854588),(1479,131953073193023),(1480,4612122917624525439038),(1481,1121520016703504534),(1482,11806479191216153165853),(1483,13356005721448725102666),(1484,1026942225639661710),(1485,8412728726838417309849),(1486,931027632500050764523706253337),(1487,1135039612953886941),(1488,1040449725517127830),(1489,12765709902292852490266),(1490,616563661211475943816349417666),(1492,13892763793),(1493,84672462856331),(1494,576491541783379985),(1495,282280554021248159845097685015),(1496,1085494518957400233),(1497,123314123386402266375880770),(1498,1035925232752582790),(1499,4612122918174683807776),(1500,4612122915973915475997),(1501,4722645732437975711782),(1502,4722803382066447106074),(1503,544997681010171936),(1504,118761685926023),(1505,62126433886240),(1506,15100256345),(1507,8486475169637500305608),(1508,132502896615563),(1509,1360149213027319846),(1511,8486331036855090659496),(1512,130307229155533),(1513,15906644173),(1514,623996742129952822722539536440),(1515,1121523315976634537),(1517,1121523315976364201),(1518,13893189777),(1519,9187523502580377649304),(1520,1121530463808970968),(1521,13892698251),(1522,122407429021691294494851138),(1523,133606837706953),(1524,1843289),(1525,1843293),(1526,623997044361407791257462669479),(1527,15101263965),(1528,614085967264501865862003212471),(1530,1139547610225057986),(1531,118209178165311),(1532,118209782038662),(1533,1843413),(1534,1040450275608510671),(1535,136905372827879),(1536,1228827),(1538,792356585258722914493660520480),(1539,1228939),(1540,11806425144171730042905),(1541,2454431560583041301546289728946210),(1542,117659959247000),(1543,235303877877822),(1544,846820508149126327687409426454),(1545,15101288653),(1546,1035948325181448397),(1547,76473708761179824573751496),(1548,284757342233196325944452268058),(1549,1163291),(1550,139104396075184),(1551,1053962173465329862),(1552,58491143595840572172175143684769849376),(1553,12550791307),(1554,15089999657227509891106),(1555,16617114724944771795730637837180223498),(1557,1053956125815570603),(1558,188030850195478),(1559,18777373906753686220839840057850413062),(1560,36574175444400737421295648),(1561,8486322025807343861928),(1562,127000640020519),(1563,7627077366491404415415201427030088),(1565,76171514199766513923948765),(1566,9187564043226314367183),(1567,12618009843415447429145),(1568,1612345298024734790),(1569,13318999609771288756258),(1570,199027308986435),(1571,103367400792108542938767439),(1572,8560329705974532849870),(1573,3383358),(1575,75264635363109005356892328),(1576,1121515068766748853),(1578,13892796561),(1579,118211594018951),(1580,27808651491862745717096462),(1581,6494019569317285339151),(1582,8486466158039527440518),(1583,12550643735),(1584,1058448728514699406),(1585,76473745654661373983580336),(1586,824254399454986286),(1587,13892796462),(1588,118761685926041),(1589,13893157009),(1590,11806479219253095694365),(1591,16617195862012337906097615151594356742),(1592,284758853980834210783664201807),(1593,1035945575932559499),(1594,11437260579115939078166),(1596,596756014607177867081553363110),(1597,11437620870935627620390),(1598,824244503850336284),(1599,1261591),(1600,133055538471123),(1601,7505090787060779112545627602010162),(1602,4422075372045669932871609907396640),(1603,9335079443521531822237),(1604,9298280542513307295960),(1605,7584096319),(1606,5608458770086332391440),(1607,307042983687456028022492430370),(1609,2332742054721546701964535277076506),(1610,11806353090426855424025),(1611,1085489020795371696),(1613,8929206035155875692742),(1614,8929264583050610270409),(1615,13892722759),(1616,136904768422005),(1617,132506990485703),(1618,102814740168732),(1619,102816619405465),(1620,1121523315305160857),(1621,1121523315976560841),(1622,127008761258150),(1623,1117025214175879373),(1624,9335137988668561154249),(1625,579425459663930110099156189318),(1626,1044962122311327951),(1627,102816015007790),(1628,792357796324418884868403224608),(1629,74962293209726507833589975),(1630,1135039612953878729),(1631,4665484090702750609235246634418192),(1632,120410416062609),(1633,8560329705972183711912),(1634,1089973376687325334),(1635,1089998115900416135),(1636,136905573728345),(1637,136905572950073),(1638,56829405732447546522087118276326309910),(1639,8855473096552094556231),(1640,1072111387911986396603986739214),(1641,9187505488733838868674),(1642,12618090910408166268950),(1643,1441185969645944864),(1644,9187505488733100589209),(1645,76473745650164369345388712),(1646,623997044361412295409798979800),(1647,9298280541962477576307),(1648,1139547610493149365),(1649,30225064158939170161885194),(1650,5050916747929848845424482624012482),(1651,96217603448967),(1652,9187505493132153921730),(1653,14698127510),(1654,1612416766616059942),(1655,12618090910408166268998),(1656,616564265674340709086543667369),(1657,1085491220087062704),(1658,1540314091594899538),(1659,139104396075113),(1661,9187564044322335940742),(1662,309521584070535899066608844832),(1663,36574286124867380379582496),(1664,13893156910),(1666,277330306866150144393750110242),(1667,74962034905763282190721176),(1668,8523413693780991590574),(1669,12282175630),(1670,1117024664621359281),(1671,8597218666330316988586),(1672,927841585306451985),(1673,972895730905047175),(1674,262473513392650549699564290058),(1675,1080977172481187894),(1676,1085474174569488529),(1677,8302030241399103266870),(1679,819741454247182390),(1680,74962293200719308108980422),(1681,11806479223652149010464),(1682,114859759342597480827494432),(1683,8412728729037172129949),(1684,1639378441600868396),(1685,14905419600110645796898),(1686,1089990971020664967),(1687,13651153631026661310546),(1688,1085470326278955150),(1689,932356186829086859),(1690,119861331804371),(1691,8486322025257252274310),(1692,120958493655094),(1693,8633913992245169733770),(1694,616566986015765833424005963970),(1695,1044962122311000233),(1696,132506923172011),(1697,12550643854),(1698,13893157039),(1699,842273196279382070),(1700,123314123386405014953541657),(1701,12766160267753147719706),(1702,56826155056903920743997579),(1703,134706416238771),(1704,1089956880120168509),(1705,1135040157474242621),(1706,15975159617400802197518),(1707,9187564043223428407462),(1708,15503843463),(1709,8633913992245169840270),(1710,1121499123901980711),(1711,4471816694674765146555282656568727401299984416),(1712,5111677298569826727285816451121184),(1713,131956429406352),(1714,1040432681274695830),(1715,873794544507895942),(1716,981902926401323098),(1717,1040455773166624934),(1718,8523413684433464967302),(1719,130306021105806),(1720,76473487400254785128300658),(1721,123157785804833),(1722,14698029195),(1723,15369437304),(1724,69823804979453883109982342),(1726,136351925338169),(1727,73148904228073844054827122),(1728,1085497268072366249),(1729,1117024661197946937),(1731,73148498426729119146492047),(1732,127008760782983),(1733,111829881547431942942285874),(1734,9298140911124588765262),(1735,100615448510550),(1736,963870386017198219),(1738,873799495061913738),(1739,10537255051),(1740,8486511180284925698087),(1741,9298244509316563935374),(1742,1121528813870399654),(1743,138550948626493),(1744,4103511361042210295020694892911508331650449442),(1745,8412728726837745918105),(1746,9298275974030614200352),(1747,1228815),(1748,1085468127255675049),(1749,1089957431755284594),(1750,133050638917746),(1751,916151799441142539984130727986),(1752,16241279009),(1753,102264245985359),(1754,113262181089393),(1755,1089957431218323570),(1756,1008892086827352125),(1757,9298167905235635920957),(1758,125907906732129),(1759,12550643862),(1760,132506252230832),(1761,164715276911536210420766502787198669389858),(1762,19948973322278186973741062),(1763,1089970077414260850),(1764,102266662387880),(1765,11745280135),(1766,11745304711),(1767,102266258841655),(1768,8412526042313250930856),(1769,1089955232597753970),(1770,102264245854287),(1771,113262181089377),(1772,1053944573493633099),(1773,1089982173786554446),(1774,1540340479873966102),(1775,106664776032399),(1776,133055671844960),(1777,12282183833),(1778,990878239617589387),(1779,8523413693231168536710),(1780,12618036865563303231567),(1781,16070165170111809658597839933443613082723850613281160350154784),(1782,1089984367172526097),(1783,139104395583661),(1784,76170739364449026380628113),(1785,118209782096015),(1786,927827292729384988),(1787,1080983771161567322),(1788,1134992874514653275),(1789,846820506821127387566534443087),(1790,911198831170329072692273528880),(1791,123155705282656),(1792,113811735650449),(1793,131953878761569),(1794,9150593952648576835612),(1795,1139512972051587184),(1796,72541969292404120653103136),(1797,118211392774289),(1798,131955221282960),(1799,1089992070599164000),(1800,14429905030),(1801,8929215042348351627343),(1802,1008926175781945437),(1803,1139543212648366256),(1804,1139536065151557826),(1805,1026944424528593053),(1806,11745222672),(1807,1135026963334570077),(1808,119858981978175),(1809,118209245298823),(1810,67797767510161627584789409332214644768),(1811,56523739179596072250032191),(1812,824256600088952967),(1813,74962330121229603585056975),(1814,1121530462734835865),(1815,103367400738063147178860569),(1816,7158178974346683555903),(1817,7158165463547801419914),(1818,34088618950688),(1819,8634112154473641828406),(1820,842269348727054478),(1821,59487983428382150590640564383324520527),(1822,100065759191064),(1823,8670811983991209574535),(1824,963870386151424134),(1825,972877035583225992),(1826,13892968519),(1827,138550679928895),(1829,1135028616763613340),(1830,1135030815786868892),(1831,1040455770549117063),(1832,96768768532615),(1833,9187577558973266985127),(1834,13577348635934797389872),(1835,13577348635934797389871),(1836,1121528814205984944),(1837,136905372336297),(1838,1139534415615557660),(1839,9335174027362191507637),(1840,12765628834750780792858),(1841,1117024664621359272),(1842,131957033476281),(1843,1121523315976298665),(1844,4746653366473757432138642799214726),(1845,76473561164692741804105885),(1846,1040455772025577647),(1847,34760011924705551143452694),(1848,1116994972370542679),(1849,9150269683578593550423),(1850,873799495061684358),(1851,1117015863091470423),(1852,1117015867252736089),(1853,104579721136910600143331354),(1854,986394982230483078),(1855,842269348727013518),(1857,124528251295933720827265049),(1858,8929233021562488823895),(1859,1080947479962837016),(1860,96768768655499),(1861,1026944424797028505),(1862,128104850071694),(1864,579425459663930110096941596806),(1865,1558295504352813130),(1866,981868287690743863),(1867,59487618107295779518994961689299574863),(1868,15101288605),(1869,8412728729036769173657),(1870,68917073748282960992985282),(1871,38689869393186286123597850),(1872,84122774093878),(1873,1008925627905581208),(1875,10268844167),(1876,968374537145409671),(1877,9187568539678377894089),(1878,8929061901823173116039),(1879,12765664862997775466522),(1880,13208386729564038815782),(1881,981886983818403975),(1882,792356587398716327545924870176),(1883,927827294809759772),(1884,8744810635517526139046),(1885,1914089222441812042),(1886,1121521666641985730),(1887,13208337187767973437478),(1888,126453904359487),(1889,9298194954321929101383),(1890,8523368657784718016706),(1891,101167351849095),(1892,1139547053219913757),(1893,1117015862554853409),(1895,1008892088638775320),(1896,8486466127797655748697),(1897,11745280145),(1898,123155772538913),(1899,79724123611272),(1900,1121530463808970936),(1901,1139539362478129323),(1902,1053968769125081187),(1903,1035941725963935914),(1904,873799495061987466),(1905,1026944423521960093),(1906,34759975017706604842237978),(1907,15053083657681976754216),(1908,1121523862846480534),(1909,1932087675817869326),(1910,1116991675178483832),(1911,79172152467503),(1912,13087727702),(1913,846818694760842776950768074774),(1914,113811735658631),(1915,4464621029226359275545),(1916,73148646203360735290384559),(1917,13355924648408021327914),(1918,118209782366271),(1920,139104395591853),(1921,1058442681200779430),(1922,1666464917665529957),(1923,7505115550092362133623752429551632),(1924,100617260679303),(1925,68917073748281861346967709),(1926,1135043461781430389),(1927,76171477310752275358351477),(1928,1089984369185931377),(1929,1932092624492707862),(1930,124806650757288),(1931,68915671629080378624761991),(1932,67705159137225994754449440),(1933,3539151),(1935,30225396227355194209665034),(1937,9150404784419448447030),(1940,1085495065290563751),(1944,103367622207080622914215958),(1946,1040432681274720431),(1949,9298280542513306992820),(1950,1040449723772100783),(1951,932341891634380939),(1952,74055635657431192826331271),(1953,38688983890914605919617038),(1954,1053941280395296874),(1955,1026919682631098536),(1957,8486430115490425069607),(1959,1974501),(1961,1139547611231748280),(1962,8486484121854260568154),(1963,8265123242997524987979),(1964,75264524642109965081100456),(1965,8929151952371149299727),(1966,599230684468377668925912498208),(1967,67706708771828323725066272),(1968,8265123215511814979677),(1970,5756032745219017154593),(1971,564555065922452715531917860897),(1973,70729023428980979902242951),(1974,810742502202146832),(1975,1035926881885814886),(1976,9150620988537844391975),(1977,2028471242602572963435951522136070),(1978,96218677297287),(1982,16711983320),(1986,7158165463547868733606),(1987,132502896590993),(1988,6863017558368784269427),(1989,2434178864865948503441732438204450),(1990,747805852612919969107342098470),(1994,113812004118673),(1995,282280555275775397087943393307),(1996,8523413693231168536719),(1997,10537279627),(1998,1080977169528700945),(1999,1121530462734844057),(2002,1026944423119003801),(2004,15053083660431359901748),(2006,113811198894215),(2008,96217401974833),(2011,16980385949),(2012,96768768688143),(2013,224307486441571),(2015,13872496542763753201720),(2017,1121528814138876109),(2018,873798944500670602),(2021,1121521666642108610),(2023,1121521666641903773),(2025,14020538874663015440444),(2029,623997044361407791257462661287),(2031,8633913992795529773222),(2033,139104396075057),(2035,487304290122605574901487157182466651111458),(2037,1080987069696786566),(2039,1116992773615460380),(2041,623987672972052396215984635936),(2042,9298276025712023183453),(2043,32040223946947669726396443),(2046,136905372278833),(2048,108202661326189092844003375),(2049,136905372278929),(2055,819738704729284624),(2058,1139547609419391129),(2059,70126220951324129169359015),(2060,12618469225971206258775),(2061,12618662935181008764995),(2062,1116992772810154000),(2066,104576695564622343550132250),(2067,9298140877039728304144),(2068,9298140877039728304207),(2069,1135039057962598461),(2073,1693423836756484184),(2076,1121528813870317752),(2077,15571148995),(2080,9335043388333347782801),(2082,2535548817784198423396314847182882),(2084,9335174030110903173301),(2085,127006680727726),(2090,132506654679185),(2092,1121529912375025817),(2093,108202698242195238399959087),(2094,13872496536165609562167),(2095,13208332681419566997542),(2097,84672664182919),(2098,1117005969499996217),(2099,9150404814659709632569),(2100,810742502202245148),(2101,131955221282913),(2103,1080962878159519856),(2104,139104395698349),(2107,132502762168459),(2108,1139547611097522381),(2109,8523413675636834746439),(2110,108203104088588605979025455),(2112,931005871798895159291025457208),(2113,886401642303803698614343491631),(2115,1135039061318303868),(2119,1116994972370608217),(2121,9298275989428407902297),(2124,69521167673662056447795350),(2127,1040450275608486038),(2129,1026919682631073959),(2130,119310837670039),(2131,125903745982561),(2133,599232499111769452597506064552),(2136,8634085150470546735193),(2137,13892821131),(2138,963872585040011353),(2139,873799495061840010),(2141,1040438178900009098),(2142,12282110087),(2144,14429905041),(2145,119859250954390),(2146,10537320587),(2148,102265118662790),(2151,14429913271),(2154,1008892637925654624),(2156,1117016417008943256),(2157,1117010367815549017),(2158,981886983818158173),(2159,8117553796209653702795),(2161,69823804974949734531809414),(2162,74962256293718160435437736),(2163,1008923976758403161),(2164,9297843626821280489496),(2166,9298167937122211668057),(2168,623996742093032377855321178280),(2169,70730757467960454830981289),(2171,968376736504209471),(2174,30225912736189258144243752),(2176,9150666047630171045977),(2177,1117015867253014617),(2178,14429904959),(2183,96216864792609),(2186,133600864116769)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577496 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bec03980c31079 0x38a2039d0f7031e 0x30e08c8ca518fa 0xa4e16081a11c4d) (w 0x363c19dc36f1cdd 0x3843cc873b075e 0x30c27c8293019a 0xc44039811905fe)) (q (w 0x63c3f0866b0cde 0x302c3bb4073943a 0xf5410183990a92 0x1a14341844b0512) (w 0x49c09485710ade 0x288c36b89cb0f8a 0x1a4c73087590eaa 0x11da061c7e106de))) (q (q (w 0x1b5c384812701da 0x29dc26c87590ea6 0x1c46ad40ed883e 0xebc0618c590312) (w 0x3b4471866711be 0xe044078421020a 0x437441a88cd10b6 0xdbc0c78d9f09aa)) (q (w 0x27bc33a910511a6 0x1f8403a807311ba 0x27bc06d90c28187 0x13540c780730186) (w 0x4647638aa280e7 0xb8c1768de31a16 0x30e039832513e6 0x105420f90991131)))) (q (q (q (w 0x32da093c7e107c6 0x6241ad889915be 0xaf415f8ec704c6 0xf8c26a8147024e) (w 0xc9445182ed0fc2 0x32da093c5ff13e6 0x107c1b48129875e 0x1f845fb889906de)) (q (w 0x20c427c89f31146 0x63e03a8073064a 0xac444c8427196d 0x1d4451818f024e) (w 0x202c449889f13e6 0x1e3c03983250186 0x1cc3c7412780e6 0x1f841b780ec831f))) (q (q (w 0x3b4882889881db 0x52c0938105031e 0x2a6c27c80c31016 0x228c17686751062) (w 0x30e0398075064a 0x3941ad8d2d13ed 0xbb43f083e31132 0x3b63c785ff064a)) (q (w 0xbb427484ef04e1 0x49e061832500e6 0x228c06681290675 0x1e3c07687e1064a) (w 0x1cc4f980c3021e 0x42c09384d500ea 0x24c2039c0730186 0x128c57c40759b9e))))) (q (q (q (q (w 0x3b608c873a8187 0x252c4488b7510c9 0x49e59e8db68217 0x1a6c08384410851) (w 0x21345ba810b1526 0x22444b58463024e 0x42e4c8807309aa 0x1cc27984171525)) (q (w 0x4a65e28e60824f 0x50c0668105199a 0xdbc1f48071028a 0x1c8c3b6854d0ad2) (w 0x3c440858939024e 0xebc4d783f907fe 0x13544b5890b07c6 0x279c3ab8a1f0e6a))) (q (q (w 0x224403987d9160e 0x6947ba410b9322 0x252c0398990831f 0x2b1a101c6710cca) (w 0xb02138c2db0932 0x80c47142899f8a 0x25c048873a8407 0xc46338894a85ff)) (q (w 0x50a19dc2030d2d 0x36b475380ed81da 0x209c504898e86d3 0x105e0888a0c87ab) (w 0x11241cc83f71b85 0x26fc4e8828703f6 0x22145408f5d0ace 0x14c412382031216)))) (q (q (q (w 0x209c25182db02b2 0x10a633888e2884f 0x112e8018d710bf1 0x264224bc6611321) (w 0x136647184ef0cca 0x1af40c8827d0551 0x8fc1d0872712f6 0x1c1c1fb823b047a)) (q (w 0x2a044c7849d0942 0x109c4e087d7170a 0x26244b5890b110a 0x80c45482cb1462) (w 0x153e123882702b2 0x309434e83091f51 0x2c2fc89910b82 0x122424e823b047e))) (q (q (w 0x27045c28a81131e 0x14c44b588851eba 0x22a41658a311312 0x153c12381590406) (w 0x10a4413894b09b2 0x3d405a80c489b3 0x165c1cd862301e6 0x30c32586cb172a)) (q (w 0x263c6928d5f05b6 0x8f460e83a11322 0x80c4b588850476 0x15a42f3894b1152) (w 0x296c3b486cf0e36 0x14ec3b189a90ec2 0x264205ac159048e 0x27fc2e086170cfe)))))) (q (q (q (q (q (w 0x263c2ca8bff1db2 0x2d419c82c305b6 0x1da43b0871b14b6 0x56412382030a76) (w 0x2d42778496816b 0x33846e340b59296 0x2e744c785950422 0x1f5c3e089a91322)) (q (w 0x155c19d8bb10e36 0x5641238203016a 0x35fc22540b59296 0xa3c6f240c3a006) (w 0x30c1708bcf0e76 0x2e744c79003161e 0x26a43898991109a 0x141c3e084e909e2))) (q (q (w 0x80c05a89c10fae 0x2d64a58159048e 0x7dc4718d5d1795 0x263c39386bd0187) (w 0x13ac2768a3b081e 0xb0c16b82db05a6 0x28c45e189c10fb2 0x242c44280b51312)) (q (w 0x91c454820312d6 0x37aa05ac94b02b2 0x28ec38984090186 0x1f6428382c305a6) (w 0x242c4428a311786 0x91c454820312d6 0x263c250849d02b2 0x267413b40c38946)))) (q (q (q (w 0x2f3c32d81ab0522 0x20c0bb40c5a072 0x8ec4268069015a 0x80c4868339172a) (w 0x1c6c78d4069848e 0xb0c1708dc700d2 0x20b44c8803d018a 0x344c06189890016)) (q (w 0x128c49c898f1d56 0xf8c05a84891d0a 0x10a441381590a62 0x3522034c4d9118e) (w 0x20e0ac8b53184a 0x8fc0418f011321 0xce464a8dc70476 0x221416182e105ca))) (q (q (w 0x564454896b1216 0x141c38989e70eca 0x42aa041c2470406 0x20c6e3845d0cca) (w 0xfdc2f38427131e 0x13644638069124a 0x2b641384291296 0x24e42c982191d7d)) (q (w 0x1704678877d0dea 0x25ec2fe850906a2 0x2ec427484eb07fa 0x12242ab89831382) (w 0x242c2d086f71c2e 0x1dd4486896d12d6 0x91c10183f70fae 0x8fc11d898f0bce))))) (q (q (q (q (w 0x13c418a40b59152 0x9e40c984891382 0x221418280b5015a 0x179c213898f12d6) (w 0x249412381590406 0x252c26c88c700d2 0x8ec4c888270852 0x2b6454823f047a)) (q (w 0x35244e084eb17c9 0xcd41698d2b0d7a 0x221411e823f015a 0x141c389896b1216) (w 0x56410188a907ee 0x2494214894b104e 0x882056c24700d2 0x80c0fb88e31aba))) (q (q (w 0x13ac5d940b59152 0x30e1fb8d491382 0x22a411e80b50fa1 0x91c10187d91476) (w 0x325461280ac816b 0x221435e82d30672 0x25ac06185070e26 0xfdc04180b51216)) (q (w 0x263c4a582470406 0x1a449285e7084e 0x56421484d9118e 0xb5c2b34083904e) (w 0x20c38740ad847e 0x80c0348925015a 0x209c0ac82471152 0x13ec27e831480d3)))) (q (q (q (w 0x10446a487231382 0x2d435e81730816 0xb6c16988c7131e 0x2eb45c287d10586) (w 0x80c4b5890b110a 0x1ffc1218159048e 0x20e03488271152 0xbcc05ac71b0675)) (q (w 0x20c16b81590ffe 0x91c454882700d2 0x91c101850680d3 0x91c10183390e26) (w 0x24346e040839b62 0x20c11d806912b6 0x42f407640839366 0x80c11280711eb6))) (q (q (w 0x22a4123833b0d8a 0xb0c471899d0312 0xb6c4c782cb118e 0x36b405840c5904e) (w 0x26243ff83a1004a 0x31411d82450486 0x231c4c788e3133a 0x22a416182cb05b6)) (q (w 0x36c41f18083104e 0x9610182471152 0x25b41798b810ffd 0x1c6c034895b1b62) (w 0x20e45482470676 0x3165fa8fcf1be1 0x1cec18790b31099 0x24344b68bf51322))))))) (q (q (q (q (q (q (w 0x1ffc12187d1161e 0xb6c463898f018a 0x9449280830596 0x36c4101890d12da) (w 0x91c413806912b6 0x2132012c4291152 0x28cc4c8830f1f4a 0x94486896d1502)) (q (w 0x1a66d882470406 0x2fec2fc83dd0a45 0x3e945198e8b0a82 0x25b411d82451312) (w 0x20e01288a9121a 0x94486896d1465 0x238c653884c818b 0x1f440628991061e))) (q (q (w 0x263c16688c70106 0x1a41238203004a 0x1a60128a091b62 0x37b2041cdab0049) (w 0x50c3ff8dd30126 0x213408780830282 0x1a44ad830f11c6 0x2d419b4069804a)) (q (w 0x91c6d8820300d2 0x2a0436a81fc80d3 0x20e28189e71772 0x90c3ff836911c5) (w 0x9601288a900d2 0x2644034c66511c5 0xf442e94025804a 0x3160488d96816b)))) (q (q (q (w 0x92076c0971c7d 0x3d639d81190dca 0x941658fb10acd 0x209c46382470406) (w 0x240128dd3006a 0x3d46d880230062 0x3d616882ac806b 0xfca0feca9f118d)) (q (w 0x1ed210cc2370ae6 0x5ec87942778932 0xb5e17382bc851f 0x295219bc63708c1) (w 0xb34540428b8516 0xcc08a433b984a 0xd462428d65057e 0xec49c83851e81))) (q (q (w 0x209c61281011372 0xaf44638b850592 0x19c42058291053a 0xe9c6e3865b0cba) (w 0x96412a82570ffe 0x944b5890b110a 0xd42b382c30fa2 0x36c4101824711c6)) (q (w 0x19bc4c1403b8912 0x262420487c70b86 0x238c3e2896b1216 0x80c12385071322) (w 0x1a72080c533072e 0x196c2fc86170b82 0x91c2b382c30076 0x14cc2448db10406))))) (q (q (q (q (w 0xee4c8863d0202 0x2d9c49c8351118d 0x122401d898f0922 0xd42b382c3004a) (w 0x36c4101824711c6 0xec3e083108077 0x36c4101899111c6 0x376a01dc8e30cca)) (q (w 0x4061d4836707ca 0x5cc27f87c71381 0x1ffc12484110816 0x8dc593808f04f2) (w 0x22140c481b30466 0x1f146d8896b1216 0x264410182470a0e 0x170451b863d00d2))) (q (q (w 0xec11d80250bf2 0x6cc722856e8367 0x80c12387d70eea 0x17ec2c083a112f6) (w 0x6ce01d823b004a 0x74c6a085b51305 0x2c1c0808dad046a 0x170410182470fb2)) (q (w 0xec11d80250bf2 0x8da080c1b3074e 0x4042b781890116 0x25ec2c081b3074e) (w 0x1f5c3ba83a10bf6 0xec11d8203048e 0x126c4e04101804a 0x102c0b984ff0e46)))) (q (q (q (w 0x348c35282490822 0x4520d9c5070e26 0x238a14ec1a10346 0x2e54156884d18be) (w 0x62414e88c7059a 0x1f5c3838dad046e 0x141c38980250476 0x4044c781b30ffe)) (q (w 0x91c01d80691322 0x242c4b582031b62 0x1e144c14101910a 0xea40e985b50367) (w 0x1ffc04783f1046a 0x100c20985ed124a 0xec11d81011312 0x91c3ec8b07004a))) (q (q (w 0x37c413403b8406 0x9416682db118e 0x12c481c408f8586 0x256c161808f131e) (w 0x80c12385670076 0x37e11d89391b62 0xc3404783ff1b41 0x159c2e1879b0612)) (q (w 0x22144c185070fa2 0x19bc2b48db10406 0x26444c4823b124a 0x24e406f88e3048e) (w 0x12c4686857c811f 0xe0c53d909f045a 0x256c4718035011e 0x37c49c80250076)))))) (q (q (q (q (q (w 0xe0c58583f2806b 0x150c2588d0c811f 0x14f485281448203 0x15dc1bf822d0a1e) (w 0x155c04781010aea 0x25b406f80350cc2 0x9401d895b121a 0x3b4c78840359272)) (q (w 0xdfc2878e13214a 0x25b465a8575124a 0x262449c8557121a 0x9401d895b0cc2) (w 0x37e2588e62811f 0x143c4c48e131249 0x25b44868663193a 0xd4332828f01be))) (q (q (w 0x24e404780250cc2 0x34ca080c03b12b6 0xe0c1e18f3f00b6 0x23c14780df0202) (w 0x393c49c8665121a 0xec4ad86610aae 0x14f2047c035004a 0xec4ad80350a5e)) (q (w 0x37e047896d121a 0x23c06f8a87165d 0xec4ad890d12da 0x7f2047c0351272) (w 0x16044e882c305a2 0x12c441385fb131e 0xd410184890966 0x24e401d895b048e)))) (q (q (q (w 0xec4ad853d004a 0xec4ad890d19e6 0x2dcc6a84035806a 0x260c5bd8a5b163e) (w 0x24344b684e90f0a 0x24e401d895b0406 0x262404782471322 0xec70740df806a)) (q (w 0x42c49240df81be 0x23c2ab89831c56 0x37c25880351312 0x19bc01d895b1272) (w 0xd647186711296 0x50c0128b770e75 0x23e01281a5045e 0x256c16682cb07a9))) (q (q (w 0xbfc11a40df8076 0x379a047c025011e 0x23c11b8097013a 0x155c01a8463004a) (w 0x277450a408f8f0a 0x37c4638abb2176 0x118c012890d0586 0x159c3c28557006a)) (q (w 0x23c11d8db10406 0x349c6a94025848e 0x256c486896d0a1e 0x275441340358076) (w 0x24344b684891736 0xec4ad8db10406 0x263c77b8826811f 0x24344b68b331736))))) (q (q (q (q (w 0x25ec01d895b0406 0x3782012c489004a 0xd6401a40df8076 0x263c28387d1011e) (w 0x8ec1238db10406 0x23e48680df192e 0x23c26080350fa1 0x80c4868c970476)) (q (w 0x256c06f82471b62 0x2c7c0d9408f8076 0x141c1ac87c5006a 0x13a40478989004a) (w 0x2644123820301be 0xec4ad854300d2 0xd60bb81f0804b 0x182a01dcd4d0285))) (q (q (w 0x1ab438e8267083a 0x175464787910f26 0x6c0ff81bb0bd6 0x89c5dd8395008a) (w 0x272c34b86c51d62 0xf345bd8ad90fb2 0x2b9a034c5491342 0x274a047c1250246)) (q (w 0x37e414866121d2 0x37c080c6670049 0x12241dc89d91042 0x12c440f8813165e) (w 0x2ce206fc8150fc2 0x2cb2085c81f1026 0x204c59784af17a6 0x2862091c4b1103e)))) (q (q (q (w 0x11ec5508189057e 0x2084258882906ce 0x209457e83ed0586 0x1f644e5810b0246) (w 0x122432f882b0d32 0x20a441088150fc2 0x1dac1bb410b8962 0x274c3ec861b1396)) (q (w 0x118c40e86a10b06 0x1f8459783c90912 0x12c4414881f1026 0x7dc6054123804a) (w 0x191c34085b30502 0x10fc3db87c5160e 0x2b845bf85070fb2 0x170430c869916f2))) (q (q (w 0x201c60b8b2d1056 0x20a41e4881f1022 0x2092092c8210a92 0x942a481250246) (w 0x12bc24488210216 0x204c3f08b2f0962 0x2762085c823103e 0x2cbc40a810b151a)) (q (w 0x183a085c81f1026 0x37c4124123995e 0x42c1dc89d90246 0x204c59784b1102a) (w 0x73c2a040df903e 0x48e337880e8217 0x19c441580731031 0x20aa092c80f0cca)))))))) (q (q (q (q (q (q (q (w 0x204c54141b39506 0x3d0a0fec4af103e 0x15d41b390a51b4e 0x141c3db86470b02) (w 0x206430c8699075e 0x19c401285571056 0x20a4244866b0cca 0x48c41183e30962)) (q (w 0x920ffc12501be 0x7fc40742038cd2 0x89e30c874e83ff 0x37c1f186690215) (w 0x274c30c81b28217 0x204c2578489024a 0x12c44148825103e 0x7fc410810b004a))) (q (q (w 0x15241d78eba8217 0x9440c87d90b82 0x19ac3388125165a 0x20ac34c88231042) (w 0x7fc06f84af1052 0x7f4091880f0216 0x42e2a180df8962 0x1f7a091c3831d89)) (q (w 0x15244d7412584a2 0x7f61238b7a8367 0x99e73081ff8ea2 0x2a1214ec10d02d5) (w 0x13b453442ff8a72 0x2cf459d431189d6 0xda61948ecf06a3 0x206c20f91150049)))) (q (q (q (w 0x2cea1b4c369102e 0x14e42394377a17a 0x205c06689e7143e 0xddc71e83510282) (w 0x33d440b437f8d56 0x287c29a8351028a 0x38f435589e716da 0x434404808506ee)) (q (w 0x3b3c1b4837f020a 0x1ec21b4c3291036 0x20621bfc3f300d6 0xca476783691982) (w 0x20842ab907a870b 0x208c2d7866914a6 0x33440a880d1016 0x205c71e85390cda))) (q (q (w 0x1c41c286fb0d56 0xca41bb81d10d5e 0x3b3c40d81110282 0x3b3c1a883691032) (w 0x12644a643778652 0x11d423b841f1032 0xe6e504880e870b 0x921d3c66b0049)) (q (w 0xd9c2bf43cd8cbe 0xf5633288da87a3 0x2f1a1eed0170aed 0x10761a583530962) (w 0x12242588cd5003d 0xd841b18522884f 0x26a214cdf10a82 0x25f204dc77f1f5a))))) (q (q (q (q (w 0x2541f187e108d6 0x2f144ae444b848e 0x1d5c5c8846f09ae 0xfc41d489e7143e) (w 0xd9c1c1893b083e 0x8e40c4844b07e6 0x944c2809b012a 0x19ac3378993129a)) (q (w 0xf8c3f086650ce2 0x19dc5bf4095848e 0x1f6458385b11526 0x26e12383af00e6) (w 0x1bc41b98c410e39 0xebc4d081d91b8a 0x76612387d70eea 0x2e8c2748cbb12b9))) (q (q (w 0x24ec0ec80471cc2 0x26c212841f0836 0x262c2e085c90b96 0x1d5c58381b30b62) (w 0xebc4f387d91342 0x15244c9894d00e6 0x19bc4c286650ce2 0x243c4be866b004a)) (q (w 0x254493821712de 0x2443bf4383848e 0x1cc473444b812e 0x118612c83a088bb) (w 0x2dfa235c2471485 0x125e123841f0c32 0x91c27a85cd170d 0x13b612a8f0289b3)))) (q (q (q (w 0x13d658b80771e95 0x18e227ec6310049 0x17fc2ab45078bfe 0x14ce30680248a13) (w 0xcca19cc2470671 0x17fc21b4333848e 0x14ee123853a886f 0x192a2a7c62d0049)) (q (w 0x91c3264557848e 0x15b612386468acf 0x10d22b7c2470c91 0x17fc21c44358bfe) (w 0x15ce12386848873 0x1a022bec2470be1 0x91c34145a1848e 0x17362ff86728b93))) (q (q (w 0x92139c2730049 0x91c19a45d38c5e 0x17562ff8b04866b 0x27022f5c5ff16c1) (w 0x91c52745f1848e 0x17f62ff8c9a8bef 0x30da306c247137d 0x91c3eb460f848e)) (q (w 0x185612389e68c23 0x2a4a30fc2470fb1 0x17fc66e462d848e 0x18c612387c68c5f) (w 0x34231bc5ff198d 0x2f9c01240d1848e 0x191e2ff89c68c73 0x361a324c5ff1989)))))) (q (q (q (q (q (w 0x17fc644464b8bfe 0x137e2ff84de8c9b 0x2fb232fc2471399 0x91c5bf46678bfe) (w 0x19ae2ff8f0c8cd3 0x92339c5ff1e1d 0x17fc77c467f910e 0x1a0e7a980248d03)) (q (w 0x3f6a342c2471e85 0x91c0b846898bfe 0x1a4e1238bba82e3 0xbca34bc2472065) (w 0x91c25f42f3848e 0x1a661238bbc897f 0x149a350c2470e85 0x91c3a64527848e))) (q (q (w 0x1ab612390808d57 0x42aa35fc5ff17a9 0x17fc28846c78bfe 0x1b2e1238c208a23) (w 0x2742367c5ff2035 0x91c2d546d3848e 0x16fe2ff85be8b57 0x292a36ac2471759)) (q (w 0x91c15046d78bfe 0x1b8e2ff8d2c8543 0xd6a378c5ff1661 0x91c08b435b8bfe) (w 0x138e2ff84e2822f 0x14b20e7c1cf0049 0x91c5b6452d848e 0x175e2ff85d68e1f)))) (q (q (q (w 0x334238ac2471d3d 0x91c5154719848e 0x194612386508e3b 0x3012397c5ff1a9d) (w 0x91c5424731848e 0x1cee12389a08e6f 0x290237ac2470de9 0x91c65f4743848e)) (q (w 0x18ee31d80248e9b 0x2ca3acc5ff1e75 0x17fc64140b38bfe 0x1d8e2ff8c808ec3) (w 0xace2ff82470565 0x29223b4c2471ac1 0x91c65c476b848e 0xdae1b580248ee7))) (q (q (w 0x38223bbc2471909 0x91c540477d848e 0x8a612382288f0b 0x29323c5c2471c49) (w 0x91c056478d848e 0x120e2ff8482815b 0x1a423c7c2471e31 0x91c58d4691848e)) (q (w 0x1e4e1238ad28f23 0x12ea2d7c2470b5d 0x3c1225dc5ff048e 0x91c06147a18bfe) (w 0x1e8e2ff8eac8187 0x110a2ffc5ff1575 0x91c0414443848e 0x49e12381268107))))) (q (q (q (q (w 0xcea163c247058d 0x91c034433b848e 0x1906123864080d3 0x92123c24705fd) (w 0x265c5144025a0b2 0x1eb6383861085ff 0x1ec671080731c8d 0x257a3dacb25086d)) (q (w 0x1bf23dcc93f00e6 0x1ee428846fd87fa 0x1ee6849895e8a23 0x1f1e45c80731195) (w 0x1f2e4a38073130d 0x99e03984f904cd 0x219c3cc8665145a 0x3294535842f0cde))) (q (q (w 0x1f3655f81050232 0x39845d184e90aa9 0x12240794555875e 0x27c40538543019a) (w 0x55443983670672 0x1c470e840507d2 0x2c8c404842f10ce 0x20241658143157e)) (q (w 0x2afc19187cd1646 0xb240c682a8814f 0x180c39d8ce31b8a 0x17242e586210c02) (w 0x42408385730c5a 0x29c3b3830f09f2 0x85c3328a2d0aaa 0x1b3438987250e22)))) (q (q (q (w 0x1d5c39a8c4b0f8a 0xc8c30887070c2a 0x2afc2178867075e 0x29c338886e814f) (w 0x1e62053c3a7157e 0x29e55f80a70cde 0x1e12079c2cd0f7d 0x2fe442c41098596)) (q (w 0x1b9455f80a7031b 0x7ac69b40a78f9a 0x29b20f5c0090122 0x29b40b44555821a) (w 0xab22e4ce2314e2 0x286471a45cb8f5a 0x187c2a48ab68c03 0x1f8448f89210c43))) (q (q (w 0x1bd47aa85b28d9b 0x7c23d6c61f160e 0x82c2dd87bf9606 0x29c77e89b48f9b) (w 0x1e2438485d08fa3 0x1cc2da897f127a 0x12444a647d7875e 0x2f442f587d9927e)) (q (w 0x30442b584890b02 0x16cc3c487090eea 0x24ac4a2836f0a92 0xd7c2e087ad0fae) (w 0xbf456487d118fe 0x1eb43e686650602 0x82c2dd81d30b82 0x1eb643b89ee8f13))))))) (q (q (q (q (q (q (w 0x187c5838edd0b65 0x139c1af84350f5a 0x7b42f28ac900ae 0x1e24338866303e2) (w 0x82c2dd81d30b82 0x74c2dd86cd0b7a 0x10dc5e341ed8b82 0x22843e0848909cf)) (q (w 0x24144b18ba512ae 0xb6c2b745b3928e 0x255c3e18c0b0216 0xbe4279830d0612) (w 0x186457085a109de 0x17042b285b3130a 0x24144bb887d1206 0x18444d48947130e))) (q (q (w 0x19943e58c4b0f8a 0x122411444f38ce2 0x255c3e1810b0a7a 0x186457084ef05f2) (w 0x19944c387cb120a 0x22822d0c671128e 0x139c24487c10972 0x16844c28ba512ae)) (q (w 0x17042b284f31186 0x178c2f282fd120a 0x19c44a389870f96 0xf241af835903da) (w 0x16ec10586651592 0x185c175865a85fb 0x70c248869d130a 0x12245e890b112ae)))) (q (q (q (w 0x251c17e893501a2 0x19c456487cb130e 0x1b3410585650cca 0x7b44bb85c103a6) (w 0x16ec0f688df0b76 0x7b679485768387 0xbae75c85f30aed 0x22b405e80731135)) (q (w 0x17cc727816a85fb 0x14240f781ed06aa 0x199456485e30386 0x82c2dd8b0303e2) (w 0x7b622e88d48387 0x70c1d3820b0f7d 0x154c1b541c38b76 0x312c389436b8c76))) (q (q (w 0x2b241ec8c2a88bb 0xf660e1820b0b76 0x13ce424865f108d 0x154e46f865f11b9) (w 0x82c2dd8edb07b1 0xd4119420b8386 0x198433282b51d12 0x116c2be40359ca2)) (q (w 0x72e0e5828e8467 0x2352147c17d19b5 0x18521ecc6630cca 0xd9c6778a1f1156) (w 0x122433085090afe 0xf6433288d3079a 0x116c4f7861488b7 0x15fc1b38cef143e))))) (q (q (q (q (w 0x234c24486610a12 0x116e1e683d90cca 0x19941d181cb0b45 0x287c62341cb8cc2) (w 0x19a430287e10f56 0x185c20f88dd1dba 0x15961e686610cca 0x237c46e907d115d)) (q (w 0x16ce30887750b43 0x2e2c0be8f8900ea 0x16041d181cb0b46 0x198422d85650cb2) (w 0x1994469848907b2 0x19842d94075879a 0x72e3328b8b079a 0x99456a80690c41))) (q (q (w 0x362c0c8858501aa 0x216c47088dd115e 0x19d45c581cb11be 0x18443d387a10d9e) (w 0x11cc677801d0cc6 0x107c3308615143e 0x234c24483cd07b2 0x351446841cb8cca)) (q (w 0x33bc1b388dd01a2 0xf6430a8a1f0396 0xf3433288d30912 0xf3406686488397) (w 0xf3420f84730cca 0x122430a8a1f0396 0x15dc1ec866511a6 0xf3428480751cca)))) (q (q (q (w 0x17a44db41cb8cc2 0x31c46f4836f0e8a 0x237c47088dd1dba 0x39942bb81cb0fc2) (w 0x1994469841f00ea 0xf6433083cd0a12 0x13a42f840758912 0x116e33288d68397)) (q (w 0x23821b4c15906d1 0x3ae45c5856595fe 0x8ec18284e90d1e 0xda471a87850be2) (w 0x12e424483d908b6 0x194c16186610962 0x116e33280750562 0xda42d1cb3d21a9))) (q (q (w 0x12e41ec8ed50652 0x38542f845b38962 0x1ebc31545bb91ae 0x1fa456b837e8b7b) (w 0xd94201841311a2 0x233c47088d70b76 0x198c33290cf13de 0x18f422d8d770b66)) (q (w 0x12d425c84b10956 0x2a2203ac48900ea 0xdfe7cd8ea71d42 0x2de222dc14d0be1) (w 0x12ae46488cb1432 0x16ce30a87570df9 0x13222f1c13b1731 0x116c45d44c98a26)))))) (q (q (q (q (q (w 0x13a425c84b1101a 0x72a22dc8330912 0x22fc53388bb0912 0x299c45d81531166) (w 0x2ee20e5c8b3117e 0xc3c5c644b9829a 0x116c46481cb1196 0x17c20e5c83309d2)) (q (w 0x232a22dc9310912 0x20cc22d85030cca 0x2cf46a38a0c88b7 0x5340a8880d0fce) (w 0x72c69c883308b6 0x198c45c414d9262 0x5360a688ae8397 0x216222dc1531771))) (q (q (w 0x20343f38ea71aea 0x1994457415182a2 0x22fc4598ce88bcb 0x185450f8cd51172) (w 0x53400f84891262 0x12e40a88bb88be7 0x335445c85f31176 0x185450f88330912)) (q (w 0x53400f85e51196 0x116c45d41519262 0x116e46588330912 0x22e427c8c010e29) (w 0x33422d8b331826 0x20cc45988bf02a2 0x53400f85e51196 0xc3c7e941519262)))) (q (q (q (w 0x232462587c51066 0x24c42f288cb02a2 0x22bc33888b888b7 0x140c04787150973) (w 0x1f1441984891772 0x24c42f288cb1896 0x544464814d003e 0x53422d88ba829b)) (q (w 0x22cc45f8da2829b 0x1c243084151829a 0x12aa2f9ccd508b7 0x5442a085171f9e) (w 0x24c424488b3117e 0x117c2834151829a 0x2ac02f8ea088bf 0x56c69c44ab827e))) (q (q (w 0x18ee6a388ae8a0f 0xdc2a180f70282 0x53c3f381531176 0x3de419814b101a) (w 0x194e03f808510b1 0x1b36419814f0fce 0x3dc36683df0155 0x53c45d880d0fce)) (q (w 0x22fc41981530296 0x3a8407d40f79166 0xf7c09584aa87bf 0x194c07b80ab00be) (w 0x3dc6df88ae87bf 0x216207cc3df01f2 0x3a8407e812b20c6 0x2ac07b805f01f2))))) (q (q (q (q (w 0x347c0a1405f8ca6 0x194c02f803701ee 0x17c28387e680bf 0x347c530885881f3) (w 0x22ec68880f713da 0x22cc07b80f91d36 0x17e02f87e7117e 0x150c0a883a7115d)) (q (w 0x3dc0ac88ba81ef 0x150a02fc05f101a 0x9fc00340f982a2 0x3f628681ce800f) (w 0x1832095c2a30c0d 0xa8e19188e521ce 0x41415987150f39 0x1b44347812f09d2))) (q (q (w 0x17e412d820d041e 0xa8a159c01f0bbe 0x96c2fc42a38a86 0x39ac255c6d107bf) (w 0x1436764884e8a0f 0x185c2a185df0a0d 0x18b448f45078546 0x25dc4a28a971a42)) (q (w 0x50c0388a51161a 0xbb434784e9025a 0x96c12a820d0da2 0x17e465182b30476) (w 0x150c15186170a0e 0x198c14f801f0bbe 0x1a2c347412d8646 0x177c735831d0746)))) (q (q (q (w 0x1a2a151c1810baa 0x115426483650746 0x4b42ea89bd0306 0x199433085df0302) (w 0x4b61e68665119e 0x52c30b8e5d0d1d 0x42c1a983230c1a 0x244455a84890966)) (q (w 0x41c42ef81831c32 0x328c2fe42b3825a 0x4e218ec519190e 0xa8c18e868f08be) (w 0x96c10786d10cc2 0x177c1e681830302 0x374538425b9e02 0x96c47988f706d2))) (q (q (w 0x198c09690710566 0x2c046038176825b 0x56c80e425b825a 0x4b414f8a5d0547) (w 0x4b4572825b1d4e 0x5dc83b82a284b7 0x2c04572825b01b2 0x28cc14f812d14ba)) (q (w 0x4b40c18ae51602 0x20d40a988d6825b 0x20e40a5881284b7 0xace5048bf50547) (w 0x1d1a18ec5df0955 0x3447b815b07be 0x167c39c43df8bbe 0x1fa222ac5df0b22))))))))) (q (q (q (q (q (q (q (q (w 0x1154332845f82b6 0x235c096831d07be 0x3edc159431d8cca 0x4b60c1812d063a) (w 0x5ec72c82551eb1 0x16042d082ec8567 0x17e42fa877504aa 0x198428482b30c22)) (q (w 0xf34191829f0cca 0x107c3b542b38bbe 0x8ec5b388e4863b 0xacc09686651e02) (w 0x239487385ba825b 0x1e0c36d862a8567 0xb2436e86bd0f5e 0x8fc7f343df858a))) (q (q (w 0x5ec0ee8c3288ab 0x132611d8e588957 0x2bf2083c10708ad 0x145c6b944578922) (w 0xeac40a45078cca 0x156c30d84d7100e 0x1d5c06a80d701a6 0x18542f986d30c1a)) (q (w 0x13c09f4519883e 0x164603780ab1b22 0xa7c2c8808d0a31 0x18f486c83910646) (w 0x21121c8c5430912 0xe4228cc81f0296 0x3af450c850d074a 0xdf476a82a30a86)))) (q (q (q (w 0xe4614f82f10a32 0x50419281050e29 0x1fc0458c7d1062 0x164676b806e8a1b) (w 0x1fc286814b1011 0xe4402f90bd0b22 0x3b542a183a505e2 0x22242a18b2f06fa)) (q (w 0x142c28985190a1e 0x141c27482a31daa 0x3db40a790688723 0x20040a7884e874b) (w 0x142e3688a090a0f 0x3e7c26280cb01fd 0x3a9c19887971bfe 0x43c16182cd0a16))) (q (q (w 0x1e0430740cb8282 0x142e3e084b881ff 0x17c24481511176 0x311c20c85048a1b) (w 0x22c445e88c11bf6 0x231433085090a42 0x12241f1840307fa 0x54445d814d0242)) (q (w 0x334c00f8cd9079e 0x144e46588bf1166 0xce431482c32091 0x142411d83dd1a7e) (w 0x19841d082110b2a 0x14344658c4b0e26 0x406460f43dd80be 0x33ba28cc66307b2))))) (q (q (q (q (w 0x146433688b9193e 0xf7446284130fce 0x22cc45f8cd3003e 0x143428988b51196) (w 0x22ec2f886110e12 0xf7602f848902a2 0x146645f84d507f5 0x106620c84490cd1)) (q (w 0x14141b6c39906d9 0x198428c8e370832 0x144c45a83dd1182 0x334c00f850d1196) (w 0x22fc45988b1117a 0x17c41e7814d0242 0x54445d848900be 0xf7630887750e12))) (q (q (w 0x181c13d842304d5 0x3c8c5bc87010cd2 0x10641b685050e46 0x22c445e88c11c6e) (w 0x17c41e7814d0242 0x54445d848900be 0x232430887a70eea 0x183c822822684f7)) (q (w 0xe640de87230f02 0x13ec7918b790ada 0x12244588857117a 0x23241e781511176) (w 0xde620f837886db 0x15a445a8b3f003e 0x1794465442389aa 0x14362f884ef09f7)))) (q (q (q (w 0x22f427f8f2301fd 0x2cfa07fc8c91162 0x1dec30744ff8cc6 0x108a289c449087e) (w 0x144c2828a690dc2 0x1c241e784ff003e 0x19842f886111352 0x22f42b484890cea)) (q (w 0x534090805f1162 0x22d43f081511176 0x26a407f44238bce 0x108c46585f10c22) (w 0x17c2b484890bce 0x1f8446481511176 0x19b41b688c28847 0x17c42b487c11172))) (q (q (w 0x54445d848900be 0x1f841ee86111352 0xc44370837886db 0x22c445e801f0972) (w 0x103c30887090be2 0x23143f0848900be 0x1f9c32281511176 0x54445d85690826)) (q (w 0x72a25cc8c5116a 0xe4c27f801f19de 0x1c2446584230cc2 0x18441ee836d0972) (w 0x72e24487e1116a 0x54445d89310a19 0xdb645c805f0912 0xf8c0e5866d04f5)))))) (q (q (q (q (q (w 0x72e1ee836d09aa 0x22d4202837f0fcd 0x22cc256801f0396 0x5340a888bb117e) (w 0x11e486f818c8397 0x1334357814103a2 0xf7427481110396 0x53402f84890be2)) (q (w 0x24c41b681511176 0x17c28584fa8397 0x26d40a888bb0912 0x6321b6cabf04f7) (w 0x9ec0a6836d018a 0x3a8468f814686db 0x132c0628dcd088e 0x54445d814d06da))) (q (q (w 0x85c0e5835f06b2 0x56c813414d84f6 0x25c887887282a3 0x158c1eb41cb8122) (w 0xc9c3e3427b86ba 0xd6620287de864f 0x253c4a682d116f1 0x1daa1b6c0d30be6)) (q (w 0x17cc30c8b79054a 0x20644158829083e 0xba46e4437f901a 0xf763d3861087af) (w 0x108e52a82fb1529 0x111e0bc8b0110b1 0x21ca25cc6df0a11 0x379a265c01302b6)))) (q (q (q (w 0x158413d44cd82de 0xde01b810284f7 0x1b5227dcc8d0fe9 0xb2c36a44ff85b6) (w 0x142e39f82f28a0b 0x40e45f082970edd 0x30fa14bc25704aa 0x26c45ef450d883e)) (q (w 0x14667fa895c8a27 0x1b7c0c78b190999 0xebc43344cd83d2 0x29ac2c8ceaf0f32) (w 0x17960ff85d5820a 0x18522fac2cd0669 0x2d7c54a45fd8d0e 0x183e04e8b51161e))) (q (q (w 0x186e6118d59085d 0x19c443786190639 0x19bc28446299436 0x25c30d8de70c57) (w 0xcce22e83328c8b 0x179418182630c51 0x5a4203864e88bb 0x11742258e1d10ce)) (q (w 0x25c33887b10cde 0x68c00f822f0122 0x193c20387ec88bb 0x17d2314c16911d6) (w 0x387442c8767029e 0x18a4225886b0e36 0xc1443d86710f62 0x68c116827b08ba))))) (q (q (q (q (w 0x24404586450336 0x8b6332861b012e 0x111a13dc6710f61 0x32c06c81430232) (w 0xccc53a8a1900be 0x3a3428485768197 0x41ba0cdcc610336 0x3d1411383331422)) (q (w 0x3bb40c390670cde 0x66e13d819b111a 0x694113c5e50285 0x32c11d8237155a) (w 0x11761cc856c8197 0x186c0cd827b0195 0x2162065c66f003e 0x111c06681890b96))) (q (q (w 0x308c0d2827b028a 0x19c41e883848337 0xf4600f86110e12 0x7c1e880d9044d) (w 0x79c337850904f6 0x66c0a280cd0472 0xc3c6a188448337 0x34fa1e8c88d030e)) (q (w 0x32c0cd83d11d1a 0x8b430d866f0a12 0xc476940cb8cca 0x36746f3857f04c2) (w 0x1424733861b046e 0x22e474a82ac8337 0x232c63a882a87a3 0x1c142908cde8adb)))) (q (q (q (w 0x69461182268b97 0x186c13d801f0336 0x8b433280cb0cde 0x68c25c85fe8337) (w 0x66e30d822d0336 0x66c113c67105f9 0x13e44eb419b8cca 0x2c7c52d81fc845b)) (q (w 0x12e62f9894284f7 0x236a2f2c5c30c41 0x19944ba461b8ce2 0x236c30d894300e6) (w 0x12e402c83c48c37 0x2c3c24483f11966 0x26c48e85eb013a 0x19a4332888d0cd6))) (q (q (w 0x1adc7b78549083e 0x19bc0538a0312ca 0xd840c1817f030a 0xe9c4a1856306c6) (w 0x33425c40598ac2 0x17ac587848916aa 0x26c1318971123a 0x3dbc2a48d8b092e)) (q (w 0x107c446856306c6 0x1adc30887a71286 0xe9c0bf81850306 0x19cc5f785aa878b) (w 0xd9c67784891efa 0x22342b185610aea 0x107c0c2818302fe 0x18440fe8709078a))))))) (q (q (q (q (q (q (w 0x1adc4a1861b00b2 0xe9c0bf81850306 0xf16337896480b3 0x281c2f5405980b2) (w 0x158c1b1836112e2 0x211427c830f171a 0x223402c80e51b7e 0x250c0c1818502fe)) (q (w 0x236c332861b074e 0x914508896880b3 0xb0c55790668973 0x15860c1817f030a) (w 0x134626884c51ef9 0x16aa2b1c3a711b5 0x19cc4b28b79178a 0x236c332866f111a))) (q (q (w 0x13444b881fd0ac2 0x158c20f861b00b2 0x5fc0c281830d6e 0x12cc63445619286) (w 0x2d8c3718a448b57 0x5540878d431eda 0x10dc2d5881f1522 0x29c05e84b916ce)) (q (w 0xd8c1b0835d11b6 0x60c0c2817f11fa 0x13444b888bf0c36 0x19c42b1856100b2) (w 0x39c3d1405991b6 0x1646de895286bb 0x1bc21b0cf4f12d2 0x19c44a140e781ce)))) (q (q (q (w 0x254c1ea888d09de 0x6140c188db00b2 0x9ec1e2436382fe 0x21141ea888d061e) (w 0x186c0c1818502fe 0xd8c46d8f4f12d2 0x5fc7ca90a682ff 0x3d3c4b488db06c2)) (q (w 0x10e202cc05912a6 0x17f20bfc3a70ce2 0x264a0c1c3e30fc2 0x113c1094185a1da) (w 0x2d0469a421386be 0x3a450285430a82 0x2b2c5ae80590696 0x113421a820286c3))) (q (q (w 0xd8407285431a6a 0x3940bf88d286c3 0xd8e0498be282ff 0x4a1e2c2c30575) (w 0xce4179823b0162 0xfac23887490e36 0x10540668367004e 0x10bc05e817501b6)) (q (w 0x5fc24983e30fc2 0xd2c0b683c502b2 0x9e0708313168e 0x9c63586510025) (w 0xf8c3f0842f017a 0x2d1c1a5816d078a 0x11c2013c0e10626 0x2341b380130a16))))) (q (q (q (q (w 0x33401383f107da 0x1f8421780bd082a 0x5640bf849307c6 0x2d1c1a5816d078a) (w 0x9e1b180e10626 0x2c620a80cd0305 0x28fc1f9836702fe 0xd841f180e1004e)) (q (w 0x3a656580e8804f 0xfca0bfc02708c6 0x7c071847d147e 0x9c1b083e302fe) (w 0x60e01380e882ff 0x2f402a86d50025 0x1f846a283f318d6 0x3a4071847d07c6))) (q (q (w 0xb2c4044055804e 0x11e423e8a7910b2 0xb0c50c818301c6 0x119a02ac02700aa) (w 0x216439480bd0322 0x1d741e187db085e 0xd2c06683e30fc2 0x60e23c80e3004e)) (q (w 0x15b4189c0b30799 0xf441618a191722 0xf0e20a80cd055a 0x6444bc8c091041) (w 0xc4c46543c38786 0x2bfc5c882c31432 0x10541e188b9118a 0x312c38986110e0e)))) (q (q (q (w 0xc4c69b80bc8627 0x38c01383e30fc2 0xd2c09181830126 0x60c1e0805b08f2) (w 0x15602a817f0752 0x48e1af83b70865 0x156013805501d1 0x402074cb7d078d)) (q (w 0x15406e83bf0872 0x37409180e882ff 0x2da2074c17f00aa 0x15406c80e90782) (w 0x7c1b380b080ab 0x1541f6802708fa 0x10d42298212804f 0x23409d81571ece))) (q (q (w 0x5dc1b08873004e 0x1641a5817902ea 0x43c06e8b8280ab 0x217433881430872) (w 0x5dc1b0887300aa 0x9c1a5817902ea 0x1561d3885c804f 0x9e1b18acb004e)) (q (w 0x1ca43cc81910cbd 0x16470d40b190b2 0x17e42ec85a481d3 0x3552091c5f90bc2) (w 0x4ee349886b09ea 0xdb402f8ff31175 0xd920abc32706fe 0x164519417f80b2)))))) (q (q (q (q (q (w 0x84e02c850e8307 0x2cba189c0590959 0x1644ed432780b2 0xd8602c8b3286bf) (w 0x30ea1b2c0591735 0x164007437f80b2 0xede02c862e801f 0x2fd21dfc05919a5)) (q (w 0x16466c43c180b2 0xf1e02c8d3c8787 0x1eea1e8c059190d 0x1646e843d580b2) (w 0x10ce02c8f1687d7 0x3e9221ac0591f9d 0x1647a3443980b2 0x113e02c8468889b))) (q (q (w 0x3c2a233c0591681 0x1640c3446980b2 0xfee02c83fa830f 0x14ba238c0591689) (w 0x164102447980b2 0x12b602c8ba4840b 0x428a25cc05910fd 0x16463c44d180b2)) (q (w 0x142e02c8ce489eb 0x1a8a287c0591129 0x164595452f80b2 0xbde02c82f68ac3) (w 0x3b8a2b1c0590edd 0x164261456d80b2 0x178602c8e8a8987 0x38622f5c0591f95)))) (q (q (q (w 0x1644c0461b80b2 0x18be02c8ebc8c53 0x3a722f1c0590bc5 0x16414b464580b2) (w 0x3d606980f480b3 0x1e1453a84491f15 0x267214bc74f04f6 0x10ce0c082e10866)) (q (w 0x11261a183451a5d 0xd0c1a286190cd1 0x2ff4013909e8ca7 0x74c7dc83e88cd7) (w 0xcfc30a873b0e6a 0x243a339c3450682 0x28c2e08b6717fe 0x1cd43c383e9188a))) (q (q (w 0xd0419f861503fa 0x9643f583230b52 0x19ce19186730476 0x2ffc48782cd18f5) (w 0x3114038821f0b82 0x1cd4385878707d2 0x4dc43581fd0e76 0x16a41a28341067e)) (q (w 0x19cc14f82ed0646 0xefc335421f91d2 0x34c40cd4673948e 0xe9c10f8463013a) (w 0x2b6c2b34687842e 0x160448782cd0892 0x19ac65a8c3d0912 0x1994489868711da))))) (q (q (q (q (w 0x16a41d38509043e 0x1a1e6c0872c8893 0x150c487849111e9 0x23b4237848917c2) (w 0x185c62285c10d0e 0x7f43348a1f0f0e 0x142422482ed026e 0xd0c1a2833f074e)) (q (w 0x87c19185a9053e 0x3f8c19c421f919a 0x19bc46642ed859a 0x87e10f89030893) (w 0x1a1e1a1833f0bf9 0x328c59646a391da 0x187c3ba8adc8d6f 0xd141a0833f0c22))) (q (q (w 0x240c10f88ff0646 0x1994489421f8892 0x1b3630f8b07172e 0x2042367c1f71a29) (w 0x12c433540ef81de 0x19bc36689028db7 0x87c48383450682 0xf74305421f8646)) (q (w 0x233236fc2630d9b 0x116c237421f843e 0x187a22dc343067e 0x186a37ec733064a) (w 0xe9c4664701867a 0xcc3b184848e0b 0x43432487111652 0x3943828111021e)))) (q (q (q (w 0x3940a0821f1162 0x1c42396c21f1162 0x87c45890b3161e 0x1cb422d88ec8e73) (w 0x36c36f82d68e7f 0x1244249890f1022 0x22c41a183450e7e 0x1c1439688ed043e)) (q (w 0x124c71888108dbf 0xc9444988cd067a 0x1faa396c21f1162 0x224c08784050df6) (w 0x23a436f8325119a 0x240a36fc8f50e72 0x3e1c0e981e90b6e 0x1d1448387eb160e))) (q (q (w 0x1cb42378403080a 0x233444990f711da 0xd0419f87e1064a 0x87c4588343068a) (w 0x1b3222dc45b0e5b 0x1b363828343068a 0x36c16b873984c6 0x1244249890f1022)) (q (w 0x87c458872d08b6 0x23d4396873885af 0x244c33288cc88b7 0xb0c3c2830f0e73) (w 0x23b4072845b057a 0x20dc0a9872d05ae 0x23d410f88b10dbe 0xcfc37e83e885af)))))))) (q (q (q (q (q (q (w 0x394351445b8682 0x116c0388145019a 0x116e10f88b1064a 0x11bc244854305ad) (w 0xd0c1928615143e 0x9fc68246a3867e 0x19a471a8aff0da6 0x243c40882db0d9a)) (q (w 0x19ac24484b10966 0x116c47486a311da 0xd3c1a1885f068a 0x15a419282d70e0a) (w 0x1a8e38082d688b7 0x244c3298b57121d 0xb5c19287050d46 0xc9432987388d47))) (q (q (w 0x3ba36fc7051126 0x287c30b846f1c5a 0x243c30a86690d0e 0xd0c1a2833f0dbe) (w 0x87c458832505ae 0x224c35188ed08b6 0x3944f540ef8e0a 0x184413187750ae2)) (q (w 0xc941a2833f0d9a 0x22c444980ef11fe 0x195c487445b843e 0x266c244863f0b02) (w 0x287c30b877508de 0xcfc30a86690c22 0x1c141928343068a 0x23b444980ef11fe)))) (q (q (q (w 0x186c47640ef88b6 0x244c4cd863f08de 0x18443298a1f0eea 0xcf419f86150cd2) (w 0x1c1416b8343068a 0x3734537871088b7 0x22c446680ef01b6 0x1bbc1354687843e)) (q (w 0x6dc0ca861d0dd2 0x15c44cd86050c16 0x1d143a089cb15b2 0x1a1c408849908de) (w 0x116c46690f711da 0x41a2833f11fe 0x87c4588343000a 0x1c1448780ef042e))) (q (q (w 0x1c14224848288b7 0x112610f88b101de 0x19bc30785090bfd 0x1c1410f88b1014e) (w 0x1c12307c45b01de 0x10e418f46538ca6 0x3cd4146803505ea 0x185c131868f14aa)) (q (w 0xbac1ee86050c16 0x32b4271821321ca 0x194c48986610a12 0x116c0d184490c1e) (w 0xd0c1a2833d121e 0x22c407782d70e0a 0x6dc0ca4035843e 0xd1419f85711336))))) (q (q (q (q (w 0x3bc10b821f0002 0x3cd4170844e8003 0x1bac00088ff0346 0xfa413580710dfe) (w 0x1cd4131827f0eea 0x185436686690c22 0x141a28341067e 0x1c1410f88b10686)) (q (w 0x16466803501de 0x6dc37685e91dcd 0x2c1c2b88001188a 0x1e9430287a91396) (w 0xd3c1a18345067e 0x6dc20040018e0a 0x266c62285b70c16 0x272c5838ad90ae2))) (q (q (w 0xd0419f87450e82 0xd0c00188f9068a 0x240c07782170e0a 0x1c414981468007) (w 0x1cd430583e904c6 0x15ac4e587790f52 0x33424486570b02 0x185c0018c2d08de)) (q (w 0x23fc476866f0002 0xcfc002844921ee 0x1c141a183450682 0x87c458863d01de) (w 0x64748035119a 0x1e1c26b86771889 0xd040fe86690ea2 0xf8c3f08343068a)))) (q (q (q (w 0x1994489867111e2 0x438288cd0cde 0x10cc0ce844c8003 0x1630b8cca8007) (w 0x238201ac62b074d 0x18742cb40ef8102 0x4f20cac5670aae 0x38c516419d81c6)) (q (w 0x87e0718a7e836f 0x1fb2135c4a30be1 0x1af2146c8f702b6 0x1e14056823d04fa) (w 0xb2c5c280c30bee 0xbca13ec00102b2 0x13c46fb42d782aa 0x1c4c75a42eb8be2))) (q (q (w 0x2bfa18fc3251896 0x5fa19ec92320ca 0xcfe50285411a36 0x284c201843b1b32) (w 0x2d9c45988bd0d7a 0x5840da8f7103ee 0x187c51d82250446 0xcf4122831f0502)) (q (w 0xd060008aff1432 0x1c8c45d843b067d 0x5cc1fc840307fe 0x37f4464820105b2) (w 0x1b044598857117a 0x286414082450c3e 0x350c7f7433f8002 0x60c4c98c6d11ca)))))) (q (q (q (w 0x2efc58089991432 0x2bfc1a08071067e 0xcf418f8c4b0e26 0x36fc332902a867f) (w 0x360c15680cd11c2 0x1c1c19f88c512f2 0x1af219fc31f0c22 0x419280c3015a)) (q (w 0x30e0778b8e815b 0x235a077c64d0a89 0x381c46783c11916 0x1984241434193e6) (w 0x27cc19188af079a 0xd061a08dc88687 0xf341b783af1dc9 0x46c46f88dd11aa))) (q (w 0x10843308343020a 0x441446989f30fc2 0x12247708323115e 0x27cc1a0819305c2) (w 0xd0619188af119e 0x22bc21085511115 0x1a1c9f30646 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,67),(1,9187320822454533054599),(2,136897050124345),(3,289697918461280687942310903814),(5,1139547611097399374),(7,98967590600843),(9,79174099320848),(15,14362787926),(18,1121515066619011186),(19,14161666199),(26,1859771),(27,7969822186296669511815),(28,761192459397087372),(29,6936786505969716887691),(42,9262121074),(44,9187564043225642967215),(47,12214255649),(48,8892109845987662585992),(50,1121499123834839191),(52,11327920130544305618217787722030965290764719144994),(55,7526974223339490459784),(57,8389353535),(58,1139547611030298790),(64,1080966727188471920),(65,170157800777973701560060336633980609863706),(67,1040428282691068039),(68,127007485730951),(71,114852565094406978030247963),(74,9150517408498885935224),(77,37783175096033157212422223),(83,14429937839),(86,16617317566371967976878387134537662489),(88,4746653354683778851505658367819823),(89,1121516168144158835),(90,307042076882518938999410982946),(94,11677450286),(95,282280555386464868729455443995),(97,131953677172799),(98,11745337483),(100,6936786505969716887692),(101,5030609574688195362243500925935662),(104,34760417753075723381891134),(111,1013429227599626264),(115,8043748803868984664179),(116,123709488119965),(118,1058448728514551943),(119,9298280537015279353971),(121,309521584070553913464782585885),(122,93696215524046854884212761),(123,15100985398),(124,123707272880182),(126,8302030246898272804978),(127,4192877687674215211631825992392432482469347382),(128,1925234),(131,12765664862996902682643),(132,279256165937053721),(133,123709487775768),(137,6899906541816393212043),(138,1035928528602734689),(139,9150620989089882620001),(145,76171477306276165736333480),(146,684626315781218328),(147,4612167953621134778447),(148,104580384913433786791354394),(149,111829918476946136319320103),(150,139104395567159),(153,9335043392731394293913),(154,616568194535689516738900566168),(155,3506223),(157,569514684466248475120794722346),(158,84672462856327),(164,8486434621845811880075),(166,119309226369078),(168,9298140877039728304161),(171,41875712459469586383053874963440918575),(175,9262120995),(180,106663836205190),(181,106664104640646),(182,106664641511558),(183,15234842758),(184,111234457600773039487164461),(185,14905419600110310195234),(186,106663970422918),(187,106664238858374),(188,106664775729286),(191,116561924391106),(193,139103321997465),(194,9298276029016866521177),(195,810744151738220686),(198,118206762106934),(199,127005338452103),(201,1139547609419407541),(202,511804786755282129721090455014657052999714),(203,3367551376800435435113348226649338853659590690),(205,8523359635189950996526),(206,118207835938951),(212,819750800968704134),(213,1035923583082487942),(214,1035927981128999046),(215,1035927981531652230),(217,896306371617738378730550288463),(219,1135025313731919996),(223,8892371075109162901638),(224,702640715096104976),(225,15906488491),(229,123157047533601),(230,1121515067826962569),(231,995415378846400626),(232,14698127495),(236,80076315231497168894443141128726044007945438394204170),(237,1342130966025822218),(240,1491007),(245,1058472368484507787),(246,138553096355903),(247,1053937981860438154),(248,1053944578930204810),(249,1053944579064422538),(250,102266662354989),(254,3407934),(255,2842686),(257,1794162),(258,98967926169768),(261,1941675),(264,136905372786861),(265,1139534415615557826),(266,132503836164269),(268,8892262988718240293006),(271,118211392782471),(275,138551015882798),(276,4464634531777159290905),(277,71335294362919492103053487),(278,104576695600647841765367834),(281,61146921975065661993044060364001869858),(288,13577348635934796931113),(291,31133418915283603353247766),(297,842269349196734606),(301,123157785837601),(302,1085469776858718353),(307,4612167953620597448730),(309,4464548965583262318617),(310,282280554021248159845097685010),(312,36574175471421785496559638),(313,102816619585650),(314,6936818044912748806298),(315,12618117929805699014681),(317,4612194984015327379516),(318,16617317566371968345849299055015043094),(321,14698537099),(322,1558330689396105290),(324,7158160957199126675594),(325,8523229028602338467990),(326,123158389719073),(327,9335174029561080242357),(329,56524034377051842955886655),(331,20771621605576233774097300763688845344),(332,8117522241875204046988),(334,873792346491412614),(336,9150666050926625734753),(337,107212853936161),(344,14429921343),(345,614085967375191324306421825568),(355,11053877419088275192193349978912437587221630205986),(363,1441182670238457873),(367,6752323568832181616776),(369,12416393279),(373,594277112914646985156463951901),(374,792358098593123057195790295072),(375,1103501218134016168),(376,14362001441),(377,1441182670238515217),(379,123709890879630),(380,9298212941231439978587),(382,138553096257582),(383,91280319496422626523660302),(392,117269494288334069109948482),(393,977399330331181209),(394,307039355139001662269479469084),(398,4280162589091381624882),(399,9150666024530091565088),(403,1013429227600052418),(404,123155504037921),(407,15089945614031377539106),(408,1116995522328051832),(409,34088887451696),(410,1441185969646010400),(411,75263749811297729922900116),(412,1441185969377509408),(413,8295815049477050219873841153589280),(414,614090802635603750486079299616),(415,614090803521155609589799313440),(416,1139547607406018623),(417,14698364991),(424,968360241749172248),(428,684626314707722264),(429,69521278376644494559854707),(430,7932937721842857205875),(431,9150666051479267770566),(432,1121520016837673154),(433,1695883),(434,1013429226861772953),(436,1008889885925007393),(437,75264524655616365983866994),(438,5111781304270406811949900633661465),(443,123155503128600),(444,6937391256114866212516770131591240),(446,85772108693537),(447,9298280541963685781725),(448,102265051611169),(449,9150620991290315456632),(450,846825948315481241548315213846),(451,11437526324480443850790),(453,616563963332200838486138675369),(454,118209245290641),(455,1035945575932575944),(456,1139532211961094177),(461,136904298676248),(463,1116971880478548015),(464,136905372786864),(466,6641602578040793202721),(467,1532018),(469,2028466290842674116885172300431366),(470,13651153627726985224245),(473,911200040096166724809433808943),(474,32040223946947669726396426),(475,76171514199764863985320051),(477,113813211979915),(478,299616551934913580619228512281),(479,1121515618656944322),(480,139104932864194),(481,1121515617918664857),(482,100617260679225),(483,75264524660127665011499202),(485,199018786078797),(486,2072690),(488,1139532215182966941),(489,819734303528837174),(490,121510599155912),(491,9187316319954417287321),(492,2072666),(495,33801217365467661710479232388333880489371964375074),(500,1504245711217672206),(501,810744701695393960),(506,13893132430),(509,75264266383184937822576844),(523,120410952933529),(524,4243192540849809039422),(526,9187514500331140137155),(528,12483682458),(529,69822365989283351690920078),(531,846826250805483333048840445974),(532,9298172442926432616593),(533,846853145309220565352855535686),(534,74962256293718161173332102),(535,113811198656646),(536,131956429406394),(537,1121499123834855559),(538,136904298741917),(539,119860996235379),(540,123708078530713),(545,1393961290351289868872409633420785229786054690),(547,9150404815207183466553),(549,136351187067000),(550,98967590625448),(552,1597518),(554,3991996744684384869592982791661288652735299618),(555,36574175471427284665614392),(556,1013427026764472460),(558,1693419988130136137),(559,102264245854241),(560,1121528813869981841),(562,623996742093032377856529334414),(563,1013431426891710658),(564,8302030247998388715677),(565,11806425148020893351983),(568,123709488201922),(569,1540279456911474710),(570,1540279456911376406),(571,1540278906820018198),(572,76473450461724047117402288),(573,126458401448087),(577,8634116658627051675711),(587,37783396492990838746046526),(594,2434136767347830231678982132613144),(597,8486344547104082747565),(598,75264118786712700003614914),(604,70729023460508926341406892),(605,579425459663488706752232800306),(607,63140865388219903370051416335550316610),(609,123708950913169),(611,1035947225669820618),(612,1121528814205984817),(613,1008885490630311969),(614,581901641826260206933842673710),(616,98967590600871),(617,1053965467771551777),(619,1558296054712647754),(620,4612208498112677388350),(621,1558296054712582170),(622,1558295504352788506),(623,121510196109427),(624,75264524637605818181296335),(625,8523413677836462268531),(626,8080642278821190549639),(627,569518312498405754068088193139),(630,1085496714558021798),(633,579425457376087913271931486236),(634,72844680538322124993282214),(637,8264825971336050040848),(638,136905640812658),(639,544961395582771217),(640,123314123386407213708361757),(642,247723820176318481),(643,1116978479159509025),(644,15705333875),(645,616566985831266862540508430530),(646,103367400765086945107173401),(647,8892375600152152965314),(648,623996741465770981068261556284),(649,626472924403049035414726164632),(652,9298276029017134923869),(654,1008882191826165785),(655,1135030266232520860),(656,75264524642109967430238414),(658,4612208489316584243260),(659,7140032177226189398194071995605024),(660,856730678146176996341057290266),(661,34760233285634986286137366),(662,463901001343385614),(663,9187564045425673248962),(665,16443531378),(669,1585320401323098144),(677,194620672491619),(678,194621209362531),(679,139104933027954),(681,70730646787462470421692454),(682,96217804750987),(683,1693419988130136120),(688,75264524660117768198791362),(689,9187564043223227007144),(690,8855274858999894630432),(691,1693419987324829752),(694,123708481487005),(695,1693419988130267192),(697,1711436585126035516),(700,9187564043226314096814),(702,1657386792527921200),(709,74959156763271189135605788),(711,13282160193960348811304),(712,7018293141066635139717726162575386),(713,13282196226605859799080),(715,277330306866150144393750085666),(720,886435798775119776134854410287),(721,1008924524568256608),(722,623996742093032377854448730280),(723,9150666051479267508390),(725,123709488251033),(727,264950301457015742814237351950),(729,19109680920556707112912770890949935110),(733,67707889516590669652017184),(734,990463861641951598581708652594),(735,6863017558368448749683),(740,968370138360529046),(741,623997044324473768516387455091),(742,1135035763589070963),(743,930978063257944152151251673116),(744,103367400792108542871592982),(745,136905641074802),(746,7018293141068443015225189143044183),(747,837770147146031219),(749,132506923163821),(752,123709756555417),(753,995414828553298071),(754,37783175123059703584112682),(757,136904298946754),(760,436899747295903776),(761,4243161012903638188054),(762,11806461176817912307744),(763,279253966913945622),(766,391858252256100374),(767,69823804974949733793914995),(768,9150404799259163885600),(772,6937153602761000305435512970862614),(774,544999332492329016),(776,3440702),(777,986406528176316550),(778,3506238),(781,139103322169538),(783,3473470),(784,4243237584543737692202),(787,13724918087124272185396),(788,72846082657523057020125360),(790,3948017612972844769342),(791,136904298823874),(792,517249969341432039186687935647780430217282),(795,1040433780785995891),(796,132505044328562),(797,100065961099318),(800,7708226811039945284971416212938800),(801,14698274955),(802,8302030249098034733250),(803,69520097640890996886650995),(804,837770147146154099),(805,69520097640890996886724723),(807,136904701403248),(808,30789479899153),(815,4243233078742872473638),(819,623997044287575753677314777203),(820,522480785270915134),(821,127008090284239),(825,9187564043225576104130),(830,118761685926071),(831,842274297670320242),(832,70730683807090447654183027),(833,1139547610493157490),(834,3357663246472329019406),(836,623997044287575753677247668339),(837,132506856521949),(838,4888640139939716502281388394299568),(840,579423645831947342402778808346),(841,279249568330498086),(842,1135030265225281660),(843,206716307021912),(844,436899196801892378),(845,4612208498113751253054),(846,4612208495364301094974),(847,14497112150),(848,284755528881373903497283764246),(850,11806461176816637050897),(851,1116979029653635192),(852,792351447766887042227961823264),(853,34760565381070958293868591),(854,113648177709826069249294392),(855,14698127502),(856,14499438098204019736582),(857,19948530528354027813552134),(858,14315123789751604543522),(859,1117025214578606279),(860,14942159955973048975366),(861,15089733908562725388294),(862,15089887040847405711394),(863,623996742055602896474280017976),(865,2810167),(866,3547439),(867,569508639911113083534869594227),(869,7140032177226632345236223594078240),(871,262473513724727971823355183114),(872,123155772473377),(873,544992735422562360),(874,30789479956497),(875,846820507706404471567714803734),(876,3350817),(877,1121523315909517519),(878,14794739135668052885538),(880,3187015),(881,981902925864427635),(882,11745312907),(883,3186987),(888,8043748803866770071667),(890,3984978655114472964138),(891,1121528812863414441),(892,117570471080877648846643206),(893,11745312913),(897,76171477306278366437540040),(899,3449143),(900,3449175),(901,3547447),(902,3350841),(903,414381199000584218),(906,4243165518152533000218),(907,8596867365216134987910),(908,130872972157180921396854798),(909,3547457),(910,8486340043495864393742),(911,13208413748962376736809),(912,3318099),(913,14942313105852063088706),(914,9262121061),(915,15052993570294320398402),(916,126453099315302),(917,13208765035231608365154),(919,134702389682291),(920,96723215973965194959642656),(921,3481935),(922,3514703),(923,3800425643785434152982),(925,481939041164967978),(926,114852565094406983399596124),(929,12987052816778924843040),(931,107212048482320),(934,569517100915682962544873619472),(939,3514715),(940,9298280537012527595635),(941,1008919575892967457),(942,131950657454192),(944,7505070978810781986970028349177906),(945,119861331779699),(946,3514721),(947,85771169087516),(948,623984045235574534627597467680),(952,1080947483117223969),(953,96723363809133159824875552),(954,3449191),(955,539804122564168675934457020448),(958,8855220860884745682976),(959,136348703965304),(962,34088887451680),(963,3416427),(965,8276094665860160089353458796740640),(966,36574286205931623916429337),(967,8264789916148537090080),(968,8855220860884745650208),(969,156547669297411121435583051938136097832974),(971,842258351462817825),(972,128652122570858),(974,981863890114265121),(975,1085468127255666827),(976,1666451723256750181),(979,3449203),(986,123709689585779),(988,9298276029012705771609),(990,14429905050),(992,4612122917624927993888),(996,113809789468811),(997,1135035763588415551),(999,1053928634199359594),(1001,16174678125),(1002,5050916748228279694518374726336544),(1004,9150593986729276547159),(1005,118207634554904),(1006,12618009843414642122777),(1008,639039),(1009,122408203798455938494070850),(1019,648594221636526105),(1028,83572145831960),(1046,136905372663977),(1057,127008023109807),(1065,131951798304880),(1066,1121530461929537689),(1068,100064820248630),(1070,12483379334),(1073,1135039055814991951),(1075,113258959781966),(1077,3539006),(1079,119856029548634),(1081,123154564431968),(1082,13892763694),(1089,15101173917),(1092,981870490875019297),(1093,120409006760070),(1095,1058459724167897239),(1099,1139543211977072834),(1104,1053965468308422689),(1115,7018293144695921571928420030791706),(1209,15772278923),(1226,13429788191944845393964),(1230,1121499123901980838),(1231,13892935819),(1233,562984041503260701),(1234,9150666047626010296409),(1235,113813010899089),(1236,3449209),(1237,36574175471422334782791712),(1238,118761685901447),(1239,109412398870107956041179215),(1244,123314123386405015691821122),(1245,1116979028982546552),(1249,113809789468817),(1250,702637417165496353),(1252,13892673607),(1253,3481959),(1255,109412029908202684592807978),(1259,12765664863547799822362),(1262,13892804747),(1263,129206509478030),(1264,11142297321521979711530),(1265,1441214006924009504),(1266,8855419025868775497821),(1268,13892698183),(1270,13892788359),(1273,12483674175),(1274,7637848342013284106256),(1275,118209782169742),(1276,1396182408629731366),(1277,113813212414091),(1278,109962371203209),(1279,139104396075240),(1280,16980386011),(1281,1044962122311065775),(1283,1013429227600052344),(1284,16711950489),(1285,842257252689756246),(1286,14429667481),(1287,1135039612953886923),(1289,15053052125886106165314),(1290,13892968602),(1291,117657006293078),(1292,136351656902713),(1293,1134985730172354606),(1295,3514711),(1299,13892763787),(1302,138547727220860),(1303,102265118744710),(1306,136905372786883),(1307,136905372328105),(1308,981863342841479246),(1309,3481903),(1310,981863889644036125),(1311,1008884940605751374),(1320,463901001410535438),(1322,1040432131183337622),(1323,9150593984536427307062),(1324,203417369329699),(1326,1117015865104793657),(1327,113811198787734),(1329,13893066891),(1330,113811266068650),(1333,102814740168794),(1335,102816082477195),(1337,118210855911559),(1338,34088887386144),(1342,1896072624640409638),(1343,113809789468807),(1349,2941271),(1351,123708951339183),(1352,968376734692081697),(1354,1040432130981970062),(1358,1135035759427665981),(1359,1040432681274704047),(1362,1135020366264647741),(1363,68010047157495888950247560),(1364,8634112177563386011744),(1365,116560246309013),(1366,102816149790859),(1369,1135030266030686301),(1372,16174678121),(1374,833263249520951440),(1375,14429839495),(1376,1695939),(1377,37783211921947516931080224),(1378,15101255833),(1382,1013428126208983073),(1383,1441214007192444960),(1384,1008926723457204320),(1386,2170465435547780508135207559380998),(1387,102264178589712),(1391,284758551601733291994249576486),(1393,1053944579265749130),(1394,136349642858551),(1395,14020088512500852293692),(1396,14430101639),(1397,10334953487),(1398,100617059254407),(1399,13893189767),(1400,13208332681418425950255),(1401,13892763783),(1402,129207314800782),(1403,11806461172968749006865),(1405,131955220938849),(1406,4464621029226359275576),(1407,508940846511808544),(1408,136352528539703),(1411,3481963),(1412,103915594293390),(1415,13893034119),(1416,136905372786737),(1417,1080966174814380079),(1418,136351925583929),(1419,8486322008206566809616),(1420,13892706350),(1422,131951059410991),(1424,11208343687),(1425,118210050629785),(1434,131953877983279),(1435,1116999372497830022),(1438,14429593735),(1443,100615448510488),(1444,129204361674891),(1445,465522895143708307142464802077541291606022),(1447,8523269561548874670223),(1448,13893132463),(1449,12987070831177367224352),(1450,8486326530506415587462),(1451,16711950551),(1452,7600743172038122463310),(1453,6752206471939576045596),(1455,873801143792525446),(1457,10335953035),(1458,69521389070625237620080840),(1459,66524144861216),(1461,1117016417008984216),(1468,4612231017210124419128),(1474,53330005327897),(1476,977398780709625990),(1478,4612231017210392854588),(1480,4612122917624525439038),(1481,1121520016703504534),(1482,11806479191216153165853),(1483,13356005721448725102666),(1487,1135039612953886941),(1488,1040449725517127830),(1492,13892763793),(1493,84672462856331),(1495,282280554021248159845097685015),(1496,1085494518957400233),(1498,1035925232752582790),(1499,4612122918174683807776),(1500,4612122915973915475997),(1503,544997681010171936),(1504,118761685926023),(1505,62126433886240),(1506,15100256345),(1507,8486475169637500305608),(1508,132502896615563),(1509,1360149213027319846),(1511,8486331036855090659496),(1515,1121523315976634537),(1517,1121523315976364201),(1518,13893189777),(1520,1121530463808970968),(1524,1843289),(1525,1843293),(1528,614085967264501865862003212471),(1532,118209782038662),(1533,1843413),(1535,136905372827879),(1540,11806425144171730042905),(1542,117659959247000),(1543,235303877877822),(1544,846820508149126327687409426454),(1546,1035948325181448397),(1548,284757342233196325944452268058),(1549,1163291),(1554,15089999657227509891106),(1555,16617114724944771795730637837180223498),(1559,18777373906753686220839840057850413062),(1560,36574175444400737421295648),(1561,8486322025807343861928),(1562,127000640020519),(1569,13318999609771288756258),(1572,8560329705974532849870),(1573,3383358),(1575,75264635363109005356892328),(1576,1121515068766748853),(1578,13892796561),(1579,118211594018951),(1581,6494019569317285339151),(1582,8486466158039527440518),(1585,76473745654661373983580336),(1586,824254399454986286),(1587,13892796462),(1589,13893157009),(1590,11806479219253095694365),(1591,16617195862012337906097615151594356742),(1593,1035945575932559499),(1599,1261591),(1607,307042983687456028022492430370),(1609,2332742054721546701964535277076506),(1615,13892722759),(1616,136904768422005),(1618,102814740168732),(1620,1121523315305160857),(1621,1121523315976560841),(1623,1117025214175879373),(1624,9335137988668561154249),(1625,579425459663930110099156189318),(1630,1135039612953878729),(1633,8560329705972183711912),(1636,136905573728345),(1639,8855473096552094556231),(1642,12618090910408166268950),(1643,1441185969645944864),(1647,9298280541962477576307),(1648,1139547610493149365),(1649,30225064158939170161885194),(1651,96217603448967),(1653,14698127510),(1654,1612416766616059942),(1655,12618090910408166268998),(1657,1085491220087062704),(1659,139104396075113),(1661,9187564044322335940742),(1662,309521584070535899066608844832),(1663,36574286124867380379582496),(1664,13893156910),(1666,277330306866150144393750110242),(1667,74962034905763282190721176),(1668,8523413693780991590574),(1669,12282175630),(1671,8597218666330316988586),(1675,1080977172481187894),(1676,1085474174569488529),(1679,819741454247182390),(1684,1639378441600868396),(1685,14905419600110645796898),(1691,8486322025257252274310),(1693,8633913992245169733770),(1695,1044962122311000233),(1697,12550643854),(1700,123314123386405014953541657),(1701,12766160267753147719706),(1707,9187564043223428407462),(1708,15503843463),(1709,8633913992245169840270),(1713,131956429406352),(1714,1040432681274695830),(1715,873794544507895942),(1716,981902926401323098),(1717,1040455773166624934),(1718,8523413684433464967302),(1719,130306021105806),(1721,123157785804833),(1722,14698029195),(1724,69823804979453883109982342),(1726,136351925338169),(1729,1117024661197946937),(1732,127008760782983),(1733,111829881547431942942285874),(1734,9298140911124588765262),(1735,100615448510550),(1736,963870386017198219),(1738,873799495061913738),(1740,8486511180284925698087),(1741,9298244509316563935374),(1742,1121528813870399654),(1743,138550948626493),(1746,9298275974030614200352),(1748,1085468127255675049),(1751,916151799441142539984130727986),(1753,102264245985359),(1754,113262181089393),(1756,1008892086827352125),(1757,9298167905235635920957),(1759,12550643862),(1760,132506252230832),(1764,102266662387880),(1765,11745280135),(1766,11745304711),(1770,102264245854287),(1771,113262181089377),(1772,1053944573493633099),(1774,1540340479873966102),(1775,106664776032399),(1777,12282183833),(1779,8523413693231168536710),(1783,139104395583661),(1785,118209782096015),(1786,927827292729384988),(1787,1080983771161567322),(1788,1134992874514653275),(1789,846820506821127387566534443087),(1791,123155705282656),(1792,113811735650449),(1793,131953878761569),(1794,9150593952648576835612),(1797,118211392774289),(1798,131955221282960),(1800,14429905030),(1802,1008926175781945437),(1806,11745222672),(1807,1135026963334570077),(1815,103367400738063147178860569),(1817,7158165463547801419914),(1818,34088618950688),(1819,8634112154473641828406),(1820,842269348727054478),(1821,59487983428382150590640564383324520527),(1824,963870386151424134),(1825,972877035583225992),(1829,1135028616763613340),(1830,1135030815786868892),(1832,96768768532615),(1833,9187577558973266985127),(1834,13577348635934797389872),(1835,13577348635934797389871),(1837,136905372336297),(1839,9335174027362191507637),(1840,12765628834750780792858),(1843,1121523315976298665),(1844,4746653366473757432138642799214726),(1846,1040455772025577647),(1848,1116994972370542679),(1849,9150269683578593550423),(1850,873799495061684358),(1851,1117015863091470423),(1852,1117015867252736089),(1853,104579721136910600143331354),(1854,986394982230483078),(1855,842269348727013518),(1857,124528251295933720827265049),(1859,1080947479962837016),(1860,96768768655499),(1864,579425459663930110096941596806),(1865,1558295504352813130),(1866,981868287690743863),(1867,59487618107295779518994961689299574863),(1868,15101288605),(1873,1008925627905581208),(1875,10268844167),(1876,968374537145409671),(1879,12765664862997775466522),(1880,13208386729564038815782),(1881,981886983818403975),(1883,927827294809759772),(1887,13208337187767973437478),(1888,126453904359487),(1889,9298194954321929101383),(1893,1117015862554853409),(1896,8486466127797655748697),(1897,11745280145),(1898,123155772538913),(1900,1121530463808970936),(1902,1053968769125081187),(1903,1035941725963935914),(1904,873799495061987466),(1908,1121523862846480534),(1909,1932087675817869326),(1911,79172152467503),(1912,13087727702),(1913,846818694760842776950768074774),(1914,113811735658631),(1917,13355924648408021327914),(1923,7505115550092362133623752429551632),(1924,100617260679303),(1929,1932092624492707862),(1930,124806650757288),(1935,30225396227355194209665034),(1937,9150404784419448447030),(1944,103367622207080622914215958),(1950,1040449723772100783),(1954,1053941280395296874),(1963,8265123242997524987979),(1964,75264524642109965081100456),(1967,67706708771828323725066272),(1968,8265123215511814979677),(1970,5756032745219017154593),(1973,70729023428980979902242951),(1975,1035926881885814886),(1977,2028471242602572963435951522136070),(1986,7158165463547868733606),(1987,132502896590993),(1988,6863017558368784269427),(1990,747805852612919969107342098470),(1994,113812004118673),(1995,282280555275775397087943393307),(1996,8523413693231168536719),(1997,10537279627),(1998,1080977169528700945),(2011,16980385949),(2013,224307486441571),(2015,13872496542763753201720),(2017,1121528814138876109),(2018,873798944500670602),(2031,8633913992795529773222),(2035,487304290122605574901487157182466651111458),(2037,1080987069696786566),(2039,1116992773615460380),(2043,32040223946947669726396443),(2046,136905372278833),(2048,108202661326189092844003375),(2049,136905372278929),(2055,819738704729284624),(2058,1139547609419391129),(2062,1116992772810154000),(2066,104576695564622343550132250),(2067,9298140877039728304144),(2068,9298140877039728304207),(2076,1121528813870317752),(2077,15571148995),(2080,9335043388333347782801),(2082,2535548817784198423396314847182882),(2085,127006680727726),(2090,132506654679185),(2093,108202698242195238399959087),(2094,13872496536165609562167),(2095,13208332681419566997542),(2097,84672664182919),(2099,9150404814659709632569),(2101,131955221282913),(2108,1139547611097522381),(2110,108203104088588605979025455),(2113,886401642303803698614343491631),(2115,1135039061318303868),(2119,1116994972370608217),(2130,119310837670039),(2137,13892821131),(2138,963872585040011353),(2139,873799495061840010),(2141,1040438178900009098),(2142,12282110087),(2144,14429905041),(2146,10537320587),(2148,102265118662790),(2151,14429913271),(2156,1117016417008943256),(2157,1117010367815549017),(2158,981886983818158173),(2161,69823804974949734531809414),(2162,74962256293718160435437736),(2163,1008923976758403161),(2168,623996742093032377855321178280),(2174,30225912736189258144243752),(2176,9150666047630171045977),(2177,1117015867253014617),(2178,14429904959)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577496 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf343308dd91831 0x217402b8a9511ba 0x342c0a290db01c2 0x235488288d30fc2) (w 0x1084082834303da 0xd164f98323115e 0xd1404b809110b9 0x7b41a0834593e6)) (q (w 0x80c0f643418686 0xd0417285bf079a 0xd144f98323115e 0x7b4332822683db) (w 0x2d242664227864a 0xc9411381a30906 0xd060f683a703da 0xd021a1c67103d9))) (q (q (w 0x199417e4341a20a 0x2b7c20f88f285fb 0x98c13987990ce2 0x23bc480866f0312) (w 0x38cc15f82bd001a 0x44141a087e114de 0x17421a2c1ed044e 0x23cc1a7c5711516)) (q (w 0xe9c338836f0a92 0x363c3948ee10f32 0x62407080cd0fc2 0xd140f682270cde) (w 0x15241a743dd8682 0x1cc49e8ec312fe 0xe121a7c7e107c6 0x1de450f84751992)))) (q (q (q (w 0x24ac2a4836f0ae2 0x61c14d834f128a 0xe9c18187cb1612 0x79c04886650ce2) (w 0x7b43f0866f07ba 0x36c06691050682 0xadc11381990312 0x324c4824187868a)) (q (w 0x19bc1d3836f083e 0x29ac6c787291dc2 0x6240c381050232 0x7b411383410fc2) (w 0x30a0c3c34501c2 0x2d1c39484f504e2 0x46417d83311b1e 0x38406682270682))) (q (q (w 0xaec0f6899d068a 0x14ac47940c3830e 0x39cc48286710a92 0x5b46c787290cde) (w 0xd1406d80e1019a 0xd040f6867f133a 0x1b940c382bb04c6 0x28b2061c2270186)) (q (w 0x38453580730cca 0x1a0c3c1ed0232 0x181400b8043019e 0xfa477d84771b16) (w 0x1ccc58387090f4e 0xebc2a487550ea6 0x20243cc85d5083e 0xc8c1f18a6b02be))))) (q (q (q (q (w 0x1f841b781ed0232 0x25c73f40078002 0x19bc00381ed0342 0x61c0f680c305c6) (w 0x1c1398292800f 0xbf2003c1ed030e 0x1c0f680cf864a 0x33a003c1ed023a)) (q (w 0x3b02067c1ed023a 0x7b407080970846 0x5bc2ff8728830f 0x30c15887e107c6) (w 0x33c0c381ed0232 0x1e0f683a7000e 0x226450b8d8f1b95 0x7b41928119000e))) (q (q (w 0x2bb4003c0c30562 0x1ce039886e819f 0x7b43328671145a 0x61e0f680cf03ce) (w 0x159a138c0070285 0x1c0a042938b06 0xc94138805318ca 0x1cc50d4187830e)) (q (w 0x199411c8091064a 0x61c11380cf0686 0xad40a0407383da 0x78400380c300e6) (w 0x28c0528338800f 0x187c39983af07d2 0x1ce003886b0e36 0x135c26e80411ee5)))) (q (q (q (w 0x125424683ab0d0a 0x28e0038001083e 0xfa426e86f90e95 0x29600083ab094e) (w 0x5840b3905f10f1 0x1da420284fa8187 0x1c30a40cf800e 0x786003886a830f)) (q (w 0x2e420f6c001184d 0x85c5aa4227800e 0xa6e0038c4a84e3 0x17da158c7830b1d) (w 0x360c35f42e3800e 0xa9c23b42fd800e 0x7f2191c0070cbe 0x1c08441fd800e))) (q (q (w 0xc9600385f08213 0xb5a1a0c0070e29 0x64407a42d78596 0xbdc2a04343800e) (w 0x8960038224868b 0x882111c0070445 0x1c19c4221800e 0xd3e0038cd68673)) (q (w 0xab2155c0070555 0x1c19a42ad800e 0xaa600382a8866b 0x268a157c007055d) (w 0x456a43dd800e 0x10860038b948803 0x1f02211c00716f1 0x1c3064449800e)))))) (q (q (q (q (q (w 0x116e0038610889f 0x18b2237c0070c3d 0x43f14483800e 0x125600086b8891b) (w 0x1c8a251c0010d75 0x439344a78002 0x14ae00086b0899b 0x2b0a2a8c0010c61)) (q (w 0x1c3ea458f800e 0x34600380d08b6f 0x33f205ec0070179 0x1c32f45d5800e) (w 0x17c600386688bd3 0x3d7a2fbc0071f19 0x1c5c645ff800e 0x183e0038a748c1b))) (q (q (w 0x1a4a308c007176d 0x1c2924615800e 0x140600085008a4b 0x1a6225fc001097d) (w 0x4359461f800e 0x18b60038afc8c57 0x1b4a318c0070d35 0x1c5dc464d800e)) (q (w 0x195e0038c308ca7 0x65a32fc0070e1d 0x1c62d4197800e 0x19de00386a88cd3) (w 0x38d233fc0011a91 0x1c3524685800e 0x1a4e00387368d0f 0x26e2252c0010949)))) (q (q (q (w 0x450946998002 0x1a8e003873a8d37 0x303a352c0070de9 0x1c3a646a9800e) (w 0x1ace00387768d63 0x1e1235cc0070ef9 0x1c11446bb800e 0x1afe000878a8453)) (q (w 0x2bfa348c0070d21 0x1c3c846c1800e 0x1c00087928d9b 0x1a76003869c8da7) (w 0x12ea2d7c0070b5d 0x1c2c544bb800e 0x400384428b17 0x400380828887))) (q (q (w 0xb1e00382c68107 0x1362123c007048d 0x1c03444d9800e 0x1c0ec40698002) (w 0x482241d98002 0x600083108dbf 0xbfa188c007092d 0x1c23542ff800e)) (q (w 0x125e0038e8288d7 0x13ca19dc0070675 0x1c05844f3800e 0x180600386008163) (w 0x17d209dc0070275 0x1c22b45f5800e 0x179600385e488af 0x17f2079c00701e5))))) (q (q (q (q (w 0x1c2f945fd800e 0x16ee00385ba8be7 0x9ea2d9c0070b65 0x1c310427b800e) (w 0x154e00385528c43 0xaca199c0070665 0x1c1b642b3800e 0x1066003841886db)) (q (w 0x3d22b2c0070ac9 0x1c14b40f5800e 0xbb600382ec852f 0x9aa0ffc00703fd) (w 0x1c13e426b800e 0xbae00382ea84fb 0xcfa19ec0070679 0x1c18e433f800e))) (q (q (w 0x78438582ac800f 0x1ba614d8712863b 0x12b21b4c53106d1 0x3dac7ef44ad883a) (w 0x6be0df81ae8dd7 0x2e82065c0a70195 0x19220dfc66b0ec6 0x5ec0d646ed834e)) (q (w 0x163e281858e82f7 0x1760ef820f00b9 0x1fe20efca1f030d 0x83e3fd8b170bd2) (w 0x11ba377c1a31aad 0x1aea37aceb11396 0xb0c35d46f9860a 0x61c3018f128dfb)))) (q (q (q (w 0xb44069822905c6 0x155c30182aa8453 0x4346cf42ab859a 0x1641d042e38232) (w 0x180e11d822480b3 0x1bfe41582db1325 0x1c0649382d11029 0x10ba382c53106ed)) (q (w 0x27b4217470f9642 0x13bc3504711a166 0x1c562a088f68d43 0x1142064cde30191) (w 0x199451684f90906 0x322391c86f0ece 0x21bc20f8723021e 0x1e640c086711de2))) (q (q (w 0xe9c0f28209040e 0x2172064c16b10ba 0xd1c73681ef0cde 0x326064816b02de) (w 0x15fc0ee81c509a1 0x7961a38d6d2076 0x60410b80a70335 0x5bc1d381e51ada)) (q (w 0x32442e816b068e 0x1a603486208193 0x19c43cc89cf10dd 0x17e448441e58cde) (w 0x88c11d824503df 0x2172103c3f500e2 0x2c1c103886703ca 0x74c105846f1476))))))) (q (q (q (q (q (q (w 0x32439480bd02d6 0x4041d381f283cb 0x11440b541e583ca 0x7be2f281ee83e7) (w 0x28b2103c48b0755 0x5ec69d42098892 0x7a442e417b83e2 0x11bc58389cf120a)) (q (w 0x1ca40f981d300aa 0x5ac0f2886f0192 0xc3c041860e80ab 0x62482f8ef08107) (w 0x34ec0bd89cb0a92 0x80c336846f0f32 0x19c4038872903e6 0x5ac06481e500aa))) (q (q (w 0x2b8c0f78a2c80ab 0x82c33686630f32 0x19c439481d30406 0x61a0bdc16b0192) (w 0x285a0f4c36f1dd6 0x1ca41d781e9014e 0x1e6402a81f30192 0x5ec43781e50cde)) (q (w 0x326754805590ba 0x2f20bdc2c30d09 0xa2c6b241e58bb6 0x423c1de880e83df) (w 0x165c2b741f191ca 0xcbe19784cc8517 0x21ca1d5ca9f0179 0xef659e8dff16c6)))) (q (q (q (w 0xa621fac1cf0a81 0x18b214cc4a908d2 0x281c34f446985a2 0x212a1aac35508c6) (w 0xab2254c8510b16 0x12cc553456f819a 0x1e740a8865e8b17 0x41462b88d7082a)) (q (w 0x2c8c0718ceb0282 0x134a0a8c0850da2 0x105426e83af0cc2 0x4dc3ab879d18ae) (w 0x54446b80bd0eb6 0x162c3688ceb1646 0x26401080851b9a 0x162e0718141020a))) (q (q (w 0xbbc09c83e10d1d 0xb7c18d83d101f6 0x12cc3688151018e 0x5f472184b70626) (w 0x214071800d0b16 0x2ae432641398042 0x12143b1848682a3 0x1fe40ad895485bf)) (q (w 0x38c09c814485df 0xc4e32285408273 0x2cf457983f50651 0x50218dc13901c6) (w 0x38c240853f09be 0x34233854087c3 0xca401683e1095e 0x5143718139010a))))) (q (q (q (q (w 0x80c18d813981c6 0x71c10241398272 0x150a0e3c2370472 0x37474c82a30626) (w 0x81609c888b0282 0x21cc0ac87db19d5 0xca211cc2050272 0x81411c84171aea)) (q (w 0x1fc4e288728473 0x3b5436880dd027e 0x4fe10281390472 0x46c08889c515a1) (w 0x4fe09c8205027e 0x502102c5a304b5 0x8e612d8139145e 0x8e406e83691ad1))) (q (q (w 0x96c7cd8205027e 0x2bc0e4803c840b 0x4e4265403d8156 0x81419480dd218a) (w 0x55440440ab84b6 0x443f685ab015f 0x1fa20e4c1390696 0x19c14c420582aa)) (q (w 0x37c3fb84b3021a 0x4e428a85450966 0x150c259837c80cf 0x37c033847081bf) (w 0x2f2033c0ab0392 0x3edc51640df9f0e 0x28640a584230ece 0x12c41fa90c10efe)))) (q (q (q (w 0x42c09c85430912 0xf6c01e41c9958a 0xd2409c84af064e 0x7240468bdd0a86) (w 0x19c055813f158a 0xc9c031803c827f 0x4e45628543095e 0x19c09f807f0022)) (q (w 0x8c405e40638156 0x2f2055c23b00cf 0xc5c097413f84b2 0x108c0db40c7818e) (w 0x12243bf8a191b7e 0x2d5c548851701fa 0x2fe456285410a86 0xdf207ec0630272))) (q (q (w 0x2d8c0a080dd01d2 0x18c07e80110232 0x3e543fb87da81fb 0x18c07e8a631b7e) (w 0x3f60318acd0272 0x3741de87970281 0x18c09c8ed50da2 0x5642d1412f81fa)) (q (w 0x4bc59183770652 0x21ba031c06301fa 0x1c9405380bd04fa 0x2c8c1a880cd02be) (w 0x3e5443390c110b2 0x3e6c6df80e30ce2 0xb2c18e40fd877a 0x4be06687db0322)))))) (q (q (q (q (q (w 0x3f607e8b3d2191 0x116a09cc2cb0559 0x1f3a0e4c2c714fa 0x134c0a988491d4e) (w 0x17e2118c5311142 0x3fdc113420b8416 0x6400d85e88473 0x11c02486a28033)) (q (w 0x6e40da8220808f 0x6e612a80bc836b 0x25520eec1dd0179 0x33544a6422181a2) (w 0x22e406888c084fb 0xfdc2534299916a 0x1c2415584728547 0x239a155c9a90e0e))) (q (q (w 0xab2163c8d50d42 0x4d481c43138312 0x1b8400041359db2 0x287c677839306f2) (w 0x1a4a000c187064a 0x17cc304431b81a6 0x116c0698709063b 0xb1c46b43278532)) (q (w 0xd4651b80bc858f 0x9f21b4c23b0d09 0x439213ec7090556 0x1124473437989c6) (w 0x886110893e8727 0x26a12ac2550955 0x23c116409b883e 0x8b60e38d64811f)))) (q (q (q (w 0x40721dec483124d 0x1d0c49343db8826 0x8d405e43e18806 0x105e59a8224846b) (w 0x8b2233c69712dd 0x1aea116c1a303de 0xc3414544719b3e 0x235c81288de8517)) (q (w 0x1fa4261880e88e7 0x2c5421188e68903 0x5a46b5448791ca 0x235c8818b528957) (w 0x12243359102895f 0x124433588d28967 0x195c46b44b78912 0x15f2261c8e5162a))) (q (q (w 0x1a6a269c55b0aba 0x19fc35f443f887e 0xb4e1fb82d30d7a 0x20d46cf85030c19) (w 0x125437944df91ce 0x127c184828a8a07 0xa6c24386bb0f6e 0x239c30c8b1510b6)) (q (w 0xde405e428b91ca 0x145673680bc86f3 0xf863a183e11315 0x34ea28bc47d0c91) (w 0x2d9a02dca9500b6 0xa2e46b88af0516 0xff4266849b0d7d 0x117407f458b87ee))))) (q (q (q (q (w 0x8ec16183aa81ff 0x5845e588808757 0x110c196864082c3 0x170c122824107f2) (w 0x239446f88e111ce 0x1f143cd88d911a2 0x1a4449f445d8536 0x24fc7ab8eae8b47)) (q (w 0x5ca2edc9570b57 0x12fa0b9c3070546 0x13bc224849b093e 0x2082151c29b0f8a) (w 0x16c225fc8470872 0x17042c4862121fa 0x3f7c0c485f91d62 0x9e410b88df11b2))) (q (q (w 0x240425f42798972 0x395410080b48973 0x2d616a82d90656 0x1e52100c3cb191d) (w 0xe5c694849b094e 0x1b0216ac3250796 0x119205acbc3016a 0x17444a642d99b36)) (q (w 0xebc0f4446592fa 0x239a304c071097f 0x1906467880f0306 0xe8402c8abd2071) (w 0x3d62290c2110a42 0x41542b1825919c2 0x9662ca82110742 0x13f627e82e90cb1)))) (q (q (q (w 0x280a319c63302fd 0x71c7c446458a12 0x19840d185091f32 0x198432241938326) (w 0xb241278338838f 0x191610884d0849f 0x27fc28482590a41 0x145c2bf42598b2a)) (q (w 0x12d625a8cde8a2f 0x37da2dfc2e50b7d 0x5bc255465796a6 0x174e2e988548957) (w 0xd7a335cb59124d 0xd361a68353068e 0x203a1afca350ce5 0x8c44ab46738452))) (q (q (w 0x19fe20485508463 0x1002348c5e500d1 0x9a4132869106ea 0x168415785530b0a) (w 0x237442d88d90322 0x1dd438388df115e 0x19ac14942af88b6 0x248c48f89270e02)) (q (w 0xb4616885668527 0x237446a85d111a1 0x2e7a0efc1df06eb 0x11a447243a38746) (w 0x11a646e88e1101e 0x1f603e852b0d91 0x10405b852b802e 0x235425983928083)))))))) (q (q (q (q (q (q (q (w 0x1c3c6ad439391ae 0x239a04eca15013a 0xa8a259c8d51cf6 0x107c11342a38c32) (w 0x1a5e2dc8bfe8d23 0x16041b38a0f07d9 0x3b742d088dd15e2 0x27840fc81c88d3f)) (q (w 0x12bc47341c99caa 0x277404e41f991aa 0x15c04e44af942a 0x10ba350ca151dbe) (w 0x35410346a383d6 0xff4224822701ae 0x287c46888e706ea 0x1e9c20f8a59030e))) (q (q (w 0x195c431420788b6 0xf846c685190922 0x249c6c687428a33 0x203c16888e48caf) (w 0x20ac286894e85a3 0x173e2e7884e8a1b 0x239c41a908f0ca5 0xd661ac88148d93)) (q (w 0x8a2370c2110ac5 0x3acc50a42298932 0x84c2a044998d46 0x11a686d84688427) (w 0xdd2379c1050681 0x2342380c80f01a6 0x238446e88e52106 0x150404682f68e0f)))) (q (q (q (w 0x2c4c2c181c885ef 0x236442d88e111ca 0xa6c3cd81e10d8a 0x35c05141c98322) (w 0xdd4068836f01aa 0x1d5c50f88d511a2 0x8ec6e040a3830e 0x1c8e2b0862e8e1f)) (q (w 0x19ce86d867311c9 0x5bc216472791a6 0x108c1528cd4885b 0x1c2a5876d091a) (w 0x235430c831109b2 0x287c47088e711ca 0x66405e4007830e 0x6a610b81a88333))) (q (q (w 0x2f20d0c1a10179 0x25c05e41a5834a 0x27e10b809e812f 0x2f211bc2370179) (w 0x85c12f425784ae 0x79e0f380bc84bf 0x2f20d1c1a30179 0x22c05e40918122)) (q (w 0x8be11780bc8117 0x2f20d5c2170355 0x269c05e42a59612 0x12365a480bc8623) (w 0x191a26ccd370179 0x359c05e454b842e 0x1cb610b8d6c8c8f 0x35e2325c2170c95))))) (q (q (q (q (w 0x2d4405e4733842e 0x1ce66e680bc8e6f 0x2f239dcdef0179 0xfac05e473f9c72) (w 0x1d0670e80bc87d7 0x2f23a2ce890179 0x3b8405e474994be 0x1d3610b8cfa8e97)) (q (w 0x2f23a7ce510179 0x2ab405e47519bbe 0x1d5654a80bc8ea7 0x2f23b1ced30179) (w 0x1a0405e47699966 0x1dae50180bc8d03 0x2f23b7cf3d0179 0x1bac05e47779f0a))) (q (q (w 0x1de610b8bce8dd7 0x2f23bdc2171985 0x85c363425384a6 0x8ae11580bc8d8f) (w 0x2f23becda90179 0x1e7c05e46e58dca 0x1e1610b8bb48f07 0x2f22bcc2170af1)) (q (w 0x21c05e47899cce 0x32606480bc810f 0x2f21c5c38b0179 0x1bec05e478b9a1e) (w 0x1e465e480bc8df7 0x2f23c9ca650179 0x20405e479d94aa 0x1e7e61980bc8103)))) (q (q (q (w 0x2f21c6c38d0179 0x13d405e47a39a7e 0x1e9610b8d0889eb 0x2f23d4cce70179) (w 0x85c35c47ab911e 0x6be10b81ae8d73 0x2f2366c2170d99 0x346405e47ad9dbe)) (q (w 0x5260a480bc8f5f 0x2f2062c0c50179 0xe0c05e40ed81da 0x112e22580bc8707) (w 0x2f204ac0950179 0x13b405e42198432 0xbfe10b82fe89db 0x2f23d8cb5f0179))) (q (q (w 0x210c05e45c98b92 0x95612a80bc8f77 0x2f2230c4610179 0x63c05e41eb83d6) (w 0x10be21780bc831f 0x2f2053c0a70179 0x155405e40cb8196 0x72e0e580bc8aab)) (q (w 0x2f23dfcd5b0179 0x16405e47c19fbe 0x1bbe37780bc80b3 0x2f202ec05d0179) (w 0x7bc05e47c39b96 0x1f1e54780bc83df 0x2f2388c7110179 0x71c05e47cb957e)))))) (q (q (q (q (q (w 0x85e10b904a838f 0x2f22dfc5bf0179 0x12bc05e41938326 0x9e613c80bc895f) (w 0x2f202dc05b0179 0x27405e422d845a 0x1a8e35180bc813b 0x2f2350c6a10179)) (q (w 0x190c05e435d86ba 0x12ce25980bc8c87 0x15205ec4990179 0xbc224cc00d0022) (w 0x167c0bf42f180c6 0x1f3637981408b3f 0x1f3e39c80c510b9 0x166e2cd86330cb5))) (q (q (w 0x30321b6c49306d9 0x114295463380c6 0x9dc61a80f4808b 0x23944078e7105a2) (w 0x9de203874681eb 0x2382168c6e905d9 0xbb646b88dd08ae 0x2efc22bc38d0fd1)) (q (w 0xbc400f8413211e 0x237446b82ed0c5a 0xa7c58a88e511c2 0x18b60e5864685db) (w 0x1ba60ac83770e72 0x19323e8c3050c1d 0x34023eac49119ee 0x3343a4829d0066)))) (q (q (q (w 0x1e4c11b8189055a 0x1aec11d870b1b3e 0xb343308b6703c2 0x7e239bcb190e6e) (w 0x1d7c6cf8af501fa 0x1fa456b829b0d76 0x198439b83e30daa 0x3f48814737859a)) (q (w 0x16243f4864d0f27 0x367c2c5833b049a 0x2d9c14d86bb0ebe 0x236446e88e711a2) (w 0x1cdc33082cd10b6 0x37c146424d91ae 0x7ac146c6e90932 0xc3411e83328dd3))) (q (q (w 0x27e415680b904da 0x113c38585890c4a 0x6440f0864d0846 0xb3442d88d911ba) (w 0x124433088e704db 0xbb412686e905e2 0x1ce4439424d853e 0x239412688d685db)) (q (w 0x1ba63878332849b 0x1d8c37d874f145d 0x9446cf87378fd2 0x1f6e35d87d78476) (w 0x198447082cd16ce 0x28403684588fc3 0x233c39b8cf30c52 0x8ec1828d9f1106))))) (q (q (q (q (w 0x7941668b670d76 0x93414f81eb0fc2 0x3702036cbbf0cc2 0x2865b3823b119e) (w 0x1b6126806d11c2 0x148a0f2cb190689 0x15045fd8caf0cda 0x1a8c4f6846883d7)) (q (w 0x11a60368063053e 0x2374051c85b0145 0x11a422d87a70f42 0x1b417880630cda) (w 0x1e8405144698202 0x1ba2051c45b0f4e 0x2342291c4391b3e 0x18c40790db0636))) (q (q (w 0x794291862985e2 0x4fc6794523859a 0x53c3fc46e98a82 0x12e607587af0972) (w 0x20840aa86e90ff1 0x198423485230972 0x28a234c24d00da 0x11a448081010cda)) (q (w 0x1b40f282f100c6 0x186435640a3849a 0xa6c3db846991ce 0x72417b87068973) (w 0x12e422d8775049a 0x198405185a9059a 0x72646e806d05e2 0x233c407843903d5)))) (q (q (q (w 0xd0c0e48661049a 0xbc405181e10e16 0x1b647288dd00da 0x62415680cd0ec5) (w 0x8ec12882370fd2 0x28e0f0870b0d0a 0x29444f080430d9d 0x181a0e4c85b11ba)) (q (w 0x140a0f5c55f0ab2 0x58c0fb81db0172 0xaa41568043002e 0x11ac0c88a5113c2) (w 0x22c3f44017848a 0x10e34280a304a2 0x2f0c12782c50391 0x23644708565048a))) (q (q (w 0x784362829b0e26 0x72621d84a48147 0x2f20edc0fd0fd1 0x203c83587110cda) (w 0x235c47080430596 0x28e2d480a3053e 0x1ce43f48a2f0df5 0x235c6b9825b02b6)) (q (w 0xda126c0a3017b 0x277c42e83c301b2 0x1c483588cf12e6 0x9143f482c314a2) (w 0x35cc470815b002e 0x28c2d488d711ba 0x1c2c362829b0e26 0xde036824d03c2))))))) (q (q (q (q (q (q (w 0x10c051c2cb0735 0xdc03688e1049b 0x10ee3e3862e85ef 0x14fc0a084e90de5) (w 0x77c38080cd098a 0x287c21d866d11aa 0x233c47388e10d52 0xbc403680370cc2)) (q (w 0x28c00b42f785ee 0xa6c38988dd11c2 0xbdc0f0870b0d8a 0x40403685a9006e) (w 0xde5048380802f 0xda17bcc150c5d 0x26b442e4037886a 0xd0424582388877))) (q (q (w 0x25cc21d801f083e 0x13bc22483970912 0x235c473866d11aa 0xf8c2d4829f11b2) (w 0x17e211cc1010cc2 0x8ae2ec83b90456 0x203c85a80d3058d 0xb1e46b829f003e)) (q (w 0xf0c2e9859f0cb9 0x239c34888d48773 0x2b5c1f8443b91ae 0x235c21d815b0752) (w 0x19b425cc2f107c6 0x8e608082390cc2 0xf8c228822b0c5d 0x8ae00b823900da)))) (q (q (q (w 0xf8c22880630e45 0x42412184808a07 0x367c473883507ba 0xf8c2288661086a) (w 0x5c11c85030456 0x1d8c6eb422b80da 0x10dc08481c88473 0x12d407e8bc71b3e)) (q (w 0xff400f84890fd2 0xfdc1038449080a 0x236446888d511ce 0x19b446b863d053e) (w 0x5c330806d0456 0x35431583408393 0xdd427783b101ae 0x234446a88e70876))) (q (q (w 0x287c0a9866d10b6 0x19840e482f1030e 0x29420e4c8d70456 0x400446842078486) (w 0x72408043b191ba 0x198425a84ac8393 0x120646785ea886f 0x33421c90dd0f99)) (q (w 0x120446a83750e02 0x10dc00f866111ce 0x8ac00b829f119e 0x1b40c38a1f0392) (w 0x124400040178202 0xa7c58a804280db 0x8ae05e81c991c2 0x16a474c8661000d))))) (q (q (q (q (w 0x236411582f10ad2 0x1a21bc0170392 0x1fa437d81831116 0xe0441a8739029e) (w 0x15a42d488d9086e 0x8ac00b81c905e2 0x1bec6c8811e8457 0x10de031837d0ec6)) (q (w 0x8ae00b834d0455 0xd365068739145d 0x1206277866d11a9 0x7c646b834d03e2) (w 0x7c400f848119fd 0xa7c58a88e511ae 0x367c2c7883483e3 0x1984473861903e2))) (q (q (w 0xa7c46b88e5162a 0x31439c8a2c83e3 0x1bec043829c8903 0xbb4194813f01be) (w 0x3b52043c0c5051a 0x21c146c6d10f5e 0x21e115801703e2 0x7c30c878d11a9)) (q (w 0x3a4473880f1d32 0x21c14f86610872 0x19b486e408791ca 0x20d433088e701e6) (w 0x1fa2079c8e5010e 0xe0441a87af029e 0x21e079822b010e 0x3ce428814f1005)))) (q (q (q (w 0x21a0f8ca3d107d 0x2efc4704087919e 0x2352115c08711ca 0x14dc020866d0682) (w 0xc540fb84030446 0x1b1415582870b1a 0x116c199844f0c9a 0x108c0ad815303c2)) (q (w 0x238488188d7048a 0x18c043885b11b2 0x106166822b05e2 0x60c6cf8e99000d) (w 0x15a42d487270666 0x8ac1788063002e 0x91446c8041059a 0x1e472808711c2))) (q (q (w 0x2392020c2d111c9 0x15a414f80410516 0x10600385e7002e 0x1c115c0a111c9) (w 0x1c3c5b340418082 0x440c3ea8486850f 0x18c4728b1511ae 0x104003829f05e2)) (q (w 0x20d404788e6800f 0x60c3e2875711aa 0xa6c0c385e10872 0x239417880630e4e) (w 0x21c10b80070082 0x1e0808017053e 0x4052020c6c30559 0x166c32e40878786)))))) (q (q (q (q (q (w 0x31245eb428b8786 0x9142be429d8b3a 0xb0c65085f085a3 0x238446a86c1083e) (w 0xca438886d085db 0x25cc6ac885c8847 0xf5a281c431002e 0xb1c1e190391952)) (q (w 0xd7c2b0866d0cc2 0x5c0038503146a 0x5c2308423058f 0x162211c0070a06) (w 0x239c46a84490912 0x140c336866111ae 0x172a02cc017000e 0x108c02c80630d2e))) (q (q (w 0x1c00b85030cc2 0x32a4174856280b3 0x108e51a83c32072 0x203a230c66111cd) (w 0x2b4416903907ae 0xc94184830d0912 0x235446884ef0b6e 0x118442d88d911ae)) (q (w 0x19b40038017058e 0x108a02cc0590a06 0x140c02c8d731f86 0x4aa02cc007002e) (w 0x1b9c11985f70cf2 0x1ad43cd86c50f4e 0xb2414d81e108b6 0x1b041228bc3058a)))) (q (q (q (w 0x216c46c88e111ce 0x18f400b85690b52 0x140a056c661000e 0x16400b80070422) (w 0x4ae084839a80b3 0xda108c4351b3d 0x1f6c3424037919e 0x16433082c78146)) (q (w 0x2b21cdc8e1000e 0x2f0c1868c251f76 0xa6c389824f0736 0x216c46c88e111ce) (w 0x198400b85690b52 0xf1c33080ee815b 0x1c00b8595146a 0x10da00bc059015a))) (q (q (w 0xdc02c40ad9412 0x1e0808017000e 0x74c1f9872b0c41 0xa7c2188b190f5a) (w 0x3b7446e845b0eea 0x5e00388e111be 0xc2478f40599402 0xb141258ce281df)) (q (w 0x12c07786bb0c1e 0x16447385e5172e 0x3b7446f88e1049e 0xa6c38988d911ba) (w 0x16600381fd0f0e 0x92e003829f0d41 0x13a42f687d10d1d 0x185c0ec80471cc2))))) (q (q (q (q (w 0x182c3038441084a 0x116c3d381870eae 0x16c42e285c70b82 0x7660fe8787075e) (w 0x11c730843f09b9 0x7641328ce30d7a 0x273c1d785b10b8e 0x61c3ab824b11a2)) (q (w 0x236442d81fd0f0e 0x235446f8edd11ba 0x1c4c470824f00b2 0x183a023c0070536) (w 0xc4407787e904a2 0x6cc1d4804b11a2 0x11c47385e5172e 0x237c47088d5049e))) (q (q (w 0x1c4c46c88dd1dba 0x1c0fe87870536 0x60c339404780b2 0xbc403188cf006e) (w 0x362c15385528097 0x23540ef88d106de 0x16600388dd11be 0x3be023804b002d)) (q (w 0xdc4728b1508d1 0x5c14d87b7053e 0x16f200bc0ef008e 0x11e20086dd04d2) (w 0x105c5e581f70032 0x160c2c28acf058a 0x237c47085650322 0x236446e8edd0b42)))) (q (q (q (w 0xa6c389829f10b6 0x1e9c3ba81e10d8a 0x19d400b800708b6 0x182c13f85f081df) (w 0x3545e5846d0802 0x644578858501ae 0x168446f88e1055e 0xa7c46c88dd1dba)) (q (w 0x1e9c3ba81e10d8a 0xbc400b800708b6 0xfbc46840ef81de 0xd9c1d483e700e2) (w 0x6445788b97082e 0x3b7446f88e111ce 0x1dd40f086c511ba 0x1c0fe878708b6))) (q (q (w 0x10c200bc0ef002e 0xc42077c0170f76 0x385470184d70752 0x107c21888d70e22) (w 0xb2c1ec8663101e 0xa7c077801f0086 0x93447081870eae 0x2f2077c8e10392)) (q (w 0x3be07781b38096 0x41444584b30861 0x1fa44078ea70df6 0x235c02184130596) (w 0x3bc47081870eae 0x10c16381c88087 0x1cf2021c0ef11c2 0xa7c4728487178a))))))))) (q (q (q (q (q (q (q (q (w 0x10c05e829b0f8a 0x239c470800711be 0x10c05e803701de 0x3be0b181608087) (w 0x405465481f50d79 0x235400084890d32 0xf8c3d2801f0cc6 0x236442d856920d6)) (q (w 0x233c161828b0792 0x1c4c47089e3162a 0x282446b41618536 0x23844f18b1502c2) (w 0x8ca0b0c29b0e26 0x58447385c3061a 0x2efc60482c5101e 0x91412789e31786))) (q (q (w 0xa7c42d88df11c2 0x1c4c00b85690a12 0x1c021829b0f36 0x16d4201804482c3) (w 0xc5420085c70446 0x163430e80d701aa 0x417423585570556 0xa7c4728b152206)) (q (w 0xa6c3db871308b6 0x7f43c381e10d8a 0x91400388df11b2 0x1fc01c404591ae) (w 0x4cc820885d1b92 0x418c12d851b00d6 0xebc46840399ae6 0x44446a8eaf0112)))) (q (q (q (w 0x1ae46f8105145e 0x107c2418cab11a1 0x410446a84e907a2 0xf0c6548dc90cc6) (w 0x1140358039010e 0x96c0a9815b0fd2 0x1d5c28488d71ae6 0x19d41788063030e)) (q (w 0x12c00388df119e 0x3bc0b0801711c2 0xe602181e10d8a 0x12e42bb828302d1) (w 0x142446b906b1ab2 0x16044678161002e 0x239c2e182450afa 0xa6c3cd88df0072))) (q (q (w 0x5e47080070086 0x1cf412083cf0885 0x5c01b88e5162a 0x238447382450b86) (w 0x1e6c14f88d911be 0xe40b0829b0f8a 0x1c0f086c501de 0x115c84740178086)) (q (w 0x235c26184132206 0x10e00b83cc8073 0x18c419284450c4d 0x11420786de808b) (w 0xa5c1848c250f66 0x216c46b80390c7a 0x1f5c2fa403991b2 0xa6c38988e516ce))))) (q (q (q (q (w 0x18f41088296808b 0x1c4c1278039008a 0x216c00b829f0536 0x10c47388cf11b2) (w 0xe600388df11c2 0x1f1436f85510c21 0xa6c20784090592 0x170c5df86c11786)) (q (w 0x5c46b804311ce 0x1c46f88d910b6 0x2f0a00bc03911c2 0x239446780458422) (w 0xe400b8043177e 0x1894197401791c2 0x3efc1ff8e5507f2 0x236442d88e5162a))) (q (q (w 0xdc14d87b70f36 0x33434985fd087a 0xdbc20387e90ec6 0xa7c46e86a111a2) (w 0x238447385c3017a 0xbc4003804311be 0x437413d4039802e 0x1c443df8e7d05c6)) (q (w 0x233c58c8c67013a 0x12e39c88e711be 0x21e06683130f7d 0x1fa43b186fb0116) (w 0x3d402588d1080e 0xdc003829f162a 0x1edc3858a1f0072 0x10c14d81e1030e)))) (q (q (q (w 0x5c17888e1017a 0xaa405c852a8073 0x14dc13d832d055a 0x10c47381d70806) (w 0x23740c88a510c2a 0x238401c824510b6 0x235c0f0870b02b6 0x12e00b800711be)) (q (w 0x28bc23a80cd1385 0x14e46358d5906ce 0x61c50f804b20d6 0x235c12d815b0fd2) (w 0x2392025c01705e2 0x170c3cd8e57006e 0x237402188e70536 0xe400b800711be))) (q (q (w 0xe02044c04b11c2 0x27646781831f6e 0x1034099cc550fd1 0x35642218d9f145e) (w 0x2c5422e82410666 0x170c3cd803711ca 0x22402188e70536 0x5c01c82450096)) (q (w 0x216c46c88df11c2 0x50a00bc007053e 0x1c0e58145010e 0x24245df89108073) (w 0x12e26082128087 0xdf2043cfb706f9 0x102c2664089886a 0x9943f486870d7a)))))) (q (q (q (q (q (w 0x126c24f89f9071a 0x5440c49103211e 0x1c2c11d81fb0f82 0x7845b386bb0e26) (w 0x1c00b812d0536 0x2c5447288d910b6 0x58605e88d7053e 0x233c00b81b3050d)) (q (w 0x8620b0c16111ca 0x5841e641638476 0x1fa43c9815082c3 0x5845b3823b0daa) (w 0x18820d9c2cd002e 0x74280840105aa 0x2e413286bd0b0e 0x3b7441a85a10aa6))) (q (q (w 0x27e442d88d911be 0xa7c46e8191055a 0xb3400b85e7000e 0x116c3ba81e10e16) (w 0x8fc11e81fd0f0e 0x5cc41a40b996ce 0x12dc468885b11b2 0x2e40a8849b093e)) (q (w 0x1aec33a81b311ae 0x8f411d8017059a 0xf340b08b67047e 0x327c3f440b991ca) (w 0x3b740ad8af10762 0xbc446b815191ba 0x1dd41e68173800e 0x6ce0b080b908b6)))) (q (q (q (w 0x1c155806b18fd 0x440c0ad87e9079a 0xbc403188d704b6 0x58409b875708b6) (w 0x1ae47280b90366 0x19041a1861b003d 0x19d414f88cf11ba 0x784385806b02c2)) (q (w 0x233c23c85408173 0x1ac5b3823b0172 0x203a05cc8e5002e 0x27405c4161840a) (w 0x99418a406b80d6 0x6b415481b10173 0x7ec3e086eb0312 0xa7c35d86850476))) (q (q (w 0x216c0968675000e 0x784385801711b2 0x203c16583cd0367 0x2e120e4c1210f9e) (w 0x7243e7880f1622 0x72600b88d700d6 0xe540e5cc430b25 0x6b42a98eb10362)) (q (w 0x8ec3e086eb0312 0x1aec342830b060e 0x216c31e812d0bce 0x1dd446e88df11b2) (w 0x1ac00383cd08b6 0x1fa20d6c29f002e 0xc2c3d7860f0492 0x6b416583df101e))))) (q (q (q (q (w 0x1dd43d383cd1dba 0x179c00388dd08b6 0x216c035863d0cea 0x20d400b88cf11b2) (w 0x18d45f041d98392 0x16ec3c484891b92 0x7641e686630a12 0x5c09680070392)) (q (w 0x8fc05c41c980d6 0x1aec34282a903f6 0x278205cc1e10e16 0x11520ecc1d5047a) (w 0x1aec34280b9060e 0x5c2f38edd07be 0x236442d863d0cea 0x116c3d387750322))) (q (q (w 0x1ac0f086c503b2 0x2e600388df11ba 0x2c4434241f5879a 0x142434182c303ef) (w 0x7240fa85950af2 0x1ac00b8007053e 0x34c02087dc8393 0xefc00f88d7101e)) (q (w 0xba42878e5f0bba 0x2f8476c839d0586 0x6241b385630c6a 0x15dc2bc85750f46) (w 0x4b4003829f0a12 0x1ac2ca85e70c9e 0x6b40d94041802e 0xb2c32040b98172)))) (q (q (q (w 0xf340e486750172 0xd8421185128173 0x2e4327859520f2 0x4b42f3829f0392) (w 0x2f205cc06b002e 0x2e422d877502e6 0x2761e680b9013a 0x225c2a181a51711)) (q (w 0x1042bb85790aea 0x18c003829f0a12 0x16542f3864f0172 0xf3400b806b013a) (w 0x423c1a684de8083 0x239424388d72206 0x137a035c041053e 0x235c57b910303b6))) (q (q (w 0x10414f88e5090e 0x1ae14d871300d6 0x1e7c0e987d30c41 0x276342823b1cb6) (w 0x375c3078b1902c5 0x203c3d787cf1b3e 0x235c46e809d0596 0x10414f88cf11be)) (q (w 0x27600b806b000e 0xcd4342830908a9 0x116c3ba829b0e26 0xb141648fe68173) (w 0x239c0c881d90172 0x236446f8edd11ba 0x1b1400b85e710b6 0x10422d877503c2))))))) (q (q (q (q (q (q (w 0x1ac31e809d000e 0x235c0a880bc80d7 0x116c3ba806b05e2 0x33cc2a2406b800e) (w 0x121c5b384890476 0x5c020829f11ca 0x367c095409d919e 0x1ac467809d086a)) (q (w 0x1784393409d8082 0x18c46780590bd6 0x1e9c04e824b05e2 0x9b202cc06b08b6) (w 0x1a7c1d8406b97d2 0x1dd400b829f1dba 0x164003804108b6 0x113a02cc09d05e2))) (q (q (w 0x1f3c84785ff0cf6 0x239458a85f51b3e 0x239c14d8713053e 0x1e7a04ec8d70082) (w 0x203a05cc3510416 0x6e45c28dc9004a 0x12241a880b90476 0x27410188d50892)) (q (w 0x239c02c829f11ae 0x5a012c0170082 0x28c19a40a18142 0x28447284351b3e) (w 0x10414d8713004a 0x3f46cf4025919e 0x2bdc2fa91030fd2 0x10447388e504da)))) (q (q (q (w 0xc2411f8bae8143 0xcd434282a9055a 0x784385829b0e26 0x17e40468d6e8147) (w 0x80c29288d48173 0x1afc244865b0c2e 0x90c3f480b911a2 0x1af43af860f0476)) (q (w 0x203c1dc82c50592 0x28c16188cf0596 0x237c0f086c503b2 0x236447388dd0322) (w 0x28400b805910b6 0xa6c389802511ae 0x283a05cc0070082 0xfcc1f8836719da))) (q (q (w 0x1fa407e801e8257 0x234435f80770d32 0xcac38e80710256 0xee41e480b91b3e) (w 0x5c14f88d70142 0x1dd414d875f0e26 0x203c16188cf08b6 0xb1416486bd0596)) (q (w 0x236447381910146 0x1b1401281d900b2 0x237c46e804103c2 0x2c52050c85b000e) (w 0xb2c40780a11412 0x940c881d90146 0x236446f88dd11ce 0x1b1402c829f10b6))))) (q (q (q (q (w 0x96003804103c2 0x2b9458087af1d95 0x4aa01cc039059a 0x10422d8775011a) (w 0x28646e8017000e 0x11cc24180bb0c55 0x1abc46a84ef048e 0x16bc03c807b00e2)) (q (w 0x54c3f480a111a2 0x235c12d819102b6 0x216c05e88dd11ce 0xbc402081870eae) (w 0x28601280070462 0x10e43f4814f1069 0x233c46e86290f5e 0x5c050802503ca))) (q (q (w 0xa7c21a80ac8147 0x1640518203004a 0x182426c40a38142 0x1144482890111e6) (w 0x80c051800d0932 0xbc402c8007053e 0x1ac4724059804a 0x164050804111ce)) (q (w 0x9601280a1006e 0x1f3c07480f5003d 0x239404e85f51b3e 0x1c4c012829f119e) (w 0x784385829b0f6e 0x1660208187143e 0x1aba035c56d1b3d 0x3f42c581f915ae)))) (q (q (q (w 0x367c11f87e90676 0x235c2fa8b6715ee 0x216c46c88e711ca 0x10414d875f0e26) (w 0x8ac00b405980b2 0xe400b405980b2 0x53c21c88348073 0x1ba410287e9101e)) (q (w 0x7843858039119e 0x185201cc01700b2 0xb3c0c5864d0376 0x1c841ca842a813b) (w 0x28611e8d2b0b2e 0x892051cc250561 0x28c0c582ad15d6 0x44405083330732))) (q (q (w 0x78438586c509aa 0x189482e8187143e 0x1edc16685570c46 0x7b403e40a18536) (w 0x35c06a83cb1696 0xab411281d70a8e 0x6c40c5809d0ef6 0xe6468283330146)) (q (w 0x189431180a111aa 0x417424385570b02 0x235c12d90e702b6 0xa7c42d88d911ce) (w 0x1edc01285690bce 0x78438586c50536 0x7f43c38187143e 0xbc40318041002e)))))) (q (q (q (q (q (w 0x16400382310072 0xcca02cc8e5059a 0x16465e870f00d6 0xb340208217000e) (w 0xa7c00b80250072 0x7dc00b403991ca 0x1b7a02cc039004a 0xc9430787e90822)) (q (w 0xe84244823b027e 0x16416182c92072 0x216c46c88e711ae 0x9401c80170082) (w 0x14cc76c406b817a 0x15e428480590586 0xa7c012801700d6 0xe8202cc0070072))) (q (q (w 0x56c27e87e904ba 0x14242ca88d71ae6 0x9400b806b0af2 0x1640038039053e) (w 0x1641bf854080b3 0x9402080070072 0x5544114007802e 0x5a46ce40178ff6)) (q (w 0x1c457402582de 0xe43d588748073 0x1124207867e8083 0x235c46a85c309de) (w 0x236446f88e111ce 0x12ba02cc29b0f8a 0x14241bc40418082 0xefc628817e80d7)))) (q (q (q (w 0x170435b409d896a 0xfc41f983a90b62 0x28e072854a8143 0x239416d8b470e31) (w 0x2340498b1d0d9a 0x35f42b240ad80e2 0x10401c814501b6 0x51406d8d7c8173)) (q (w 0x2f606d87188177 0xe40f080ad0171 0x28bc1c040ad8082 0x21cc7cd88408173) (w 0x2e40a140f58652 0x4ae01c80ad1a16 0x2c3c095809310b9 0x25cc42e412b8072))) (q (q (w 0x5461218718825b 0x3a446984971011 0x3b741e641538872 0x4ac46f82d90142) (w 0x183c0c18d9e8143 0x54c36a82431afa 0x235c050809315ae 0xf8c46788e5022a)) (q (w 0x7f43c3829b0256 0x28601c8041025a 0x58e0728a270319 0x28601c8b0f0141) (w 0x21ca0b7c1150efd 0x2c3c0964173961e 0x4b600380a100be 0x150426383a307a9))))) (q (q (q (q (w 0x5cc2288543112e 0x4b4587836302de 0x4ac050806300be 0x6fa050c3e3000e) (w 0x2b0459b412b81ca 0xa0c01c80a10c6e 0x234c00088d4825b 0x4b42b483e30256)) (q (w 0xe414d87b708ce 0x235c47280a1096e 0x3772096c2030257 0x24c51383f3019a) (w 0x2841e6839282df 0x1752095c12d0256 0x4ac4738be91afa 0x25cc59b412d9b3e))) (q (q (w 0xe41f1863708a2 0x2ea0c5c1010142 0x238420b86c100e2 0x169c0c481e10d8a) (w 0x62c28484e30082 0x4b205dc0390142 0xa0c2f0866302a6 0xf8c22880a10c6e)) (q (w 0x225c2e6412d8256 0x62c14d812d02a7 0x4ac05d83e308a2 0x1c3c30740bb8072) (w 0x32f42b6812d9b3e 0x2ec1e680ad08a2 0x4ac05083e30316 0x380476a40a191ca)))) (q (q (q (w 0x114459b40ad8da2 0x2c3c1f180ad2166 0xd140498b368177 0x17c58780bb08a2) (w 0x2861f180070142 0x28431e83cd00b1 0x2ee50783f080b3 0x1384285800b19bd)) (q (w 0x28bc62a412b87c6 0x2c3c3308d9f1c06 0x1f20c5c007115e 0x181430384130182) (w 0x15c430b81d70036 0x6247298bcb082e 0x1b141f1828f1f12 0x116c3d3877503c2))) (q (q (w 0x4ca00dc0410142 0x6c6cf8413145e 0x183c0c588df1dba 0x159458782450586) (w 0x22bc47088dd11ae 0x6e020800710b6 0xa0c42e407d8202 0xe400d8b0f00b2)) (q (w 0xb0c360401b80fa 0x2e8202cd0bb0eba 0x16b44ca407d81ca 0xb443028171036a) (w 0x185c3c0879505ba 0x196c253870d0b02 0x122c24986990cba 0x107c0008489091e)))))))) (q (q (q (q (q (q (w 0xa04059807d11a6 0x2f0c20484d30586 0xf8c00382450d82 0x1e6c2b4863d0082) (w 0x1e9c0f086c50536 0x19d447080a108b6 0xe41ec8663079a 0x380a000c8d70036)) (q (w 0x21745e18d9f1f36 0x402088d7161e 0xed2000c8e10072 0x28a00dc48f0916) (w 0x404587804106be 0x12400d407d8142 0x10ec27783410892 0xf8c46c88e711aa))) (q (q (w 0x234c330866d0b52 0x401c810100fa 0x28c020401b91ae 0x3652024c3cd161e) (w 0x31cc3c28ea305ce 0x1245608c6307f6 0x32c400d8b0f0082 0xe433183e30016)) (q (w 0x1912005c0010142 0x16546ce8bdb19c2 0x41e685090016 0x2e00d80a10072) (w 0x17341418b0f10b9 0x12600580390036 0x2172051cb0f02c5 0x28c31c8b0f18e6)))) (q (q (q (w 0x1c00080390092 0x9651a80248093 0x2c3c01280930175 0x165401c800b0036) (w 0x605080010092 0x2e467804511c1 0x198400dc0410142 0xbb446940458002)) (q (w 0x152c14181c501ca 0xb0c73a8f890d8e 0x10446785651dba 0x28401c8b0f008a) (w 0x1160508039051e 0x11400dc01b0001 0xf340058040808b 0x114005c0a10002))) (q (q (w 0x12600380f8808b 0x1bf46ca40bb8002 0x15841b086f70356 0x19844b9807d1b3e) (w 0x114458784350082 0x11405080bb07c6 0x114409581530002 0x402280a107c6)) (q (w 0x1e1432a8d9480fb 0x39a43468a0f0a7a 0x18e4051838f18e6 0x2c3c1e681010406) (w 0x114228807d0072 0x402083e3000e 0x27a471740458142 0xf6442e880f0126))))) (q (q (q (q (w 0x238400d86c10306 0x287c01c8b0f119e 0x1b6c4698041026e 0x2c0508001008a) (w 0x165434585408017 0x41f184510a5e 0x600580a1008a 0x5cc5d48b5b18a9)) (q (w 0x2b409090b30996 0x1c02f8037161e 0x19f2000c0a10002 0x175a005c1a30a2e) (w 0x4835401b8342 0x39430985c88083 0x1f606d8762808b 0xd6a050c00111a1))) (q (q (w 0x39432481a3008a 0x235a022c00106ba 0x3a9c6b140418082 0x2b632581448147) (w 0x1c46f98b1d0e31 0x2440b640bb81ca 0x306116879d012e 0x383207cc11b1755)) (q (w 0x46da411b8002 0x246433586d68257 0x11947688c108267 0x54e1c2813306de) (w 0x1d1411b80970eb9 0x5c6048814482c7 0x5ce0038045115d 0x175c44586fb1b65)))) (q (q (q (w 0xdbc33685530312 0x400388af11a2 0x62e46e817311a6 0x69643785d110cd) (w 0x33407281df11a5 0x12409580010ec6 0x62e470818b0082 0x3843e141ad8406)) (q (w 0x6ce0628b370363 0x39486d8d7d0acd 0x4ac2c1876300fa 0xa6c3db88e511ba) (w 0x1020dac8e10072 0x27f403341bf886a 0x13c02b8e4d0152 0x15e04886fb00fa))) (q (q (w 0x15c47082510fd1 0x1aec11d82c30e96 0x6fc1e68d9f0c1e 0xe40d6818b0082) (w 0x2cda02bc8cf036a 0x1f66ba8067a17a 0x23746be90db1355 0x1fc68588e111ca)) (q (w 0xe485e8b372182 0xcc32440a980ae 0x407282df06b6 0x2a6054811a8317) (w 0x10d45e183c11b3d 0x15c02088e10237 0x10b202bc8cf0152 0x68c2eb806b091a)))))) (q (q (q (q (q (w 0x19da035c03900ae 0xf346cf829b0e26 0xe402b81b300d6 0x2c0c9406b91c2) (w 0x19841e680750a12 0x68c00084351b3e 0x1c4c33b80570082 0x15c01c806b0536)) (q (w 0x17437d82608017 0x24424687bf00b6 0x384072875d0716 0x68c00581630182) (w 0x104000806b0072 0x2d3c685400b80ae 0x1b041618d7d1bc6 0x2384005803900ae))) (q (q (w 0x15c08d804080af 0x2e46788e10016 0x1fc5b18d0b0171 0x2c02f90bd166e) (w 0x2cda020c12b000e 0x10447040579f36 0x342c0288e748083 0x3d202dc2e71bc6)) (q (w 0x3b54090805d82b2 0x1ae85e805b06ee 0x378c08682e7216d 0x17c03586d10652) (w 0x2f141a04075800e 0x10d41c040a98be6 0x10485e805b00ea 0x2e6005800700be)))) (q (q (q (w 0xf207ac7170cb1 0x13c07a854f1c9a 0x17ac73a807f16c6 0xf685e805b086a) (w 0x51408280cd0151 0x1d2027c07f16c6 0xdf40058041086a 0x10403a80b91412)) (q (w 0x183a005c8cf0016 0x2372020c6bb0756 0x2a600088d11d7e 0x17e205cccdf0959) (w 0x3c5207ac13f0386 0x68c2df850909da 0x165401c876b0dde 0x177c2b1411b8016))) (q (q (w 0x41e41b086f717fe 0x1692095c59519c2 0x454439413f8f22 0x378c39c86a702b3) (w 0x235a0b1c0db0aaa 0x64e000875f0d96 0x46eb41ad8536 0x239485e8114836b)) (q (w 0x6fe01c88d7036a 0x70e06d864b1a15 0x3e606d80f9166d 0x15c07c86c911ad) (w 0x6fc01c86370cc6 0xaca0e2c8d7036a 0x18dc02b81c9a182 0x6d40df81c50072))))) (q (q (q (q (w 0x42f402b41bf91ae 0x237c20f8482838b 0x13a430d866111a6 0x2b9c47341d98a82) (w 0x234446a81d91b3e 0x1f142a084e90002 0x53403e81c50536 0x23940df80070a86)) (q (w 0x367c6be86ba83b3 0x6fc2f08e990cc6 0x1ca473980d083b7 0x314469886f10ce) (w 0x421c80e90362 0x4b20efc1db037e 0x6fc02481df0cc2 0x24408f41e58016))) (q (q (w 0x9e208fcde31a16 0x3b74342823b0492 0x2c3f48d7d11ba 0x1cec2378b071396) (w 0x2c0ec811f03ca 0x76c0df804903be 0x77e0ed81e50b9a 0x3943b781ef05e9)) (q (w 0x19840e386810b32 0x1040d9811f1b3e 0x76c024800b03be 0xbca020c8e5037e) (w 0x12fa0e3c7e91afa 0x235446e88df00ee 0x76e00088d10fd2 0x71c03b82430179)))) (q (q (q (w 0x2f600088d10fd2 0x77e14d81e10e26 0x6fc024804103b2 0x1d0421c80ae8083) (w 0x6c406286470c5a 0x1d02024c00700be 0x190c3b38647029e 0xa3400540af8362)) (q (w 0x47c1be41bf8092 0x12405781bf0dd2 0x1c020805f0016 0x378c02e83768093) (w 0x17609081d10222 0x2be00381c300bd 0xddc85e8f9b0a39 0x1bb459b41118652))) (w 0x2bc003804100be 0x44406d8de3021a 0x1c020805f0092 0x15f)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1695930),(1,9187320822454533054599),(2,136897050124345),(3,1523767),(5,1966266),(7,98967590600843),(9,79174099320848),(11,1053925885352951841),(12,517972787932028935),(13,837770145065492526),(15,14362787926),(18,1121528813869678726),(19,14161666199),(26,1859771),(27,136904298676257),(28,1523894),(29,6936786505969716887691),(30,75263934179643330485428338),(32,1116999372698968096),(33,9150666031676581601312),(34,968376186747904046),(35,2268186199260011093222982293004695722995455806136694095878),(36,1116999372698968110),(37,1139547610023665858),(39,8301687931539043344471),(42,11476746374),(43,9150458859503498698886),(44,594281041481226211992829026336),(45,1121502972125323398),(46,1008926725336440865),(47,12214255649),(48,8892109845987662585992),(49,1761313),(50,1121499123834839191),(51,1116999372497887370),(52,20605366676720917908702815054700265506),(53,9187487461688797700129),(54,2454456319082185944647827542622240),(55,7526974223339490459784),(57,3948013102775342137361),(58,1121519465538207777),(62,1117013117131743377),(64,1080966727187955758),(65,37782621648639761320222746),(67,1139534410984587297),(68,9187491965286344687649),(69,9731956782),(71,7708172341678216737237175869120541),(72,9597706286),(74,9150517408498549981230),(75,9597673518),(77,37783175096033157212463183),(78,5111783787105498716785698932170867),(79,7600707155339020124207),(80,1523790),(81,1080987069696909447),(82,17377065107396725235215872413134773559489896203139951542550534),(83,14429937710),(84,13208904686951895588902),(85,765703205647949870),(86,8486340044052465868847),(87,9150593973541580021875),(88,579425458335422223084186812463),(89,1121516168144158835),(90,61147003124512628533347503398608715808),(92,5111783787106052213695599101984883),(93,130875075378813523542269984),(94,1072152797237131319102224588832),(95,282280555386464868729455443995),(96,1040438178832629806),(97,1612415116274950179),(98,10537230382),(99,6899897521421925163148),(100,7932924208294927613998),(101,74961924054142260064706606),(103,41875225637054517871645300465569751072),(104,4243215057748501389391),(111,132502560841774),(115,8043748803868984664179),(116,123709488119965),(118,1058448726903808046),(119,166042362306595),(121,1134992877669023777),(122,1085480771370754094),(123,15100985398),(124,74961481363810236908052614),(126,123159732002961),(127,34348054017427171135392283601465469089373557030966),(128,1925234),(131,12765664862996902682643),(132,32989040082969),(133,123709487775768),(136,1008906932382269473),(137,6899906541816393212043),(138,1035928528602734689),(139,9150620989089882620001),(141,1121523313291452462),(145,76171477306276165736333480),(146,684626315781218328),(147,4612167953621134778447),(148,104580384913433786791354394),(149,76473745654668521547251895),(150,76171218979781747280150560),(151,7932780071112055119919),(153,56829527426905171310089983228375580694),(154,5050916748231932676825507436077208),(155,3506223),(156,1396146123604959254),(157,69520835506133846121111594),(158,84672462856327),(159,5111781311226121239383643729780782),(164,8486434621845811585070),(166,119309226369078),(168,130872972157180370634285070),(169,56829527426905171605481103130450649110),(171,41875712459469586383053874963440918575),(172,8486511180837500797049),(175,9262120995),(176,102264783110177),(177,74961887327287847607803950),(180,106663836205190),(181,106664104640646),(182,106664641511558),(183,1540344881343037527),(184,10067468334),(185,118209983176750),(186,106663970422918),(187,106664238858374),(188,106664775729286),(189,12415533088),(191,116561924391106),(193,139103321997465),(194,9298276029016866521177),(195,428),(197,8486484176835144245363),(198,118206762106934),(199,127005002620974),(201,8356976753445953985663830949232672),(202,511804786755282129721090455014657052999714),(203,411078048925822023393198867443441444667426),(204,100616656707630),(205,8523359635189950996526),(206,118207835938951),(208,100616522227758),(209,127005875298350),(210,6937123888570771325853141190762518),(212,819747502366441519),(213,1035920284480225327),(214,623996741465770997563419394080),(215,1085467576962695215),(216,12282028078),(217,1116999372497985582),(218,12483428449),(219,1135025313731919996),(220,132503030833198),(224,702640715096104976),(226,1116999372497985681),(227,96723215991983997152780320),(228,614085967375065221867588689952),(229,2434166482744992814041768730624034),(230,1121515067826962569),(231,995415378846400626),(232,14698127495),(237,70730646931616696126595119),(238,102815948431406),(239,9150422830705606516768),(240,432),(243,102815813951534),(244,463918595677175822),(245,203417369485362),(246,2028456387322359838346022978994186),(248,981870490338148385),(249,94017506295886),(252,871585959134137421904588783648),(254,416),(255,347),(256,60150082105389812032584132286841421858),(257,1794162),(259,463901001343180814),(260,76167418540621664331956256),(263,579425458335449234233570484240),(266,132503836164269),(267,127006680727599),(271,118211392782471),(272,569520125960471728564357226575),(274,1360113478899384334),(275,563003285842837578),(276,544998782669348889),(279,94019452526638),(280,128657893703713),(282,96768432914478),(284,927843787886829614),(297,842268247806033966),(298,8892366574258851520558),(299,132503030800430),(300,76473745654668520809152627),(301,123157785837601),(303,797231703320035375),(307,4612167953620597448730),(309,544988887400054809),(312,8486326530504804843567),(313,102816619585650),(314,6936818044912748806298),(315,878281101167960143),(318,1042420474522404676952757035030),(321,14698537099),(322,1558330689396105290),(324,7158160957199126675594),(329,7626800101776549234997265286414391),(332,569518312129322200471960215606),(333,413),(334,9187519004480456212649),(336,9150666050926625734753),(337,2535600816706715727049574304145440),(338,103915459821614),(340,1396146674501828646),(342,1396146674501730326),(360,1657386792527921199),(361,479138343840596640478122039811007288967193),(363,1441182120482643985),(367,981902929555538035),(373,72543592885088743304986653),(375,1035951069262037025),(376,704545),(379,75264118786714899563798722),(380,9298212941231439978587),(382,76171477301746171789574232),(383,11142482000992471924750),(397,3800425643785434095641),(398,846820508149536170096974290966),(399,9150666024530091565088),(401,6936868843000473018281953585455155),(402,53332488683552),(403,569518312129322200471960215577),(404,123155504037921),(408,1116995522328051832),(411,75263749811297729922900116),(412,175925618933792),(414,74962256181103973447884832),(415,74962256289203565623631904),(416,517964540790104090),(423,175925887369248),(426,123709488128120),(428,927825095786504216),(429,69521278376644494559854707),(432,1121520016837673154),(433,1695883),(434,1013429226861772953),(436,11878727712),(437,75264524655616365983866994),(438,623996741243946148984655372313),(442,846820508149536209131449016342),(446,85772108693537),(449,9150620991289979502638),(450,846825948315481241548315213846),(451,11437526324480443850790),(456,1139532211961094177),(463,1116971880478548015),(464,136905372786864),(466,6641602578040793202721),(467,1532018),(470,13651153627726985224245),(473,911200040096166724809433808943),(475,76171514199764863985320051),(477,113813211979915),(478,74961001415156162498355282),(479,1121515618656944322),(480,139104932864194),(482,100617260679225),(486,2072690),(489,819734303528837174),(493,9150404794864540327993),(494,68722698223645),(496,871584749913088770774127009824),(500,1504245711217672206),(501,810744701494034478),(506,1013429777355882610),(512,264949393471234821048244518918),(524,517967839459205205),(526,9187514500331140137155),(528,1441220603993653277),(531,846826250805483333048840445974),(532,9298172442926432616593),(535,113808715595822),(537,1121499123834855559),(538,136904298741917),(540,123708078530713),(547,9150404815207183466553),(548,563003285842886688),(549,136349039394862),(550,98967590625448),(556,1013427026764472460),(557,420),(559,102264245854241),(563,206724829847640),(567,424),(568,1135009371148189728),(571,1540278906820018198),(573,126458401448087),(576,1134993428028817454),(577,481935743771099215),(586,1823976541990764550),(593,1841990940500246534),(594,297135835857889432578000748568),(595,1824012830304206920),(596,9298276037809067155484),(597,8523364149786171228294),(602,9298280541962410467443),(605,70730646931578211273465906),(612,1121528814205984817),(613,1008885490630311969),(616,98967590600871),(620,8486322022506594091054),(621,1558296054712582170),(622,1558295504352788506),(626,8080642278821190549639),(627,569518312498405754068088193139),(633,70730646652354481600380956),(634,72844680538322124657705006),(637,8264825971336050040848),(639,544961395582771217),(642,247723820176318481),(643,1116978479159509025),(644,15705333875),(646,6937208072120736654353789046415415),(647,8892375600152152965314),(648,623996741465770981068261556284),(650,1040455772025577518),(652,58491143595847221928563082456961048608),(655,1135030266232520860),(656,75264524642109967228846224),(658,563013731606028348),(659,7140032177226189398194071995605024),(660,856730678146176996341057290266),(662,463901001343385614),(669,1585320401323098144),(677,69520097640877801673220143),(678,194621209362531),(695,1396198901371297830),(697,1711436585126035516),(700,9187564043226314096687),(702,1657386792527921200),(709,1010265462141227400649450840096),(712,7018293141066635139717726162575386),(721,70730425570698803507068954),(725,7018268385895135562577349572223002),(727,32342566095827116572925966),(729,2332724721747644911244232848785414),(733,8265123232005696978976),(735,9187316318854703898670),(741,623997044324473768516387455091),(742,1135035763589070963),(743,931005868699490840600908587036),(744,103367400792108542871592982),(749,7018293146509753131294524483231770),(752,123709756555417),(753,995414828553298071),(756,517972787932479526),(757,136904298946754),(760,63779392733266),(761,517963990832963606),(762,1441218405239021600),(766,47834259308566),(768,1116992773346951200),(769,1360184397399375886),(774,563016481593065532),(775,4026925088),(778,26391433527334),(781,139103322169538),(783,53332421484570),(793,100065894137889),(795,1040433780785995891),(797,100065961099318),(803,873776402297569326),(804,837770147146154099),(805,69520097640877802277199919),(808,30789479899153),(809,563003285641101341),(811,7140032177226632345205983198953504),(815,50583642456090),(819,623997044287575753677314777203),(820,792726998207307791),(834,3758489632),(835,1441218403963764753),(836,623997044287575753677247668339),(841,463919145969901590),(842,1135030265225281660),(843,1121528814138876131),(845,1837530777085706319),(846,563013732344275036),(849,8671005656369452859438),(850,486447589735653418),(853,34760565381070958293868591),(856,69521130482871455388450832),(857,65894057930196371574030368),(860,1080943079433035808),(861,4026990624),(864,62126165450784),(866,3547439),(867,569508639911113083534466506799),(869,7140032177226632345236223594078240),(870,1080943079164600352),(872,123155772473377),(873,2332742054721878788405404268511246),(874,30789479956497),(876,3350817),(879,309515236545922659105659748386),(880,1121528813870022824),(881,981902925864427635),(882,10335903790),(884,1085491218274721838),(888,8043748803866770071667),(890,517972787999858726),(891,1121528812863414441),(892,12684034080),(893,10335952942),(894,12415631392),(895,1135043455740772409),(897,76171477306278366437540040),(898,83569393541144),(900,3449175),(901,3547447),(906,14765547616),(908,130872972157180921396854798),(909,3547457),(911,13208413748962376736809),(914,9262121061),(916,126453099315302),(918,8523413684433464639535),(919,134702389682291),(920,96723215973965194959642656),(921,69823804979453883109654575),(922,3514703),(924,10268762158),(927,842264400186425390),(928,9596944400),(929,12987052816778924843040),(931,107212048482320),(932,113809789468718),(933,873799495061684270),(934,9187564044321865908271),(935,96767157788718),(936,106664775770158),(937,102816149495854),(938,1040432130646196270),(939,3514715),(940,9298280537012527595635),(941,1008919575892967457),(942,131950657454192),(944,7505070978810781986970028349177906),(945,10067517486),(946,3514721),(947,85771169087516),(948,579425459663930110096673128494),(952,1080947483117223969),(953,96723363809133159824875552),(954,3449191),(955,7158165463547868659758),(956,8486331036855090610223),(958,1085468126920122414),(959,136348703965304),(961,1085468126852767790),(963,3416427),(965,8597218666330316947502),(967,8264789916148537090080),(968,132502762119214),(971,842258351462817825),(972,128652122570858),(976,1666451723256750181),(979,3449203),(980,84672664100910),(984,873801143523786798),(986,123709689585779),(988,9298276029012705771609),(990,14429905050),(993,10067435566),(996,113809789468811),(997,14429511726),(999,102265118728238),(1000,12683968544),(1004,9150593986729276547159),(1028,83572145831960),(1065,131951798304880),(1068,100064820248630),(1075,113258959781966),(1079,119856029548634),(1081,123154564431968),(1092,981870490875019297),(1115,7018293144695921571928420030791706),(1230,1121499123901980838),(1231,13892935819),(1234,9150666047626010296409),(1239,109412398870107956041179215),(1245,1116979028982546552),(1252,13892673607),(1253,3481959),(1259,12765664863547799822362),(1266,8855419025868775497821),(1270,13892788359),(1274,7637848342013284106256),(1275,118209782169742),(1276,1396182408629731366),(1277,113813212414091),(1284,16711950489),(1285,842257252689756246),(1286,14429667481),(1291,117657006293078),(1292,136351656902713),(1295,3514711),(1302,138547727220860),(1306,136905372786883),(1308,981863342841479246),(1311,1008884940605751374),(1320,463901001410535438),(1323,9150593984536427307062),(1324,203417369329699),(1326,1117015865104793657),(1333,102814740168794),(1337,118210855911559),(1343,113809789468807),(1358,1135035759427665981),(1362,1135020366264647741),(1364,8634112177563386011744),(1365,116560246309013),(1369,1135030266030686301),(1396,14430101639),(1399,13893189767),(1403,11806461172968749006865),(1405,131955220938849),(1415,13893034119),(1420,13892706350),(1422,131951059410991),(1435,1116999372497830022),(1438,14429593735),(1443,100615448510488),(1449,12987070831177367224352),(1451,16711950551),(1457,10335953035),(1458,69521389070625237620080840),(1459,66524144861216),(1461,1117016417008984216),(1474,53330005327897),(1481,1121520016703504534),(1492,13892763793),(1493,84672462856331),(1496,1085494518957400233),(1503,544997681010171936),(1504,118761685926023),(1505,62126433886240),(1507,8486475169637500305608),(1524,1843289),(1525,1843293),(1528,614085967264501865862003212471),(1532,118209782038662),(1533,1843413),(1540,11806425144171730042905),(1544,846820508149126327687409426454),(1549,1163291),(1554,15089999657227509891106),(1559,18777373906753686220839840057850413062),(1575,75264635363109005356892328),(1578,13892796561),(1582,8486466158039527440518),(1587,13892796462),(1589,13893157009),(1590,11806479219253095694365),(1591,16617195862012337906097615151594356742),(1593,1035945575932559499),(1599,1261591),(1618,102814740168732),(1621,1121523315976560841),(1630,1135039612953878729),(1639,8855473096552094556231),(1642,12618090910408166268950),(1655,12618090910408166268998),(1664,13893156910),(1667,74962034905763282190721176),(1669,12282175630),(1675,1080977172481187894),(1679,819741454247182390),(1685,14905419600110645796898),(1697,12550643854),(1701,12766160267753147719706),(1713,131956429406352),(1722,14698029195),(1729,1117024661197946937),(1732,127008760782983),(1733,111829881547431942942285874),(1734,9298140911124588765262),(1735,100615448510550),(1736,963870386017198219),(1740,8486511180284925698087),(1741,9298244509316563935374),(1742,1121528813870399654),(1743,138550948626493),(1746,9298275974030614200352),(1751,916151799441142539984130727986),(1756,1008892086827352125),(1757,9298167905235635920957),(1759,12550643862),(1770,102264245854287),(1777,12282183833),(1779,8523413693231168536710),(1785,118209782096015),(1786,927827292729384988),(1788,1134992874514653275),(1789,846820506821127387566534443087),(1791,123155705282656),(1794,9150593952648576835612),(1797,118211392774289),(1800,14429905030),(1807,1135026963334570077),(1819,8634112154473641828406),(1821,59487983428382150590640564383324520527),(1824,963870386151424134),(1829,1135028616763613340),(1830,1135030815786868892),(1840,12765628834750780792858),(1849,9150269683578593550423),(1851,1117015863091470423),(1852,1117015867252736089),(1854,986394982230483078),(1859,1080947479962837016),(1864,579425459663930110096941596806),(1865,1558295504352813130),(1866,981868287690743863),(1867,59487618107295779518994961689299574863),(1868,15101288605),(1875,10268844167),(1879,12765664862997775466522),(1880,13208386729564038815782),(1881,981886983818403975),(1883,927827294809759772),(1889,9298194954321929101383),(1896,8486466127797655748697),(1898,123155772538913),(1908,1121523862846480534),(1911,79172152467503),(1913,846818694760842776950768074774),(1914,113811735658631),(1923,7505115550092362133623752429551632),(1924,100617260679303),(1937,9150404784419448447030),(1944,103367622207080622914215958),(1954,1053941280395296874),(1963,8265123242997524987979),(1968,8265123215511814979677),(1970,5756032745219017154593),(1975,1035926881885814886),(1994,113812004118673),(1995,282280555275775397087943393307),(1996,8523413693231168536719),(1997,10537279627),(1998,1080977169528700945),(2018,873798944500670602),(2037,1080987069696786566),(2039,1116992773615460380),(2046,136905372278833),(2049,136905372278929),(2055,819738704729284624),(2067,9298140877039728304144),(2068,9298140877039728304207),(2093,108202698242195238399959087),(2095,13208332681419566997542),(2099,9150404814659709632569),(2110,108203104088588605979025455),(2115,1135039061318303868),(2130,119310837670039),(2138,963872585040011353),(2141,1040438178900009098),(2142,12282110087),(2148,102265118662790),(2151,14429913271),(2156,1117016417008943256),(2161,69823804974949734531809414),(2168,623996742093032377855321178280),(2176,9150666047630171045977)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577496 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe14608836f1da1 0x334056411f8266 0xbc409b8a1f023e 0x3a6421c800100c6) (w 0x1c020805f015e 0x15c0b040498092 0x2bc21c80490c6e 0x126003804100be)) (q (w 0x55440090bd1375 0x2bc21c80491052 0x126003804100be 0x15e024825b0081) (w 0x367c1a0860d129d 0x4142a0818309d2 0x17c17885e11bc6 0x15c02480070082))) (q (q (w 0x18346ba8a2c815f 0xe4486c8d9f1c9a 0xdf4031854109d2 0x15c0248041015e) (w 0x4862f0837c815f 0x38485e81411d66 0x2392099c00700be 0x12402b8133015e)) (q (w 0x1bec1e940418082 0x1c00088b51a3e 0x234c24982988093 0x203400087cb03a2) (w 0x22ec02480070e72 0xda2024c11b000e 0x5b40bc83eb078a 0x16fc062817702d2)))) (q (q (q (w 0x10d403a80490036 0x1744410401b8082 0xc72024c8151032 0x1b8202bc187143e) (w 0x19242ca819f1dd2 0x2be00580e50a96 0x202439484930d25 0x13ec35840c590ce)) (q (w 0x3147cd80a1080a 0x33446b88d30002 0x1422062c0af0a96 0x947cd85210d2e) (w 0x10d402d80af018a 0x401c80410016 0x3443f940af8036 0x542062c7f909f6))) (q (q (w 0x2b203bc0c500ee 0xe4057863701c2 0x411c401b8036 0x282446b803901b6) (w 0x3d406f40ad8082 0x203c24986b3015f 0x33a07ac00b0002 0x407a8663015e)) (q (w 0x28446985310016 0xe42988075008a 0x235c05680410036 0x2be2f58040808b) (w 0x160405440cf808a 0x1ddc2fd81890153 0x183c35d823b0586 0x2c00d80391b3e))))) (q (q (q (q (w 0x5cc23789cb11a6 0xdbc078807281eb 0xdd440788df01a2 0x43f488d511ba) (w 0x3d43308187143e 0x28446980ad0ec6 0x3042039c173019e 0x33c03980cd17d2)) (q (w 0x234c0c38a1f0142 0xdf2039c04502e6 0x11403980cf8dd2 0x46c056801b0016) (w 0xa4436340458082 0x2c37b865b0ef2 0x1224192822080e7 0x1aec16180a100e6))) (q (q (w 0x2acc6cf818b11a6 0x1922050c6610cda 0x394325854b09ca 0x417a056c0450072) (w 0x24a2078c9551552 0x3d648d883b0ca6 0x7ac4bf82d312a9 0x36c13186931042)) (q (w 0xb0c15f82bb019a 0x261c76185e88237 0xdbc279415192fe 0x194c0784155908e) (w 0x46c0c4815102aa 0x1cc24480f50186 0x1aec11f823d0586 0x234c3318d9f0c1e)))) (q (q (q (w 0x272c14d875f015a 0x422d87a708de 0x6c02280390142 0x33402b40a18082) (w 0x403982bf0912 0x16ec85a88d6815b 0x12242dd40f185ce 0x2840c580f100e6)) (q (w 0xe402080450036 0x282057c0af0143 0x2842a180410096 0x3c62ec85f88097) (w 0x12ec30b80a90cb1 0x33415e826301e2 0x12241b0818900ae 0x8ec1618073015a))) (q (q (w 0x12c6cf860f0d76 0x272c057818b11a6 0x11400d800b08de 0x28401c80410002) (w 0x52c02787668097 0x334024837d1112 0x4cc0c3854b143e 0xbc403a8a090bd6)) (q (w 0x10400080390096 0x180a025c0450036 0x1b144fb83a100e2 0x172c0f081891cfa) (w 0x19b433185091b3a 0x10431b80450002 0x3842022c00b0096 0x13e02580390c6e)))))) (q (q (q (q (q (w 0x172c30785b90991 0x412c8d9f0b9a 0xe4022804f0016 0x116020801b0096) (w 0x17ac1db8e4b0a1d 0x17c03a85410256 0x6c0258595008a 0x6e00580070082)) (q (w 0x3a9c07c40418406 0x64c05e8162808b 0x3f414d871303c2 0xe400d8041079a) (w 0x4547598a728097 0x1acc244848511ca 0x235c07280010392 0x12e01c80410096))) (q (q (w 0x7e4027c01b0799 0x12c14d875f0082 0x6cc0e281c68097 0x1ce14d87130872) (w 0x4fa050c0390096 0xb0c3bb874b0332 0x367c30786bb0476 0x2840058101079a)) (q (w 0x133a054c01b0072 0x2cdc725807f1a16 0x73c2a18bfb009e 0x2a40ef90bd0a82) (w 0x12c00080410142 0x6b2025c01b0072 0x12c1e680c101b6 0xe402081c50036)))) (q (q (q (w 0xb0c36a87e88143 0x6b46f1810d2176 0x1041e681c50142 0x12e01c801b0096) (w 0x12c46b81c90369 0xe2025c0410072 0xf34096804b00e6 0x12e00d800b0096)) (q (w 0x12c003805d00bd 0x1b440228ed480bb 0x1c025805f00ba 0x3a6403e8120808b) (w 0x1c025805f008a 0x71422f88d6808b 0x96c025800700be 0x7140b0405d8096))) (q (q (w 0x12c02f805d0872 0x14459b4073800e 0x436406d8de3028a 0x1c02f813300c6) (w 0x12c039804f1c9a 0x3e5a003c05d008a 0x128424e849307ee 0x1124113875709b6)) (q (w 0x61c1d7880f09de 0x23543e788df11ce 0x446c88d711a2 0x10400380750202) (w 0x3752022c01b079a 0x446888d701fa 0x76c85e90c88003 0x6c080800111a6))))) (q (q (q (q (w 0x602280390082 0x2c85e8f9b0049 0x235c0da8039000e 0x1429240018002) (w 0x23542dd88e70d76 0x104003807511ae 0x6c1e680011b3e 0x1e443c1800e8003)) (q (w 0xb0c21a8470800b 0x4041b580050e96 0xe41018001079a 0x33c00580070036) (w 0x1d2c1738001086a 0x404101836b000a 0x1c01c801b0016 0x90c01e87e88017))) (q (q (w 0xdc35d860f0586 0x367c00d800b0072 0x1c0008435009e 0x1e3328001919e) (w 0x2005c40314b9 0x9bc000401b8ce2 0xe618b8000806f 0x201ec66f0001)) (q (w 0x4640004041823a 0x12e17d8000808b 0x2027c10f0001 0xc0c00040518602) (w 0x1ce1d3800080bb 0x203ac2730001 0x79c000407d83ba 0x2a60f180008143)))) (q (q (q (w 0x2056c3190001 0x350c00040af94d6 0x30639f8000817b 0x2067c2750001) (w 0x44c00040f18ea6 0x3e6129800081eb 0x2080c3310001 0x36fc000410d994a)) (q (w 0x44e5058000821f 0x2040c0810001 0x1940004119933a 0x46e27a800080cb) (w 0x208ec1490001 0xe0c00040ed81da 0x25604a80008243 0x2095c7970001))) (q (q (w 0x954000412d8f62 0x4fe7ca80008267 0x2053c0a70001 0x66c00040cb8196) (w 0x52e21980008293 0x2001c0030001 0x31c0004035806a 0x2634041884a8003)) (q (w 0x31e440896712b2 0x54617281990231 0x18120aac6890231 0x58671b88cb1e46) (w 0x25220acc1590efd 0x37d20b1c9191c76 0x1e2c2fd417385d6 0x157c2ae869c8317))))))) (q (q (q (q (q (q (w 0x162c38f8c248327 0x251c4a785f50a92 0x25344368941128a 0x78438d88b91232) (w 0x11bc4e5829b0ebe 0x2c3c08a80948333 0x12c0648e90812b 0x45408b80a10896)) (q (w 0x31ca04acb0f012a 0xb8408c40c99b36 0x54403e822f089a 0x1f4001812c822b) (w 0x54627883408007 0xcc01880c10e91 0x2c6408e8d011d22 0x29c00d803d0337))) (q (q (w 0x26141518986833f 0x2acc240850c835b 0x6b41d78483044e 0x179c0cc841f02c2) (w 0x7c00386570a32 0x1e8414d875f0e12 0x29c01e845b0f4e 0x362c20f8322836b)) (q (w 0x255c0dfc91b06de 0x6d445d8955127e 0x67c22d87090f4e 0x29c00d803d003e) (w 0x66e053819a836b 0x5c40a0804f1ec9 0x1c1406687630e72 0x7c02f836d00ae)))) (q (q (q (w 0x70e053803d0336 0x124429a841f0779 0x7c00381c30fb2 0xf40da819b0462) (w 0x24fa0e1c01b014e 0x1e9c0e18955037e 0x17c0cd845b0e12 0x6c01e81b50462)) (q (w 0x6d603980a7003e 0x37fa0dfc4f11cc1 0x3b4351412b8256 0x99c43340ed8336) (w 0x114082810d015e 0x2c6407681448387 0x25601e809481db 0x33406d8e790be5))) (q (q (w 0x24fc4968dff0e92 0x29c5878073012a 0x38404b8146812b 0x20f208bc117038b) (w 0x24d44958917037e 0x24640a8883a837f 0x1140d8815882a3 0x18fc2f84117822e)) (q (w 0x272c20f80d10ad6 0x255c23780730a92 0x24b44aa836f127e 0x257448d803d02b3) (w 0x29c00d8095022e 0x44476a4095836a 0x34040188e908223 0x2c6408e8749007a))))) (q (q (q (q (w 0x124c1934117814e 0x6d60d28728823b 0x33409684d90122 0x61c50f801f0282) (w 0x1cc00d8117014e 0x72608e8048838f 0x1ea40a380cd00e6 0x61c0e38a1f012e)) (q (w 0x6c053801f022e 0xcc58c80c0822f 0x45c022842f1a02 0x2bc7b089d68067) (w 0x306022804f020a 0x71e06680d90391 0x1d5c0608a1f0f86 0x6c08b8033030e))) (q (q (w 0x1fca019c0a7003e 0x45e20288191d4e 0x292019c03300e5 0x34c06a83970832) (w 0x120c39a875701ae 0x255c0c38aa90bfa 0x22ec01e841f01a2 0xdbc49f887112a2)) (q (w 0x67c03989551236 0x25431e801b0066 0x5b2019c0a7003e 0x51a052c06502e2) (w 0x28605081151f8a 0x17418286fd0e95 0x172069c0a102da 0x3c4032823b0fa2)))) (q (q (q (w 0x71406940d582e2 0x25401980a101aa 0x29c587876881a7 0x35e0608a1681ab) (w 0x1d5c11d8235012e 0x11405381870d0a 0x1d2c00180730586 0xcc00d80d3008a)) (q (w 0x16c19440d3812a 0xcc069806b0362 0x2fa402b4033812a 0x256165833880b7) (w 0xa4a069c5430065 0x3a5c43340f19bf6 0x1ce422581158f32 0x333c0b880f1028a))) (q (q (w 0x53413e8cef019a 0x58c20f80d30912 0x116c50f87b71396 0x7c0c3829b08de) (w 0x29c00d803d0336 0x419c39c844681a7 0x8ec12b86010d0a 0x4cc02280510316)) (q (w 0x122463f805680a3 0x66c06980510a86 0x6c01e801f0066 0x3e743a04051814e) (w 0x1ca078c09701a7 0x34c0a1405180a2 0x219a069c7390dca 0x1ce405787991a96)))))) (q (q (q (q (q (w 0x58e02281050066 0x2024739831b0e51 0x58e0ff81628317 0xe920c5c18b10cd) (w 0x1d440bb81750872 0x50c04b80330df6 0x47c039419f8dca 0x61c50f819f0036)) (q (w 0x5040a180cd0896 0x144053801f18ce 0x3b401e8162823f 0x1ba0b1c11f0082) (w 0x13c019837d16d6 0x62c3e18023012e 0x144076804500be 0x7c0b1811f0082))) (q (q (w 0x36440b84023814e 0x25407b4051814e 0x3343a780490476 0x287c00f81470c8e) (w 0x6c0f0871b030e 0xcc02880a718ce 0x34c02880f10093 0x33a028c07318ce)) (q (w 0x256096806f8642 0x8c504804900e5 0x1d4404a40498066 0xcc21a8049012e) (w 0x1c02881330046 0x2a9408488148093 0xf4020819a80a3 0xd0405740958092)))) (q (q (q (w 0x131429f873909d2 0xf0401140d3820a 0xebc17c40ed8066 0x1082078c3411d5e) (w 0x4264a7883f1d2a 0x61c3ab805101e2 0x3b408fc1e10e36 0xcc00f88b701a6)) (q (w 0x61c3ab804f020a 0xf40248041012a 0x12603980a70046 0x29c01982f70335) (w 0x7a04ac03d0046 0x50403980cd00b6 0x6c04a8033014e 0x334213853e80b7))) (q (q (w 0xdf41a0876309d2 0x29c00f80d31112 0x16c039804f020a 0x61c50f80490066) (w 0x5a2011c0230036 0x8ec87840498342 0x4b202dc3050c1e 0x49204ac023038a)) (q (w 0xdf435d834f05b6 0x20402e83050366 0x78438d86fb1bc6 0x34e04a81210046) (w 0x71406986e502d9 0x12c14440d38046 0x352025c0450092 0x285a06ac0450082))))) (q (q (q (q (w 0x6c40228101022a 0xf423789cb01aa 0x2cda040c081014e 0x12404080751e12) (w 0x1d601180d3008a 0x1740d9837d00b5 0x1c01e86fb1bc6 0x8c03a80950efa)) (q (w 0xdc002816c80b7 0x1d401181c500b6 0xde011804b000b 0x12e0578591142d) (w 0x1d5c01b811b1e12 0xf402480d5030e 0x1cc0028105008a 0x16053802300ea))) (q (q (w 0xde00280a50045 0x1d2c17081770641 0x1c01b843500ba 0x1401181c50142) (w 0x363a019c6e50066 0xde06680e1036a 0x5b434280970155 0xdc3b182c106fa)) (q (w 0xb0c1738187143e 0x3543a580030092 0x1cc019804f008a 0x8c002801b007a) (w 0x2b401c84d08007 0x8e0dc8214800b 0xce4af8db90a21 0xc03e818f02ed)))) (q (q (q (w 0x22c07c4039808a 0xa9404881768093 0x29c0a4807d031e 0x1f401c80cf0006) (w 0xc05381490302 0x14247cc403980e6 0x1f43aa803d1632 0xe40d180a70292)) (q (w 0xaa2001c0730006 0x72a01cc265058a 0x294429681bb03aa 0x1d62c0857c80b7) (w 0x1c7c30382690801 0xeb4296805b0c32 0x17a41ca845b0f4e 0x11bc4e5907d0322))) (q (q (w 0x2062f78a5080fb 0x11a034c0690bd1 0x86c5b38685037a 0x1dd483e87a70032) (w 0xe403481d508b6 0x660f0870b0322 0xab4134801d0929 0x34ac02d82cd13f2)) (q (w 0xe400c8225048a 0x75c0f0870b0d8a 0x1dd483e839500d2 0x660c885e908b6) (w 0x764a7818519a9 0x253c4c98f311055 0x295c07f87428073 0x3c8c464801f1176)))))))) (q (q (q (q (q (q (q (w 0x15741688966808f 0x5f43ac405b8ab6 0x1a608c874d0356 0x25544ac80b512b9) (w 0x264a045c29b0f36 0x2464ae894d16a6 0x5940b38daf10d1 0x7b46378e92812b)) (q (w 0xb9c08c409786e2 0x2965f4827c8143 0x50c0a08029013d 0x2d61c482de8157) (w 0x1d9a069c0ab0005 0x356516875d18da 0x3b60f0871b0006 0x345c02882cb1d0d))) (q (q (w 0xb0c32e85810766 0x44c3968773214a 0x1e6c076807f028e 0xc0f0829b0e36) (w 0x14240ce80fd000e 0x6a2028c01f007a 0xc076cde7053a 0x144231803d0a12)) (q (w 0xbc018857e80a3 0xf42848051027a 0x2140a1402f9ac6 0xc45b18fea8063) (w 0x5f4627865a80a3 0xb0c02e80cf0e5e 0x1ae436681d3060a 0x14458e802f0276)))) (q (q (q (w 0x36ec552402f8006 0x13c028c0c71786 0xc0178085820a 0x2ec4fb402f800e) (w 0xa07cc1e10177 0x2d8c6b1405980b2 0x1c6202cc02f00b2 0x4f40a38b1d00e2)) (q (w 0x78402c80ff81c2 0x1de202cc02f0006 0x19408c866702fa 0x1fc3b981470586) (w 0x1c6c7f58d631f36 0x1c017805903c2 0xc0f080ff0006 0x4f46b1402f805e))) (q (q (w 0x1c042802e80b3 0x31b4402402f8006 0x1dcc165882b104a 0x7cc0b6805c810b) (w 0x4fc5b180d481ff 0xc141b180fe81ab 0x1c6c06a86b90227 0xf8c001800703c2)) (q (w 0x2640a140d5805e 0x35601780d50133 0xc9420d8b850949 0x187c122840f0682) (w 0x214c3928f610cbe 0x4146ff863b015e 0x456020804f008a 0x20fa08dc0e30de1))))) (q (q (q (q (w 0xd045e1894f061e 0x7c0038ab3018e 0x13c082802f0236 0x18f406a81150082) (w 0xd044a440c78006 0x285a08ac95913ca 0x3d845fc811b8682 0x114020804f015e)) (q (w 0x31c58780d5020a 0x14e44aa402f805e 0xd40768057018f 0xbc4031824514a2) (w 0xa403880cd00be 0x1ff202bc1410286 0x25643ae815b00fe 0x5040a1802900ae))) (q (q (w 0x15e01780030036 0xd8c06ac08d0995 0x50c014805701db 0x30202bc02f0282) (w 0x3b540c38ea70eae 0xbc4020804f0da2 0x36c03583288183 0xbc060814100ae)) (q (w 0xcf400586c0805f 0x1d745b18afa8017 0xbc001800b12b2 0x674880819480af) (w 0x2bdc19c87fd047a 0x262c462856907fa 0x1edc44089591b06 0x2c19f833d0e36)))) (q (q (q (w 0xc02b81e10536 0x44c18f4057805e 0x15c1f1802f0006 0x1b0400d894880d7) (w 0x7c73b8a190be6 0x29fc10f80cd01b2 0xbc001805700d6 0x279400a85b280af)) (q (w 0x16c4ac875d1292 0xa6c3cd800b067a 0x2e0f086c501de 0x40431d8bbf10a5) (w 0x297475383da80d7 0x44e12286c10c02 0x7c1928e0b1349 0x360c08a89e50d9a))) (q (q (w 0x2c035811312b2 0x4140228041009e 0x2e017800300ae 0x15e0b6816b00b9) (w 0x249c48c806d122d 0x16c15085690806 0x2eaa035c29b0f36 0x101c40d87f501b6)) (q (w 0x1ac48d895d05b6 0x1b045e1830500ae 0x2c017800301f2 0x2dc04b40578036) (w 0x33bc27583e509ba 0x44041f0841f19aa 0x1d5c3b280f9126e 0x25240c3803f143e)))))) (q (q (q (q (q (w 0x259c44089590eba 0xc00d80571246 0x3fa01fc00b005e 0xc5e1830507c6) (w 0x4fc0038df880af 0xfcc0b789f51256 0xc9420982a10ad2 0x33406d8e791de6)) (q (w 0x2ec02b87c90126 0xc0c381e1143e 0x2c01f801b005e 0xa842b4806c80af) (w 0x25644c58949126e 0x78402b80bb12ce 0xc01f83e30036 0x16201fc00b005e))) (q (q (w 0x2c01f80e114fe 0x15e0bd90ce807f 0x1660b980a31cf1 0x16449685ab0115) (w 0x19d4077805b2176 0x1d5c362879b0586 0x78414d868500a2 0xc1228057030e)) (q (w 0x2c0228b37020a 0xbc01f8041009e 0x25244f285b280a3 0x248c4b3888112b2) (w 0x13c020810500a2 0xfc0228b37002a 0x2cdc587802f0016 0xbc005803f008a)))) (q (q (q (w 0xd47cc80c68017 0x91452882250312 0x78422d86c504fa 0x18c17880030036) (w 0x1c40a080cd005e 0x2c060805f0286 0x5488082fc802b 0x2c031802f000e)) (q (w 0xbe6f18110802b 0xa401780ed0029 0x2c06081410286 0x1ca4097835a8017) (w 0xa00ac025031a 0x3e6c814403f8af2 0x3ada028cd8d1c3e 0x1a5409882c30842))) (q (q (w 0x1fc02680b308a6 0x50c5b28bc709ce 0x12d402883250912 0x1460f0871b000e) (w 0x22ec40d8d990271 0x3740f0870b00a2 0x142401f835b019a 0x2c0018015007a)) (q (w 0x1aac7a240158036 0x219c42c8729007a 0x940bc817502ee 0x3bbc2b940258006) (w 0x2acc75b830f07ba 0x3a028c29b0f8a 0xc14056860f1ffa 0x1340288001019e))))) (q (q (q (q (w 0x1c34a814300a6 0x7c08e835916c6 0x2d8c01e85090a42 0x2aa404d895680a3) (w 0x1a54028891b127e 0x2d8c2848521000e 0x5400f8025007a 0x5600580030036)) (q (w 0xc943dc84211c09 0x286436580fd1566 0x78438d81870eca 0x5400d8007141a) (w 0x8742b78146804b 0x3d5c3fa83e900fe 0x21cc4ab8b6715ee 0x246c4ae8a5d1176))) (q (q (w 0xc3968367004a 0x1c2c38d81870e6a 0x142400a801b03c2 0x3f46dc4051807a) (w 0x2bdc2fa80190fea 0x22ec4aa8aa912ae 0x94438895112ba 0x78438d800300a2)) (q (w 0x379a012c03d002a 0x1aac4bf4051835e 0x6b41d78161044e 0x1d940cc8657083e) (w 0x15e22d87a7030e 0x29744398b630f1d 0x1e84003805100ae 0xf42848025003e)))) (q (q (q (w 0xc00d845b0f4e 0x5600a800b0bce 0x960718a7305bd 0x15e00f8e7902ad) (w 0x2402b8ea70155 0x9600d802480b3 0x61c50f81c70281 0x6c284800b007e)) (q (w 0x5401e8025003e 0x1c00d802500b2 0x51a02cc0150006 0x172c6c4805701b2) (w 0x9400f86ab12aa 0x14244ab80070036 0x16448d88bb007a 0x560058003002a))) (q (q (w 0x2572012cde30d95 0x5202bc91b02b2 0x83410a40598f7a 0xdc00780a900ba) (w 0x1ae0c38a1f00ca 0x1d8403b86d50fe1 0x51c131816d00fe 0x1e9c035827105ce)) (q (w 0xb8417281e108b6 0xc2e580690586 0xf400d80070a12 0x1ae02c800b002a) (w 0x2cdc7798b630d95 0x287c06680db1cf2 0x1ac0a081870eca 0x5400d800700b2))))))) (q (q (q (q (q (q (w 0x1fbc06287f080b3 0x28416186850486 0x1ae28485cb0232 0x15c0c387650049) (w 0xac16f806b1b12 0x38409e8147005a 0x142400d800700b2 0x2c0018015007a)) (q (w 0x27414a8336802b 0x400c0e68061001e 0xeec28f817f0e06 0x11ec23e80b10506) (w 0x31ac0a3836706f6 0x1ccc09f808d1c16 0x172007c0030a12 0xc1432d872f133e))) (q (q (w 0x90c36a860f0586 0xd9c23d80b1041e 0x9600185090e66 0x28e451f8449036d) (w 0xefc24483f313f6 0x6c1f1802508fe 0xf40058007001e 0x9aa012c015004e)) (q (w 0x20043fa87df204e 0x3740128a190daa 0xc003800f0036 0x3e00a803d0016) (w 0x1f24058836705bd 0xc399801b001e 0x3e01e8509002a 0x1ca2012cd9b18b9)))) (q (q (q (w 0x24c42c8013040e 0xfc012c02500e2 0x1c62a85090006 0x5401e800b001e) (w 0x3fc4e48476804f 0x1cc43ec8305083e 0x179c001804704fa 0x78438d876507c6)) (q (w 0x2c62a829b0f6e 0x287c013801d08b6 0x1c00a801b030e 0x7600780cd003e) (w 0xc00e85690049 0x2c007800718aa 0x1f42007c015007a 0xc00980ff0486))) (q (q (w 0x2640078140803b 0x124c104400f802a 0x2d1c003887310de 0x4d43ac40259b1e) (w 0x36746558595056a 0x183c36f893c804f 0x1044121868702de 0x2d8c1928095204e)) (q (w 0x1e9c779809108ce 0x287c3b2871b0f6e 0x61c0f0829b08b6 0x9c064402d9cf2) (w 0x940498007005a 0xc06680e501b6 0xf400d85090016 0x3bd40a0800f002a))))) (q (q (q (q (w 0x1e62007c015001e 0x28b43ab86611cc2 0x1c940af8083030e 0x4346ff88671ec2) (w 0x13c0228105015e 0x10405a40158082 0x9e041883e804b 0xd0449f886d129e)) (q (w 0x38c012402d9566 0xcc7538526804b 0x7c45b8007023e 0x61c3ab8765004a) (w 0x1040278105007e 0x1424005800f002a 0x152400c4025807a 0x296432f80268033))) (q (q (w 0xce0c9845b0f4e 0x122401984151781 0x2acc29485a3064a 0x61c3ab8015000e) (w 0x560828041009e 0x2acc29480f1004d 0x176c0a880c3000e 0x1e9c00a801f0f42)) (q (w 0x61c22d87570eea 0x13c082803d004a 0x51200ac00f0082 0x1140c680410dc6) (w 0x5400780e5053e 0x10402280d6802b 0x5442498116804b 0x168c29d81bf0682)))) (q (q (q (w 0x9e0c387650eae 0xce4ab85ab1259 0x9c01980071c3d 0x540c38757004a) (w 0x1040278105007a 0xf43cc4015801e 0x12ac7b780830032 0x5d40bc817702be)) (q (w 0x18ec0868dff0e4a 0x3c02281050006 0x6600a8ae9002a 0x11400c80e717f1) (w 0x6600a800f0082 0x1e9c3d080070059 0x13c082801f08b6 0x9600c800f0082))) (q (q (w 0x2c3c0578f610235 0x13c00a8019004a 0x3c08280450082 0x2cdc03f8328801f) (w 0xa4028800a802b 0x50c01e85090282 0x66001800f00c6 0x1c6f185cb0029)) (q (w 0xa4031800b0032 0x142400781410286 0x16bc177400b807a 0x6d200ac2f10eb6) (w 0xbc402f801516c6 0x50c0148071019a 0x6c005802f0282 0xf41188187143e)))))) (q (q (q (q (q (w 0x3c060800f0006 0x50c01480d48017 0x4aa00ac3630282 0x13c3688ed51d4e) (w 0x2e007800b002a 0x5e4037400f8c36 0x565b1817702d6 0x78407b871b0109)) (q (w 0x200a00cc00b0006 0x2e2012c6bb0382 0x12c400c81af1b3a 0xc01e85090016) (w 0x1b540124019801e 0x64013ca19004b 0x3a40078003002a 0x1ed2007ce410016))) (q (q (w 0x660728b930036 0x9438c82db073d 0x1c00c802d83c2 0x27dc08780711be6) (w 0x17200cc10b01ca 0x5ac0b483c50df2 0x205a017c00f02da 0xce49d87f109fe)) (q (w 0x74c0a3806500b9 0x624112861500e2 0x1b1418282c30232 0x2c740f086b90d0a) (w 0x11e1618024807f 0xfc21a85cb00d2 0xfe00185090016 0x65c01d81d301e9)))) (q (q (q (w 0xa7c1ee830d0952 0x54a01dc281060a 0x12a42b4810f019a 0x6c84383dd0076) (w 0x1ae4342803300b6 0x287c5b18b1d01de 0x1e6c0f086c5030e 0x200201dc0190536)) (q (w 0xf7412187df05b6 0xa6c3db85cf004a 0x14029805c80a3 0xadc01c8051017a) (w 0x61c50f8b63019a 0x144016882a8073 0xe40a3810f00e2 0xcc5d8801b1bce))) (q (q (w 0x14437f402d96c6 0x33408780250073 0xcc016801b02a6 0xfc0c38a1f0076) (w 0x14240178b63000e 0x2c01e800f0032 0xd8c00e400f8006 0x3c62a801987c6)) (q (w 0xc400480d2801f 0x260078099001e 0x36400384390029 0x3e0058de30282) (w 0x560048a090015 0xd9409184071b05 0x97c0128aa51bce 0x478381a90a86))))) (q (q (q (q (w 0x33c131817d0302 0x1e9c398830500ba 0x1340f0845b0e36 0x37400f809f00a6) (w 0xf400d80070a12 0x378c0a1814101b2 0x2400780030016 0x3640078019002a)) (q (w 0x2532000c0090282 0x2645c88190452 0x3e00786330001 0x287c00790e3006d) (w 0xf4284801b026e 0x18c0018b63011a 0x40a081430052 0x3c044800a801f))) (q (q (w 0x1d42bd40158002 0x21c84381890b86 0x1dc458e82ff002e 0x1422c401780e2) (w 0x2dac6f3817f06fa 0x5c0038bb1197a 0x540a9838506ce 0x1424066800b1b22)) (q (w 0x27c02680630036 0x50c00781410052 0x7843628137143e 0xf4001829b0f36) (w 0x2824002c00105e2 0x378c02f80a50016 0x2c00d845b000a 0x40a080cd05e2)))) (q (q (q (w 0xdf421a8d06800b 0x6c00780630016 0x601e8001000a 0x5dc0bc832101fd) (w 0xd8c00380010872 0x50c014800507c6 0x2a000c00b0282 0x55415e40058782)) (q (w 0x20ec27c8928801f 0xbc444480f113ae 0x7c08f814c802b 0x1d5c00a8b570a86) (w 0x13c0208105026e 0x1e640e18a2c802f 0xf0400b90bd0033 0x4022800b0006))) (q (q (w 0x42c00f4017807a 0x403c07b811f05ae 0x78438d8007004a 0xf402081050016) (w 0x13c00b837d0006 0xf14328401d8002 0xa60b488090026 0x219c009840710a5)) (q (w 0x42ec007402d808a 0x3840238001008a 0xc000804f005a 0x660228018801f) (w 0xb601e8001000e 0x24ca017c1a71b39 0x2512018c9350dea 0xc407889470dea))))))))) (q (q (q (q (q (q (w 0x62413185810ec2 0x46486782bd0eb2 0x943ab87a70586 0x52c070813708b6) (w 0xbc0278041020a 0x74003800f005a 0x4027801706fa 0x3e001803d0a12)) (q (w 0x7c0048beb0681 0x2485e804a8013 0x41430d81370eae 0xf40008041008a) (w 0x5e005800f0006 0x43642948b3d0385 0x150454e8e4d09d2 0x4dc3ab80150d76))) (q (q (w 0x10402781051432 0x2c001801700ce 0x3c01e8001008a 0x4c1e286d4802b) (w 0x114001816d02d2 0x5e000804f06fa 0xca00ec37d004d 0x9416190cf0072)) (q (w 0x1c027801d06fa 0x4001800f002a 0x560058a09001f 0xcac1878da501ed) (w 0x1c6c01287311fde 0x12f4555401d83c2 0x9e08180fb0572 0xb600781830015)))) (q (q (q (w 0x7c404780f11075 0xbe178850701e6 0x1f1400c8ea7003a 0x41409b829b0eae) (w 0x6200ec041009e 0x1f1401740319d4e 0x4dc14d80250eae 0x8401580270586)) (q (w 0x36c6858031013e 0xf40168015003a 0x4140058003001e 0x4020804f008a) (w 0x21642828012801f 0x22009c0451012 0x402081050c36 0x2ea2002c0050016))) (q (q (w 0x262a185410bc6 0x140048b0f002d 0x16005800f0002 0x1c6c07b8eaf0211) (w 0x7c09b81e10eae 0x4c5778ae90752 0x10a41be81050006 0x40278041000a)) (q (w 0xa2004c00f0016 0xc0048b0f02da 0x3c0028429008a 0x2c0008041009e) (w 0x13e4187860c8007 0x2c5048002800b 0x60c0028a2c8013 0x404057810d008a))))) (q (q (q (q (w 0x2c00189ed0012 0x60398001001e 0xd4c0004003801a 0x261a58000800b) (w 0x2005c3470001 0x44000400d86ae 0x461a48000801f 0x2009c8610001)) (q (w 0xc02a401591f6 0x3c7f54017801e 0x2efc1aa401d8006 0x43ae82f111de) (w 0x204a00fc003001e 0x150c6048043098a 0xc00780010eba 0x1532010c1e10e36))) (q (q (w 0x128c3b6815d020e 0x129c07581d70db2 0x49c31986a50d36 0x245400c89af0b86) (w 0xfe41b88021000e 0x1e1c1f4840707fe 0x61c0fe87350eae 0xa7c20188f7003e)) (q (w 0x24141d785690eba 0x6c47988eb007a 0x400180150026 0x100c38a4021801e) (w 0x1cc20f848309d2 0x1d74010818d11de 0x23cc475803d120a 0x3c00180010036)))) (q (q (q (w 0x136c27b8c2e8043 0x61c082875709ba 0x7c05e88390286 0x24141d7875d003a) (w 0x1c400d88f3007a 0x23ac010807b00f2 0x40018013002a 0x306c757401f801e)) (q (w 0x23bc03981870eae 0x84038801f031a 0x23ac01e8905075e 0xc000801b11e6) (w 0x5241e6401f801e 0xf437d80490032 0x7c13b8003014e 0xc000875d11d6))) (q (q (w 0x10740214019801e 0x6400e82f111de 0x694039401f8002 0x2040388145019a) (w 0x1d74475801f20b6 0x1dd40c38a1f0036 0x3c00c890108b6 0x34200fc0010006)) (q (w 0x634477807317d2 0x2404475801d003e 0x3c00d88f30032 0x1a4a00ec0010006) (w 0x1bec06681050252 0x101c47b87470ec6 0x23bc0c387570806 0x7401e80a7120a)))))) (q (q (q (q (w 0x64480801b11e6 0x400188eb0eba 0x2fc410b4019801e 0x140058001146a) (w 0xc92002c009001a 0x1b4c24184db017e 0x1407e89011ec2 0xff43ab82f111de)) (q (w 0x61c202874707ee 0x241400d88f3075e 0x23dc4758019007a 0xc0078013002a) (w 0x1c48a40058002 0x6c4798449000f 0x2600088f70922 0x14dc241841f00e5))) (q (q (w 0x240451a89110012 0x23cc1d7800503d2 0xf448288eb0036 0x1600088f70032) (w 0x4140278f611cc1 0x23cc00280710286 0x24140c387570036 0xc00788eb007a)) (q (w 0xc39640058002 0x16c2004c00b006a 0xe1c2c4807d0402 0x1c2c2f38eb10a92) (w 0x1e1c22d877503c2 0xdcc002835503fa 0x6c47983af07d2 0x64447581870e6a)))) (q (q (q (w 0x24480852d03aa 0xf4482818d17f2 0x400a80130032 0x141fa8003001e) (w 0x2fac24140098036 0x244778073083e 0xf4482801b11e6 0x26000800511d6)) (q (w 0x15040a184e90509 0x1d5c002800900e2 0x6c47983af030e 0x401e890511d6) (w 0x8c08280ce800b 0x1cc0658eaf0302 0x7a44808a350a2a 0x1d5c00d88f3075e))) (q (q (w 0x1405388ef030e 0x64475803d120a 0x401a800b002e 0x183c18780068013) (w 0x2f411d8839029e 0x1d1c00480710cd2 0x23ac00c800501be 0xfb40018001002e)) (w 0xb0022 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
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
  intro h29 h32 h40 h55 h59 h61 h73 h79 h80 h95 h96 h111 h119 h123 h128
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577496 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3916,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u18 Z1094 18),(R u40 Z2018 40),Z2920⟩,⟨⟨Z329,Z4009,Z329,Z329⟩,(R u18 Z1299 18),(R Z2218 u111 111),(R Z3199 u61 61)⟩,⟨⟨Z615,Z4092,Z615,Z615⟩,(R u125 Z1493 125),Z2344,Z3560⟩,⟨⟨(R u82 Z910 82),Z4158,(R u82 Z910 82),(R u82 Z910 82)⟩,Z1781,Z2647,Z3799⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3934,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1151 u55 55),Z2077,Z2972⟩,⟨⟨Z353,Z4027,Z353,Z353⟩,Z1342,Z2241,(R u63 Z3269 63)⟩,⟨⟨Z671,Z4109,Z671,Z671⟩,(R Z1552 u96 96),Z2379,Z3633⟩,⟨Z960,(R u98 Z1829 98),Z2691,Z3830⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3952,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1189,(R u34 Z2125 34),Z3086⟩,⟨⟨(R u1 Z426 1),Z4044,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1393 u95 95) u123 123),Z2266,Z3335⟩,⟨⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z4125,(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,(R u34 (R u1 Z1666 1) 34),(R (R (R (R Z2485 u80 80) u104 104) u111 111) u128 128),Z3718⟩,⟨(R u82 Z998 82),Z1893,Z2753,Z3866⟩⟩,⟨⟨⟨Z276,Z3990,Z276,Z276⟩,(R Z1234 u96 96),Z2166,(R u127 (R u125 Z3152 125) 127)⟩,⟨⟨(R u79 Z555 79),(R Z4061 u29 29),(R u79 Z555 79),(R u79 Z555 79)⟩,Z1424,(R u125 Z2310 125),Z3493⟩,⟨⟨(R u18 (R u1 Z833 1) 18),Z4141,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,(R u98 Z1740 98),(R u98 (R u82 Z2577 82) 98),Z3759⟩,⟨Z1053,(R u98 Z1950 98),Z2795,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3921,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1108 82),(R u40 Z2025 40),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z333,Z4014,Z333,Z333⟩,(R u18 Z1308 18),Z2223,(R u125 Z3209 125)⟩,⟨⟨Z627,Z4096,Z627,Z627⟩,(R u32 Z1513 32),Z2357,Z3578⟩,⟨⟨Z917,Z4162,Z917,Z917⟩,Z1792,Z2656,Z3805⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3938,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1156,Z2088,Z2990⟩,⟨⟨(R Z400 u80 80),Z4031,(R Z400 u80 80),(R Z400 u80 80)⟩,(R Z1363 u59 59),Z2250,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨Z695,Z4113,Z695,Z695⟩,(R u32 Z1607 32),(R u63 Z2390 63),Z3642⟩,⟨Z964,Z1852,Z2700,Z3839⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3956,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u32 Z1196 32),(R u34 Z2134 34),(R Z3093 u59 59)⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4048,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,(R u32 Z1399 32),Z2270,Z3384⟩,⟨⟨Z788,Z4129,Z788,Z788⟩,(R u98 (R u65 Z1692 65) 98),Z2499,Z3724⟩,⟨(R u82 Z1008 82),Z1905,Z2761,Z3875⟩⟩,⟨⟨⟨Z287,Z3995,Z287,Z287⟩,Z1251,Z2175,(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨(R Z562 u73 73),Z4079,(R Z562 u73 73),(R Z562 u73 73)⟩,Z1436,Z2329,Z3500⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4146,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,Z1751,Z2594,Z3764⟩,⟨Z1064,(R Z1984 u55 55),(R u40 Z2871 40),(R Z3902 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3926,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z1115 82),(R u40 Z2029 40),(R u125 Z2956 125)⟩,⟨⟨(R u79 Z340 79),(R Z4018 u29 29),(R u79 Z340 79),(R u79 Z340 79)⟩,(R u82 Z1323 82),Z2229,(R u63 Z3235 63)⟩,⟨⟨(R u79 Z648 79),Z4100,(R u79 Z648 79),(R u79 Z648 79)⟩,Z1519,Z2368,Z3613⟩,⟨⟨Z935,Z4166,Z935,Z935⟩,Z1799,Z2671,Z3810⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3943,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1176 u95 95),Z2102,Z2995⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4036,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,Z1369,Z2255,Z3319⟩,⟨⟨(R Z719 u80 80),Z4117,(R Z719 u80 80),(R Z719 u80 80)⟩,(R u32 Z1623 32),Z2435,Z3683⟩,⟨Z970,Z1867,(R (R Z2721 u55 55) u61 61),Z3848⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3960,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u32 Z1202 32),(R u98 Z2151 98),Z3112⟩,⟨⟨Z521,(R Z4053 u29 29),Z521,Z521⟩,Z1404,Z2274,Z3445⟩,⟨⟨Z792,Z4133,Z792,Z792⟩,(R u34 (R Z1729 u2 2) 34),Z2525,Z3735⟩,⟨(R u82 Z1012 82),(R u40 (R u34 Z1917 34) 40),Z2776,Z3880⟩⟩,⟨⟨⟨Z300,Z3999,Z300,Z300⟩,Z1265,Z2192,(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨Z575,Z4083,Z575,Z575⟩,(R Z1443 u96 96),Z2333,Z3521⟩,⟨⟨(R u18 Z890 18),Z4150,(R u18 Z890 18),(R u18 Z890 18)⟩,Z1764,(R (R Z2620 u55 55) u59 59),Z3784⟩,⟨Z1074,(R (R (R Z2008 u104 104) u111 111) u119 119),(R Z2881 u55 55),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3930,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1130,Z2067,Z2966⟩,⟨⟨(R u79 Z344 79),Z4023,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u82 Z1331 82),Z2233,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z658 79),Z4104,(R u79 Z658 79),(R u79 Z658 79)⟩,Z1534,Z2374,Z3617⟩,⟨Z948,(R u40 (R u34 Z1811 34) 40),Z2680,Z3823⟩⟩,⟨⟨⟨Z184,Z3948,Z184,Z184⟩,(R (R Z1181 u95 95) u119 119),(R Z2116 u73 73),Z3015⟩,⟨⟨(R u1 Z420 1),Z4040,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1388 u95 95),Z2259,Z3325⟩,⟨⟨(R Z723 u80 80),Z4121,(R Z723 u80 80),(R Z723 u80 80)⟩,(R u32 Z1631 32),(R u40 Z2453 40),Z3697⟩,⟨(R u18 Z981 18),Z1881,(R u125 Z2731 125),Z3859⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3984,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1218,(R u98 Z2158 98),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u79 Z543 79),(R Z4057 u29 29),(R u79 Z543 79),(R u79 Z543 79)⟩,(R u32 Z1412 32),(R Z2299 u61 61),Z3475⟩,⟨⟨(R u32 Z796 32),Z4137,(R u32 Z796 32),(R u32 Z796 32)⟩,(R u98 Z1735 98),(R u34 (R u18 Z2551 18) 34),Z3741⟩,⟨(R Z1044 u29 29),(R u98 Z1937 98),Z2782,Z3884⟩⟩,⟨⟨⟨Z316,Z4005,Z316,Z316⟩,Z1288,Z2200,Z3195⟩,⟨⟨Z601,Z4087,Z601,Z601⟩,(R u125 Z1483 125),Z2339,Z3543⟩,⟨⟨(R u82 Z903 82),Z4154,(R u82 Z903 82),(R u82 Z903 82)⟩,Z1769,(R Z2643 u119 119),Z3791⟩,⟨(R u18 Z1083 18),(R u40 Z2014 40),(R (R (R Z2909 u104 104) u119 119) u128 128),Z3912⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3917,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u18 Z1095 18),(R u40 Z2019 40),Z2922⟩,⟨⟨Z330,Z4010,Z330,Z330⟩,(R u18 Z1302 18),(R (R Z2219 u111 111) u123 123),(R Z3200 u61 61)⟩,⟨⟨(R Z616 u80 80),Z4093,(R Z616 u80 80),(R Z616 u80 80)⟩,(R Z1494 u95 95),Z2345,Z3561⟩,⟨⟨(R u82 Z912 82),Z4159,(R u82 Z912 82),(R u82 Z912 82)⟩,Z1789,Z2652,Z3800⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3935,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1153 u55 55),Z2080,Z2977⟩,⟨⟨(R u40 Z362 40),Z4028,(R u40 Z362 40),(R u40 Z362 40)⟩,Z1343,Z2242,(R u63 Z3270 63)⟩,⟨⟨Z674,Z4110,Z674,Z674⟩,(R u63 (R u32 Z1560 32) 63),Z2380,Z3635⟩,⟨Z961,(R u98 Z1839 98),Z2696,Z3833⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3953,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u32 Z1190 32),(R u34 Z2128 34),Z3087⟩,⟨⟨Z460,Z4045,Z460,Z460⟩,Z1394,Z2267,Z3337⟩,⟨⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z4126,(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,(R u34 (R u1 Z1668 1) 34),(R (R (R (R Z2486 u80 80) u104 104) u111 111) u128 128),Z3719⟩,⟨(R u82 Z999 82),Z1894,Z2755,Z3868⟩⟩,⟨⟨⟨Z277,Z3991,Z277,Z277⟩,Z1235,Z2170,(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨(R u79 Z556 79),(R Z4062 u29 29),(R u79 Z556 79),(R u79 Z556 79)⟩,Z1428,(R u125 Z2312 125),Z3495⟩,⟨⟨(R u18 (R u1 Z836 1) 18),Z4142,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,(R u98 Z1742 98),(R u98 (R u82 Z2583 82) 98),Z3760⟩,⟨Z1057,Z1958,Z2801,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3922,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1109 82),(R u40 Z2026 40),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u79 Z334 79),Z4015,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u82 Z1316 82),Z2224,(R u125 Z3211 125)⟩,⟨⟨(R (R Z639 u15 15) u29 29),Z4097,(R (R Z639 u15 15) u29 29),(R (R Z639 u15 15) u29 29)⟩,(R u32 Z1514 32),Z2358,Z3579⟩,⟨⟨Z922,Z4163,Z922,Z922⟩,Z1794,Z2664,Z3806⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3939,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1158,Z2089,Z2991⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4032,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,(R Z1364 u59 59),Z2252,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨Z702,Z4114,Z702,Z702⟩,(R u32 Z1617 32),(R u63 Z2394 63),Z3644⟩,⟨Z966,Z1854,Z2706,Z3840⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3957,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u32 Z1197 32),(R u34 Z2137 34),(R Z3094 u59 59)⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4049,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,(R u32 Z1400 32),Z2271,Z3417⟩,⟨⟨(R u32 Z789 32),Z4130,(R u32 Z789 32),(R u32 Z789 32)⟩,(R u98 (R u65 Z1694 65) 98),Z2511,Z3725⟩,⟨(R u82 Z1009 82),(R u40 (R u34 Z1906 34) 40),Z2762,Z3876⟩⟩,⟨⟨⟨Z288,Z3996,Z288,Z288⟩,(R Z1256 u29 29),Z2179,(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨Z565,Z4080,Z565,Z565⟩,Z1440,Z2330,Z3503⟩,⟨⟨(R u82 (R u65 Z862 65) 82),Z4147,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,Z1752,(R (R Z2615 u55 55) u59 59),Z3765⟩,⟨Z1065,Z1997,Z2872,Z3904⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z3927,(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,(R u82 Z1119 82),(R u40 Z2031 40),(R u125 Z2957 125)⟩,⟨⟨(R u79 Z341 79),Z4020,(R u79 Z341 79),(R u79 Z341 79)⟩,(R u82 Z1325 82),Z2230,(R u63 Z3236 63)⟩,⟨⟨Z652,Z4101,Z652,Z652⟩,Z1520,Z2369,Z3614⟩,⟨⟨Z937,Z4167,Z937,Z937⟩,(R u40 (R u34 Z1800 34) 40),Z2673,Z3813⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3944,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1177 u95 95) u119 119),(R Z2112 u73 73),Z3003⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4037,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,Z1370,Z2256,Z3321⟩,⟨⟨(R Z720 u80 80),Z4118,(R Z720 u80 80),(R Z720 u80 80)⟩,(R u32 Z1628 32),(R u40 Z2446 40),Z3684⟩,⟨(R u18 Z971 18),Z1868,(R (R Z2722 u55 55) u61 61),Z3849⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3981,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1211,(R u98 Z2152 98),Z3113⟩,⟨⟨Z522,(R Z4054 u29 29),Z522,Z522⟩,(R u32 Z1406 32),Z2275,Z3449⟩,⟨⟨(R u32 Z793 32),Z4134,(R u32 Z793 32),(R u32 Z793 32)⟩,(R u98 Z1730 98),Z2537,Z3737⟩,⟨Z1023,(R u40 (R u34 Z1918 34) 40),Z2778,Z3881⟩⟩,⟨⟨⟨Z304,Z4000,Z304,Z304⟩,Z1274,(R Z2193 u59 59),(R u125 Z3175 125)⟩,⟨⟨Z590,Z4084,Z590,Z590⟩,(R Z1445 u96 96),Z2335,Z3524⟩,⟨⟨(R u18 (R Z900 u2 2) 18),Z4151,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,Z1765,Z2630,Z3786⟩,⟨Z1075,(R (R (R Z2009 u104 104) u111 111) u119 119),Z2898,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3931,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1132,Z2070,Z2968⟩,⟨⟨Z345,Z4024,Z345,Z345⟩,(R u82 Z1332 82),Z2235,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z659 79),Z4105,(R u79 Z659 79),(R u79 Z659 79)⟩,Z1545,Z2375,Z3619⟩,⟨Z950,(R u34 Z1815 34),Z2681,Z3826⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3949,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1182,Z2117,Z3016⟩,⟨⟨(R u1 Z421 1),Z4041,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1389 u95 95) u123 123),Z2261,Z3327⟩,⟨⟨(R u79 Z761 79),Z4122,(R u79 Z761 79),(R u79 Z761 79)⟩,(R u32 Z1632 32),Z2458,Z3704⟩,⟨(R u18 Z983 18),Z1882,(R u125 Z2735 125),Z3860⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z3985 u29 29),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1224,(R u98 Z2160 98),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u79 Z544 79),(R Z4058 u29 29),(R u79 Z544 79),(R u79 Z544 79)⟩,(R u32 Z1413 32),(R Z2300 u61 61),Z3488⟩,⟨⟨(R u32 Z797 32),Z4138,(R u32 Z797 32),(R u32 Z797 32)⟩,(R u98 Z1736 98),(R u34 (R u18 Z2557 18) 34),Z3745⟩,⟨(R Z1048 u29 29),(R u98 Z1938 98),Z2783,Z3885⟩⟩,⟨⟨⟨Z319,Z4006,Z319,Z319⟩,(R u18 Z1290 18),Z2205,Z3196⟩,⟨⟨(R Z612 u80 80),Z4089,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1490,Z2341,Z3553⟩,⟨⟨(R u82 Z906 82),Z4155,(R u82 Z906 82),(R u82 Z906 82)⟩,Z1777,(R Z2644 u123 123),Z3793⟩,⟨(R u18 Z1087 18),(R u40 Z2015 40),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3918,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u82 Z1103 82),(R u40 Z2020 40),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u79 Z331 79),Z4011,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u18 Z1303 18),(R (R Z2221 u111 111) u123 123),(R Z3201 u61 61)⟩,⟨⟨Z618,Z4094,Z618,Z618⟩,Z1500,Z2354,Z3572⟩,⟨⟨(R u82 Z914 82),Z4160,(R u82 Z914 82),(R u82 Z914 82)⟩,Z1790,Z2654,Z3801⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3936,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1154 u55 55),Z2083,Z2978⟩,⟨⟨(R u40 Z363 40),Z4029,(R u40 Z363 40),(R u40 Z363 40)⟩,Z1344,Z2247,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨Z675,Z4111,Z675,Z675⟩,(R u63 (R u32 Z1562 32) 63),(R u63 Z2385 63),Z3639⟩,⟨Z962,(R u98 Z1840 98),Z2697,Z3835⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3954,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u32 Z1191 32),(R u34 Z2131 34),Z3091⟩,⟨⟨(R Z484 u2 2),Z4046,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u32 Z1395 32),Z2268,Z3339⟩,⟨⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z4127,(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,(R u34 (R u1 Z1669 1) 34),(R (R (R Z2487 u80 80) u104 104) u128 128),Z3721⟩,⟨(R u82 Z1000 82),Z1901,Z2756,Z3873⟩⟩,⟨⟨⟨Z281,Z3992,Z281,Z281⟩,Z1239,Z2171,(R u127 (R u125 Z3154 125) 127)⟩,⟨⟨(R u79 Z557 79),(R Z4063 u29 29),(R u79 Z557 79),(R u79 Z557 79)⟩,Z1429,(R u125 Z2321 125),Z3496⟩,⟨⟨(R u18 (R u1 Z838 1) 18),Z4144,(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,(R u98 (R Z1745 u66 66) 98),(R u98 (R u82 Z2586 82) 98),Z3762⟩,⟨Z1058,(R u40 Z1959 40),Z2804,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3923,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1113 82),(R u40 Z2027 40),(R u125 Z2943 125)⟩,⟨⟨(R u79 Z335 79),Z4016,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u82 Z1319 82),Z2226,Z3220⟩,⟨⟨(R u79 Z646 79),Z4098,(R u79 Z646 79),(R u79 Z646 79)⟩,(R u32 Z1515 32),Z2359,Z3587⟩,⟨⟨Z925,Z4164,Z925,Z925⟩,Z1795,Z2665,Z3808⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3941,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1161,Z2091,Z2992⟩,⟨⟨(R Z402 u104 104),Z4033,(R Z402 u104 104),(R Z402 u104 104)⟩,(R Z1366 u59 59),Z2253,Z3317⟩,⟨⟨Z704,Z4115,Z704,Z704⟩,(R u32 Z1618 32),(R u63 Z2396 63),Z3661⟩,⟨Z967,Z1860,Z2707,Z3841⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3958,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u32 Z1199 32),(R u98 Z2145 98),(R Z3096 u59 59)⟩,⟨⟨Z512,(R Z4051 u29 29),Z512,Z512⟩,(R u32 Z1401 32),Z2272,Z3432⟩,⟨⟨Z790,Z4131,Z790,Z790⟩,(R u98 (R u65 Z1695 65) 98),Z2512,Z3726⟩,⟨(R u82 Z1010 82),(R u34 Z1911 34),Z2767,Z3877⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3997,(R Z296 u66 66),(R Z296 u66 66)⟩,(R Z1260 u29 29),Z2185,(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨Z569,Z4081,Z569,Z569⟩,(R Z1441 u96 96),Z2331,Z3506⟩,⟨⟨(R u82 (R u65 Z864 65) 82),Z4148,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,Z1754,(R (R Z2616 u55 55) u59 59),Z3773⟩,⟨Z1071,(R (R (R Z2005 u104 104) u111 111) u119 119),(R u40 Z2875 40),Z3905⟩⟩⟩,⟨⟨⟨⟨Z88,Z3928,Z88,Z88⟩,(R u82 Z1120 82),Z2064,(R Z2962 u123 123)⟩,⟨⟨Z342,Z4021,Z342,Z342⟩,(R u82 Z1328 82),Z2231,(R u63 Z3246 63)⟩,⟨⟨Z653,Z4102,Z653,Z653⟩,(R Z1525 u29 29),Z2370,Z3615⟩,⟨Z938,(R u34 Z1802 34),Z2678,Z3816⟩⟩,⟨⟨⟨Z139,(R Z3945 u29 29),Z139,Z139⟩,(R (R Z1179 u95 95) u119 119),(R Z2114 u73 73),Z3004⟩,⟨⟨(R u1 Z408 1),Z4038,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1375,Z2257,Z3323⟩,⟨⟨(R Z721 u80 80),Z4119,(R Z721 u80 80),(R Z721 u80 80)⟩,(R u32 Z1629 32),Z2448,Z3686⟩,⟨(R u18 Z972 18),Z1875,(R (R Z2724 u55 55) u61 61),Z3854⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3982,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1212,(R u98 Z2154 98),Z3117⟩,⟨⟨Z528,(R Z4055 u29 29),Z528,Z528⟩,(R u32 Z1407 32),Z2276,Z3456⟩,⟨⟨(R u32 Z794 32),Z4135,(R u32 Z794 32),(R u32 Z794 32)⟩,(R u98 Z1731 98),Z2538,Z3738⟩,⟨Z1027,(R u34 Z1924 34),Z2779,Z3882⟩⟩,⟨⟨⟨Z307,Z4003,Z307,Z307⟩,(R Z1285 u73 73),(R Z2195 u59 59),Z3177⟩,⟨⟨Z591,Z4085,Z591,Z591⟩,(R Z1446 u96 96),Z2337,Z3536⟩,⟨⟨(R u82 Z901 82),Z4152,(R u82 Z901 82),(R u82 Z901 82)⟩,Z1766,(R (R Z2641 u119 119) u123 123),Z3787⟩,⟨Z1076,(R (R Z2010 u111 111) u119 119),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3932,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1135,Z2074,Z2969⟩,⟨⟨(R u79 Z346 79),Z4025,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u82 Z1334 82),Z2236,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z660 79),Z4107,(R u79 Z660 79),(R u79 Z660 79)⟩,Z1546,Z2376,Z3620⟩,⟨Z951,(R u98 Z1827 98),Z2682,Z3828⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3950,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u32 Z1184 32),(R u34 Z2119 34),Z3071⟩,⟨⟨(R u1 Z423 1),Z4042,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1390 u95 95) u123 123),Z2262,Z3328⟩,⟨⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z4123,(R (R (R u79 Z771 79) u80 80) u95 95),(R (R (R u79 Z771 79) u80 80) u95 95)⟩,Z1659,(R (R (R Z2482 u104 104) u111 111) u128 128),Z3706⟩,⟨(R u18 Z985 18),Z1887,Z2736,Z3861⟩⟩,⟨⟨⟨Z244,(R Z3986 u29 29),Z244,Z244⟩,Z1227,(R u98 Z2161 98),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u79 Z545 79),(R Z4059 u29 29),(R u79 Z545 79),(R u79 Z545 79)⟩,Z1418,(R Z2302 u61 61),Z3489⟩,⟨⟨(R Z799 u15 15),Z4139,(R Z799 u15 15),(R Z799 u15 15)⟩,(R u98 Z1737 98),(R u34 (R u18 Z2560 18) 34),Z3756⟩,⟨Z1051,(R u98 Z1948 98),Z2793,Z3886⟩⟩,⟨⟨⟨(R Z322 u15 15),Z4007,(R Z322 u15 15),(R Z322 u15 15)⟩,(R u18 Z1293 18),Z2211,Z3197⟩,⟨⟨(R Z613 u80 80),Z4090,(R Z613 u80 80),(R Z613 u80 80)⟩,(R u125 Z1491 125),Z2342,Z3555⟩,⟨⟨(R u82 Z907 82),Z4156,(R u82 Z907 82),(R u82 Z907 82)⟩,Z1778,(R (R Z2645 u119 119) u123 123),Z3794⟩,⟨(R u18 Z1088 18),(R u40 Z2016 40),(R (R Z2911 u104 104) u128 128),Z3914⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3920,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1107 82),(R u40 Z2021 40),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z332,Z4012,Z332,Z332⟩,(R u18 Z1306 18),(R (R Z2222 u111 111) u123 123),(R u125 Z3208 125)⟩,⟨⟨Z625,Z4095,Z625,Z625⟩,(R u32 Z1512 32),Z2356,Z3575⟩,⟨⟨(R u82 (R Z916 u66 66) 82),Z4161,(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,Z1791,Z2655,Z3803⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3937,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1155 u55 55),Z2086,Z2989⟩,⟨⟨(R u40 Z372 40),Z4030,(R u40 Z372 40),(R u40 Z372 40)⟩,Z1355,Z2249,(R u63 Z3272 63)⟩,⟨⟨Z694,Z4112,Z694,Z694⟩,(R u63 Z1571 63),(R u63 Z2388 63),Z3641⟩,⟨Z963,(R u98 Z1841 98),Z2699,Z3837⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3955,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1192,(R u34 Z2132 34),(R Z3092 u59 59)⟩,⟨⟨Z497,Z4047,Z497,Z497⟩,Z1398,Z2269,Z3341⟩,⟨⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z4128,(R (R (R u79 Z776 79) u95 95) u111 111),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,(R u98 (R u65 Z1689 65) 98),Z2488,Z3722⟩,⟨(R u82 Z1007 82),Z1903,Z2757,Z3874⟩⟩,⟨⟨⟨Z282,Z3994,Z282,Z282⟩,Z1245,Z2172,(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨Z558,(R Z4064 u29 29),Z558,Z558⟩,Z1430,(R Z2324 u111 111),Z3498⟩,⟨⟨(R u18 (R u1 Z840 1) 18),Z4145,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,Z1746,(R u98 (R u82 Z2587 82) 98),Z3763⟩,⟨Z1063,Z1971,Z2859,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3924 u29 29),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1114 82),(R u40 Z2028 40),(R u125 Z2955 125)⟩,⟨⟨Z336,Z4017,Z336,Z336⟩,(R u82 Z1322 82),Z2228,(R Z3229 u128 128)⟩,⟨⟨(R u79 Z647 79),Z4099,(R u79 Z647 79),(R u79 Z647 79)⟩,(R u32 Z1516 32),Z2367,Z3602⟩,⟨⟨Z926,Z4165,Z926,Z926⟩,Z1796,Z2670,Z3809⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3942,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1167,Z2093,Z2994⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R Z4034 u29 29),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,(R Z1367 u59 59),Z2254,Z3318⟩,⟨⟨(R Z718 u80 80),Z4116,(R Z718 u80 80),(R Z718 u80 80)⟩,(R u32 Z1620 32),(R u63 Z2399 63),Z3682⟩,⟨Z969,Z1866,Z2719,Z3847⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3959,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u32 Z1200 32),(R u98 Z2148 98),Z3111⟩,⟨⟨Z516,(R Z4052 u29 29),Z516,Z516⟩,Z1403,Z2273,Z3439⟩,⟨⟨(R u32 Z791 32),Z4132,(R u32 Z791 32),(R u32 Z791 32)⟩,(R u34 Z1714 34),Z2513,Z3733⟩,⟨(R u82 Z1011 82),(R u40 (R u34 Z1916 34) 40),Z2768,Z3879⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3998,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1262,(R Z2191 u59 59),(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨Z572,Z4082,Z572,Z572⟩,(R Z1442 u96 96),Z2332,Z3517⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4149,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,Z1763,(R (R Z2619 u55 55) u59 59),Z3774⟩,⟨Z1072,(R (R Z2006 u104 104) u111 111),(R u40 Z2878 40),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3929,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1129,Z2065,Z2965⟩,⟨⟨(R u79 Z343 79),Z4022,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u82 Z1329 82),Z2232,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z654,Z4103,Z654,Z654⟩,Z1532,Z2371,Z3616⟩,⟨Z941,(R u40 (R u34 Z1810 34) 40),Z2679,Z3817⟩⟩,⟨⟨⟨Z172,Z3947,Z172,Z172⟩,(R (R Z1180 u95 95) u119 119),(R Z2115 u73 73),Z3007⟩,⟨⟨(R u1 Z417 1),Z4039,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1381,Z2258,Z3324⟩,⟨⟨Z722,Z4120,Z722,Z722⟩,(R u32 Z1630 32),(R u40 Z2450 40),Z3688⟩,⟨(R u18 Z974 18),Z1880,(R (R Z2726 u55 55) u61 61),Z3858⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3983,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1215,(R u98 Z2157 98),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z532,(R Z4056 u29 29),Z532,Z532⟩,(R u32 Z1411 32),(R Z2297 u61 61),Z3458⟩,⟨⟨Z795,Z4136,Z795,Z795⟩,(R u98 Z1732 98),Z2539,Z3739⟩,⟨Z1039,(R u98 Z1936 98),Z2781,Z3883⟩⟩,⟨⟨⟨Z310,Z4004,Z310,Z310⟩,(R Z1286 u73 73),(R Z2196 u59 59),Z3194⟩,⟨⟨Z600,Z4086,Z600,Z600⟩,(R u125 Z1480 125),Z2338,Z3540⟩,⟨⟨(R u82 Z902 82),Z4153,(R u82 Z902 82),(R u82 Z902 82)⟩,Z1768,(R (R Z2642 u119 119) u123 123),Z3789⟩,⟨(R u18 Z1081 18),(R u40 Z2013 40),(R (R Z2907 u119 119) u128 128),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3933,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1141,Z2076,Z2971⟩,⟨⟨Z349,Z4026,Z349,Z349⟩,Z1341,Z2240,(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨(R Z669 u73 73),Z4108,(R Z669 u73 73),(R Z669 u73 73)⟩,(R Z1547 u96 96),Z2378,Z3632⟩,⟨Z952,(R u98 Z1828 98),Z2690,Z3829⟩⟩,⟨⟨⟨Z194,Z3951,Z194,Z194⟩,(R u32 Z1187 32),(R u34 Z2122 34),Z3085⟩,⟨⟨(R u1 Z424 1),Z4043,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1392 u95 95) u123 123),Z2265,Z3333⟩,⟨⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z4124,(R (R (R u79 Z772 79) u80 80) u111 111),(R (R (R u79 Z772 79) u80 80) u111 111)⟩,(R u34 (R u1 Z1663 1) 34),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3716⟩,⟨(R u82 Z997 82),Z1892,(R Z2749 u119 119),Z3864⟩⟩,⟨⟨⟨Z275,Z3989,Z275,Z275⟩,(R Z1229 u96 96),(R u98 Z2163 98),(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨Z548,(R Z4060 u29 29),Z548,Z548⟩,Z1423,Z2309,Z3491⟩,⟨⟨Z830,Z4140,Z830,Z830⟩,(R u98 Z1739 98),(R u34 (R u18 Z2561 18) 34),Z3758⟩,⟨Z1052,(R u98 Z1949 98),Z2794,Z3895⟩⟩,⟨⟨⟨(R u79 Z328 79),Z4008,(R u79 Z328 79),(R u79 Z328 79)⟩,(R u18 Z1297 18),(R (R Z2217 u111 111) u123 123),(R Z3198 u61 61)⟩,⟨⟨(R Z614 u80 80),Z4091,(R Z614 u80 80),(R Z614 u80 80)⟩,(R u125 Z1492 125),Z2343,Z3559⟩,⟨⟨(R u82 Z909 82),Z4157,(R u82 Z909 82),(R u82 Z909 82)⟩,Z1780,(R (R Z2646 u119 119) u123 123),Z3795⟩,⟨(R u18 Z1089 18),(R u40 Z2017 40),Z2912,Z3915⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
