import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s1778674 : Store4 := (node (node (node (node (node (lf 155655) (lf 3162371) (lf 155655) (lf 155655)) (node (lf 3288703019) (lf 3375485) (lf 3288703019) (lf 3288703019)) (lf 15436669062) (lf 13282196226605859799080)) (node (node (lf 12013723795) (lf 3522847) (lf 12013723795) (lf 12013723795)) (node (lf 32439284424723) (lf 128655075131446) (lf 32439284424723) (lf 32439284424723)) (lf 50033618214931) (lf 16040943847)) (node (node (lf 745499) (lf 3473723) (lf 745499) (lf 745499)) (node (lf 101167352135830) (lf 128657222615126) (lf 101167352135830) (lf 101167352135830)) (lf 1558296054712647706) (lf 1666395090623021106)) (node (node (lf 10847144912192706764806) (lf 3514795) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 103366643826842) (lf 2064508) (lf 103366643826842) (lf 103366643826842)) (lf 1777873) (lf 13872528070709319761976))) (node (node (node (lf 1105927) (lf 3449251) (lf 1105927) (lf 1105927)) (node (lf 166029477404710) (lf 3359103) (lf 166029477404710) (lf 166029477404710)) (lf 6107521035) (lf 1630362445917470762)) (node (node (lf 1237015) (lf 3211559) (lf 1237015) (lf 1237015)) (node (lf 102816619585683) (lf 117660227125306) (lf 102816619585683) (lf 102816619585683)) (lf 133055538421906) (lf 70926084186217)) (node (node (lf 1279072875734843412) (lf 3547567) (lf 1279072875734843412) (lf 1279072875734843412)) (node (lf 8120639543) (lf 138552827412566) (lf 8120639543) (lf 8120639543)) (lf 1810525) (lf 16309174450)) (node (node (lf 3288670247) (lf 3391851) (lf 3288670247) (lf 3288670247)) (node (lf 8389107765) (lf 136354877866086) (lf 8389107765) (lf 8389107765)) (lf 1612345848116297766) (lf 14020102025498824900700))) (node (node (node (lf 2885902347) (lf 3383707) (lf 2885902347) (lf 2885902347)) (node (lf 1450033) (lf 3473791) (lf 1450033) (lf 1450033)) (lf 22415016010) (lf 68727060930667)) (node (node (lf 712727) (lf 3457327) (lf 712727) (lf 712727)) (node (lf 133053390676114) (lf 128655343566906) (lf 133053390676114) (lf 133053390676114)) (lf 999917878962176150) (lf 13577380161132188794928)) (node (node (lf 2342938) (lf 3457359) (lf 2342938) (lf 2342938)) (node (lf 16644513974) (lf 131956025983066) (lf 16644513974) (lf 16644513974)) (lf 16980353243) (lf 68727329415221)) (node (node (lf 58827026571307) (lf 3482023) (lf 58827026571307) (lf 58827026571307)) (node (lf 1548465) (lf 136355146301546) (lf 1548465) (lf 1548465)) (lf 15503769766) (lf 2072796))) (node (node (node (lf 368653) (lf 3408159) (lf 368653) (lf 368653)) (node (lf 7583703081) (lf 136351119769646) (lf 7583703081) (lf 7583703081)) (lf 925777) (lf 68727060930605)) (node (node (lf 1269787) (lf 3522869) (lf 1269787) (lf 1269787)) (node (lf 1396146674501828630) (lf 138550948364346) (lf 1396146674501828630) (lf 1396146674501828630)) (lf 8120901719) (lf 1990771)) (node (node (lf 1368103) (lf 3539287) (lf 1368103) (lf 1368103)) (node (lf 1414163272302936090) (lf 1917034) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 14967070935) (lf 66527500640313)) (node (node (lf 58827026554891) (lf 3424633) (lf 58827026554891) (lf 58827026554891)) (node (lf 1630279) (lf 138554572243056) (lf 1630279) (lf 1630279)) (lf 66527500755017) (lf 1949918)))) (node (node (node (node (lf 141838208024582) (lf 3195139) (lf 141838208024582) (lf 141838208024582)) (node (lf 4094042157) (lf 3391869) (lf 4094042157) (lf 4094042157)) (lf 7047159881) (lf 1925227)) (node (node (lf 14161207443) (lf 3178789) (lf 14161207443) (lf 14161207443)) (node (lf 63225878470707) (lf 131953610063926) (lf 63225878470707) (lf 63225878470707)) (lf 12470404365078758055954) (lf 16040943791)) (node (node (lf 6107389979) (lf 3506491) (lf 6107389979) (lf 6107389979)) (node (lf 101167352037526) (lf 131955757547606) (lf 101167352037526) (lf 101167352037526)) (lf 1558296054712582170) (lf 1990866)) (node (node (lf 127005875364007) (lf 3424615) (lf 127005875364007) (lf 127005875364007)) (node (lf 103366643761306) (lf 128658296356966) (lf 103366643761306) (lf 103366643761306)) (lf 122060556402896) (lf 2040024))) (node (node (node (lf 10134610055) (lf 3482023) (lf 10134610055) (lf 10134610055)) (node (lf 166029410254886) (lf 3383707) (lf 166029410254886) (lf 166029410254886)) (lf 129207314768011) (lf 15973834954)) (node (node (lf 188435) (lf 3309867) (lf 188435) (lf 188435)) (node (lf 133603213631667) (lf 119859250413626) (lf 133603213631667) (lf 133603213631667)) (lf 6241820755) (lf 70926083956785)) (node (node (lf 19193348118) (lf 3178821) (lf 19193348118) (lf 19193348118)) (node (lf 8120639541) (lf 1785946) (lf 8120639541) (lf 8120639541)) (lf 8389369947) (lf 68727597867123)) (node (node (lf 7046897705) (lf 3457387) (lf 7046897705) (lf 7046897705)) (node (lf 16980091067) (lf 138553901154406) (lf 16980091067) (lf 16980091067)) (lf 1612345848116068390) (lf 14020102025498824900668))) (node (node (node (lf 11476787339) (lf 3490065) (lf 11476787339) (lf 11476787339)) (node (lf 3288719405) (lf 3506559) (lf 3288719405) (lf 3288719405)) (lf 22415016006) (lf 68726792478797)) (node (node (lf 5972877333) (lf 3522863) (lf 5972877333) (lf 5972877333)) (node (lf 4094074931) (lf 131953878499386) (lf 4094074931) (lf 4094074931)) (lf 999917878962077846) (lf 13577380161131920359472)) (node (node (lf 2342934) (lf 3342675) (lf 2342934) (lf 2342934)) (node (lf 1531963) (lf 136354072559706) (lf 1531963) (lf 1531963)) (lf 16913244378) (lf 68727597867061)) (node (node (lf 58827831877675) (lf 3391859) (lf 58827831877675) (lf 58827831877675)) (node (lf 1515697) (lf 138554169589866) (lf 1515697) (lf 1515697)) (lf 66528037642343) (lf 2072764))) (node (node (node (lf 149536802701320) (lf 3440927) (lf 149536802701320) (lf 149536802701320)) (node (lf 1466419) (lf 102266795671606) (lf 1466419) (lf 1466419)) (lf 1728595) (lf 16175194347)) (node (node (lf 221203) (lf 3424567) (lf 221203) (lf 221203)) (node (lf 1396146674501730326) (lf 119861129461846) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 8120901717) (lf 1666395641519816786)) (node (node (lf 30239724216359) (lf 3391835) (lf 30239724216359) (lf 30239724216359)) (node (lf 1414162721943142426) (lf 1966192) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 1827037) (lf 13872528070710125199448)) (node (node (lf 10994736881380184383498) (lf 3449251) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 5839069255) (lf 136355683172466) (lf 5839069255) (lf 5839069255)) (lf 66527500754985) (lf 8658067577)))) (node (node (node (node (lf 1204359) (lf 3293443) (lf 1204359) (lf 1204359)) (node (lf 1433647) (lf 3416479) (lf 1433647) (lf 1433647)) (lf 6107537483) (lf 59930564976683)) (node (node (lf 14161436819) (lf 3195173) (lf 14161436819) (lf 14161436819)) (node (lf 11289668611578937106450) (lf 136351656640566) (lf 11289668611578937106450) (lf 11289668611578937106450)) (lf 133605361377491) (lf 16040911023)) (node (node (lf 6107389979) (lf 3522875) (lf 6107389979) (lf 6107389979)) (node (lf 100617260679318) (lf 133055269191766) (lf 100617260679318) (lf 100617260679318)) (lf 1558295504352788506) (lf 1990834)) (node (node (lf 100067236438150) (lf 3457383) (lf 100067236438150) (lf 100067236438150)) (node (lf 1548349) (lf 131956831289446) (lf 1548349) (lf 1548349)) (lf 63229100089443) (lf 2039992))) (node (node (node (lf 11208417415) (lf 3514795) (lf 11208417415) (lf 11208417415)) (node (lf 1071953480082866342) (lf 3408255) (lf 1071953480082866342) (lf 1071953480082866342)) (lf 6241755211) (lf 15973834922)) (node (node (lf 188423) (lf 3408175) (lf 188423) (lf 188423)) (node (lf 102266796662930) (lf 1523770) (lf 102266796662930) (lf 102266796662930)) (lf 1540279456911474710) (lf 13577380161132188991568)) (node (node (lf 19193348118) (lf 3293509) (lf 19193348118) (lf 19193348118)) (node (lf 8120639529) (lf 126458467762266) (lf 8120639529) (lf 8120639529)) (lf 8389369941) (lf 66528306159669)) (node (node (lf 1400875) (lf 3375473) (lf 1400875) (lf 1400875)) (node (lf 16912982202) (lf 131957099724906) (lf 16912982202) (lf 16912982202)) (lf 15973802182) (lf 14020102025498824769596))) (node (node (node (lf 13624500363) (lf 3522833) (lf 13624500363) (lf 13624500363)) (node (lf 3288719401) (lf 3539327) (lf 3288719401) (lf 3288719401)) (lf 22414966854) (lf 68726792478765)) (node (node (lf 3825393673) (lf 3162419) (lf 3825393673) (lf 3825393673)) (node (lf 93091568025198314593337364) (lf 133053390143546) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 999917328870719638) (lf 132507124760752)) (node (node (lf 19193348118) (lf 3359063) (lf 19193348118) (lf 19193348118)) (node (lf 1414163272303001642) (lf 138553095848026) (lf 1414163272303001642) (lf 1414163272303001642)) (lf 1827035) (lf 2039929)) (node (node (lf 32438747488267) (lf 3424627) (lf 32438747488267) (lf 32438747488267)) (node (lf 12617973936) (lf 133057014022256) (lf 12617973936) (lf 12617973936)) (lf 62129454243913) (lf 16980345020))) (node (node (node (lf 149538950479880) (lf 3473695) (lf 149538950479880) (lf 149538950479880)) (node (lf 32439284441139) (lf 117659958689846) (lf 32439284441139) (lf 32439284441139)) (lf 50033618231379) (lf 16175194343)) (node (node (lf 221195) (lf 3506487) (lf 221195) (lf 221195)) (node (lf 100617327796375) (lf 1753174) (lf 100617327796375) (lf 100617327796375)) (lf 8120901705) (lf 1666395641519816754)) (node (node (lf 30239724199943) (lf 3539291) (lf 30239724199943) (lf 30239724199943)) (node (lf 103916399648939) (lf 1982578) (lf 103916399648939) (lf 103916399648939)) (lf 1810649) (lf 13872528070710125199416)) (node (node (lf 129205167055019) (lf 3187075) (lf 129205167055019) (lf 129205167055019)) (node (lf 6912925767) (lf 138554706460786) (lf 6912925767) (lf 6912925767)) (lf 66528037642313) (lf 8658067569)))) (node (node (node (node (lf 9799024774) (lf 3326211) (lf 9799024774) (lf 9799024774)) (node (lf 166029477404714) (lf 3441021) (lf 166029477404714) (lf 166029477404714)) (lf 7181393995) (lf 1630362445917470794)) (node (node (lf 434197) (lf 3309861) (lf 434197) (lf 434197)) (node (lf 11289920813158069854226) (lf 138550679928886) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 133605092909203) (lf 1974385)) (node (node (lf 6241624091) (lf 3350935) (lf 6241624091) (lf 6241624091)) (node (lf 1515577) (lf 136353804124246) (lf 1515577) (lf 1515577)) (lf 999920078253867162) (lf 16309174450)) (node (node (lf 126455515504774) (lf 3309929) (lf 126455515504774) (lf 126455515504774)) (node (lf 8389107771) (lf 133056342933606) (lf 8389107771) (lf 8389107771)) (lf 1892455) (lf 2072701))) (node (node (node (lf 13356032135) (lf 3547567) (lf 13356032135) (lf 13356032135)) (node (lf 1071953480082833550) (lf 3441023) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 7315628109) (lf 15772237994)) (node (node (lf 450583) (lf 3440943) (lf 450583) (lf 450583)) (node (lf 133053390700723) (lf 126456320278586) (lf 133053390700723) (lf 133053390700723)) (lf 1540279456911376406) (lf 13577380161132188991536)) (node (node (lf 19193348118) (lf 3342661) (lf 19193348118) (lf 19193348118)) (node (lf 16711622839) (lf 128657491050586) (lf 16711622839) (lf 16711622839)) (lf 8389369933) (lf 68727329415253)) (node (node (lf 32438747504683) (lf 3457393) (lf 32438747504683) (lf 32438747504683)) (node (lf 1548473) (lf 133056611369066) (lf 1548473) (lf 1548473)) (lf 15973802150) (lf 14020102025498287898684))) (node (node (node (lf 106507) (lf 3522845) (lf 106507) (lf 106507)) (node (lf 7583703087) (lf 1425454) (lf 7583703087) (lf 7583703087)) (lf 1712209) (lf 68727060930637)) (node (node (lf 5972877321) (lf 3309875) (lf 5972877321) (lf 5972877321)) (node (lf 1499191) (lf 136351925076026) (lf 1499191) (lf 1499191)) (lf 1777753) (lf 16174940336)) (node (node (lf 160532187676712) (lf 3424599) (lf 160532187676712) (lf 160532187676712)) (node (lf 1414163272303001626) (lf 1884262) (lf 1414163272303001626) (lf 1414163272303001626)) (lf 1827031) (lf 66528306077785)) (node (node (lf 58827831894059) (lf 3375481) (lf 58827831894059) (lf 58827831894059)) (node (lf 178126521466952) (lf 136355548954736) (lf 178126521466952) (lf 178126521466952)) (lf 62129454243881) (lf 3129472))) (node (node (node (lf 1812127763) (lf 3490079) (lf 1812127763) (lf 1812127763)) (node (lf 63225878454323) (lf 1490998) (lf 63225878454323) (lf 63225878454323)) (lf 63228026216531) (lf 16175194287)) (node (node (lf 483355) (lf 3391803) (lf 483355) (lf 483355)) (node (lf 101167352135846) (lf 126458199326806) (lf 101167352135846) (lf 101167352135846)) (lf 16711885015) (lf 1666395641519685682)) (node (node (lf 56628540203047) (lf 3318163) (lf 56628540203047) (lf 56628540203047)) (node (lf 103366643826858) (lf 2031736) (lf 103366643826858) (lf 103366643826858)) (lf 1810641) (lf 13872528070710125068344)) (node (node (lf 102266259726474) (lf 3219847) (lf 102266259726474) (lf 102266259726474)) (node (lf 5839052807) (lf 138555109113976) (lf 5839052807) (lf 5839052807)) (lf 66528037642281) (lf 8658034801)))))
set_option maxRecDepth 65536 in
private def p1778674 : Prog := (q (q (q (q (q (q (q (q (w 0x76a13cc27b04f1 0xa4c0fb430182e6 0xc1610f820d0607 0xa240fb430780a6) (w 0xa2613b82118422 0x15c126825f044d 0xa240ef422781ee 0x99610582648613)) (q (w 0x882185c2890601 0x984109430d841e 0x8c4138821c8427 0xc4601480c0861f) (w 0x21a189c04500a1 0x9f411a431580ee 0x29e02b80a70446 0x22211ac30f00a1))) (q (q (w 0x14c10e820b0462 0xc660cd81f8862f 0x8ea128c27104a1 0xa1411f42098412) (w 0x7da18dc2190477 0x82c118428f851e 0x2ec106823c8463 0x9ec12b423d843e)) (q (w 0x4bc18ec21b04af 0x9561458254863f 0x8ca145c2090435 0xa141414233841e) (w 0x836106821e8643 0x96a026c31f0099 0xa2c025425b850a 0xc960d281f88647)))) (q (q (q (w 0x12e12c830d0095 0x14c08982510439 0xc7e18f805284b3 0xa4a193c03f055d) (w 0x9ba10fc21f04c2 0x1dc06c420b8416 0x9ec13a426181ce 0x80613e820084eb)) (q (w 0x88e02b80030446 0x9ca038c07100f2 0xa141164079850a 0x1dc14c4273847e) (w 0x83c122427d856e 0x9160e581ec841f 0x32401783230171 0x9ae138826a8527))) (q (q (w 0x9a2191c0a301ad 0x6440f74269850a 0x5760ae81308653 0x51a131c27b04c5) (w 0x4e40ef414782ba 0x77e03380c482bb 0x3dc00182010495 0x27405082228403)) (q (w 0x286018804e813b 0xc22125c0ab0391 0xc6c06c427b8396 0x2e414580528613) (w 0x48408e82008173 0x80614881f68243 0xfc027427184e2 0x7dc10f80508517))))) (q (q (q (q (w 0xa4605581c4843f 0x14a182c305009d 0x7da18ec12d063a 0xa16142828d851a) (w 0x93c07b42838506 0xcae08b8162849f 0x6b4137c27104dd 0x3040068066835b)) (q (w 0xa240f04271817e 0x6860d081f883c3 0x8fe06c8285047d 0x3da142c04501b5) (w 0x1640b440f7849a 0xa260208050849b 0x7dc14a82490442 0xc060ff83008443))) (q (q (w 0xa0a3c159028d 0x81c0014159840a 0xe1018002840b 0x2d202bc22500ad) (w 0xa540fb40b58472 0x80e124821483ef 0x2d2103c249042d 0x9fc00140b58492)) (q (w 0x15e13f80568007 0x3da0acc25f02b1 0x91c10240f784be 0x5e40bd8226840b) (w 0x1401181de82f3 0x5ee13781b08047 0x286181820d0141 0x7e20d8c03f01ad)))) (q (q (q (w 0xc418341df833a 0x71e08d81c6842b 0x1420bdc19102f5 0x26c1884217841a) (w 0x3de07b8266844b 0x8e609c80310639 0x142123c0fd0099 0x65c1134249807e)) (q (w 0x46c09841978332 0x1040a581408333 0x8e012802284bf 0x7a2133c0f90269) (w 0x4340c341e98322 0x72c0f4410d821e 0x38e07580e2821f 0x6fa0c3c0290331))) (q (q (w 0x4c40ccc09b0236 0xa418341e981c2 0x5b4007806484ff 0x2c4062406582de) (w 0xa3c13a81ba818b 0x6ee017804e82db 0x37a14ac0f3036d 0x47c096431181d6)) (q (w 0x2e601780b8823f 0x65a18ec0e703dd 0xc7a0bec17d02fe 0x164044431f8062) (w 0x84003432d8466 0x4060808134865f 0x30a198c19f03f1 0x9cc06a433380c6)))))) (q (q (q (q (q (w 0xcd603380c484e7 0x22a19bc1e505bd 0x6440f5427384e6 0xc11480608673) (w 0x5c00c82228007 0x660b281bc802f 0x6ca0dec0eb03e5 0xfc159433b8232)) (q (w 0x45607e8114867b 0x63219fc1a303f1 0x72c17741a38346 0x42408281208683) (w 0x1f603e81a28213 0x2e005800d011d 0x50a006c173035d 0x6440d64121820e))) (q (q (w 0x4c04641a383fa 0x2fc01080b08027 0x4c04740218186 0x2360fd82448027) (w 0xc2a047c1fd0651 0x7ec13d41ad83fe 0x43e0ff810e848b 0x5aa13dc16502d1)) (q (w 0x14033430b81fa 0x3f417540058162 0xbac0b982fe80cf 0x62c00a807e8653) (w 0x5cc17d4015831a 0x72c164407f85ce 0x9c05a418b858a 0x42c0c740278196)))) (q (q (q (w 0xb740e582e0816b 0x72c17a410b85be 0x52c169418d85f2 0x49609281c2831f) (w 0xee01e803b0409 0x232102c139023d 0x502046c1fb0506 0x75419b41c7838e)) (q (w 0x86411d81b083ab 0x3dc0c041b18492 0x60607781d481ef 0x7d4079815f036d) (w 0x192079c1d50302 0xc41544065833a 0xbc018829c82bf 0x75602f8316836f))) (q (q (w 0xa0e152805f05d1 0x6ea14ec1fd0401 0x4640bd41bb807e 0x5e40b4417b83fa) (w 0x7bc0c2814282f3 0x52c12d81c6830b 0x36418d8054838f 0x82e105829c80ab)) (q (w 0x87a18bc15b03f1 0x16c04e4337807e 0x16e037807500ba 0x21a02ec19b0369) (w 0x2c197406f861e 0x18c19980bf0026 0x4e11280d68017 0xb4203ac03100a5))))) (q (q (q (q (w 0x8d4043409d8082 0x89619680c2836b 0x89211ac03f0609 0x89618381f70052) (w 0xbc2182c0130515 0x17c185427d84fa 0xa1603b82848617 0xbc213dc05f04f5)) (q (w 0xc3e17982ed01e6 0x982196c3130561 0xc4c15c432f807e 0x9ce03b82728627) (w 0xcf2199c0970565 0xcb41674343812e 0x2240bf8002865b 0x892001c0970366))) (q (q (w 0xc414540898122 0xce019804882ff 0xb24163818b03d9 0x33e06781e48093) (w 0x40200ac19b0029 0x4060618135001e 0xbd209ac31305a9 0xbca0f6c2f9048a)) (q (w 0x142189c2b900ee 0x834119808b0022 0xcd2008c30303ee 0x4cc01180c5001e) (w 0x7b417b400f8262 0x42c0d682d68047 0x782062c2db05be 0x9bc19d413182e6)))) (q (q (q (w 0x820f6c0970267 0x62002c271000a 0x6617a82ed031a 0xce2137c1910681) (w 0xbac17382e30396 0x25c0da427185ca 0x2e0d2800a866b 0xb92006c1ff0019)) (q (w 0x57200cc2f70032 0x57617b82c3031a 0x5340ed817d03d5 0x23406582790642) (w 0x39c122828f051a 0x3a4052414d8396 0x43c02381ea81d3 0x85416340478322))) (q (q (w 0x24c01e8222821f 0x83400b801b00a2 0xb401580350426 0xc1c18180cb019a) (w 0x3a40244017848a 0x8dc091814f037e 0xec0ac8253049e 0x144144803d007e)) (q (w 0xa0413a813b027a 0x5c016802b041a 0xc1c1818211051e 0x854164818b058a) (w 0x30200bc10f016e 0x2ac00dc0e101de 0xfc029802902be 0xc0c10680510072))))))) (q (q (q (q (q (q (w 0x5e0de8017006b 0x14401f815f060d 0x5e00b8303041a 0x5a01dc1490655) (w 0x8c418a4017819e 0xbf417a82ef053a 0x9141944093856a 0xa2416a40ab83c2)) (q (w 0x38607e82cc819b 0xb02074c1910019 0x104025410f8272 0x18c0d2816e8097) (w 0x48e09c82c280c7 0x24417080e905ad 0x9b4062810f0246 0x2ac03f40c58422))) (q (q (w 0x4e415f40ab83c2 0x77409c818a829f 0x574055814f02e6 0x9dc06280f5018e) (w 0x62a062c2df0422 0x8d20aec1ad02fe 0x3f4097416f8062 0x72c180827704aa)) (q (w 0xacc157815f0272 0xadc15482b9056a 0x4ce0b9813282bf 0x4ce0998327043d) (w 0xb0c19e8031048d 0x122099c13305ca 0x52409c82c901ce 0xa040d9811702c6)))) (q (q (q (w 0x4dc0b9821104da 0x57c099814f0246 0x5c19f82968093 0x4ce0b782c68247) (w 0xa5a062c1230189 0x31600b80c500c6 0xa1c13c830105ad 0xb6c0c8813903d6)) (q (w 0xb6415e810b05c2 0x8340ae412381ca 0x48c16f415d8606 0x1f603e82968247) (w 0x574175814d05cd 0x4ec09e8196829b 0x7ac0ee80990196 0x5cc09c818b0592))) (q (q (w 0x9dc140814d029e 0x28204cc15f0422 0x12404c82c3067a 0x48c03e815f0266) (w 0x2c14b404981ca 0x31407780f10092 0xcc414b400b802e 0xc7a005c00b002e)) (q (w 0x5e09c82c900ce 0x23a011c0ab0045 0x2a01dc1a30076 0x93405f400b806a) (w 0x12613f80c0806b 0x89404b80190136 0x142033c28d00f2 0x5cc0eb82e3008e))))) (q (q (q (q (w 0x9bc0ee404780fe 0x9dc1368047035e 0xc0c10682110502 0x11c194833a808f) (w 0xc1a023c21104da 0xb940b2816d030e 0x1f617a818d05da 0x4dc03e8097008d)) (q (w 0x5ea011c0c70046 0xbdc023c2f1012e 0x2c033802305fe 0x240ac4023852e) (w 0x1ec05a822b000e 0x22c00881290102 0x7c02c80dd0152 0x14406180c10202))) (q (q (w 0xc1c118820d0052 0x60c06982010606 0x8c04480f5044a 0x5cc16b40078016) (w 0xb7c004c10b03ba 0x31c108827705b6 0x1e1488297000e 0xb5c16c80e905b5)) (q (w 0x84413680118122 0xb6c08583388047 0x8c07a80e505b2 0xb8416f82110502) (w 0x9dc00482da8047 0x8c004c0c70422 0x1c19f829105be 0xb6c1058010800f)))) (q (q (q (w 0x5ec178401185c2 0x24400882ff05ee 0x94133816a8047 0x840588059017a) (w 0x98c0b9804900cf 0x1640bc4049851e 0x27c0b680bf0256 0x64c0ca81650136)) (q (w 0x64159808d03d6 0x12417a818d05da 0xa0403c826304e2 0x394108828d051e) (w 0x98c03380348033 0xbac1948165051e 0xd617e82f905e6 0x5a40bb8175044d))) (q (q (w 0x434039802100b2 0x7bc0c481d1039e 0xa04132826b03d6 0x84414e819102ca) (w 0xbdc17482b705e2 0x39401a801905f6 0x8c005800701ea 0x3d2004c2df0012)) (q (w 0x644006809101da 0xa2c01f8012801b 0x3940fb820f061a 0xae4009c01101ea) (w 0x3400982b08033 0x1c108826d0032 0x4940a582cc801b 0x3600682d68027)))))) (q (q (q (q (q (w 0xc12009c0130639 0x7dc107830d067a 0x4407a80e50566 0xab2006c007001a) (w 0x39c01d4011800e 0x8440988281026e 0x5cc00680c70022 0x39c0a580328023)) (q (w 0x49416780450516 0x7dc098830d040e 0x1c00580110562 0x3600680c70012) (w 0x7dc18681250269 0x24003800b001a 0x8441408012801b 0xbac15782e30322))) (q (q (w 0x24003800b001a 0x10c0c2823e801b 0x39c09282d10296 0x84414082ed05f2) (w 0x34159828d04b6 0x3600480070016 0xa0418e8125031d 0x64415b800b0422)) (q (w 0x3417f82f705e2 0x142004c0070012 0x360fb830d067a 0xc34112834300a1) (w 0xae2008c29703ee 0x5cc0f64013866e 0xcfc14b8337055e 0x1c00680070012)))) (q (q (q (w 0x1c19b82b68013 0xf400140078012 0x8cc136802b005a 0x844183821f0232) (w 0x59c05b829703ee 0x26c00d4003800e 0x2740a3811b037e 0x1e401480510072)) (q (w 0x7dc1468307061a 0x2c00182f5031a 0x44001c00700c6 0x91401b801c8013) (w 0x1441a180930232 0xc1c0fb830d0406 0x2406381a10026 0xc940018007052e))) (q (q (w 0xe001800d000e 0x98404d81c7059d 0x8ec073803f0362 0x90a004c2490432) (w 0xbb419e8261042e 0xfc19a400d8566 0x4617c82b90626 0xccc0d0817b0561)) (q (w 0x4940044013852e 0xa4414b80130342 0x3400580070006 0xc14882970342) (w 0x68414b8011000e 0xc9400380030522 0x6840234003800e 0x1c17f829905ee))))) (q (q (q (q (w 0xe00383250006 0xa406081990201 0x72c1468079060e 0x260e98026800f) (w 0xb4004809500e1 0x164045800705de 0x30406180e50136 0x244014801f01ea)) (q (w 0x834112830700a2 0xa5c0fb82330606 0x1e001800b0632 0x72c122813703d1) (w 0x144014803905ba 0x1c06380ef060e 0xa3403c8303041a 0x73405240078016))) (q (q (w 0x8dc08d81c102da 0xe401e8159028e 0x144014801f005a 0xbf40668165060e) (w 0x1e400382f305d6 0x2dc181828d041a 0xc005831901a6 0x14c014800e800f)) (q (w 0xc0c1068245026e 0xad419782ee8013 0x83c00280c70012 0xae2004c29703ee) (w 0xc0c10680090492 0x1c001800b0632 0x5b40e880a4800f 0xbc408d81650382)))) (q (q (q (w 0x56418c8237028e 0xe401f803d05a6 0xa24014802b005a 0x83403c830700a2) (w 0x2c05b8303051a 0xba417d82ff0006 0x1e00181df000e 0x83412482890555)) (q (w 0xa4400581250606 0x40304007800e 0x1a402b80a70452 0x36404580830166) (w 0x603b8315050a 0x6f40018331000d 0xc402582048007 0xc19b82ac800f))) (q (q (w 0x4bc07e82e68007 0x7ec17c4009823e 0x7f417b400b83fe 0x2c17f400d83f6) (w 0x3e00180ac8017 0x36a008c23d009d 0xc34107832d00ee 0x34c022814104ba)) (q (w 0x92418d80da8027 0x4c1678077007e 0x7140e1809b0236 0x4e0a48331052e) (w 0x7fc0e28127001d 0x34c16d81c305be 0x3a009c013001f 0x3e0ab80130632)))))))) (q (q (q (q (q (q (w 0xbc02a401383c6 0x4c09f800e8033 0x2e006800a801f 0x36172805f0545) (w 0x54c0de800f0559 0x4e018804c801f 0x7940f181610529 0xb6c0fe82e08037)) (q (w 0x7e0378052803b 0x442010c05b0175 0x95c128812d0212 0x86c10e80ff01f6) (w 0x6d2011c05304b2 0x7fc16f4027807e 0x7ec170402985b6 0x3ac016c2df0057))) (q (q (w 0x602280008067 0xd6124803f0611 0x5e0fd80170591 0x55400181510055) (w 0xb4001402b85be 0x46416d403782aa 0xac0f880368077 0x88410a82ba8057)) (q (w 0xe00181570056 0x7ec16a4037805a 0x4157403d85a6 0x8c410c823b05c6) (w 0x43c0094001843a 0x4e08a80fd020e 0x4c15482850581 0x92c14b809b0002)))) (q (q (q (w 0x7e40cf819d0392 0x86411d8041016e 0x6144821d04a2 0x4e401881df0011) (w 0x95c08d8001058a 0xb02000c2890436 0x40a281070472 0x104144821904b6)) (q (w 0xc7c0ce80e08003 0x415d813903f2 0x260ad81f08003 0xb6c01580370002) (w 0xc4011400183fe 0xc5c0fa40138272 0xec02e819b01e2 0xb2c0098037022e))) (q (q (w 0x60158001057a 0x416e800f03e1 0xb2a000c0370056 0xac0ab82bd000e) (w 0x3bc00240078002 0xdc19881f301d6 0x1c00081b903be 0xc16f81ff05b6)) (q (w 0xadc0fd82b88003 0x606780008007 0x161588165055d 0x1ac08181d901ed) (w 0x3e004833e800f 0xfc06480210525 0x8603b82d88027 0x4a011c01b05d9))))) (q (q (q (q (w 0x6ec017821b0412 0x8c13e80010542 0xa4a009c0850562 0x38c187809b0072) (w 0x415081e70622 0x7ec00d82f08047 0xbb4009802305e6 0x84158401380da)) (q (w 0x4c0fe82f3037a 0xa9c0fe82a28027 0x25c0ea40218002 0x72011c2f905d6) (w 0x4c03b82ad037a 0x17c0ef82ae8057 0x14c10d82090176 0x9f400180c90012))) (q (q (w 0x4c03b80850036 0x6c01940138056 0x2e404d80df0063 0x4e009802b00da) (w 0x6c00980c905bd 0x414f40138056 0xac01780128057 0xa9c0fd82a48027)) (q (w 0x6c00f802f0057 0x4c0f980338002 0xbc00f40378122 0x244009801f8042) (w 0xaa01bc1f3006e 0x8201cc0010172 0x31c01c801b0172 0x7cc01b809b01ea)))) (q (q (q (w 0x2bc01281c28043 0x74012c0eb015a 0x7201bc0210002 0x6c01b40398012) (w 0x40154037805a 0x24401382ac8057 0xdc0008024804f 0x7ec17440218042)) (q (w 0xfc00c402585d6 0xc01580e50026 0x342001c0310036 0xc00080f50036) (w 0xc04880328007 0x34407a40038026 0x6f401380f30002 0xab200cc0030026))) (q (q (w 0x6407280eb006a 0x72001c0030026 0xb6a00cc00303e6 0x25c00f40278006) (w 0x7e0018013004e 0x44a013c03f01b1 0x5c404380f90356 0x90402c823104a2)) (q (w 0xb7405180d504e6 0xb6c14f82d9038a 0x840098001055a 0x7c07580e50006) (w 0x25c00640318032 0x4c000808b010e 0x6a413d400d8006 0xa6c00282af0312)))))) (q (q (q (w 0x98c01382b30562 0x8b4117823b04d2 0xc40e282dd001a 0xc01080130002) (w 0x6400f80eb01ca 0xb6a002c1a10007 0x7cc017802303fa 0xa7c0c0801b000a)) (q (w 0x1600d80390002 0x2c042800100c9 0x1c008400d8012 0x4740828283048e) (w 0x63c020825f0286 0xf4015800105fe 0x5c012800b034e 0x98c00680250616))) (q (q (w 0x1d410c821b04b6 0x40ab81b7057a 0x1400481550056 0xa2003c0030632) (w 0x6f400a4009800a 0xe0048003010a 0x1400180070015 0xc00782968007)) (q (w 0xb7404d81c48007 0x974107832301ae 0x54416580430242 0xc16c80e50292) (w 0x414f81f103e6 0xe0f980eb055a 0xc00e801b005a 0x414f802f060e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1778674 : (runProg 5 (evenMask 217) (s1778674,get4 s1778674 0) p1778674).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h15 h31 h39 h55 h59 h61 h79 h80 h95 h96 h112 h114 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u78 := (R u112 (R u96 (R u80 Z819 80) 96) 112)
  have u76 := (R u112 (R u96 (R u80 Z822 80) 96) 112)
  have u72 := (R u112 (R u96 (R u80 Z823 80) 96) 112)
  have u18 := Z883
  have u82 := Z884
  have u84 := (R u114 (R u82 Z909 82) 114)
  have u86 := (R u114 (R u82 Z912 82) 114)
  have u90 := (R u114 (R u82 Z914 82) 114)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u114 (R u98 Z1737 98) 114)
  have u102 := (R u114 (R u98 Z1740 98) 114)
  have u106 := (R u114 (R u98 Z1742 98) 114)
  have u103 := (R u39 Z1958 39)
  have u50 := (R u114 Z2541 114)
  have u113 := (R u114 (R u98 (R u82 Z2577 82) 98) 114)
  have u116 := (R u114 (R u98 (R u82 Z2583 82) 98) 114)
  have u118 := (R u114 (R u98 (R u82 Z2586 82) 98) 114)
  have u122 := (R u114 (R u98 (R u82 Z2587 82) 98) 114)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u8 := (R u114 (R Z3911 u72 72) 114)
  have u12 := (R u114 (R Z3933 u76 76) 114)
  have u14 := (R u114 (R Z3954 u78 78) 114)
  have u17 := (R u114 Z4002 114)
  have u81 := (R u114 Z4004 114)
  have u33 := (R u114 Z4088 114)
  have u97 := (R u114 Z4090 114)
  have u7 := (R u39 (R u15 (R u8 Z309 8) 15) 39)
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have good : Claims4 f s1778674 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z3317,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u18 Z1077 18),Z3873,(R u18 Z1077 18),(R u18 Z1077 18)⟩,(R (R (R Z1795 u97 97) u100 100) u103 103),(R Z2673 u50 50)⟩,⟨⟨(R u65 Z446 65),Z3467,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1247,Z4045,Z1247,Z1247⟩,Z2077,(R u127 Z2843 127)⟩,⟨⟨(R u15 (R u14 Z622 14) 15),Z3594,(R u15 (R u14 Z622 14) 15),(R u15 (R u14 Z622 14) 15)⟩,⟨(R (R Z1390 u95 95) u123 123),Z4119,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,(R (R Z2299 u47 47) u61 61),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R Z941 u17 17),Z3763,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R (R Z1496 u95 95) u125 125),(R u114 Z4152 114),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,(R u112 (R u80 Z2479 80) 112),(R Z3096 u59 59)⟩⟩,⟨⟨⟨Z88,Z3333,Z88,Z88⟩,⟨(R (R (R Z1154 u7 7) u31 31) u55 55),Z3880,(R (R (R Z1154 u7 7) u31 31) u55 55),(R (R (R Z1154 u7 7) u31 31) u55 55)⟩,(R u39 Z1867 39),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z512,Z3500,Z512,Z512⟩,⟨Z1273,Z4054,Z1273,Z1273⟩,(R (R Z2115 u97 97) u106 106),Z2870⟩,⟨⟨(R (R u14 Z694 14) u16 16),Z3620,(R (R u14 Z694 14) u16 16),(R (R u14 Z694 14) u16 16)⟩,⟨(R u12 Z1404 12),Z4123,(R u12 Z1404 12),(R u12 Z1404 12)⟩,Z2329,(R (R (R Z2964 u113 113) u123 123) u125 125)⟩,⟨⟨(R u18 Z971 18),Z3803,(R u18 Z971 18),(R u18 Z971 18)⟩,⟨(R u14 Z1519 14),Z4156,(R u14 Z1519 14),(R u14 Z1519 14)⟩,(R (R Z2616 u55 55) u59 59),(R Z3198 u61 61)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3341,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1182,Z3884,Z1182,Z1182⟩,(R (R (R u39 (R Z1982 u7 7) 39) u47 47) u55 55),Z2755⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z3540,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R (R Z1286 u81 81) u90 90),Z4060,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,(R Z2219 u123 123),(R Z2883 u55 55)⟩,⟨⟨(R (R (R (R u15 (R Z748 u7 7) 15) u16 16) u31 31) u47 47),Z3684,(R (R (R (R u15 (R Z748 u7 7) 15) u16 16) u31 31) u47 47),(R (R (R (R u15 (R Z748 u7 7) 15) u16 16) u31 31) u47 47)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z4129,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,(R u112 Z2358 112),Z2972⟩,⟨⟨Z1027,Z3830,Z1027,Z1027⟩,⟨(R u96 (R u80 Z1646 80) 96),Z4160,(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,(R (R (R Z2644 u113 113) u116 116) u123 123),(R (R (R (R Z3224 u118 118) u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u14 (R u8 Z261 8) 14),Z3462,(R u14 (R u8 Z261 8) 14),(R u14 (R u8 Z261 8) 14)⟩,⟨(R u8 Z1201 8),Z4032,(R u8 Z1201 8),(R u8 Z1201 8)⟩,(R u39 (R u8 Z2021 8) 39),Z2768⟩,⟨⟨Z618,Z3570,Z618,Z618⟩,⟨(R (R Z1364 u31 31) u59 59),Z4064,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,(R u12 Z2233 12),Z2912⟩,⟨⟨Z917,Z3724,Z917,Z917⟩,⟨(R (R Z1471 u31 31) u61 61),(R u114 Z4144 114),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,(R u127 Z2420 127),Z3091⟩,⟨⟨Z1039,Z3860,Z1039,Z1039⟩,⟨Z1746,Z4164,Z1746,Z1746⟩,Z2655,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3319,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u18 Z1087 18),Z3874,(R u18 Z1087 18),(R u18 Z1087 18)⟩,(R u34 Z1813 34),Z2700⟩,⟨⟨(R u65 Z447 65),Z3488,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1248,Z4046,Z1248,Z1248⟩,(R Z2086 u33 33),(R u127 Z2847 127)⟩,⟨⟨(R u14 Z628 14),Z3595,(R u14 Z628 14),(R u14 Z628 14)⟩,⟨(R (R Z1392 u95 95) u123 123),Z4120,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,(R (R Z2300 u47 47) u61 61),(R (R (R (R Z2959 u113 113) u122 122) u123 123) u125 125)⟩,⟨⟨Z961,Z3787,Z961,Z961⟩,⟨(R (R Z1497 u95 95) u125 125),Z4153,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,(R (R u112 Z2482 112) u128 128),(R (R (R (R Z3118 u116 116) u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3335,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),Z3881,(R (R (R Z1155 u7 7) u31 31) u55 55),(R (R (R Z1155 u7 7) u31 31) u55 55)⟩,Z1898,(R (R (R Z2747 u113 113) u118 118) u125 125)⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z3524,(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨Z1274,Z4055,Z1274,Z1274⟩,(R u34 Z2122 34),Z2879⟩,⟨⟨(R (R (R u15 (R Z745 u7 7) 15) u16 16) u31 31),Z3632,(R (R (R u15 (R Z745 u7 7) 15) u16 16) u31 31),(R (R (R u15 (R Z745 u7 7) 15) u16 16) u31 31)⟩,⟨(R u12 Z1410 12),(R u114 Z4126 114),(R u12 Z1410 12),(R u12 Z1410 12)⟩,(R u14 Z2339 14),Z2966⟩,⟨⟨(R u18 Z985 18),Z3806,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R u96 Z1530 96),Z4157,(R u96 Z1530 96),(R u96 Z1530 96)⟩,(R (R Z2619 u55 55) u59 59),(R Z3199 u61 61)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3397,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u8 Z1185 8),Z3885,(R u8 Z1185 8),(R u8 Z1185 8)⟩,(R (R (R u39 (R Z1983 u7 7) 39) u47 47) u55 55),Z2761⟩,⟨⟨(R u12 Z569 12),Z3543,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u18 Z1293 18),Z4061,(R u18 Z1293 18),(R u18 Z1293 18)⟩,(R Z2221 u123 123),(R Z2884 u55 55)⟩,⟨⟨(R (R (R (R u15 (R Z749 u7 7) 15) u16 16) u31 31) u47 47),Z3706,(R (R (R (R u15 (R Z749 u7 7) 15) u16 16) u31 31) u47 47),(R (R (R (R u15 (R Z749 u7 7) 15) u16 16) u31 31) u47 47)⟩,⟨Z1447,Z4131,Z1447,Z1447⟩,(R (R (R Z2380 u78 78) u102 102) u106 106),Z2978⟩,⟨⟨Z1032,Z3835,Z1032,Z1032⟩,⟨(R u96 (R u80 Z1649 80) 96),Z4161,(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,Z2652,(R (R (R (R Z3225 u118 118) u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R (R u8 (R Z374 u7 7) 8) u16 16),Z3463,(R (R u8 (R Z374 u7 7) 8) u16 16),(R (R u8 (R Z374 u7 7) 8) u16 16)⟩,⟨Z1235,Z4034,Z1235,Z1235⟩,Z2064,(R u127 Z2834 127)⟩,⟨⟨(R u15 (R u14 Z619 14) 15),Z3575,(R u15 (R u14 Z619 14) 15),(R u15 (R u14 Z619 14) 15)⟩,⟨(R (R Z1366 u31 31) u59 59),Z4114,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩,(R u12 Z2239 12),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z922,Z3735,Z922,Z922⟩,⟨(R (R Z1473 u31 31) u61 61),(R u114 Z4146 114),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,(R u112 (R u80 Z2465 80) 112),(R Z3092 u59 59)⟩,⟨⟨(R Z1048 u17 17),Z3861,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u39 Z1751 39),Z4165,(R u39 Z1751 39),(R u39 Z1751 39)⟩,Z2656,(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3325,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1129,Z3875,Z1129,Z1129⟩,(R u39 Z1854 39),Z2710⟩,⟨⟨(R u65 Z452 65),Z3489,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1256 u17 17),Z4048,(R Z1256 u17 17),(R Z1256 u17 17)⟩,Z2102,(R u127 Z2850 127)⟩,⟨⟨(R u15 Z634 15),Z3596,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1393 u95 95) u123 123),Z4121,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,(R (R Z2302 u47 47) u61 61),(R (R (R (R Z2960 u113 113) u122 122) u123 123) u125 125)⟩,⟨⟨(R (R Z964 u81 81) u84 84),Z3789,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z1500,Z4154,Z1500,Z1500⟩,Z2499,(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3337,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1177 u95 95),Z3882,(R Z1177 u95 95),(R Z1177 u95 95)⟩,(R u34 Z1910 34),(R (R (R Z2748 u113 113) u118 118) u125 125)⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z3538,(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨(R (R Z1282 u81 81) u90 90),(R u114 Z4058 114),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,(R (R Z2193 u47 47) u59 59),(R Z2880 u55 55)⟩,⟨⟨(R (R (R u15 (R Z746 u7 7) 15) u16 16) u47 47),Z3639,(R (R (R u15 (R Z746 u7 7) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u7 7) 15) u16 16) u47 47)⟩,⟨(R u12 Z1414 12),Z4127,(R u12 Z1414 12),(R u12 Z1414 12)⟩,(R u14 Z2348 14),Z2969⟩,⟨⟨Z1023,Z3826,Z1023,Z1023⟩,⟨(R (R (R Z1551 u78 78) u86 86) u90 90),Z4158,(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R (R Z1551 u78 78) u86 86) u90 90)⟩,(R (R (R Z2641 u113 113) u116 116) u123 123),(R Z3200 u61 61)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3399,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u8 Z1188 8),Z3886,(R u8 Z1188 8),(R u8 Z1188 8)⟩,(R (R (R u39 (R Z1984 u7 7) 39) u47 47) u55 55),Z2762⟩,⟨⟨(R u12 Z573 12),Z3553,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1311,Z4062,Z1311,Z1311⟩,(R Z2222 u123 123),(R (R Z2909 u118 118) u128 128)⟩,⟨⟨(R (R (R u15 (R Z750 u7 7) 15) u31 31) u47 47),Z3716,(R (R (R u15 (R Z750 u7 7) 15) u31 31) u47 47),(R (R (R u15 (R Z750 u7 7) 15) u31 31) u47 47)⟩,⟨(R (R Z1469 u31 31) u61 61),Z4132,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,(R u127 (R u112 Z2411 112) 127),Z3071⟩,⟨⟨Z1037,Z3837,Z1037,Z1037⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z4162,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,Z2653,(R (R (R Z3227 u118 118) u125 125) u128 128)⟩⟩,⟨⟨⟨(R (R u8 (R Z378 u7 7) 8) u16 16),Z3464,(R (R u8 (R Z378 u7 7) 8) u16 16),(R (R u8 (R Z378 u7 7) 8) u16 16)⟩,⟨Z1236,Z4039,Z1236,Z1236⟩,Z2065,(R u127 Z2837 127)⟩,⟨⟨(R u15 (R u14 Z620 14) 15),Z3578,(R u15 (R u14 Z620 14) 15),(R u15 (R u14 Z620 14) 15)⟩,⟨Z1381,(R u114 Z4117 114),Z1381,Z1381⟩,(R u12 Z2243 12),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z934,Z3741,Z934,Z934⟩,⟨Z1478,(R u114 Z4148 114),Z1478,Z1478⟩,(R u112 (R u80 Z2474 80) 112),(R Z3093 u59 59)⟩,⟨⟨Z1064,Z3866,Z1064,Z1064⟩,⟨(R u39 Z1763 39),Z4166,(R u39 Z1763 39),(R u39 Z1763 39)⟩,Z2664,(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3327,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R (R (R Z1153 u7 7) u31 31) u55 55),Z3876,(R (R (R Z1153 u7 7) u31 31) u55 55),(R (R (R Z1153 u7 7) u31 31) u55 55)⟩,(R u39 Z1866 39),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z3495,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨(R Z1259 u17 17),Z4049,(R Z1259 u17 17),(R Z1259 u17 17)⟩,Z2106,Z2859⟩,⟨⟨(R u14 Z681 14),Z3613,(R u14 Z681 14),(R u14 Z681 14)⟩,⟨Z1394,Z4122,Z1394,Z1394⟩,(R Z2325 u125 125),(R (R (R Z2961 u122 122) u123 123) u125 125)⟩,⟨⟨(R (R Z966 u81 81) u84 84),Z3799,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u14 Z1510 14),Z4155,(R u14 Z1510 14),(R u14 Z1510 14)⟩,Z2594,Z3177⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3339,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1180 u95 95),Z3883,(R Z1180 u95 95),(R Z1180 u95 95)⟩,(R u34 Z1922 34),(R (R (R Z2751 u113 113) u118 118) u125 125)⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z3539,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R (R Z1283 u81 81) u90 90),Z4059,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,(R (R Z2195 u47 47) u59 59),(R Z2881 u55 55)⟩,⟨⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),Z3641,(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47)⟩,⟨(R u96 Z1427 96),Z4128,(R u96 Z1427 96),(R u96 Z1427 96)⟩,(R u14 Z2349 14),Z2971⟩,⟨⟨Z1025,Z3829,Z1025,Z1025⟩,⟨(R u96 (R u80 Z1644 80) 96),Z4159,(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,(R (R (R Z2642 u113 113) u116 116) u123 123),(R Z3201 u61 61)⟩⟩,⟨⟨⟨(R u14 (R u8 Z249 8) 14),Z3458,(R u14 (R u8 Z249 8) 14),(R u14 (R u8 Z249 8) 14)⟩,⟨(R u8 Z1192 8),(R u114 Z4027 114),(R u8 Z1192 8),(R u8 Z1192 8)⟩,Z2011,Z2767⟩,⟨⟨(R u12 Z574 12),Z3560,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1341,Z4063,Z1341,Z1341⟩,Z2223,(R (R (R Z2911 u116 116) u118 118) u128 128)⟩,⟨⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z3719,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1470 u31 31) u61 61),(R u114 Z4142 114),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,(R u127 (R u112 Z2414 112) 127),Z3085⟩,⟨⟨Z1038,Z3858,Z1038,Z1038⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z4163,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩,Z2654,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩⟩,⟨⟨⟨(R u1 Z417 1),Z3465,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1242,(R u114 Z4043 114),Z1242,Z1242⟩,Z2076,(R u127 Z2841 127)⟩,⟨⟨(R u15 (R u14 Z621 14) 15),Z3591,(R u15 (R u14 Z621 14) 15),(R u15 (R u14 Z621 14) 15)⟩,⟨(R (R Z1389 u95 95) u123 123),Z4118,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,(R u112 Z2255 112),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z935,Z3756,Z935,Z935⟩,⟨(R (R Z1495 u95 95) u125 125),(R u114 Z4150 114),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,(R u112 (R u80 Z2476 80) 112),(R Z3094 u59 59)⟩,⟨⟨(R (R Z1070 u81 81) u86 86),Z3868,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u39 Z1764 39),Z4167,(R u39 Z1764 39),(R u39 Z1764 39)⟩,Z2665,(R u63 Z3269 63)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1778674 ok1778674)
