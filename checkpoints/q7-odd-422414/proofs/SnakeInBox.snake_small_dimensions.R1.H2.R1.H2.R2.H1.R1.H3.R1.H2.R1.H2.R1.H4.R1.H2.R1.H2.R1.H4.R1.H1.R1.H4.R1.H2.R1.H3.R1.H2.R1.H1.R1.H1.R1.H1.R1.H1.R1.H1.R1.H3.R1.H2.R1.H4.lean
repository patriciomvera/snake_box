import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s1640691 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 139100906021037) (lf 3326245) (lf 9518817198302440800262)) (node (lf 10330573028832560988168) (lf 1712209) (lf 12885426200) (lf 10330573028832560988168)) (node (lf 58827026571307) (lf 127558852821158) (lf 133053792796736) (lf 58827026571307)) (node (lf 63225610002451) (lf 139104933028083) (lf 63225610002451) (lf 63225610002451))) (node (node (lf 13356032135) (lf 106115221553312) (lf 3547567) (lf 13356032135)) (node (lf 19193348110) (lf 14832804051) (lf 136349911810076) (lf 19193348110)) (node (lf 8633913990596238000266) (lf 1630362445917470794) (lf 827488) (lf 8633913990596238000266)) (node (lf 12685058227) (lf 8120901689) (lf 12685058227) (lf 12685058227))) (node (node (lf 918828892453707914) (lf 13490512007) (lf 3408231) (lf 918828892453707914)) (node (lf 1482921) (lf 14564360392) (lf 16644333688) (lf 1482921)) (node (lf 1360112928808026126) (lf 139104127639757) (lf 131956831289446) (lf 1360112928808026126)) (node (lf 101167352037526) (lf 139104597409980) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 10403111059) (lf 15772246155) (lf 3506547) (lf 10403111059)) (node (lf 6715398561535624495238) (lf 1089999767986790562) (lf 105565599039546) (lf 6715398561535624495238)) (node (lf 97318524493969) (lf 132506990543024) (lf 97318524493969) (lf 97318524493969)) (node (lf 1414163272303001626) (lf 3449251) (lf 1414163272303001626) (lf 1414163272303001626)))) (node (node (node (lf 1204363) (lf 106115557073053) (lf 3506479) (lf 1204363)) (node (lf 50031738724379) (lf 14027399313) (lf 15435874328) (lf 50031738724379)) (node (lf 58827831861259) (lf 108807751488355205353373736) (lf 1876035) (lf 58827831861259)) (node (lf 133603213615283) (lf 139104664576181) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 109962438189190) (lf 811075) (lf 3359063) (lf 109962438189190)) (node (lf 12886220956) (lf 14564368533) (lf 12483584058) (lf 12886220956)) (node (lf 11611234445) (lf 130307900334283) (lf 16107044960) (lf 11611234445)) (node (lf 16443220149) (lf 136904835801273) (lf 16443220149) (lf 16443220149))) (node (node (lf 11745222795) (lf 4899528713) (lf 3539303) (lf 11745222795)) (node (lf 1876149) (lf 1810525) (lf 15369355310) (lf 1876149)) (node (lf 96218744414351) (lf 132507057627309) (lf 136355146301546) (lf 96218744414351)) (node (lf 66524279136281) (lf 1024113) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 14161436819) (lf 14832738507) (lf 3187075) (lf 14161436819)) (node (lf 3288670217) (lf 958565) (lf 131953878499386) (lf 3288670217)) (node (lf 106114751766673) (lf 1666395641519816786) (lf 106114751766673) (lf 106114751766673)) (node (lf 102816351084699) (lf 3211529) (lf 102816351084699) (lf 102816351084699)))) (node (node (node (lf 4764803079) (lf 139100905906333) (lf 3473719) (lf 4764803079)) (node (lf 121506840682651) (lf 1728595) (lf 10940022812) (lf 121506840682651)) (node (lf 102815948431499) (lf 136904835915977) (lf 15435874390) (lf 102815948431499)) (node (lf 6863008549520194945170) (lf 139104664330421) (lf 6863008549520194945170) (lf 6863008549520194945170))) (node (node (lf 10403045515) (lf 1876169) (lf 3490135) (lf 10403045515)) (node (lf 811043) (lf 1540279456911474710) (lf 1335386) (lf 811043)) (node (lf 15906250925) (lf 129758144512170) (lf 15436914790) (lf 15906250925)) (node (lf 1396146674501828630) (lf 136904768684216) (lf 1396146674501828630) (lf 1396146674501828630))) (node (node (lf 7674566190327676371080) (lf 14564335817) (lf 3441003) (lf 7674566190327676371080)) (node (lf 30239724199943) (lf 139103053652125) (lf 105565330604086) (lf 30239724199943)) (node (lf 96218677297294) (lf 9298240007367613317292) (lf 138554572243056) (lf 96218677297294)) (node (lf 136902151184567) (lf 991329) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 116560313360530) (lf 15906513101) (lf 9663873040) (lf 116560313360530)) (node (lf 12416524455) (lf 2007269) (lf 12885606464) (lf 12416524455)) (node (lf 132503030800529) (lf 134706483716307) (lf 132503030800529) (lf 132503030800529)) (node (lf 102816283967642) (lf 3359007) (lf 102816283967642) (lf 102816283967642)))) (node (node (node (lf 10134610055) (lf 106115557105825) (lf 3440955) (lf 10134610055)) (node (lf 8117414157133615939724) (lf 14228807826) (lf 10469769244) (lf 8117414157133615939724)) (node (lf 129204361715851) (lf 132506789159081) (lf 786522) (lf 129204361715851)) (node (lf 3825639475) (lf 9298262528114529304756) (lf 3825639475) (lf 3825639475))) (node (node (lf 13624369291) (lf 125358554317000) (lf 3539291) (lf 13624369291)) (node (lf 1859747) (lf 66526963769431) (lf 15436374118) (lf 1859747)) (node (lf 1433647) (lf 110016824881924623227781164) (lf 16643981413) (lf 1433647)) (node (lf 101717107957911) (lf 139104664527037) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 5570224147) (lf 1663051) (lf 3482023) (lf 5570224147)) (node (lf 100616656707719) (lf 63229100089443) (lf 15369420854) (lf 100616656707719)) (node (lf 62125695688721) (lf 132507057856689) (lf 62125695688721) (lf 62125695688721)) (node (lf 864792845495992488) (lf 794689) (lf 864792845495992488) (lf 864792845495992488))) (node (node (lf 47832447000599) (lf 1712327) (lf 131951059927056) (lf 47832447000599)) (node (lf 15637881001) (lf 1612345298024710182) (lf 15369502784) (lf 15637881001)) (node (lf 32439284441139) (lf 1099011914909499570) (lf 32439284441139) (lf 32439284441139)) (node (lf 106115557187757) (lf 3490079) (lf 106115557187757) (lf 106115557187757))))) (node (node (node (node (lf 1138823) (lf 139100906021021) (lf 3408175) (lf 1138823)) (node (lf 1269787) (lf 16174948557) (lf 704536) (lf 1269787)) (node (lf 58827831877675) (lf 127558852591782) (lf 136352327729216) (lf 58827831877675)) (node (lf 102816619602099) (lf 136905641320661) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 40133852274697) (lf 581699) (lf 3178821) (lf 40133852274697)) (node (lf 19193315342) (lf 16443416787) (lf 138548935098396) (lf 19193315342)) (node (lf 1417261) (lf 1630362445917470762) (lf 1876064) (lf 1417261)) (node (lf 16443154611) (lf 136905641238745) (lf 16443154611) (lf 16443154611))) (node (node (lf 1171471) (lf 15503777927) (lf 3424615) (lf 1171471)) (node (lf 1876137) (lf 50033349713947) (lf 16912769148) (lf 1876137)) (node (lf 97318524510375) (lf 139104127639725) (lf 136354877866086) (lf 97318524510375)) (node (lf 1515577) (lf 139104597278908) (lf 1515577) (lf 1515577))) (node (node (lf 12013723795) (lf 1679437) (lf 3539315) (lf 12013723795)) (node (lf 8486285992611741450374) (lf 1876069) (lf 12482986042) (lf 8486285992611741450374)) (node (lf 132503030849705) (lf 132506722107568) (lf 132503030849705) (lf 132503030849705)) (node (lf 1414163272302936090) (lf 3482023) (lf 1414163272302936090) (lf 1414163272302936090)))) (node (node (node (lf 1335435) (lf 139101174472877) (lf 3522863) (lf 1335435)) (node (lf 6107389979) (lf 16174948497) (lf 16107044888) (lf 6107389979)) (node (lf 102816082665643) (lf 136905372803303) (lf 15704342595) (lf 102816082665643)) (node (lf 102816619585683) (lf 139104933028053) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 1812062219) (lf 11953940565911115726914) (lf 3408215) (lf 1812062219)) (node (lf 12886220944) (lf 16443482325) (lf 12885426211) (lf 12886220944)) (node (lf 15906218155) (lf 130307900334251) (lf 16241279072) (lf 15906218155)) (node (lf 9002857885867424759956) (lf 136905574121688) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 11745222791) (lf 5436416009) (lf 3211625) (lf 11745222791)) (node (lf 1026919682631073954) (lf 53332555816989) (lf 131953073193006) (lf 1026919682631073954)) (node (lf 96768768688294) (lf 139104127393965) (lf 138554169589866) (lf 96768768688294)) (node (lf 106115288719541) (lf 1024097) (lf 106115288719541) (lf 106115288719541))) (node (node (lf 10182981059645553156114) (lf 15906480331) (lf 3219847) (lf 10182981059645553156114)) (node (lf 7046832169) (lf 1876195) (lf 136351925076026) (lf 7046832169)) (node (lf 132504104607917) (lf 1666395641519816754) (lf 132504104607917) (lf 132504104607917)) (node (lf 103366643826858) (lf 3178773) (lf 103366643826858) (lf 103366643826858)))) (node (node (node (lf 4764917767) (lf 9298010295745849426076) (lf 3506487) (lf 4764917767)) (node (lf 121506840682637) (lf 50033618231379) (lf 102265050841116) (lf 121506840682637)) (node (lf 129205167038635) (lf 136904835915945) (lf 16107044950) (lf 129205167038635)) (node (lf 8929061901273753084066) (lf 9298276040563618513108) (lf 8929061901273753084066) (lf 8929061901273753084066))) (node (node (lf 11476787339) (lf 1745101) (lf 3539287) (lf 11476787339)) (node (lf 1368227) (lf 1540279456911376406) (lf 786467) (lf 1368227)) (node (lf 15906349229) (lf 129758144315562) (lf 15705350250) (lf 15906349229)) (node (lf 1396146674501730326) (lf 1121530463204868280) (lf 1396146674501730326) (lf 1396146674501730326))) (node (node (lf 7674638247921714299016) (lf 15638077641) (lf 3457387) (lf 7674638247921714299016)) (node (lf 56628540203047) (lf 121510263619740) (lf 12214517814) (lf 56628540203047)) (node (lf 1450033) (lf 1974385) (lf 136355683172466) (lf 1450033)) (node (lf 136901614297257) (lf 991297) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 1237015) (lf 15906611405) (lf 105562780467216) (lf 1237015)) (node (lf 15637749927) (lf 1892455) (lf 12885639232) (lf 15637749927)) (node (lf 132504104607889) (lf 134156727894226) (lf 132504104607889) (lf 132504104607889)) (node (lf 1548349) (lf 3408159) (lf 1548349) (lf 1548349)))) (node (node (node (lf 11208351879) (lf 106115490054320) (lf 3473723) (lf 11208351879)) (node (lf 8117414155484147122316) (lf 7852433491) (lf 15369207836) (lf 8117414155484147122316)) (node (lf 129205167022219) (lf 136904835670185) (lf 16107044954) (lf 129205167022219)) (node (lf 3557187605) (lf 2039929) (lf 3557187605) (lf 3557187605))) (node (node (lf 95118293082253) (lf 1630279) (lf 3318163) (lf 95118293082253)) (node (lf 10773348927599370633250) (lf 53332287348761) (lf 15704809578) (lf 10773348927599370633250)) (node (lf 1360113478899417126) (lf 139104396091627) (lf 16644874360) (lf 1360113478899417126)) (node (lf 100617327796375) (lf 139104664395965) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 5570453523) (lf 58829979623499) (lf 3391859) (lf 5570453523)) (node (lf 127005875314855) (lf 133606435250403) (lf 131953610063926) (lf 127005875314855)) (node (lf 106114751783085) (lf 132507057660081) (lf 106114751783085) (lf 106114751783085)) (node (lf 1116994424628740264) (lf 3162371) (lf 1116994424628740264) (lf 1116994424628740264))) (node (node (lf 5838921751) (lf 1712271) (lf 136349106503696) (lf 5838921751)) (node (lf 15637749897) (lf 128108608643239) (lf 126456722931776) (lf 15637749897)) (node (lf 63225610018867) (lf 133605831098546) (lf 63225610018867) (lf 63225610018867)) (node (lf 106115557187741) (lf 3522847) (lf 106115557187741) (lf 106115557187741))))) (node (node (node (node (lf 1204359) (lf 106115557138589) (lf 3440943) (lf 1204359)) (node (lf 3959660571) (lf 14027432081) (lf 737304) (lf 3959660571)) (node (lf 58827831894059) (lf 127008761233574) (lf 138551351017536) (lf 58827831894059)) (node (lf 100617462112403) (lf 136905641320629) (lf 100617462112403) (lf 100617462112403))) (node (node (lf 9740205152083120300038) (lf 614467) (lf 3293509) (lf 9740205152083120300038)) (node (lf 106113677893777) (lf 14832836821) (lf 11678277678) (lf 106113677893777)) (node (lf 11879686315) (lf 1630362445917274154) (lf 15435874400) (lf 11879686315)) (node (lf 12685090997) (lf 136905641238713) (lf 12685090997) (lf 12685090997))) (node (node (lf 3154255887) (lf 126457260597382) (lf 3457383) (lf 3154255887)) (node (lf 1482925) (lf 1558296054712647706) (lf 105564793733166) (lf 1482925)) (node (lf 97318524510351) (lf 139104396091597) (lf 138553901154406) (lf 97318524510351)) (node (lf 31339772813337) (lf 139104060407996) (lf 31339772813337) (lf 31339772813337))) (node (node (lf 12013756563) (lf 7315497035) (lf 3342709) (lf 12013756563)) (node (lf 8486322021408760414342) (lf 860261) (lf 12483035194) (lf 8486322021408760414342)) (node (lf 106114751783057) (lf 1085497268139327664) (lf 106114751783057) (lf 106114751783057)) (node (lf 1414162721943142426) (lf 3514795) (lf 1414162721943142426) (lf 1414162721943142426)))) (node (node (node (lf 1335443) (lf 139101174472861) (lf 3408183) (lf 1335443)) (node (lf 85772310036618) (lf 132505178579089) (lf 16643981336) (lf 85772310036618)) (node (lf 96218878664843) (lf 132506789404873) (lf 16912449603) (lf 96218878664843)) (node (lf 133603213631667) (lf 139104933028021) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 10403029131) (lf 1679561) (lf 3424599) (lf 10403029131)) (node (lf 352291) (lf 14832803989) (lf 12886237248) (lf 352291)) (node (lf 12685025453) (lf 129207851638955) (lf 16643981408) (lf 12685025453)) (node (lf 1499191) (lf 136905574121656) (lf 1499191) (lf 1499191))) (node (node (lf 1187857) (lf 14027399367) (lf 3309929) (lf 1187857)) (node (lf 1368103) (lf 68725718605853) (lf 136351119769646) (lf 1368103)) (node (lf 96768768688270) (lf 8855504637150434525356) (lf 133057014022256) (lf 96768768688270)) (node (lf 136901614297269) (lf 1024065) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 99516339626131) (lf 13758980237) (lf 3416479) (lf 99516339626131)) (node (lf 7046897705) (lf 1908965) (lf 138550948364346) (lf 7046897705)) (node (lf 106114751733905) (lf 1666395641519685682) (lf 106114751733905) (lf 106114751733905)) (node (lf 103366643826842) (lf 3424537) (lf 103366643826842) (lf 103366643826842)))) (node (node (node (lf 4765048839) (lf 106115557171377) (lf 3522871) (lf 4765048839)) (node (lf 6936696433977169445004) (lf 63228026216531) (lf 105563585773596) (lf 6936696433977169445004)) (node (lf 102816082649227) (lf 136905372803273) (lf 16643981398) (lf 102816082649227)) (node (lf 8929043885775664726162) (lf 9298276040563618513076) (lf 8929043885775664726162) (lf 8929043885775664726162))) (node (node (lf 13624270987) (lf 1876173) (lf 3391835) (lf 13624270987)) (node (lf 1400995) (lf 1540278906820018198) (lf 1335392) (lf 1400995)) (node (lf 15906218125) (lf 129207784521898) (lf 16108003440) (lf 15906218125)) (node (lf 1396146124410372118) (lf 2072701) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 7674638256168252850312) (lf 15638143177) (lf 3539307) (lf 7674638256168252850312)) (node (lf 100617059377319) (lf 1585320401323098192) (lf 12214550582) (lf 100617059377319)) (node (lf 35737416622097) (lf 7584194609) (lf 138554706460786) (lf 35737416622097)) (node (lf 136902151184565) (lf 925793) (lf 136902151184565) (lf 136902151184565))) (node (node (lf 3691192343) (lf 15906480269) (lf 9664462864) (lf 3691192343)) (node (lf 12416589993) (lf 1612345848116297766) (lf 12885688384) (lf 12416589993)) (node (lf 8855234388183685070992) (lf 134156727894194) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 68723570860061) (lf 3440927) (lf 68723570860061) (lf 68723570860061)))) (node (node (node (lf 11208417415) (lf 106115490054304) (lf 3506491) (lf 11208417415)) (node (lf 8117414157133615890572) (lf 5704933397) (lf 128653330300956) (lf 8117414157133615890572)) (node (lf 6862972516324592599178) (lf 8855486620552901755048) (lf 16643981402) (lf 6862972516324592599178)) (node (lf 7852204085) (lf 8121131065) (lf 7852204085) (lf 7852204085))) (node (node (lf 918820095555379338) (lf 56630687883271) (lf 3375457) (lf 918820095555379338)) (node (lf 1482915) (lf 66526426882073) (lf 16107462768) (lf 1482915)) (node (lf 1360113478899417102) (lf 132507057873101) (lf 16912449637) (lf 1360113478899417102)) (node (lf 101167352135846) (lf 139104127525053) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 10134659219) (lf 58829979607051) (lf 3424627) (lf 10134659219)) (node (lf 100617059360903) (lf 1053968771944571042) (lf 136351656640566) (lf 100617059360903)) (node (lf 132503030849709) (lf 132506990739664) (lf 132503030849709) (lf 132503030849709)) (node (lf 1531963) (lf 3195139) (lf 1531963) (lf 1531963))) (node (node (lf 10134634630) (lf 1663119) (lf 138548129792016) (lf 10134634630)) (node (lf 8560118009301034123400) (lf 127008828350631) (lf 128655746220096) (lf 8560118009301034123400)) (node (lf 32439284424723) (lf 2007157) (lf 32439284424723) (lf 32439284424723)) (node (lf 139101174472891) (lf 3178789) (lf 139101174472891) (lf 139101174472891))))) (node (node (node (node (lf 1335431) (lf 139101174472885) (lf 3457327) (lf 1335431)) (node (lf 6107144219) (lf 16174948553) (lf 786456) (lf 6107144219)) (node (lf 58827026554891) (lf 1908841) (lf 786499) (lf 58827026554891)) (node (lf 133602945179827) (lf 139104664576213) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 110512261177481) (lf 680003) (lf 3162439) (lf 110512261177481)) (node (lf 10805805200) (lf 16443449557) (lf 12215148598) (lf 10805805200)) (node (lf 12684992683) (lf 1630361895557480490) (lf 15704342624) (lf 12684992683)) (node (lf 16443187381) (lf 136905641107641) (lf 16443187381) (lf 16443187381))) (node (node (lf 11745239183) (lf 7047028807) (lf 3506535) (lf 11745239183)) (node (lf 1876141) (lf 1558296054712582170) (lf 11677728814) (lf 1876141)) (node (lf 97318524477583) (lf 139104396091565) (lf 131957099724906) (lf 97318524477583)) (node (lf 31339772715033) (lf 1024121) (lf 31339772715033) (lf 31339772715033))) (node (node (lf 14161240211) (lf 14027432139) (lf 3449251) (lf 14161240211)) (node (lf 1384489) (lf 893029) (lf 15369453626) (lf 1384489)) (node (lf 132504104607919) (lf 1990771) (lf 132504104607919) (lf 132504104607919)) (node (lf 103916399648939) (lf 3547567) (lf 103916399648939) (lf 103916399648939)))) (node (node (node (lf 89070240874630) (lf 139100905971869) (lf 3424567) (lf 89070240874630)) (node (lf 1286173) (lf 1080978823225868432) (lf 16912449560) (lf 1286173)) (node (lf 129204361732267) (lf 132506789404841) (lf 786518) (lf 129204361732267)) (node (lf 133603213598867) (lf 136905641074869) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 13624254603) (lf 1745097) (lf 3473751) (lf 13624254603)) (node (lf 417827) (lf 1540279456911474758) (lf 1335363) (lf 417827)) (node (lf 11879686285) (lf 129758144512202) (lf 16912449632) (lf 11879686285)) (node (lf 1396146674501828646) (lf 136905573990584) (lf 1396146674501828646) (lf 1396146674501828646))) (node (node (lf 88520417992845) (lf 14564270279) (lf 3391851) (lf 88520417992845)) (node (lf 30239724216359) (lf 139103053717661) (lf 138550143057966) (lf 30239724216359)) (node (lf 96768768655502) (lf 9298226494919463764140) (lf 136355548954736) (lf 96768768655502)) (node (lf 106115288719529) (lf 991345) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 116558702747794) (lf 14832771277) (lf 3383707) (lf 116558702747794)) (node (lf 11879653543) (lf 1941733) (lf 12885450816) (lf 11879653543)) (node (lf 132504104607913) (lf 1666395090623021106) (lf 132504104607913) (lf 132504104607913)) (node (lf 103366643761306) (lf 3490073) (lf 103366643761306) (lf 103366643761306)))) (node (node (node (lf 10134560903) (lf 106115557171361) (lf 3391803) (lf 10134560903)) (node (lf 8117414157133615939732) (lf 50033618214931) (lf 10469720092) (lf 8117414157133615939732)) (node (lf 129205167055019) (lf 136905372803241) (lf 16912449622) (lf 129205167055019)) (node (lf 8929061900174174208146) (lf 9150688575524852891828) (lf 8929061900174174208146) (lf 8929061900174174208146))) (node (node (lf 11476885643) (lf 1876181) (lf 3490139) (lf 11476885643)) (node (lf 1466531) (lf 1777753) (lf 1335397) (lf 1466531)) (node (lf 8707709976289488486540) (lf 1941613) (lf 16242221170) (lf 8707709976289488486540)) (node (lf 101717107957927) (lf 139104664527069) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 5570207763) (lf 14564270217) (lf 3342701) (lf 5570207763)) (node (lf 127005338443943) (lf 1859683) (lf 12214599734) (lf 127005338443943)) (node (lf 62126769446959) (lf 132507057856721) (lf 138555109113976) (lf 62126769446959)) (node (lf 136902151184553) (lf 925761) (lf 136902151184553) (lf 136902151184553))) (node (node (lf 5838675991) (lf 1712331) (lf 15369109520) (lf 5838675991)) (node (lf 15637815465) (lf 1612345848116068390) (lf 12885729344) (lf 15637815465)) (node (lf 1466419) (lf 134156727763122) (lf 1466419) (lf 1466419)) (node (lf 106115557187765) (lf 3473695) (lf 106115557187765) (lf 106115557187765)))) (node (node (node (lf 13355901063) (lf 106115489988768) (lf 3522875) (lf 13355901063)) (node (lf 19193348118) (lf 14564368595) (lf 131951865233436) (lf 19193348118)) (node (lf 8633859947400709554314) (lf 9150666052578913616040) (lf 16912449626) (lf 8633859947400709554314)) (node (lf 12416622771) (lf 8121032761) (lf 12416622771) (lf 12416622771))) (node (node (lf 918828891648401546) (lf 12027736542807803314182) (lf 3514795) (lf 918828891648401546)) (node (lf 1417385) (lf 66526963769369) (lf 16241680498) (lf 1417385)) (node (lf 1360113478899384334) (lf 132507057873069) (lf 16913309820) (lf 1360113478899384334)) (node (lf 101167352135830) (lf 139104597410012) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 10403094675) (lf 15772262603) (lf 3473779) (lf 10403094675)) (node (lf 127005875364007) (lf 1089997568963535010) (lf 138550679928886) (lf 127005875364007)) (node (lf 106114751783081) (lf 132506990739632) (lf 106114751783081) (lf 106114751783081)) (node (lf 1414163272303001642) (lf 3350935) (lf 1414163272303001642) (lf 1414163272303001642))) (node (node (lf 10330573028832560988180) (lf 114362766901390) (lf 12214255640) (lf 10330573028832560988180)) (node (lf 1400875) (lf 127558852821190) (lf 131954281152576) (lf 1400875)) (node (lf 63225878470707) (lf 112434676557187076642734132) (lf 63225878470707) (lf 63225878470707)) (node (lf 139100906021045) (lf 3195173) (lf 139100906021045) (lf 139100906021045))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x56623a8159098d 0xfc22acc2510471 0x119c20243f188de 0x1576045809e8ab7) (w 0x11122afc3f10879 0xafc241456187c6 0xa141448238857f 0xa261f383fa850b)) (q (w 0x4ea1fdc11702a1 0xaf4243456381a6 0x101c22c83f68acb 0x15a604580a08acf) (w 0x3a2b5c1050279 0xcca2b6c0b7031e 0x28201ac14d006a 0x67c0c8456f8ace))) (q (q (w 0x49c09583c08ae3 0x15d619d835c8ae7 0xcba2bbc38106ed 0x7ec27645798676) (w 0x80c270457b8a0a 0x882101c57b041a 0xf84207457b82de 0x15f61f2841c87c3)) (q (w 0xfcc2bfc46d082d 0x15f62be84368b03 0x160e27083d909c9 0x3a1e6c3cd0a5d) (w 0x12b400744b18962 0x12d625a800e895b 0x101a254c4a9001d 0xf94209458587c6)))) (q (q (q (w 0x16261fc81b30b0f 0x162e17782f1077d 0xfd4216c4670859 0x10a22c7c2b30b1b) (w 0xf841fa442988de 0x129e253800e88df 0x87a205c3e70815 0xfe22c8c20b02b6)) (q (w 0x3dc1d643e587ca 0x164e0ad80ca87f3 0x165617782f10781 0x130e29f84c30195) (w 0xf7e05d83df0801 0x164a200c381075d 0x4940f5453f82be 0x7b22c9c1f90436))) (q (q (w 0xdc0f5459783fa 0x59c10d459983da 0x16762bf840c8b37 0xdd22cfc1b503c2) (w 0xb6c19845a18702 0x169623684348b47 0x1446289830b0a21 0xf1e1e583c70a59)) (q (w 0x169e1e783d50a59 0x140e27a83d10a05 0x140c1ec83d30a59 0x135c1e884dc87a7) (w 0x103e2ad840e89bb 0x140e05980b70379 0x101c1f183f70145 0x156e0d081bc880f))))) (q (q (q (q (w 0x14fa2d4c58f0145 0x140e28180df0ab6 0x3a29fc0df0605 0xb6429344a5894a) (w 0x14941e885428ab7 0x101e203813e8b57 0x153a071c0b301c5 0x153e2d3852907a2)) (q (w 0x16b60fb818303d5 0x16be17682f10759 0x16c6128825506c5 0x16ce09381330665) (w 0x16d61178233051d 0x7d60fa810503c5 0x16de05f80c503b5 0x11722dcc1ed09c9))) (q (q (w 0xdac20c85bb88ce 0x16fe0bb81ea8b7b 0x7b22e0c2ef069d 0x5022e1c19f034a) (w 0x11a41ed45c5881e 0x2ec00083fd07b7 0x41e080810707fb 0x11022e3c46d08b5)) (q (w 0x49409045c98afe 0x173623684028b97 0x84c10d4417882e 0x173e05f80c102de) (w 0x174627581050999 0x5022e9c2870471 0xf9c20f45d581a6 0x2e417582de87cf)))) (q (q (q (w 0xf8e1f1841085bf 0xf0a20fc33b0661 0x6ba2ebc37d03e6 0xcec1df459d8b3a) (w 0x116e2e6845a8bb3 0x106c229c45908a5 0xf140d483be88b3 0x49c096814c8b9b)) (q (w 0x1776077814c8bb7 0x7821f1c3e30889 0x11b4227444582fe 0x86a2efc40d089f) (w 0xd6c1a645e1839e 0x1174233845086b7 0x178e15583c488bb 0x110a2f2c1fd0785))) (q (q (w 0x93c11c444388ce 0xec40d383988bcf 0x7b427045e98756 0x76607a81d88bd7) (w 0xbde17b83e30365 0xeac1d780f90639 0x8840d2821e87c7 0x41ed84228bdb)) (q (w 0x5f41fe43db8456 0x3d40ed417982f2 0x7ba0bec21f043a 0xe041df442383f2) (w 0xb7617582dc8bdf 0x9e06180270471 0x14161e583d90a09 0xeba2f8c2ab06e5)))))) (q (q (q (q (q (w 0x27a2f9c3ab01f2 0x11b41f945f580ee 0x94c126830288db 0x17de2c081e2849b) (w 0x28a2fcc0850bea 0xd3a2fdc1b108de 0x5bc1af434f84e6 0x17fe18583628bfb)) (q (w 0xf6a21ac46d0869 0x7aa149c2970526 0x27a14bc1a30352 0xaec2c743db810a) (w 0x542236c5f500ee 0x161c21845dd8bba 0x6c2300c1b10b0f 0x1634051460388de))) (q (q (w 0x27a303c2b10c0b 0xeaa2c7c07b0b1e 0x10fc218460986ae 0x105621084148863) (w 0x6d2210c16f0435 0xf54263460b882a 0x183e15b83b08c1b 0x9fa308c1d30761)) (q (w 0x740714245848a 0x27a309c1bd037e 0x61c1ba461580f6 0xc2c1d54617870a) (w 0x133c1e584c68c33 0x3fc12c83328c37 0x187e079831c8c3b 0xb1a310c2c10761)))) (q (q (q (w 0x109411546238116 0x109621f84368457 0x10de26683d1098d 0x8e2312c1f30435) (w 0xc2c1ae425f84be 0x6fc00e81bc8c4f 0x18ae0e883ae8c53 0x65a16ec0b905b9)) (q (w 0x2cc0704197816e 0xe4e178839281c3 0xe621cbc2f1072d 0x2e4170439985e2) (w 0x65605b819485c3 0x48208ec0b50239 0x2d408f4121816a 0x39605980e4823f))) (q (q (w 0x64a1cac2f10729 0x2dc0c84193816e 0xd36177834c8323 0xc7a18ec2ed0639) (w 0xbbc1a8431f85da 0x15c605b857086a3 0xc222e5c0b50b95 0xba41bf430985ca)) (q (w 0xce6173833886ff 0xd6a111c223047d 0x854281423f85de 0x41e056810686b7) (w 0x2113c2270525 0xffc05d400187ba 0xa4e23383ec8177 0x109a1eec43f07dd))))) (q (q (q (q (w 0x11ac00043ed88d2 0x2ee23580ba8003 0x3a115c43b0455 0x2f400740b38166) (w 0x2e605c800e817b 0x3a05ac0b5001d 0x12bc00740b7816e 0xffe25b800e87df)) (q (w 0x3a213c4b9001d 0x12f4007443b897e 0x119e248800e887f 0x3a234c4c1001d) (w 0x1c065400f8976 0x2e00580ca800f 0xb82006c00d0195 0x9c411f40cb85d6))) (q (q (w 0xb860348374847f 0x11ae0058007016d 0xb861b982e10531 0x47a248c27306c1) (w 0xa842f84037806e 0xdd4151837a895f 0xdee1c186188547 0x129225bc209043d)) (q (w 0x1296005800d000e 0xf1225cc0870be9 0x70c31244bb83fa 0x7540eb84a4897b) (w 0x70c10d44bf8992 0x6c05944c182a6 0x8ae115844c8a07 0x113615e80770c0d)))) (q (q (q (w 0x88410e812d02e9 0x5ac0fc821e8be3 0x189619f835e8c33 0xb3604382cd0589) (w 0x8e2252c4c90949 0x115a316c2cf05a2 0xa44162445787be 0x18c60b9821e8c5f)) (q (w 0x18ce1b0825306bd 0x18d605281730441 0x6c231bc1fd03dd 0x44c0f7463982ee) (w 0x18f60c681bc8c77 0x86a31fc37d0759 0x84070464183a2 0x8e2010c30105fe))) (q (q (w 0x9bc2ac40e1862a 0xc542f44559854a 0x8041e245e9845e 0x7fc1e146438686) (w 0x1940ca4645871a 0x1292323c1eb03de 0x1d404f4649871a 0x193614f82c08c97)) (q (w 0x193e11682330581 0x19461c2818906ed 0x86a329c3470781 0x3dc18e465583f2) (w 0x195e19e8238863b 0x8e21c7c38f075d 0xd0c1e046598716 0x82c10384a48cb7))))))) (q (q (q (q (q (q (w 0x197e11782d28cbb 0x872330c65d0785 0x74410e4663814a 0xa0e14185d28ccb) (w 0x6422e9c07b0ab9 0xc3c2fe46678342 0x19ae07783028cd3 0xcbc19882610239)) (q (w 0x19b6218846084c3 0xac2337c2330699 0xa541574671852a 0x1dc14a8606855f) (w 0x15f62be81e28c0f 0x6f2339c0790365 0xe8c330467582ee 0xe341e14661862e))) (q (q (w 0xd1c0b784a50cba 0x1986330835d06c6 0x8e432e82730781 0x132412a83170746) (w 0x12fc1d64677854a 0x19dc1ae83b7068e 0x13341ec84c50cc2 0x133c1ea84cb07a2)) (q (w 0xd1432c46618796 0xc5c32e83c50786 0xeca32cc4c9062a 0x5bc25f84a5071a) (w 0x19de1ae8363068e 0xd841e0816b0c91 0x12fc10d46498cba 0x1974324834706b2)))) (q (q (q (w 0x1984324c677062e 0xf4426683d9098a 0xf2c26783d50996 0xf142fe865c8cc3) (w 0x12fc15383ac8cef 0x19dc1a283470472 0x132412885590cb2 0xf4426683d9098a)) (q (w 0xf2c26783d50996 0xaac11c44cd8cc2 0x196432e826f0782 0x13241298357062e) (w 0x12941c683c08993 0xd7c2fe816b0cba 0x19661dc821a899f 0x12fc252838d0759))) (q (q (w 0xeb2330c16b02de 0x19841a384bf0cb2 0xefc2ac83aa8cb3 0x19e603a85fa8cef) (w 0x197233dc3890781 0x13241e183b303ae 0x19760eb83b08767 0x131a267c659099d)) (q (w 0x4c41e044cd899a 0x192426484ce8cb3 0x13141ec84c68993 0x1834265861b0992) (w 0x86a21bc437099a 0xa9c1cc44c982a6 0xc8a266c3ad0997 0x22416244cf81fe))))) (q (q (q (q (w 0x186e023814c8c1b 0x1364006800b094d 0x19f60b3814a894f 0xdca253c007094d) (w 0x11fa33fc2a7053e 0x45c0f7468180ee 0x1a160ae814c8d07 0x542343c1a10785)) (q (w 0x16a22e5c14f0b96 0x6240f545a980ee 0x129e26c84a68d13 0x7b225bc169096d) (w 0x3cc07244d9831e 0x6241c283748d17 0x7bc03281ea8d1b 0x1a3e096836080cb))) (q (q (w 0x652348c3cb09bd 0x1d424346938346 0x1a5e03180b68d2b 0x54234cc0df0381) (w 0x149a34dc0b50166 0xa2c23a469d820a 0x5560ab81550a52 0x7820abc69d09c9)) (q (w 0x105c0ef459d8b3a 0x175420781b4882f 0x5fc1b6440f81a6 0x1a762d7853a8bab) (w 0x195234fc17f035d 0x113c22046a182d6 0x105e20b81408883 0x77c33ac0cd0ce9)))) (q (q (q (w 0x1a8e20583e70276 0x14aa352c0d30a49 0xd2c1e246a786ee 0x195e2d886568697) (w 0xb82354c31506b9 0xf02355c67f0702 0xbb423583430402 0x17cc1d58571033e)) (q (w 0xdcc03486ab075e 0xcd2355c38106ea 0x135a135c33104d6 0x1ec15846a58d4a) (w 0x1abe33f82e08d5b 0xcc2358c0f50759 0x185428846b3867e 0xf54297451189b6))) (q (q (w 0x11bc0d746b58792 0x33435a84db0a22 0xe405b8243060a 0x5dc35581ef0106) (w 0xcc409983350386 0x44c35983e305e6 0x15c42f9819f08d6 0xbb41ba8069075e)) (q (w 0x90e1b986af0756 0xb82179c07b0bf5 0x10ea121c243045e 0xb8629b800b000e) (w 0xf8e0af815b000d 0x139c00580070951 0x2d4059814a88df 0x140a288c00b000e)))))) (q (q (q (q (q (w 0xc60a6814b0062 0xc2237c00d08dd 0x34288403180ca 0xc601881ee8a07) (w 0xf141e082ab072d 0x2c00684ac8a23 0x1702256c4f9000e 0x14de1af836304e2)) (q (w 0x52a2e0c1a503d5 0x191a357c0f501e2 0xa8414c46b58402 0x178e2f183968533) (w 0x1ade0a8810f0b95 0x170235cc3430661 0x178c1ca45c1833e 0x178e19d835e872b))) (q (q (w 0x1aee0ea81d7000d 0x1af62e1819503d9 0x87235fc3810781 0x9cc1a646c183ee) (w 0xf0c1e081170d87 0x1b1e0d385c10d8b 0x88219ac1170669 0x19c1bb46c983ae)) (q (w 0x1b0c1e1406789b2 0x1b0e0d384d98782 0x1b1e0fb86c70439 0x1a5c00c801d029d) (w 0x1b2e0e081bd0d2f 0x18b4366c26f05a5 0x95430f46cf8556 0xec2368c3ad075e)))) (q (q (q (w 0xe64153822f0c3e 0xcc090461f8da2 0x2fc35786d3829e 0x86a357c0f501e2) (w 0x1b3c1e246d583fa 0xc2c1af46cf8782 0x1b660eb86d48daf 0xeb236dc33b0781)) (q (w 0xa2c05346dd83ae 0xc8a370c3610dbf 0x74432a46e3820a 0x14bc1e885568dcb) (w 0xf3427a43c7878e 0x157c16a43cd8a0a 0x141615d82cb0972 0xc7a2abc1d10379))) (q (q (w 0x7441d8455f84a6 0xae615c85648dcf 0xae424682bb0a59 0x145415f850e8573) (w 0xcc0a542b98572 0x6f403181968067 0x46401a42bf8382 0xce019814e806b)) (q (w 0x195a08cc275007d 0xec429b83ad054e 0x19c4336836e8acb 0x3cc0a74657852a) (w 0xc5c29b466d81ee 0x2c006800e8dd3 0x75c0ea85330d76 0xadc1d882b88d77))))) (q (q (q (q (w 0xb7406b85028dd7 0xb041d546ed85d6 0x8c4178823705da 0x5bc0b584a6846f) (w 0xbe01780408757 0x8fa269c68109a5 0xbbc1a7423f8262 0x11ae006846a869f)) (q (w 0x17a2340c2870d51 0x31436342318462 0x1b1e2d786d08bd3 0x19a368c0bf0dd1) (w 0x59c3304067831e 0xece1d98648831f 0x11ba1a6c12b0699 0xea41af446f89ce))) (q (q (w 0x198616c82f48c93 0x12922dbc5b70435 0xd8417681330a06 0x81c10d46ef86c6) (w 0x4ac09046f18396 0x86a379c14b0066 0x1407146f58396 0xbbc1af40e3832e)) (q (w 0x640e0419785da 0x70406f86c68def 0x85610a83c08df3 0x1a6a37dc1a90759) (w 0x57c1f1800b001a 0x3423443e382b6 0x1a6e29d80070016 0x14ac28c86710a1d)))) (q (q (q (w 0x1bfe02380a68dfb 0x102380c091014d 0x11c029470384ea 0x1c160b586e4808f) (w 0x7b2383c06103d9 0x3142d68709806e 0x5bc2f0470b83ee 0xd841c386cc8bc3)) (q (w 0xd1c1ca86528d9b 0x2c00680b8872b 0x11aa05cc2eb000e 0x56c32a470d8306) (w 0x1c460af821a8e1f 0xe4046471383ae 0x1c3201cc06503de 0x7c238ac16902da))) (q (q (w 0x6fa0f8c1bf00c2 0x7600e80d90e1a 0xe5a06cc0c50d85 0xe5e26c85110cde) (w 0x19be1c582a5075d 0xec2361c01b0ded 0x9fa129c25304a2 0x60c1cc42418482)) (q (w 0x3740a84399831a 0x7c60c581f08def 0x1c3238bc0df0379 0x1c660df81c101b6) (w 0xc5c38dc4cd0dcd 0xeb426583b08e3b 0x1c7e0bf81b08997 0xeb436e81d50171)))))))) (q (q (q (q (q (q (q (w 0x1c860ff81ec8dbb 0x340058007001d 0x1c05a400f8a66 0x11043714533801a) (w 0x6f2220c0d305ea 0x21424b4723830a 0x1c960508569092f 0x86c1e083590759)) (q (w 0x1b8c22e836a8e4f 0x6f41d5445d85b2 0x1ca60bf845c8757 0x4ea395c30b0041) (w 0xb64069836b08b6 0x6b40bf872b084e 0x2cc05c81530756 0x12a40b584a5020a))) (q (q (w 0x2d420f800f03d6 0x34005800705c2 0xe041c680b908d6 0x166c393837d05e2) (w 0xeae10d816b0842 0xbd41b583070c7d 0xb6406985610b76 0x77c213841b0832)) (q (w 0x6b409c81050e56 0x19f425241ad82fe 0x7cc20f800f035a 0xb8405a81fd08de) (w 0x2cc05c846b0b42 0x1a74006800b000e 0xeac103820b0736 0x6b40de84a6835b)))) (q (q (q (w 0x11ac00680070166 0x82c1cd869d0016 0x12720d6c3ab040e 0x77c0f08105010a) (w 0x108639283f30afe 0x29a22dc3810759 0x5bc1d586c9041a 0xa3411c449d835a)) (q (w 0xee41c5836504a6 0xc5c0b780c30756 0xc5c24e83ad035a 0x22c24b41ad835a) (w 0xecc220846e851b 0xcdc10b850303d6 0xc1c0e884a7016a 0xb641d483a506b2))) (q (q (w 0x1c21d830b084e 0x11ac2d0800b001a 0xd1c00780b905de 0x6b40eb81d50676) (w 0x1b8c2ef81ae86cb 0x1bbc0bf83a981a6 0xcdc0e181fd08de 0xd5c1ac81d1094e)) (q (w 0x10ec185842705b2 0x1684005800d000e 0x3c05c82ef08d6 0x75c0ea833b068e) (w 0xd9410f43ab835a 0x7921b2c3ab06b2 0x12fc08286e308b2 0x12c423380890a06))))) (q (q (q (q (w 0x11bc0bf83650c5a 0x109c16c83ab03d6 0xcdc1ac83150616 0x3c05a81d1094e) (w 0x34003843b0676 0xbbc23585a10016 0x7540eb83470172 0x63c0a54365835a)) (q (w 0x1c05a80b3094a 0xbbc1a3800d0016 0xd940d681d703aa 0x5fc16c83a8831f) (w 0xeae0fe81ea8753 0x8421383a908de 0x2d41b2818f0272 0x1c00785a10876))) (q (q (w 0x2e4005846b001a 0xcdc19d8347094e 0x7440ea81c305de 0x8aa007c1ad03ae) (w 0x3ac18482650536 0xc9c1b7836b048e 0xea409d82f505f2 0x15842c282d9020a)) (q (w 0x10342e3841108a6 0x3ae069817f035e 0x4ee075841f0d75 0x168417083ab08de) (w 0x2d41ff83ef084e 0x70c1cd8353016e 0x75c05c81d1094e 0xb8205ac1ad03aa)))) (q (q (q (w 0x15c408e85a10276 0x70c1cd835303ba 0x75c05c81d1094e 0x47609c81ad03aa) (w 0x139c09dc1fd0781 0xb8c2848531023a 0x75405a800705e2 0x2d600781ad03ae)) (q (w 0x3ac35d82150bc5 0x11bc2b885a105c2 0xbb428485310276 0x2d400582f105c6) (w 0x3c0e1839b06a6 0x75c05c81d1094e 0x3205ac1ad03aa 0x7540eb80b5046e))) (q (q (w 0x74409c872b035a 0x6b40ea81d70172 0x4760cb8502816b 0x75405a84a502ce) (w 0x181a05ac1ad03ae 0x135426b847f0576 0xe941af418f85e6 0x5ac0d6820b0782)) (q (w 0x120a007c00f016a 0xbda05ac07b00ea 0x1c25a41ad81a6 0xfa0d7c00b001a) (w 0xb604e8097005a 0xc00d81210299 0x2760438492812f 0x134a04bc09701c9)))))) (q (q (q (q (q (w 0x159c2b44121816a 0x148c0d74215827a 0x1140698406835f 0x85602282148457) (w 0xa2c1b14265820a 0xb8e03d81b285c3 0x1ae2179c0850c95 0x9d41a842f78226)) (q (w 0xc9e189865c84eb 0xd961e6838d07a5 0x153c1e4838d0a5d 0x11d40b983a98a52) (w 0xece0a98407008a 0x131c0d483650436 0x6fc03981bd019a 0x14621f7c1a70346))) (q (q (w 0x107c29343ff8aba 0x4f42b582d701fe 0x153c2e3858506d6 0x54c05183f307ee) (w 0x14ac0bf83650436 0x6a41be8389071a 0xfbc26b84c7034e 0x20c04585b8884f)) (q (w 0x183c37e443b8a32 0x109c1e383850616 0x4f407f81eb09ca 0x34c21685850a4a) (w 0x18541d983f507ee 0x135c0d1843b0a1e 0x11d4022815307de 0x69c10d83a902e6)))) (q (q (q (w 0x135c34a84c70352 0x17521d4c36507de 0xa0c2ba43b3852a 0x6dc0a543938726) (w 0x15f416341b783d6 0x22c02280a087df 0x109e18583ac8143 0x143a1bdc2b706f5)) (q (w 0x3340a5443b8796 0xe140ea83ae8883 0x6840cf859a88b3 0x120e18785e288ff) (w 0xd1c1e286330c59 0x16943178376892f 0x129600d868a893b 0x22c2ae849d07e5))) (q (q (w 0x13c41ec850e893b 0x110607f8440894f 0xf0a165c2cb0c19 0x69c1e144a98702) (w 0x3e42f186ae8963 0x12c6258821a897f 0x131e28a83d10a1d 0x143c00783d50a25)) (q (w 0x129c21d8517098e 0xbe412383088877 0x5cc170424785ea 0x129e0ea821c8613) (w 0x1aaa263c38b0505 0xc4c36e44d385b6 0x646034819089ab 0xd82273c3870785))))) (q (q (q (q (w 0x159c09e45098676 0x49409883328a63 0xd8c1a480e08ad3 0xcc34b40e186c2) (w 0xd2606f8699037a 0x15f636381a30c3d 0xf022dcc27b029d 0x58c25f45d5834a)) (q (w 0x17560d385d4897f 0x1b3a019c0330d95 0x18361b085df8c66 0x100422d82550639) (w 0x78c30e82c6863b 0xce622b83388c1f 0x9fa22bc30f05c1 0xe3426c461d84b2))) (q (q (w 0x6840d281bc8c3f 0x15962b2835e8c5f 0xca08cc1190135 0x159c0a0463f81ba) (w 0x4ac0f745678146 0x19f6025814e8c97 0x180e03d86030c29 0x1592345c2890c29)) (q (w 0x4b436b4695862e 0x12c0a846978266 0x1a560b786948097 0x1a6632a81250845) (w 0xb021e4c3c90a51 0xebc1d682a504aa 0x1abe18d8238854b 0xa2c18b817106c5)))) (q (q (q (w 0x1ace08986b28d73 0x5860b080d5029d 0xcba299c00b0a65 0x1634338425f84be) (w 0x1b2e02284788d77 0x7fe10081ff035d 0x654004811f00c9 0x1b8e38481ea8dbb)) (q (w 0x192a31dc2010c75 0x177c070464b8402 0x7bc32981250716 0x6f22efc2010c96) (w 0x1c005864b8166 0x1c2606d82be8ddf 0x184a393c30b0761 0x14046472d8e1a))) (q (q (w 0x68c235472f8006 0x844168834a8e63 0x100407982be85a3 0x11ac377434b8762) (w 0x192e05b864a8803 0x115a2e8c5d10a91 0x17140da417182e2 0x77c33a814088af)) (q (w 0x1c00684668b8b 0x3421f44678016 0x98233ac00b000e 0x15c2377c331024e) (w 0x1cce1b9837500d2 0x6461b9819106e9 0x97e11c834104bd 0xeb239ac1770369))))))) (q (q (q (q (q (q (w 0x1cd40f54385870a 0xbde17b84ac8e6b 0x198239bc1250a65 0x82c1ca473981a6) (w 0x151c0078548872b 0x5ac05c45498a96 0x82c10380b88e77 0x82c103869a8e7b)) (q (w 0x6840d483748e7f 0xf541e585508e83 0x13a408285468e87 0x100600684008e8b) (w 0xfcc2bf81050b89 0x105a2e2c3f70b0a 0x13242b54417820a 0xfdc2e2858503e6))) (q (q (w 0x13260b5821a87ef 0x15ae1c682a50785 0x36c189845b057d 0x1d1e19d86688b8b) (w 0xf1229ac5350ce9 0x1b341e246758122 0x1d2629983aa8d9b 0x185c0c382db0c25)) (q (w 0x10e4144809e85b7 0x3dc31e871a8c2f 0x18f60e780c101de 0x1c22bdc1cf0af5) (w 0x1c604a8099055a 0x198a04ac69d08d5 0x11ac2d04099841a 0x1c6e02286068cc7)))) (q (q (q (w 0x9821cac0c50729 0x1c2416f474b8676 0x22c28f47098182 0x29425b474d89da) (w 0x13b4082854a896f 0x16bc382872c8a97 0x60c385472d83a2 0x73c060871c8e17)) (q (w 0x132610584c88e3b 0x136210ac21508f5 0x82c32d46598cb2 0x1d3e1c086c68cb7) (w 0x6f430980ef0435 0x704077870c8ea3 0x7f42ca86d5037e 0x5bc18785368ea7))) (q (q (w 0x22c0f04537817e 0x5d609881748eab 0x21e249808709c5 0xafa249c30b0dcd) (w 0x4f2071c61301c6 0x126c233413d8ade 0x126e09a870288cf 0x36209ac13504e9)) (q (w 0x3c1ca40d9834a 0xe56031870684eb 0x177a271c00f0e39 0x74c1a5456f818e) (w 0x17160e985c48697 0xe4a173c2e70671 0x2bc0bc433985e2 0x38606380e0815f))))) (q (q (q (q (w 0x125a0bcc5af0af9 0x3c34a4393818e 0x15960cb8564892f 0x17121a5c0c10695) (w 0x8441c9457d8182 0x125e06184968727 0x47a2e2c46b0e91 0x2cc2ab45df824a)) (q (w 0x254003800b001a 0x16bc1cd81f70c7a 0x2da005c12d03a2 0x2142fa40958316) (w 0x59c2f6811c8167 0x86a08ec57b086e 0x52a2f6c20902b6 0xf94050463d8da6))) (q (q (w 0x6f40a181ea8143 0x1b4e08585328d2b 0x1d2a34ac70d0d29 0x1a1a373c41f024e) (w 0x3bc36846878346 0x1b46395830b0602 0xcbe17582ef065d 0x10d4381c08b0589)) (q (w 0x5bc36444358aba 0x124613784908d93 0x82383c2690ad2 0xbb617580c305da) (w 0x18ca2c4c589013d 0x8b432f471d8676 0xf541ec84fe8cbf 0x6bc1e8869a89ff)))) (q (q (q (w 0x1d260b7816b0e57 0x4142e883d10a4d 0x14623abc1dd086e 0x1c0a3acc51d07a2) (w 0x1d42c44703884a 0x1d7626a82dc8eb7 0x1d7e2a080d309b5 0xf263a183c90a5d)) (q (w 0x198a3a1c0f50639 0xc5c1ae46638172 0x6600c86f68ec3 0xf2c2a6800f0aa9) (w 0xc5c32e454d87aa 0xe3e0ea838e8cbb 0xc5c0eb84cd0cb9 0xac2266c00f0182))) (q (q (w 0x5ac07046018c02 0xfbe04483ee81c3 0x1cb430981a101c5 0x6e00d80e48def) (w 0x18ac30981a301c5 0xb12072c1d10926 0x140a249c3f30b4a 0x532396c1d703aa)) (q (w 0x272252c14b094a 0xe5204ec09f0aba 0x7403e800d03ee 0x16bc38681bf0aae) (w 0x760e8870509c6 0x1b540fe81d50c8d 0x7542ca86d289c7 0x1b540fe86d909c6)))))) (q (q (q (q (q (w 0x14c01d80a889c7 0x14c629880a28077 0x2403e46d3808a 0xcb4065470d8006) (w 0x1a3a3b1c27f060a 0xec02a468f868e 0x15612b80288077 0x50e0a281430ec5)) (q (w 0x5161e8854d0aa5 0x1260258049016d 0x13ea05bc01900f9 0x74c0df425785b2) (w 0x13fc21383d28aa7 0x12b40ae80e28ec7 0x189c1ae8317074a 0x94a071c38d06c2))) (q (q (w 0x13e4367863303b2 0xb9a0ecc3c1071a 0x71624081c5038e 0x13fc27c828301c5) (w 0xf041c586bf09ea 0xa0a071c3d3079a 0x71e1e0838b09f2 0x189c3b082df05ed)) (q (w 0xf041c686bf038e 0xb1414a84f0838f 0x5dc1b58461084a 0x4942b781eb0106) (w 0xc5c16c84ad09e6 0xd84313835d09f6 0xe341be86bf0a02 0x13f41e282c90782)))) (q (q (q (w 0x13d427f80e3038e 0x13e414183d3079a 0xf041c584f509fe 0x1ca2071c3d3079a) (w 0x13f427080eb038a 0x5743838647086e 0x12b41318123024a 0x1aa427d83170472)) (q (w 0x7641b0862706ba 0xe341c580e309a2 0xf041e2850106fa 0xed41e9839b0d7e) (w 0x12ac27b84f9079a 0x13d427f83d509de 0x17342ac83ae81c7 0x19da075c1a9034a))) (q (q (w 0xf341e98317098e 0x48e27a84ff09f2 0x13cc240850509e1 0x84424a84f50502) (w 0x12b20aec3cd01c6 0xf4c075815d0246 0x48e07184f9079a 0x6a40d282a50b99)) (q (w 0xd743478317095a 0x13d427f80e30246 0x1a9a071c3cd07a6 0xa92091c291052a) (w 0xefc34781af034a 0xd7418b83cd0782 0x38c1ec83d70a52 0xa2425c415d87a6))))) (q (q (q (q (w 0x143c14a836908c6 0x149c24382d90a32 0x494168826b0932 0x6bc11c82df0a56) (w 0xdf41c6838b0702 0x1aa4292831702ba 0xf4c1b0862706ba 0xf5c2948523079a)) (q (w 0x9920aec0e307b2 0x1a14293843702aa 0xa2c13d85b308ea 0x7fc2b9858304ee) (w 0xe2c07585f3035e 0xf4c32f82d30d9e 0x14641eb8529079a 0xf64291855904de))) (q (q (w 0xefa0e2c15d01c6 0x1b3c10881c5098e 0xf4c1eb85290d02 0x38c1ec8523079a) (w 0xe2c31041c582ba 0xc5c1af867701ea 0x1b3c07581c5035e 0x148c1e683d30d02)) (q (w 0xf640ae83d70a52 0x55411540e381c6 0x53c18184370a4a 0xb8413d827908ea) (w 0x3c40e984d700f2 0x143c24381a5035e 0x18241d685590786 0x8fc1a382ef07a6)))) (q (q (q (w 0x38c1ab83cd0676 0x131c27a83d70a52 0xf5c29482ef07a6 0x3ae1e680e309ea) (w 0x55618b86b106c5 0x14ac21b86eb0e35 0xe0423a816301ea 0xc5c0aa86b906c6)) (q (w 0x57628c850f090e 0x83c04e858d0df9 0xb741e186450e82 0xebc21382a5056e) (w 0x121c28780770a32 0x20c24985f4813b 0xb2421a84e50e42 0x6940cf83c30246))) (q (q (w 0x5740d78365013a 0x121c287851900ee 0x14a41a3833b01d6 0xf341e984f507ae) (w 0x92c113409d81c6 0x20416a825b04ba 0xa4c21e82c7058a 0xfd41f880150b4a)) (q (w 0x17d42c4846d07e6 0x17aa00ac2bb00ea 0x13dc00a80830116 0x13fc19d84fd0956) (w 0x2741ec83cd01c6 0xb2404e83d909e6 0x70c27883cd0786 0x7342688481033e))))))))) (q (q (q (q (q (q (q (q (w 0x69404e83d907a6 0xa24059401586ca 0x13cc14a82cb0872 0x83c2708501092a) (w 0x8e41e186450cfe 0xb742788481054a 0xebc1d68763062a 0xbbc1e98365002a)) (q (w 0x38c27f833b068a 0x5604e83d9079a 0x8ec0d885870565 0xddc075c30302ee) (w 0x8e433f829f05ba 0x17cc26885b100f2 0x70c07a80f103a6 0xd14177845b0702))) (q (q (w 0x5425683170676 0xf6407183cd068e 0x27415d83d309fe 0xaa4101802c82bb) (w 0xb542f984950592 0xe2c03b84b90aba 0xa0435c82830156 0xd1417783b507a6)) (q (w 0x13fc1a38015095a 0x10cc14480e3079a 0x14041578429087a 0x27415d83d902ba) (w 0xda41808256805b 0x5541b1837d01de 0xabc21585c7005a 0x54256831709fa)))) (q (q (q (w 0x32c15d83d3068e 0xf3407184ff0676 0xf640ae8501052a 0x133c2ee402d813a) (w 0x11421784c508a6 0x1dc30386710086 0x13ec35c82d908e6 0x32c016823b05fe)) (q (w 0xaec279815d0a02 0xc5c19d84fd066e 0xf341a38015095a 0x13c41e984ff01c6) (w 0xf64240809d07b2 0x6941e14015813a 0x1dc35d85f4805b 0x11d41328526813b))) (q (q (w 0x144c14a851a81c7 0x5762e0864682ab 0x121a0e2c17703c9 0x5fc30041c78e36) (w 0x76619d86ce839b 0xdda0ffc3e3029d 0x1c42101c1a90342 0x1a5410d420f839e)) (q (w 0x3240fb870f041e 0x89e14583608423 0x1bea11fc30f06c5 0x56c01841a5834a) (w 0xe12125c10b03f2 0x1d3c0a5425783aa 0x53400d814a84b7 0x57409585108037))))) (q (q (q (q (w 0x4c435f815c84bb 0x31430f4263824a 0x9ae2ea851084cb 0xda137c297084d) (w 0x17542e085c30676 0xddc0338298806f 0x3d439b40678bca 0x137a13cc21f043a)) (q (w 0x3641cb427b801e 0x4cc1de834e81b3 0xf1c13a854e8513 0x72423d4297802a) (w 0x2c110429988e2 0x92005c1d10cca 0x72c108402581d2 0x42c0fc81b681d3))) (q (q (w 0x142a0dbc70f02b6 0x84611282290642 0x8e4013825100a5 0x47c3728194804f) (w 0x6560f781ed0bbe 0x89628480f70ae9 0x101a09ec0450279 0x197c1e24229808a)) (q (w 0xfc1a680ab00e2 0x132c15382c1045a 0x3dc0b183b1075a 0x79c0f4810b02c2) (w 0x18fc0ff80190e6e 0x60c0c5818d07f6 0x16bc04a86c30376 0xf5423c40198372)))) (q (q (q (w 0x1c60228475007f 0x15341ea815506d9 0xfd42e3842d0dfa 0x3c03880a307e6) (w 0xadc00a80ab886e 0x5b400a415586fa 0x9541d680fd02aa 0x14404880a881fb)) (q (w 0x4c409781ef078a 0xee100803b0e6e 0x60c01d87150da9 0x5d433a80a68077) (w 0x3c34c86d50be2 0xec00a80518402 0x132c07e803b800e 0x1cc0c6817704aa))) (q (q (w 0x16bc00b86c30376 0x2540dc82530032 0xc6c01d40a98306 0x2a41d783b10732) (w 0x642d780170d86 0x25411781b904a6 0x156c29240178306 0x1bac07b81748077)) (q (w 0xdf404880ab0976 0x199438a8659011a 0xf240fe86d5032a 0x62c0bb8015003a) (w 0x6e42d780730306 0x5200cc18d0032 0x97c337838b0bca 0x52054c2df0b5e)))))) (q (q (q (q (q (w 0x14bc1ea8551003a 0x640dc80170152 0x1acc003401d831a 0xed426583c9062e) (w 0x16bc0c18019003a 0x63404a82df0372 0x18ec316808c800f 0x195c28c40198c86)) (q (w 0xf2200ec52b0a1e 0x32c05c830b0032 0x1c18283030626 0x62c0c685af002e) (w 0x7c0dd81b90306 0x9b40174007812a 0x14c094811e802f 0x1c001807c8033))) (q (q (w 0xec00e40078316 0xc5c265401d8a56 0x1c640bc402f83a6 0x25617d84ca811b) (w 0x74c017808d0381 0x1c0c1818d08d6 0xf1c38283c8805f 0x6340e88296811b)) (q (w 0x1c5402885108153 0x63405486550262 0x7e406380bf0306 0x153a028c08d036e) (w 0x73c2f08753000e 0x60c0fe859508d6 0x1dc287400780a2 0x2a600383c6811b)))) (q (q (q (w 0xe6c0e8869d005d 0x1e02880070152 0xbe07480d50801 0x1c2c08d83950179) (w 0xbc20085ad03ee 0x1460e8839b0d3a 0x3fc01380430acd 0x29c11681f10082)) (q (w 0x7ec160807d0e1a 0x18441d687510706 0x3cc06d80ef0996 0x2c21b80510182) (w 0x6fc03980cd0c52 0xe6c34e8593005e 0x2e0e880070aae 0xe5421f83d50969))) (q (q (w 0x2c0fe800f0b32 0x1c0e881bf0c52 0x12d41e884688017 0x6fc0058599072a) (w 0xf1a017c0070c52 0xbe005802f03fa 0x2c29d83d10a45 0x73c0e5872a80a3)) (q (w 0x153c30683c68153 0x7e40f581250256 0xbc00380510152 0x73c01940078016) (w 0x462005c15f01aa 0x18402e81ab076e 0x192c0c281bf014e 0xce1a3854e805f))))) (q (q (q (q (w 0x153c1c9849105a5 0xcc1e083c50556 0x1cfa019c15b0416 0x166c2a740518016) (w 0x144107869b0396 0xce1e383d10066 0x176c11085ed0dfd 0x1460ad864103a2)) (q (w 0x1b34329405d8a9e 0xa5c1058393068e 0x14402e80ab878e 0x59c370405182b6) (w 0x14409c86c7023a 0x6a438b83c700bb 0x81c10281a10c5e 0x14400581af0396))) (q (q (w 0xf041c685a6817b 0x2f42cd85290792 0x14400581af0396 0x31e37883c8817b) (w 0xd4409a82730135 0x1f4017806d00c2 0x712017c70d014e 0x374025862901fe)) (q (w 0x31c10c802e8097 0x1464045804b017a 0x1cc1ff83f30afe 0x14400581af0396) (w 0xb32017c00709ca 0x6a429784990246 0x11fc2cd86f1040a 0x1464287802f02ce)))) (q (q (q (w 0x14400581af0396 0x1cc1ff83f30b4a 0x186a017c00709ca 0xfcc2bf81e301fe) (w 0x12640f9808507b6 0xbc0b280a50436 0x6bc0e5800709ca 0xbe03980510016)) (q (w 0xd6c36383cf0a59 0x874294862f0352 0x148c09c811d0442 0x14400581af0396) (w 0x14a437c85a68097 0xbc0df847f0346 0x2c0d781cb0096 0x1be4019402f80a2))) (q (q (w 0xbc0df847f0346 0xcc017404b8396 0xce0b383c8805f 0x72c10c802f0ad6) (w 0x1741ab804680c3 0x1c3411980410d8e 0xc5402a82c1014e 0xbc0d286c70c56)) (q (w 0x18fc02580c100a2 0x86c0d4862f040a 0x90202ac1cb00c2 0x50a02ec31f0abe) (w 0x18ac18882c10b6a 0x14fc182832d00ba 0x2dc361801f0b96 0x304003807d0e1a))))))) (q (q (q (q (q (q (w 0x61c0d181670e46 0xd240b2804b0e2e 0x7e0e5805501be 0x6a41ad86c7005d) (w 0x474110821d0c5e 0x4e406481cb003e 0x8dc200401f80a2 0x2c00f805103a2)) (q (w 0x125c1e4400b805e 0x7441cd869d0802 0x3bc3a182be803f 0x16043aa402f8afa) (w 0x143c24c85190166 0x122a025c4e5090e 0x144c28d849f0a0a 0x14c140804b07aa))) (q (q (w 0x3ec36185ef0936 0x1c3403e80a7054a 0x5dc031838108b6 0x8842ab81c1057e) (w 0xbc10d820d03e6 0xe6c34e8401001e 0x12e00f81d1000e 0x144c28d86070915)) (q (w 0x14aa028c3d50a9a 0x121c28785190c0e 0x104013804300a2 0xe6c34e870d014e) (w 0x83411082b7001e 0xb0411681d10436 0x118a013c0070696 0xdac08283550d46)))) (q (q (q (w 0x14ac293845d0076 0x10dc27285290a4a 0x16f201dc0070016 0x1d142a381df05b2) (w 0xf542a684e90a82 0x9c2a981770076 0x15f4007800b086e 0x1c0e8821b03e6)) (q (w 0xe2c1dc87090dde 0x12c363874f06fa 0x3c2be802f0436 0x1c0058401003e) (w 0x7e0e8839b0d3a 0xf94013c08d0ab9 0x121c04581e1083a 0xbe00384e50a32))) (q (q (w 0x188c16483c50791 0x15a41f982590b4a 0x54c24380e3004e 0x2c21b84e50262) (w 0x7cc3208169000e 0x8a201dc519003e 0x252020c47502b2 0x7d429386ef0b46)) (q (w 0xf6c29783f30afe 0x82c0938133010a 0x5a425b821b0932 0x1c27284370082) (w 0x2c05f86130a52 0x6fc03981bd019a 0x7c01d802f02ee 0x4cc370402f83a2))))) (q (q (q (q (w 0x5ac110821b0412 0x7c0e8802f0077 0x7c0e8803a805f 0x146c05084088077) (w 0xafc02280cd027e 0x4c40b486bf08f2 0x13a4105864102a6 0xbc1ea803b0792)) (q (w 0x744003800b086e 0xbe2a7801f803e 0x178a01dc1730155 0x4140de852701e6) (w 0x7cc0f081e302ee 0x6bc31a821b0b9e 0xbc0b9803b0152 0x9c1f9857f0116))) (q (q (w 0x1394243801f0a32 0x9e003800b086e 0x1784053820d078d 0x9c01781af0af6) (w 0x5ac0554027803e 0xbc00f80270077 0x5bc1458508804f 0xf1c2f0820d014e)) (q (w 0xec05484010af6 0x7c01383d10a76 0x17e428a404b805e 0x834250804b0eae) (w 0x2a420085e103e6 0x14ec275848d0076 0xbc01383d1078e 0x7e0058007003e)))) (q (q (q (w 0x13ac28e85d10429 0x1462013c43707a2 0x5cc01384e501c6 0x10dc378800f02a6) (w 0x5dc0c3801c804f 0x109c3158613056e 0xea42878077078e 0x9c0e580c1090e)) (q (w 0x76003800b003e 0x11f40f981730de9 0xfdc2bf804503c6 0x1d342a585f507e6) (w 0x1524276848f0a2e 0x9c00e83d10796 0x7c0e5800b086e 0xce200ec00706a6))) (q (q (w 0xe4416f81bd05f6 0x1d2c36d83890346 0x72c0628207001e 0x9e003800b003e) (w 0x145a017c0c105b5 0x3942aa82b7013a 0x123c28f874d005e 0x72c06083cb078e)) (q (w 0x2c00e8027003e 0xd6437a404b800e 0xeb416f86f704c2 0x314060802f084e) (w 0x12c1d483c70396 0x9c003800b003e 0xf442724007803a 0x15aa005c5d10eae)))))) (q (q (q (q (q (w 0x72c2a783c9040e 0x14ca003c007003e 0xb0200ec0f10b86 0x109c39382a70b62) (w 0x1a1c0488038803f 0x9e0fe83ab0c6e 0x11ea017c3810cb1 0x4f201cc47507a2)) (q (w 0x31435a404b810a 0x1560a2801480a3 0x1b3a02ec38106e5 0x31401b40618b2a) (w 0x18e0968262806f 0x52036c20104b9 0x314036403b8076 0x1ce185856480db))) (q (q (w 0x1712033c1fd00cd 0x1ca03bc1fd0b2a 0x9dc19940738d2e 0x236343846a80fb) (w 0x25614685f70e49 0x21a024c04902a1 0x185c1624087851a 0xe042f9409b8592)) (q (w 0x1c7c25e8444813b 0xfd41f083f30afe 0x11142eb83b28143 0x198a054c5c70afe) (w 0x3c410d409d813a 0x88c1f683ea8157 0xa740cd802300d6 0x16c149807f0102)))) (q (q (q (w 0xaf4051844d07ea 0x4414980808047 0x19e4051802307ea 0x8e0e482bd00ea) (w 0x1b02016c1a70059 0x9c42ff405b83aa 0xb3c273406b8dae 0x2de29b873a8167)) (q (w 0x1a2205ec733075d 0x1d0c36c40c183ee 0xe0403380c108d6 0x326232837e818f) (w 0x143a00cc5df0031 0x11d428c852b038e 0xf441e5854881ab 0xf2c24c40db802a))) (q (q (w 0x37e14a81cc81bb 0xc8a071c0750ab9 0x1b4a058c0ad0162 0x129c13c40e580ea) (w 0x191c01385e881d3 0x9e0038117066a 0xd82077c71d03b1 0x18f207ec63300c2)) (q (w 0x14aa08cc0bf01e6 0x3bc284405580aa 0x46e07b866a81df 0x77a013c1fd004d) (w 0x10541f3869f0882 0x3c245411d82fe 0x47e1e883d5091a 0x11a091c3cb091e))))) (q (q (q (q (w 0xa0c1b140478052 0x69c1c381db01f2 0x92c396800700ce 0xc40f4821b0b2a) (w 0x92c396854f03fa 0x4a60fe821b0b2a 0x4a42cb867d0ad9 0x7f401881150292)) (q (w 0x1dc1c480668253 0x165400e80f103d2 0x4a40a7401d83fa 0x86c1258031003a) (w 0xe24362401d83fa 0x57c0ad80770182 0x760fe801d02ce 0xbf413f865f051d))) (q (q (w 0xb7c08b8049028e 0x7ac03280270652 0xd0434181170122 0x7f409d85e509b2) (w 0x1dc2f48165003a 0x153a013c16702be 0x57c03b8027071a 0x16e41b1402782ce)) (q (w 0x11a018c0f901e2 0x126c053872f0dbe 0x170c01680910cbe 0x86c10f803100ee) (w 0x36408a826b03fa 0x1c271815d022e 0x7f400e80270436 0x9c0858050804f)))) (q (q (q (w 0x10200ec007003a 0x9e21b83d50d4a 0x1b2c26d875f08ad 0x63a013c437004e) (w 0x197c01480190086 0x15401380a5050a 0x1c09080ff0876 0x136c1ea84d68033)) (q (w 0x9d401080188053 0x9e408980cb0222 0xe9425d82ab0b2a 0x31409585110ae6) (w 0x142cb81770386 0x144092821b0d7a 0x2fc00e800703fa 0x660918486800b))) (q (q (w 0x1d7a010c6030051 0x162411d80cd0606 0x47c1ea82bb0b1e 0xc04352402d800e) (w 0xa40168589019a 0x10dc003843b0242 0x7413a80050106 0x15cc1d281130196)) (q (w 0x70c062812b0a22 0x1c02881250436 0xe042db400583fa 0x7f40038573024a) (w 0x87c031817c805b 0x3140fe8007043a 0x12a40ba85b68063 0x2fc0fe80070976)))))))) (q (q (q (q (q (q (q (w 0x1b5426481690e02 0xb42118031003a 0x3c0104031800a 0x20c05f80c503b6) (w 0x5dc01881c30846 0x7f4002802d03d6 0x31a002c0070876 0x136426986ab0656)) (q (w 0x165400383810d7e 0x86007800503fa 0x46c2cb8177004d 0xb04053824f0122) (w 0x74090800f0762 0x3fc07b80f50556 0x1403b86d902da 0x84003864704f2))) (q (q (w 0x9e1c681fd0b2a 0x1dc36c80f507f1 0xa92016c005004e 0xb6013802d033e) (w 0xc6156805f00dd 0x29a020c1d50355 0x10403b86d902da 0x7ac07480910062)) (q (w 0x1654013802d03da 0x1462013c00503fa 0x11d2016c51b07aa 0x1b4c01f40318da6) (w 0x191432380ff0062 0x3c003843703fa 0x84003801d0242 0x1dc36c816d02a6)))) (q (q (q (w 0x8600280270c8a 0xfd407f83e10e69 0x9e06980a30ace 0x8740be80370a9d) (w 0x8400e81fd000e 0xe240c480668063 0x11e010854e807f 0x158a024c0070241)) (q (w 0x407f83e9004a 0x20c01580450c6e 0x9240088589004e 0x20415982b100ae) (w 0x16141ee843100fe 0x7240d984110826 0x12cc28384d7090e 0x7f429686a50a4a))) (q (q (w 0x10ec01082b9086e 0xf44024801d000e 0x3e401b80768003 0x7f40b983090436) (w 0x44000847a8023 0x11c0108005003a 0x9602280268003 0x150c02280230b51)) (q (w 0x134053808f004a 0xc421b81fd0002 0x7421d80210572 0x4423840018092) (w 0x42448027008a 0x11c21b800503fa 0x1372000c049003a 0x4008c0070042))))) (q (q (q (q (w 0x120c07586e28003 0x3c407c854f0047 0x7f40b6821b0386 0x5cc01b821a804b) (w 0x4840128077008e 0x740fe843b0572 0x40038021000a 0x1c6c28e40258022)) (q (w 0x114302402788f6 0xae24284710ce2 0x35401583d1004d 0x9400e843b086e) (w 0xfc02a80210572 0x70c0788022804b 0x1dc0b7830f0436 0x740fe843b004a))) (q (q (w 0xae40008011000a 0x600381210042 0x1624380790df9 0x601080010a9d) (w 0x3c3a283d502ad 0x11e2005c4370016 0xf441ea847b001e 0x10dc00586d308ea)) (q (w 0x149c1ea80da8023 0x13941e5854a803b 0x41409c80150016 0x5ec083400b803a) (w 0x6c406780d10302 0xf2c26140218366 0x1b2402d8023835e 0x9600a8619001e)))) (q (q (q (w 0x87c2e080f500ed 0x941e381fd043a 0x191a012c0150c32 0x7f4132821f005e) (w 0x2c01283c90a9e 0x9607f8015000e 0x9e00a80010791 0x7ec053402b8016)) (q (w 0x3fc33c817703d6 0x11402680150016 0x1c040464031804a 0xeac31b86d502de) (w 0x9407f853b078e 0x70c35081c9009a 0xc400a802b0016 0x14941e58544806f))) (q (q (w 0x8c069826f007f 0x86c0a9816f080e 0xdc00780a703f6 0x3fc01881c30d42) (w 0x54005802b004a 0x141a018c045009a 0x54007850d0796 0x14f41e58520806f)) (q (w 0x112c0cc80ba808f 0xb640da80ed048e 0x1b442a280d30e72 0x1c02a80cb0042) (w 0x7408080ad0272 0x3c023839b06a6 0x52010c0150056 0xc601880198032)))))) (q (q (q (q (q (w 0x70c36a81730531 0x27c1fa83e10362 0x18dc00781770106 0x1942023c0150756) (w 0x1b4401180cb06e2 0xf1c0038537084e 0x11d2024c0150d42 0x840b9804d8796)) (q (w 0x540fb868d0436 0x110c1f0802b006e 0x8c0b786e88043 0x1a8402482dd0042) (w 0x11c1e38139002a 0x3fc015800b0062 0x85c2df81b08043 0x541f080210386))) (q (q (w 0x8601280ff0016 0x5407f821703dd 0x13423e4025804a 0x1260fb8022806f) (w 0xdc0b986b90436 0x27c04180250d42 0x541e3802107ea 0xac0058031008e)) (q (w 0xf2c13d400b81fe 0x5400384d709ba 0x8405a800a8043 0x7e4024400b8056) (w 0x1a4426b4021802a 0x62012c015000e 0x10ec015c02500f2 0x10141f081b50063)))) (q (q (q (w 0xfc012856301a6 0x8c0ea81a3084e 0x5bc0a98177078e 0x1372023c01502d6) (w 0x54003800f016a 0x42024c00b008e 0x54c00080150272 0x54005804702e6)) (q (w 0xbc439840118092 0x12600883c8808f 0x191c34980090bbd 0x54003865904ca) (w 0x9940c94009805e 0x1c2a7802f0012 0x1240088139002a 0x1154345843a8013))) (q (q (w 0x12bc04382d70646 0x1b72008c2390c5a 0x54003819300da 0x2cc141402f833e) (w 0x165407c83630dbe 0x1c007802f03b6 0x86c0cf821f0272 0x10ea017c009002a)) (q (w 0x115420a81b100f2 0x1a402e82d70646 0x1afc19b80270ae2 0xa400e81c302ee) (w 0x542a78019000e 0x12400081928093 0x67c0058007005e 0xbe00480150436))))) (q (q (q (q (w 0x1872024c08503c9 0xfc0d683250476 0x114c2ff8307066e 0x10441458309044e) (w 0x10c02281b1006e 0xf2400a867900ea 0x7400c8025078e 0x2c00a821b0386)) (q (w 0x26017800902ee 0xbe01f80b5081d 0x13604381c30c05 0x11bc233804b08ed) (w 0x54c0b78173001a 0xee40c8400d802a 0x3411f82dd06c2 0x3c33381930e56))) (q (q (w 0x1c0fe820d0416 0x240d0800b002a 0x89c0998022801b 0x11401b81730d72) (w 0xe2025c015078e 0x3c00680450516 0x240d080150096 0x13941e884ea801b)) (q (w 0x240f9842080a3 0x834007805102ee 0x34004801503fa 0x34c34b803e80af) (w 0x7cc0ee84170426 0x13b202dc025078e 0xba02fc4e50796 0x2c00a80210a6e)))) (q (q (q (w 0xbe012800902ee 0x82401f85370045 0x17c20b805b01a6 0x3402b8025005e) (w 0x6840f98177002a 0x2e2006c01d0012 0xe0402e82dd09aa 0x82c333819300d2)) (q (w 0x1c2a783c903fa 0x34017c1a1002a 0x95c06540098012 0x36003830b0da2) (w 0x8ec11c837b0565 0x15e0668303049a 0x29402dc0dd0945 0x16240228085006e))) (q (q (w 0x70c00c80750ace 0x9400a821f0436 0x94069800b00be 0x64041875a80bb) (w 0x17410d81c303da 0x940698009002a 0x6403a840680bb 0x54c0b98037008a)) (q (w 0x9400a80d300ba 0x10b402b82e280bb 0x115422881c3082a 0xc8c21d8121003e) (w 0xb5c065806b066e 0x2dc176835f06c6 0x1c18586d1001a 0x12c2b3400d802a))))))) (q (q (q (q (q (w 0x3401f805d01a6 0x4e4005801d078e 0x7e012801900ea 0x16c04285f705e5) (w 0x540fb820500be 0x7c025c1f3004a 0x3401f805d0032 0x2c00e83c7004a)) (q (w 0xe441e1400d8272 0xd143958239040e 0x162c00a800f068e 0x19a42e6872a803f) (w 0xec00f8015001e 0x16ac181830f061a 0x16a406680d30476 0x10ec09082b90ace))) (q (q (w 0x2c01c80450032 0x34007800709ba 0x5cc258401f802a 0x7c00a800d040e) (w 0x5c001824480af 0x159c02180530936 0x5404c801900ea 0x3e407d85ab01a6)) (q (w 0x15c39581710632 0xc24113828b068e 0x1374005801f02e6 0x54003800d001e) (w 0x19842e481de8007 0x81c395401782fe 0x13200fc0150416 0x5cc318821b014a)))) (q (q (q (w 0x54007800709ba 0x1b4c2608678809b 0x10ec0268039008a 0x4e4371805102fe) (w 0x1d400f80090016 0xd9c13a800709ba 0x6400a800d001e 0x14e0008014809b)) (q (w 0x1d6439583890939 0x144003803b0242 0x15400a800f00a6 0xb240068009009a) (w 0xedc1b0403b8006 0x13615183750506 0x8fc19b82870021 0x7402682dd0cd2))) (q (q (w 0x1244061800709ba 0x54007805302de 0x7cc00b80508023 0x16ac03086d501a6) (w 0xd84319830701f2 0x1c26e85fd0cd2 0x5e00a816f001e 0x5bc18780ab0601)) (q (w 0x11401c404d802a 0x50439c83070612 0x1154228840b0886 0x16ac06982d90646) (w 0x7419b8289009a 0x54003800f09ba 0xec00880cb00aa 0x2c004800d0006))))) (q (q (q (q (w 0xec0088055002e 0x24005801d0006 0xf542724003801a 0xf5424c400d89d2) (w 0xf540d74011893e 0x5a40b680178a6a 0xf542a0403b802a 0x1d429840458a4a)) (q (w 0xe3401d80710032 0x19640a980030016 0x284071403b8006 0x13600a80750116) (w 0x1c7c206857f0091 0xb2024c07902fe 0x12a414882c9086a 0x29403840578aee))) (q (q (w 0x5fc02485fb0022 0x10ec03c805700aa 0x70c00c8053001a 0x5401d821f0436) (w 0xee00180090016 0x5400380030051 0x198a01dc03b0093 0x15e2d083810eba)) (q (w 0x16e1f282f30031 0x5fc0ef805d883a 0x44061805700aa 0x24005800d002e) (w 0x81c10581f30006 0x5401d820d03fa 0xc2a740098092 0xe00183c90012)))) (q (q (q (w 0x11641c782310471 0x75400b4009801e 0x1c9c2f383028017 0x9406680d3007e) (w 0x146201dc015001e 0x86a024c51f0796 0xcfc35082df0dde 0x8e4011838302d6)) (q (w 0xc2c1d283170012 0x3c0018139062a 0x1892004c01505e2 0x8a030c01502d6) (w 0x18e00a81d703aa 0xc00480610762 0x8a2004c015001e 0x5cc03c80370076))) (q (w 0x1842b2801902a6 0x241d382a70746 0x3c01280030876 0x193c004c2f1002a) (w 0x77 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16980123835),(1,1916975),(2,12618662870309621391415),(3,1581239),(4,1121531013564563503),(5,9187559518733214253224),(6,16107651130),(7,139104932995265),(8,16107405340),(10,192),(11,131953476337832),(12,24),(13,8486322025807343861928),(14,1917034),(15,139104865460392),(16,138551150207144),(17,138550546104488),(18,2064438),(19,1966267),(20,16107618358),(21,16912146455),(22,1966170),(23,131957100355763),(24,2064407),(25,138551418560687),(26,1062978716488294539),(27,16912613392),(28,16644177936),(29,1121531013564669999),(31,16913317990),(32,75264635151416730710327444),(34,16108011622),(35,134702188298408),(36,2064474),(37,1135011022093238297),(38,6493771877934648713241),(40,16644522042),(41,2072763),(42,1982578),(43,5132066197314314381377602766389420),(45,235849204031517),(46,173177041248285),(47,16912957498),(48,132506923630765),(49,138555176722604),(57,76171514199764861837574320),(62,129758144372906),(74,702594531178397710),(75,4746653355894328173782950527434919),(77,995345550931083286),(78,76473745663674070930456748),(84,8458391268877788209022059355234330),(87,2028404386284037923462673126735878),(88,199018853261347),(92,124806650757288),(94,75264635376617605148655798),(100,15053101676479338151988),(111,284753715345052498620337020950),(112,9187564032779745763501),(113,1288079525166899225),(114,2029358046731506491409),(119,9335137998015148032176),(126,1139543212715114672),(140,8634125667475641458857),(142,1072109273214080734491128037431),(203,16175112368),(257,133604757184693),(264,199027308986435),(274,1139543212648169641),(277,3800277003555106373649),(289,9187577560622870315190),(301,5132066197314535751308738464964778),(304,8707921672960638042284),(306,9335174029561348718773),(321,132506453704913),(348,2031705),(357,12765583798204147130397),(366,15705358563),(367,16242229475),(398,76473745663680668939780273),(403,1121523315305357481),(407,15772459210),(412,74962440810706743259365588),(473,111829918476942290041921591),(483,2064632),(484,2064624),(495,15089887040847405711394),(496,3449143),(498,3514655),(499,3547451),(503,27808651491857247890653213),(510,2028404384168011861222355525255174),(522,3547447),(527,1139543212648317098),(530,3514715),(531,1121530463808970936),(534,3449175),(536,3514711),(538,414381199000559638),(539,1425454),(541,86),(546,11585073225236054728730),(551,3416427),(553,3481963),(557,1139547611231748280),(575,1085473625216540847),(584,132505983885488),(594,8597218666330316988586),(596,1139547611231649980),(607,9335137971074227364009),(614,1121529364297031849),(617,9335174031210683621558),(622,16644489270),(625,626472924439766858985140256943),(641,8412526042313250930856),(679,2031856),(686,157236270161942),(688,3481959),(689,11142297321521979711530),(690,76171514199765411257778348),(699,1139547611231568050),(700,1139543212648317130),(703,3416379),(708,252231818252861462),(709,16980418780),(712,1139516820342284448),(714,16980418748),(715,1139516821147631770),(717,1085473625686343855),(718,18136064262251954405949466),(719,18136064257745605194104854),(722,3416411),(725,16644882534),(728,132505715417264),(729,129206173802669),(733,3449203),(745,1288079527045980215),(748,1139544862318485724),(753,1139543212648366256),(766,1085497268139204777),(773,1950088878576943126),(775,7018491220543442926857347916062746),(778,157236001693722),(796,1396214294534086678),(804,9187564045974489211056),(806,14564352200),(813,1139544861915488429),(814,1121528812863496361),(816,13208386729564038815782),(822,128104850071694),(823,1139547609755197624),(824,12618090910408166268950),(825,11437373169657520111641),(828,252231819058159630),(829,1139544312226742453),(847,11437499272096421175334),(850,1035927976296177703),(853,9335174031210683580598),(854,1540279456911474743),(855,9187528012779088347305),(857,1085496717980688557),(859,6862977020473640075402),(875,1121528814205984944),(877,1139544862318485692),(883,76473450479738993235148974),(886,70730536080009972552138919),(889,8744810635517526139046),(897,1932094823784398907),(905,1121502422705234089),(911,11437499272096421175318),(915,1121528813870317752),(917,136351522848936),(918,75264044855604722401665196),(926,1139535513248047272),(931,9335137998015349399721),(932,1117025211692515505),(940,2031706)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1640691,get4 s1640691 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1640691 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x94393822b007d 0x86c0a98173006e 0x3c031843b0056 0x8c0d4803b002a) (w 0x86a015c015001e 0x3841d282670b66 0x8cc00a816b00c2 0xac18b85fc806f)) (q (w 0xc004833d006e 0x18c1d64009802a 0xae00a800f0012 0x8402082a90581) (w 0x6d40bb817f00be 0x34c3388433082a 0x240318427007e 0xc5c0118315004a))) (q (q (w 0xac15b8015001e 0x11240bb860a8043 0xb5c14f82f506ee 0xc00382430582) (w 0x18c213803f01a6 0x5400780250012 0xae0158315060e 0xac02a80210091)) (q (w 0x8621d8015001e 0x8400a800f0061 0x540078063075e 0x49c03e40218012) (w 0xcfc0b583610436 0xae00a80030042 0x112420a86730875 0x122018c2d705ea)))) (q (q (q (w 0x104c1f280790aba 0x1c12180550d3e 0xc4359805f0012 0xc1c01f80d30032) (w 0xcfc0b586d700c2 0x3c0108003004a 0x10ec01581c3002a 0x540eb800a8013)) (q (w 0xecc38184608017 0x154164802d052a 0xd0c1be8381078a 0xc014820b0cb6) (w 0x400680070876 0x8600480150792 0x1ec14a809b0151 0xae2e983f30116))) (q (q (w 0x10ea018c4d30639 0xae01880550056 0x3400180210016 0x2401483c90002) (w 0x1a92018c015000e 0x1e415b859f064e 0x10941658019000a 0xa54222841d0862)) (q (w 0x10ec014836702fe 0x81c00b81f3000e 0x86c10680110112 0x34010800b0062) (w 0xb400a83c90002 0x19341bb40058012 0x11241f381e102ee 0xc1c12a80d305ea))))) (q (q (q (q (w 0x27422d804505ae 0x15426986ab0702 0x5c04480c3000a 0x7cc10682070022) (w 0xa401680310436 0x400680070006 0x8400580150792 0x39400c40058012)) (q (w 0xe40a9800709ba 0xccc07f80ef02e6 0x1b6c155823904d2 0x1d1c00f83c50b2a) (w 0xf1c2a7833b002a 0xce2004c003000a 0x1cac33d8009061a 0x3bc36d816b0556))) (q (q (w 0x1d1c00f8595078a 0xc1e3833b002a 0x1d62004c0050a9e 0x165c2d28083058e) (w 0x158c02382610806 0xb240a9816b02de 0x16541e280ef0db6 0x5400384dd0272)) (q (w 0x3fc00485ab0676 0x153c2bc8259083e 0x860018005078e 0x5401081fd0dcd) (w 0xf1c2a780030272 0xf442504021800a 0xde00280318932 0xb243ac80890c1d)))) (q (q (q (w 0xf9c0f9805300a2 0xbd422384250892 0xcec39e85fd060e 0x1374069854f0006) (w 0x16ac01082d7000e 0xf1c10680370012 0xa0a01bc015000a 0x89401b85d9070e)) (q (w 0x153c00183c70e7a 0xb7c1758015000a 0x1d2201bc0090042 0xb7c01b80ef0cf6) (w 0xcec004802105d6 0xc002854f078e 0x59c07e4003802a 0x5400184370a9e))) (q (q (w 0x14406f8054800b 0x415c837700f2 0x5400384dd0876 0x8e415087590032) (w 0xd140b381c3032e 0x1cac2cd81a708fe 0xc21b8015068e 0xd8a004c0050a9e)) (q (w 0x59c004830d050e 0x153c0018437002a 0x1cac2cd81a70786 0x10dc00a8005068e) (w 0x1bca004c54f0006 0xc21b8007012e 0x3bc0048053002a 0x10dc00a8167032e)))))) (q (q (q (q (q (w 0x153c00283470006 0x1402984be800b 0xc21b854f0b36 0x99400b4005802a) (w 0xc21b815b0e26 0x2600a8005001e 0xd9c02684e30019 0x3c0148003086e)) (q (w 0x15da010c015000e 0xfd414883e10c72 0x9c00680e3086a 0x8402a84a90592) (w 0x1c014801900ea 0x1410d81c3001e 0x3c01680150012 0x2a004c015000a))) (q (q (w 0x54002800b801e 0x24015821a8043 0x3c01680070052 0x40068015000a) (w 0x8400a8005001e 0x13c134803c8003 0xd419983c50126 0x43c1a1814d026e)) (q (w 0x24000859102b6 0x600a8003086e 0xeb433680430129 0x342a7833301fe) (w 0x8d424882690a06 0x81c106820b03e6 0xeec001843703fa 0x400a8217077a)))) (q (q (q (w 0xeb433786ae800b 0x7cc04a80508013 0x5400081fd041a 0x140c00480218086) (w 0x1419782070416 0xc21b8015042e 0x3fc13e80010776 0x341f78010804f)) (q (w 0x8340f98259005a 0x3fc00082c903fa 0x140a015c015001e 0x81c105832f0012) (w 0x85c00184370776 0xac0028001002a 0x153c33685e28057 0x4103820b0e56))) (q (q (w 0xb60018437002a 0x153a013c0270056 0x2e400480f306be 0x82c0a5833105d6) (w 0x10dc1de83bb040e 0x400a82170006 0x2a002c027000a 0x1411080010416)) (q (w 0x12fc2a74009802a 0x1411080090e56 0x81c1058003086e 0x1600a800103fa) (w 0x1d1c25280ff0041 0x1c016854f0bc6 0x82c002858b0a06 0x41038003086e))))) (q (q (q (q (w 0x16c0144009802a 0x341068011000e 0x54007800103fa 0x3fc269825a8017) (w 0x107422281e300aa 0x3400880850016 0x24007872d0052 0x7cc00380050b16)) (q (w 0x40fe820d0416 0x160018437002a 0x260b3815f002d 0x82c0018437000a) (w 0x1600a8001040e 0x82c0018009086d 0x2600a8001040e 0x40c02c819d07f9))) (q (q (w 0xdac17280130212 0xc8c058821106de 0x114c2dd866105f2 0x167c20d84190ac2) (w 0x39c0f984450b3a 0xb640bf80cd066e 0x1bcc06b85ab003a 0x7f42a7811906be)) (q (w 0x10dc0048005002a 0x2e000801f0006 0x19841cf80850941 0x54000820d0ac2) (w 0x6741ef80c88027 0x40c14d82e9073a 0x77c1b7836b015a 0xed4009841b08be)))) (q (q (q (w 0x4e16c800103e6 0xc841b782c30eb1 0x4c08e845508c6 0x7cc0bf82d90016) (w 0x33419b80e7003a 0xd7c37980d70b56 0x540fe854f0232 0xc21b8009000a)) (q (w 0xc2005c001003e 0x54000820d010a 0x8f429c80ae8027 0x40c35682b50742) (w 0x78c10882910212 0x15fc227842d06f2 0x16241f983f502ee 0x4c03d86150b3e))) (q (q (w 0x16ac00580550876 0x1bcc06686ed01ae 0x4641af83370772 0x10dc2a7801f01ce) (w 0x81c10581f30006 0x2400a800103fa 0x1112004c005003a 0x83400881f300ba)) (q (w 0x5c061805700aa 0x24007802f0416 0x540028001040e 0x240078011010a) (w 0x1600a8001041a 0x1c26e800f0051 0x32002c005002a 0x40fe8005001e))))))) (q (q (q (q (w 0x7f40028051002a 0xf1c000c0150002 0x2fc0eb8564800b 0x400384a50036) (w 0xc21b8167000a 0x1cc10d4009802a 0xfd41f081b30386 0x2400c80750146)) (q (w 0x10c0a580cd000a 0xc21b8167029a 0xf240008025002a 0x41e440098002) (w 0x42c00380bc8017 0x49c2cd835f074a 0x59c09586d705ba 0x43c002800b002a))) (q (q (w 0x1e0048003086e 0x10c33080cd0d6d 0x5fc20886790ac2 0x42c02f810d0e3e) (w 0xc1c0e1810f003a 0x4ac36b803f06be 0x166c00c807502ce 0xc21b8009024e)) (q (w 0x40028025002a 0x340038054801b 0x6a401140078016 0x18c10d83af0cba) (w 0x2c0b380050002 0x1c00a8003086e 0x4ac324859a800f 0xc21b8015024e)))) (q (q (w 0x360038009000a 0x86c18b82030045 0xa7c00680630aca 0x400a85b10582) (w 0x1e0058005000e 0x540018033086d 0x8a003c0070002 0x1c26680190096)) (w 0x18c10d800901fe 0x140008015001a 0x10dc00080330016 0x150006))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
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
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h39 h55 h59 h61 h64 h76 h79 h95 h97 h103 h111 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u103 Z2416 103) 111) 127)
  have u109 := (R u127 (R u111 (R u103 Z2422 103) 111) 127)
  have u107 := (R u127 (R u111 (R u103 Z2425 103) 111) 127)
  have good : Claims4 f s1640691 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1535,Z3496,(R (R u1 Z18 1) u2 2)⟩,⟨(R Z590 u16 16),Z2011,(R Z3925 u76 76),(R Z590 u16 16)⟩,⟨Z1027,(R (R Z2642 u119 119) u123 123),Z4076,Z1027⟩,⟨Z1251,Z2992,Z1251,Z1251⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1657 u95 95) u128 128),Z3620,(R u65 Z130 65)⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u98 Z2148 98),Z3959,(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47)⟩,⟨Z1074,(R (R Z2721 u55 55) u61 61),(R Z4133 u112 112),Z1074⟩,⟨(R u82 Z1319 82),(R u64 Z3090 64),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R Z298 u66 66),(R u103 Z1779 103),Z3786,(R Z298 u66 66)⟩,⟨(R u82 Z907 82),(R (R (R Z2271 u76 76) u107 107) u112 112),Z4014,(R u82 Z907 82)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2787,Z4154,(R (R Z1155 u31 31) u55 55)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z3225 u125 125) u128 128),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z443 65),(R u103 Z1894 103),Z3840,(R u65 Z443 65)⟩,⟨Z964,(R Z2539 u97 97),Z4050,Z964⟩,⟨Z1214,(R (R Z2909 u119 119) u128 128),Z1214,Z1214⟩,⟨(R (R Z1470 u31 31) u61 61),Z3333,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1540,Z3542,(R u65 Z28 65)⟩,⟨Z628,(R u103 Z2044 103),(R Z3934 u76 76),Z628⟩,⟨Z1043,Z2673,Z4088,Z1043⟩,⟨Z1268,Z2998,Z1268,Z1268⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),(R u34 (R u1 Z1669 1) 34),Z3716,(R (R Z191 u66 66) u76 76)⟩,⟨(R (R (R Z826 u76 76) u79 79) u112 112),(R u98 Z2158 98),Z3986,(R (R (R Z826 u76 76) u79 79) u112 112)⟩,⟨(R u82 Z1108 82),Z2732,(R Z4137 u112 112),(R u82 Z1108 82)⟩,⟨(R u82 Z1332 82),Z3117,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R u103 Z342 103),(R u34 Z1803 34),Z3792,(R u103 Z342 103)⟩,⟨(R u82 Z914 82),Z2329,Z4027,(R u82 Z914 82)⟩,⟨Z1167,Z2795,Z4160,Z1167⟩,⟨Z1404,(R u64 (R u63 Z3266 63) 64),Z1404,Z1404⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1936 98),Z3866,(R u65 Z452 65)⟩,⟨(R u18 Z982 18),(R u34 (R u18 Z2561 18) 34),Z4061,(R u18 Z982 18)⟩,⟨Z1222,(R (R Z2933 u59 59) u61 61),Z1222,Z1222⟩,⟨Z1490,Z3352,Z1490,Z1490⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1546,Z3577,(R u1 Z92 1)⟩,⟨Z701,Z2064,Z3942,Z701⟩,⟨Z1057,Z2681,(R Z4118 u107 107),Z1057⟩,⟨Z1282,Z3010,Z1282,Z1282⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1737 98),Z3722,(R u65 Z231 65)⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2193 u47 47) u59 59),(R Z3998 u109 109),(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1115 82),(R (R Z2748 u119 119) u125 125),Z4142,(R u82 Z1115 82)⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z3122 u123 123) u128 128),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z401,(R u98 Z1836 98),Z3805,Z401⟩,⟨Z934,Z2375,Z4035,Z934⟩,⟨(R (R Z1181 u95 95) u119 119),Z2805,Z4164,(R (R Z1181 u95 95) u119 119)⟩,⟨Z1427,(R u64 (R u63 Z3270 63) 64),Z1427,Z1427⟩⟩,⟨⟨(R (R Z509 u66 66) u76 76),(R u98 Z1943 98),(R Z3895 u76 76),(R (R Z509 u66 66) u76 76)⟩,⟨(R u82 Z998 82),(R u98 (R u82 Z2587 82) 98),(R Z4068 u107 107),(R u82 Z998 82)⟩,⟨Z1227,Z2946,Z1227,Z1227⟩,⟨(R (R Z1499 u95 95) u125 125),Z3460,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1646,Z3593,(R u65 Z125 65)⟩,⟨Z721,(R (R (R Z2112 u97 97) u107 107) u109 109),(R Z3952 u112 112),Z721⟩,⟨Z1065,Z2692,(R (R Z4124 u109 109) u112 112),Z1065⟩,⟨(R u18 Z1290 18),Z3016,(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3741,(R u65 Z238 65)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2229,Z4006,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1129,Z2779,Z4149,Z1129⟩,⟨Z1370,Z3221,Z1370,Z1370⟩⟩,⟨⟨(R u1 Z421 1),Z1852,Z3830,(R u1 Z421 1)⟩,⟨Z951,Z2499,Z4043,Z951⟩,⟨Z1192,Z2898,Z1192,Z1192⟩,⟨(R Z1441 u76 76),(R u64 (R u63 Z3274 63) 64),(R Z1441 u76 76),(R Z1441 u76 76)⟩⟩,⟨⟨Z522,(R u111 (R u103 Z1989 103) 111),Z3914,Z522⟩,⟨(R u82 Z1011 82),(R (R Z2620 u55 55) u59 59),Z4072,(R u82 Z1011 82)⟩,⟨Z1236,(R Z2963 u125 125),Z1236,Z1236⟩,⟨Z1528,Z3465,Z1528,Z1528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1536,Z3538,(R u65 Z24 65)⟩,⟨Z618,(R u103 Z2040 103),(R (R Z3929 u76 76) u107 107),Z618⟩,⟨Z1032,(R (R Z2645 u119 119) u123 123),Z4077,Z1032⟩,⟨Z1262,Z2994,Z1262,Z1262⟩⟩,⟨⟨Z159,(R u34 (R u1 Z1663 1) 34),Z3632,Z159⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R u98 Z2151 98),Z3960,(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47)⟩,⟨Z1076,(R (R Z2722 u55 55) u61 61),(R Z4134 u112 112),Z1076⟩,⟨(R u82 Z1323 82),Z3111,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z300,(R u103 Z1791 103),Z3787,Z300⟩,⟨(R u82 Z909 82),Z2294,Z4016,(R u82 Z909 82)⟩,⟨Z1156,Z2788,Z4156,Z1156⟩,⟨Z1394,(R (R Z3226 u125 125) u128 128),Z1394,Z1394⟩⟩,⟨⟨(R u65 Z446 65),Z1905,Z3841,(R u65 Z446 65)⟩,⟨Z966,Z2541,(R Z4055 u109 109),Z966⟩,⟨Z1215,(R (R Z2910 u119 119) u128 128),Z1215,Z1215⟩,⟨(R (R Z1471 u31 31) u61 61),Z3335,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1541,Z3543,(R u65 Z29 65)⟩,⟨(R u15 Z634 15),(R u103 Z2047 103),(R Z3936 u76 76),(R u15 Z634 15)⟩,⟨Z1051,Z2678,Z4093,Z1051⟩,⟨Z1273,Z3003,Z1273,Z1273⟩⟩,⟨⟨(R u1 Z205 1),(R u34 (R Z1729 u2 2) 34),Z3718,(R u1 Z205 1)⟩,⟨(R (R (R Z828 u76 76) u79 79) u112 112),(R u98 Z2160 98),Z3987,(R (R (R Z828 u76 76) u79 79) u112 112)⟩,⟨(R u82 Z1109 82),Z2733,(R Z4138 u112 112),(R u82 Z1109 82)⟩,⟨Z1337,(R (R Z3118 u123 123) u128 128),Z1337,Z1337⟩⟩,⟨⟨(R u103 Z345 103),(R u34 Z1812 34),Z3794,(R u103 Z345 103)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2333,Z4030,(R u82 (R Z916 u66 66) 82)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2799,Z4161,(R (R Z1177 u95 95) u119 119)⟩,⟨Z1421,(R u64 (R u63 Z3267 63) 64),Z1421,Z1421⟩⟩,⟨⟨(R Z484 u2 2),(R u98 Z1937 98),Z3868,(R Z484 u2 2)⟩,⟨(R u18 Z983 18),(R u98 (R u82 Z2577 82) 98),Z4063,(R u18 Z983 18)⟩,⟨Z1223,(R (R Z2934 u59 59) u61 61),Z1223,Z1223⟩,⟨(R (R Z1495 u95 95) u125 125),Z3412,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1551,Z3578,(R u1 Z103 1)⟩,⟨Z712,Z2065,Z3945,Z712⟩,⟨Z1058,Z2682,(R Z4120 u107 107),Z1058⟩,⟨Z1283,Z3012,Z1283,Z1283⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1739 98),Z3724,(R u65 Z232 65)⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2195 u47 47) u59 59),(R Z3999 u112 112),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1120 82),(R (R Z2750 u119 119) u125 125),Z4144,(R u82 Z1120 82)⟩,⟨(R (R Z1366 u31 31) u59 59),(R Z3123 u128 128),(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨Z402,(R u98 Z1837 98),Z3806,Z402⟩,⟨Z935,(R (R Z2377 u109 109) u112 112),(R Z4039 u107 107),Z935⟩,⟨Z1182,Z2859,Z4165,Z1182⟩,⟨Z1429,(R u64 (R u63 Z3271 63) 64),Z1429,Z1429⟩⟩,⟨⟨Z512,(R u98 Z1948 98),Z3903,Z512⟩,⟨(R u82 Z1000 82),Z2594,(R Z4069 u109 109),(R u82 Z1000 82)⟩,⟨Z1228,(R (R Z2959 u123 123) u125 125),Z1228,Z1228⟩,⟨Z1500,Z3462,Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1654 u95 95) u128 128),Z3594,(R u65 Z126 65)⟩,⟨Z722,(R u34 Z2125 34),Z3954,Z722⟩,⟨Z1069,Z2693,(R Z4129 u109 109),Z1069⟩,⟨(R u18 Z1296 18),Z3071,(R u18 Z1296 18),(R u18 Z1296 18)⟩⟩,⟨⟨Z287,Z1746,Z3756,Z287⟩,⟨(R u18 (R Z900 u2 2) 18),Z2230,Z4008,(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2781,Z4150,(R (R Z1151 u31 31) u55 55)⟩,⟨Z1381,Z3222,Z1381,Z1381⟩⟩,⟨⟨(R u1 Z426 1),Z1860,Z3835,(R u1 Z426 1)⟩,⟨Z952,Z2525,Z4046,Z952⟩,⟨Z1210,Z2901,Z1210,Z1210⟩,⟨(R Z1444 u76 76),Z3317,(R Z1444 u76 76),(R Z1444 u76 76)⟩⟩,⟨⟨(R u15 Z531 15),(R u111 (R u103 Z1993 103) 111),Z3916,(R u15 Z531 15)⟩,⟨(R u82 Z1012 82),Z2624,Z4073,(R u82 Z1012 82)⟩,⟨Z1239,(R (R Z2964 u123 123) u125 125),Z1239,Z1239⟩,⟨Z1529,Z3467,Z1529,Z1529⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1538,Z3539,(R u65 Z25 65)⟩,⟨(R u15 Z621 15),(R u103 Z2041 103),(R (R Z3930 u76 76) u109 109),(R u15 Z621 15)⟩,⟨Z1038,(R (R Z2646 u119 119) u123 123),Z4078,Z1038⟩,⟨Z1264,Z2995,Z1264,Z1264⟩⟩,⟨⟨(R Z164 u2 2),(R u34 (R u1 Z1666 1) 34),Z3639,(R Z164 u2 2)⟩,⟨Z817,(R u98 Z2154 98),Z3982,Z817⟩,⟨(R u82 Z1103 82),(R (R Z2724 u55 55) u61 61),(R Z4135 u112 112),(R u82 Z1103 82)⟩,⟨(R u82 Z1325 82),Z3112,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z1796 u97 97) u107 107),Z3789,(R u15 Z308 15)⟩,⟨(R u82 Z910 82),(R (R Z2299 u47 47) u61 61),Z4019,(R u82 Z910 82)⟩,⟨Z1158,Z2793,Z4157,Z1158⟩,⟨Z1397,(R (R Z3227 u125 125) u128 128),Z1397,Z1397⟩⟩,⟨⟨(R u65 Z449 65),(R u34 Z1911 34),Z3849,(R u65 Z449 65)⟩,⟨Z967,(R u34 (R u18 Z2557 18) 34),(R Z4056 u112 112),Z967⟩,⟨Z1216,(R Z2911 u128 128),Z1216,Z1216⟩,⟨(R (R Z1473 u31 31) u61 61),Z3337,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1542,Z3574,(R u65 Z31 65)⟩,⟨(R (R Z666 u79 79) u109 109),Z2053,(R Z3938 u76 76),(R (R Z666 u79 79) u109 109)⟩,⟨Z1052,Z2679,Z4101,Z1052⟩,⟨Z1274,Z3004,Z1274,Z1274⟩⟩,⟨⟨(R u65 Z225 65),(R u98 Z1735 98),Z3719,(R u65 Z225 65)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z2161 98),Z3988,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1113 82),Z2745,(R Z4139 u112 112),(R u82 Z1113 82)⟩,⟨Z1341,(R (R Z3119 u123 123) u128 128),Z1341,Z1341⟩⟩,⟨⟨Z353,(R u98 Z1826 98),Z3799,Z353⟩,⟨Z917,Z2339,Z4032,Z917⟩,⟨(R (R Z1179 u95 95) u119 119),Z2802,Z4162,(R (R Z1179 u95 95) u119 119)⟩,⟨Z1424,(R u64 (R u63 Z3268 63) 64),Z1424,Z1424⟩⟩,⟨⟨Z491,(R u98 Z1938 98),Z3875,Z491⟩,⟨(R u18 Z985 18),(R u98 (R u82 Z2583 82) 98),Z4064,(R u18 Z985 18)⟩,⟨Z1225,(R (R Z2935 u59 59) u61 61),Z1225,Z1225⟩,⟨(R (R Z1496 u95 95) u125 125),Z3434,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1643,Z3579,(R u1 Z104 1)⟩,⟨Z718,Z2076,Z3946,Z718⟩,⟨Z1063,Z2690,(R Z4122 u107 107),Z1063⟩,⟨Z1285,Z3013,Z1285,Z1285⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1740 98),Z3735,(R u65 Z233 65)⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2196 u47 47) u59 59),(R Z4000 u112 112),(R u82 (R u65 Z862 65) 82)⟩,⟨(R u82 Z1121 82),(R (R Z2752 u119 119) u125 125),Z4146,(R u82 Z1121 82)⟩,⟨(R (R Z1367 u31 31) u59 59),Z3177,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨Z404,(R u98 Z1839 98),Z3809,Z404⟩,⟨Z948,(R (R Z2457 u16 16) u47 47),(R Z4040 u109 109),Z948⟩,⟨Z1190,(R u64 Z2874 64),Z4166,Z1190⟩,⟨Z1433,(R u64 (R u63 Z3272 63) 64),Z1433,Z1433⟩⟩,⟨⟨(R u15 Z518 15),(R u98 Z1950 98),(R Z3909 u112 112),(R u15 Z518 15)⟩,⟨(R u82 Z1007 82),(R (R Z2616 u55 55) u59 59),(R Z4070 u112 112),(R u82 Z1007 82)⟩,⟨Z1231,(R (R Z2960 u123 123) u125 125),Z1231,Z1231⟩,⟨Z1510,Z3463,Z1510,Z1510⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z1655 u95 95) u128 128),Z3595,(R u65 Z128 65)⟩,⟨Z723,(R u34 Z2126 34),Z3956,Z723⟩,⟨Z1070,Z2696,(R Z4131 u109 109),Z1070⟩,⟨(R u18 Z1303 18),(R u64 Z3084 64),(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨(R Z295 u66 66),Z1766,Z3758,(R Z295 u66 66)⟩,⟨(R u82 Z903 82),Z2233,Z4010,(R u82 Z903 82)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2782,Z4151,(R (R Z1153 u31 31) u55 55)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3223,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z434 65),Z1872,Z3837,(R u65 Z434 65)⟩,⟨Z960,(R Z2537 u97 97),Z4048,Z960⟩,⟨Z1212,(R (R Z2906 u119 119) u128 128),Z1212,Z1212⟩,⟨Z1447,Z3319,Z1447,Z1447⟩⟩,⟨⟨(R (R (R Z560 u76 76) u79 79) u107 107),(R u111 (R u103 Z1999 103) 111),Z3917,(R (R (R Z560 u76 76) u79 79) u107 107)⟩,⟨Z1021,Z2636,Z4074,Z1021⟩,⟨Z1247,Z2965,Z1247,Z1247⟩,⟨Z1530,Z3488,Z1530,Z1530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1539,Z3540,(R u65 Z26 65)⟩,⟨(R u15 Z622 15),(R u103 Z2043 103),(R (R Z3931 u76 76) u112 112),(R u15 Z622 15)⟩,⟨Z1039,Z2647,(R Z4085 u112 112),Z1039⟩,⟨Z1265,Z2997,Z1265,Z1265⟩⟩,⟨⟨Z186,(R u34 (R u1 Z1668 1) 34),Z3642,Z186⟩,⟨(R (R (R Z825 u76 76) u79 79) u112 112),(R u98 Z2157 98),Z3984,(R (R (R Z825 u76 76) u79 79) u112 112)⟩,⟨(R u82 Z1107 82),(R (R Z2726 u55 55) u61 61),(R Z4136 u112 112),(R u82 Z1107 82)⟩,⟨(R u82 Z1329 82),Z3113,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R u103 Z336 103),(R u34 Z1802 34),Z3791,(R u103 Z336 103)⟩,⟨(R u82 Z912 82),(R (R Z2300 u47 47) u61 61),(R Z4025 u112 112),(R u82 Z912 82)⟩,⟨Z1161,Z2794,Z4158,Z1161⟩,⟨Z1402,(R u64 (R u63 Z3265 63) 64),Z1402,Z1402⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1932 98),Z3861,(R u65 Z450 65)⟩,⟨Z970,(R u34 (R u18 Z2560 18) 34),Z4058,Z970⟩,⟨Z1217,Z2912,Z1217,Z1217⟩,⟨Z1478,Z3339,Z1478,Z1478⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1545,Z3575,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z671,(R Z2063 u112 112),(R Z3939 u76 76),Z671⟩,⟨Z1053,Z2680,(R (R Z4115 u107 107) u112 112),Z1053⟩,⟨Z1280,Z3007,Z1280,Z1280⟩⟩,⟨⟨(R u65 Z227 65),(R u98 Z1736 98),Z3721,(R u65 Z227 65)⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2191 u47 47) u59 59),Z3991,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1114 82),(R (R Z2747 u119 119) u125 125),(R Z4140 u112 112),(R u82 Z1114 82)⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R Z3120 u123 123) u128 128),(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z381,(R u98 Z1827 98),Z3803,Z381⟩,⟨Z922,Z2374,Z4033,Z922⟩,⟨(R (R Z1180 u95 95) u119 119),Z2804,Z4163,(R (R Z1180 u95 95) u119 119)⟩,⟨Z1425,(R u64 (R u63 Z3269 63) 64),Z1425,Z1425⟩⟩,⟨⟨(R (R Z507 u66 66) u76 76),(R u98 Z1942 98),Z3881,(R (R Z507 u66 66) u76 76)⟩,⟨(R u82 Z997 82),(R u98 (R u82 Z2586 82) 98),Z4065,(R u82 Z997 82)⟩,⟨Z1226,(R (R Z2938 u59 59) u61 61),Z1226,Z1226⟩,⟨(R (R Z1497 u95 95) u125 125),Z3437,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1644,Z3591,(R u65 Z116 65)⟩,⟨Z720,Z2077,(R Z3951 u109 109),Z720⟩,⟨Z1064,Z2691,(R Z4123 u107 107),Z1064⟩,⟨Z1286,Z3015,Z1286,Z1286⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1742 98),Z3739,(R u65 Z237 65)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2223,Z4003,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1126,Z2753,Z4148,Z1126⟩,⟨Z1369,Z3220,Z1369,Z1369⟩⟩,⟨⟨(R u1 Z415 1),(R u98 Z1840 98),Z3817,(R u1 Z415 1)⟩,⟨Z950,Z2488,(R Z4041 u112 112),Z950⟩,⟨Z1191,Z2897,Z4167,Z1191⟩,⟨Z1438,(R u64 (R u63 Z3273 63) 64),Z1438,Z1438⟩⟩,⟨⟨(R u15 Z519 15),(R u111 (R u103 Z1986 103) 111),Z3911,(R u15 Z519 15)⟩,⟨(R u82 Z1009 82),(R (R Z2619 u55 55) u59 59),Z4071,(R u82 Z1009 82)⟩,⟨Z1235,(R (R Z2961 u123 123) u125 125),Z1235,Z1235⟩,⟨Z1527,Z3464,Z1527,Z1527⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z1656 u95 95) u128 128),Z3596,(R u65 Z129 65)⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u98 Z2145 98),Z3957,(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47)⟩,⟨Z1072,Z2699,(R Z4132 u109 109),Z1072⟩,⟨(R u82 Z1316 82),(R u64 Z3089 64),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R Z296 u66 66),(R Z1769 u39 39),Z3763,(R Z296 u66 66)⟩,⟨(R u82 Z906 82),Z2242,Z4012,(R u82 Z906 82)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2783,Z4152,(R (R Z1154 u31 31) u55 55)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z3224 u125 125) u128 128),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z437 65),(R u103 Z1881 103),Z3839,(R u65 Z437 65)⟩,⟨Z961,(R Z2538 u97 97),Z4049,Z961⟩,⟨Z1213,(R (R Z2907 u119 119) u128 128),Z1213,Z1213⟩,⟨(R (R Z1469 u31 31) u61 61),Z3328,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨(R Z588 u16 16),(R (R u103 Z2007 103) u119 119),(R Z3923 u76 76),(R Z588 u16 16)⟩,⟨Z1023,(R (R Z2641 u119 119) u123 123),Z4075,Z1023⟩,⟨Z1248,Z2991,Z1248,Z1248⟩,⟨Z1533,Z3489,Z1533,Z1533⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
