import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s2559980 : Store4 := (node (node (node (node (node (lf 155655) (lf 3288702993) (lf 119311240331416) (lf 155655)) (node (lf 360314359609671692) (lf 101717107974297) (lf 58830449360938) (lf 360314359609671692)) (node (lf 102814874558611) (lf 7047159881) (lf 3162419) (lf 102814874558611)) (node (lf 11879653513) (lf 663625) (lf 117659958689846) (lf 11879653513))) (node (node (lf 13355835527) (lf 11289668611578937106450) (lf 1810525) (lf 13355835527)) (node (lf 10403111059) (lf 102816351084699) (lf 7248412720) (lf 10403111059)) (node (lf 8117414157133615939732) (lf 58829979607051) (lf 3342667) (lf 8117414157133615939732)) (node (lf 96218878664843) (lf 133605361361107) (lf 1884262) (lf 96218878664843))) (node (node (lf 10403029131) (lf 7852171315) (lf 753744) (lf 10403029131)) (node (lf 3691175955) (lf 12685058205) (lf 204517015191604) (lf 3691175955)) (node (lf 1482925) (lf 5436448843) (lf 3252619) (lf 1482925)) (node (lf 3288702989) (lf 16443416787) (lf 3288702989) (lf 3288702989))) (node (node (lf 3154255887) (lf 30790016876566) (lf 127558852821190) (lf 3154255887)) (node (lf 48932092846103) (lf 118211393167559) (lf 3326211) (lf 48932092846103)) (node (lf 127005875298439) (lf 43435743043599) (lf 117657945423896) (lf 127005875298439)) (node (lf 26391433527310) (lf 119311441748119) (lf 26391433527310) (lf 26391433527310)))) (node (node (node (lf 1204363) (lf 401425) (lf 51133398212635) (lf 1204363)) (node (lf 114910844690577) (lf 101717040758936) (lf 129758144512170) (lf 114910844690577)) (node (lf 120409073885339) (lf 13490512009) (lf 3350935) (lf 120409073885339)) (node (lf 15637749897) (lf 114912791199888) (lf 1490998) (lf 15637749897))) (node (node (lf 7305658333200028598407) (lf 133602945179827) (lf 6241820701) (lf 7305658333200028598407)) (node (lf 14161240211) (lf 103366643761306) (lf 63779392733266) (lf 14161240211)) (node (lf 1812127759) (lf 120410416455883) (lf 3244381) (lf 1812127759)) (node (lf 102816082649227) (lf 133605361344659) (lf 102816082649227) (lf 102816082649227))) (node (node (lf 13624270987) (lf 12685058227) (lf 194620672491619) (lf 13624270987)) (node (lf 5838921751) (lf 491568) (lf 2007277) (lf 5838921751)) (node (lf 56628540203047) (lf 6241787981) (lf 85771570872336) (lf 56628540203047)) (node (lf 11611234445) (lf 14564368533) (lf 11611234445) (lf 11611234445))) (node (node (lf 3154239495) (lf 828762948696850582) (lf 1908841) (lf 3154239495)) (node (lf 7969822186296669536392) (lf 127008023109831) (lf 3244303) (lf 7969822186296669536392)) (node (lf 1035927981531652230) (lf 43435675926542) (lf 1245208) (lf 1035927981531652230)) (node (lf 96218744414351) (lf 118761685926038) (lf 96218744414351) (lf 96218744414351)))) (node (node (node (lf 2617368583) (lf 97318457409680) (lf 50583642390554) (lf 2617368583)) (node (lf 7674638256168252850312) (lf 32439015923739) (lf 7315742797) (lf 7674638256168252850312)) (node (lf 981886983751221386) (lf 15638012041) (lf 3293509) (lf 981886983751221386)) (node (lf 58827831877675) (lf 63227757764691) (lf 128655343566906) (lf 58827831877675))) (node (node (lf 110511187435657) (lf 133603213631667) (lf 121510733455517) (lf 110511187435657)) (node (lf 117108257235091) (lf 4094124077) (lf 134706483716275) (lf 117108257235091)) (node (lf 88521223381137) (lf 129206375243915) (lf 3309923) (lf 88521223381137)) (node (lf 837765199746654346) (lf 1089990970954113170) (lf 837765199746654346) (lf 837765199746654346))) (node (node (lf 7453250302387237781643) (lf 12416622741) (lf 16242229475) (lf 7453250302387237781643)) (node (lf 118207768879239) (lf 1745097) (lf 1810621) (lf 118207768879239)) (node (lf 96218610196615) (lf 14832738507) (lf 113259361976336) (lf 96218610196615)) (node (lf 15906250925) (lf 48934106587159) (lf 15906250925) (lf 15906250925))) (node (node (lf 96216999387275) (lf 100617260679318) (lf 15638249672) (lf 96216999387275)) (node (lf 6107144219) (lf 1035941177416278150) (lf 3227941) (lf 6107144219)) (node (lf 7046832169) (lf 114363102478478) (lf 119857237147676) (lf 7046832169)) (node (lf 96768768655502) (lf 5973401685) (lf 96768768655502) (lf 96768768655502)))) (node (node (node (lf 10134560903) (lf 32439284441139) (lf 120960977617098) (lf 10134560903)) (node (lf 5570224147) (lf 32989308600346) (lf 15906726061) (lf 5570224147)) (node (lf 414364153013288980) (lf 58829174317131) (lf 3293511) (lf 414364153013288980)) (node (lf 10994520702001000833034) (lf 12470512453668838203410) (lf 119861129461846) (lf 10994520702001000833034))) (node (node (lf 2885804043) (lf 1089971177462849682) (lf 14832803997) (lf 2885804043)) (node (lf 1677910035) (lf 12685107381) (lf 134156727894194) (lf 1677910035)) (node (lf 368681) (lf 129207314768011) (lf 3244397) (lf 368681)) (node (lf 3288703019) (lf 6241853525) (lf 3288703019) (lf 3288703019))) (node (node (lf 918828892453707914) (lf 31339772796951) (lf 57181517660230) (lf 918828892453707914)) (node (lf 819738705199775878) (lf 47834058006599) (lf 3187075) (lf 819738705199775878)) (node (lf 127004935774343) (lf 15906513101) (lf 128652524994576) (lf 127004935774343)) (node (lf 1433647) (lf 48384350765078) (lf 1433647) (lf 1433647))) (node (node (lf 113811198713999) (lf 3825655833) (lf 58830516477995) (lf 113811198713999)) (node (lf 3959644171) (lf 5973286983) (lf 3211559) (lf 3959644171)) (node (lf 12416524455) (lf 5436465225) (lf 100067235512366) (lf 12416524455)) (node (lf 3288719401) (lf 12691760790363645214744) (lf 3288719401) (lf 3288719401))))) (node (node (node (node (lf 141838208024582) (lf 401453) (lf 1794139) (lf 141838208024582)) (node (lf 360314359609655304) (lf 101717107875993) (lf 130307900334283) (lf 360314359609655304)) (node (lf 120407060603027) (lf 14027399367) (lf 3277107) (lf 120407060603027)) (node (lf 15637815465) (lf 663569) (lf 119858981978166) (lf 15637815465))) (node (node (lf 11208417415) (lf 11289920813158069854226) (lf 6241869909) (lf 11208417415)) (node (lf 12013723795) (lf 846779546229620890) (lf 6979977264) (lf 12013723795)) (node (lf 8117414157133615939724) (lf 12175256455500821782538) (lf 3162451) (lf 8117414157133615939724)) (node (lf 129204361732267) (lf 133605361377491) (lf 1917034) (lf 129204361732267))) (node (node (lf 13624254603) (lf 4094107701) (lf 720976) (lf 13624254603)) (node (lf 5838659603) (lf 12684992669) (lf 16443662549) (lf 5838659603)) (node (lf 12081004712) (lf 6241755211) (lf 3187075) (lf 12081004712)) (node (lf 7315365933) (lf 14295916693) (lf 7315365933) (lf 7315365933))) (node (node (lf 5301739535) (lf 30239925518358) (lf 127558852821158) (lf 5301739535)) (node (lf 119309428007061) (lf 127007486189767) (lf 3350935) (lf 119309428007061)) (node (lf 819750800968704134) (lf 43985767317574) (lf 119856968712216) (lf 819750800968704134)) (node (lf 26391433494542) (lf 119311441649815) (lf 26391433494542) (lf 26391433494542)))) (node (node (node (lf 9799024774) (lf 97318524526737) (lf 50033349713947) (lf 9799024774)) (node (lf 7674566190327676371080) (lf 101716906541208) (lf 129758144315562) (lf 7674566190327676371080)) (node (lf 120409073868947) (lf 14564335817) (lf 3178821) (lf 120409073868947)) (node (lf 8560118009301034123400) (lf 114912791167120) (lf 113262180548666) (lf 8560118009301034123400))) (node (node (lf 84122371432583) (lf 102816485367955) (lf 6241755165) (lf 84122371432583)) (node (lf 14161436819) (lf 102816283967642) (lf 63779392733234) (lf 14161436819)) (node (lf 213014) (lf 129206509478091) (lf 3342685) (lf 213014)) (node (lf 129205167055019) (lf 981902380739747986) (lf 129205167055019) (lf 129205167055019))) (node (node (lf 11476885643) (lf 12148170901) (lf 194621209395299) (lf 11476885643)) (node (lf 100615582834835) (lf 458800) (lf 2007261) (lf 100615582834835)) (node (lf 56628003266567) (lf 5436448781) (lf 95667175669776) (lf 56628003266567)) (node (lf 15906218155) (lf 16443416725) (lf 15906218155) (lf 15906218155))) (node (node (lf 5301723143) (lf 101167352135846) (lf 7047274569) (lf 5301723143)) (node (lf 7969822190145161576584) (lf 118211393151111) (lf 3244315) (lf 7969822190145161576584)) (node (lf 1384489) (lf 114912858300615) (lf 100066027552796) (lf 1384489)) (node (lf 792729753094504590) (lf 118761685827734) (lf 792729753094504590) (lf 792729753094504590)))) (node (node (node (lf 4764852231) (lf 97318457376912) (lf 50033282596890) (lf 4764852231)) (node (lf 1204243) (lf 270248416591036442) (lf 7315742765) (lf 1204243)) (node (lf 1286173) (lf 8560262142083443769480) (lf 3342661) (lf 1286173)) (node (lf 58827831894059) (lf 63228026216531) (lf 1523770) (lf 58827831894059))) (node (node (lf 900812294115631238) (lf 133602945163411) (lf 14832853197) (lf 900812294115631238)) (node (lf 117108525703317) (lf 4094124061) (lf 134706483585203) (lf 117108525703317)) (node (lf 10805805208) (lf 129207314800843) (lf 3309929) (lf 10805805208)) (node (lf 1053937981860438154) (lf 5973385299) (lf 1053937981860438154) (lf 1053937981860438154))) (node (node (lf 9887797121271134789642) (lf 16443187381) (lf 16242262243) (lf 9887797121271134789642)) (node (lf 118209782161559) (lf 1745101) (lf 15906611389) (lf 118209782161559)) (node (lf 127005338443943) (lf 15906480331) (lf 117657408552976) (lf 127005338443943)) (node (lf 12684992653) (lf 48934106488855) (lf 12684992653) (lf 12684992653))) (node (node (lf 113809185431691) (lf 1515577) (lf 15638249640) (lf 113809185431691)) (node (lf 50031738724379) (lf 1035945575462789254) (lf 3309861) (lf 50031738724379)) (node (lf 3825541129) (lf 114363102445710) (lf 126454307012636) (lf 3825541129)) (node (lf 96218677297294) (lf 5973401673) (lf 96218677297294) (lf 96218677297294)))) (node (node (node (lf 13355786375) (lf 32439284424723) (lf 120960977617050) (lf 13355786375)) (node (lf 3422773267) (lf 32438948806682) (lf 130307833036972) (lf 3422773267)) (node (lf 414364153013288972) (lf 58829979639883) (lf 3342663) (lf 414364153013288972)) (node (lf 10994736874783114616842) (lf 120410953392339) (lf 1753174) (lf 10994736874783114616842))) (node (node (lf 5033287691) (lf 1089973376486105234) (lf 14832738461) (lf 5033287691)) (node (lf 1677910023) (lf 103916399599773) (lf 134156727763122) (lf 1677910023)) (node (lf 160532187676712) (lf 981897982156300426) (lf 3309933) (lf 160532187676712)) (node (lf 4094009387) (lf 5973385237) (lf 4094009387) (lf 4094009387))) (node (node (lf 1171471) (lf 31339772698647) (lf 57181517660198) (lf 1171471)) (node (lf 963853893275631750) (lf 56630687948871) (lf 3227907) (lf 963853893275631750)) (node (lf 100617059360903) (lf 15906480269) (lf 133050571571216) (lf 100617059360903)) (node (lf 26941189349391) (lf 48384350666774) (lf 26941189349391) (lf 26941189349391))) (node (node (lf 113811198697611) (lf 3825639449) (lf 59380809351242) (lf 113811198697611)) (node (lf 6107127819) (lf 7047028807) (lf 3162411) (lf 6107127819)) (node (lf 11342766217) (lf 663631) (lf 1425454) (lf 11342766217)) (node (lf 3288719377) (lf 119311441764505) (lf 3288719377) (lf 3288719377))))) (node (node (node (node (lf 1138823) (lf 3288670225) (lf 51133398278219) (lf 1138823)) (node (lf 114910844559501) (lf 101717040857256) (lf 129207851638955) (lf 114910844559501)) (node (lf 102814874558603) (lf 14564270279) (lf 3309875) (lf 102814874558603)) (node (lf 12416524425) (lf 114912858316945) (lf 126456051843126) (lf 12416524425))) (node (node (lf 13355901063) (lf 11289920815357093109778) (lf 6241869901) (lf 13355901063)) (node (lf 14161207443) (lf 103366643826858) (lf 1990771) (lf 14161207443)) (node (lf 8117414155484147122316) (lf 12175328513094859710474) (lf 3342675) (lf 8117414155484147122316)) (node (lf 102815948431499) (lf 120410953375891) (lf 1982578) (lf 102815948431499))) (node (node (lf 10403045515) (lf 3825639445) (lf 1859683) (lf 10403045515)) (node (lf 3691175943) (lf 4094107697) (lf 16443662517) (lf 3691175943)) (node (lf 1368103) (lf 7315497035) (lf 3219847) (lf 1368103)) (node (lf 11879686315) (lf 14832836821) (lf 11879686315) (lf 11879686315))) (node (node (lf 3154239499) (lf 101717107957927) (lf 127558852591782) (lf 3154239499)) (node (lf 6789122479188201341064) (lf 113812943986823) (lf 3326221) (lf 6789122479188201341064)) (node (lf 1035923583082487942) (lf 43985767317518) (lf 126454038577176) (lf 1035923583082487942)) (node (lf 25841342136334) (lf 118211661586583) (lf 25841342136334) (lf 25841342136334)))) (node (node (node (lf 1105927) (lf 97318524493969) (lf 50583642456138) (lf 1105927)) (node (lf 7674638247921714299016) (lf 1531963) (lf 129207784521898) (lf 7674638247921714299016)) (node (lf 120409073868939) (lf 15638077641) (lf 3195205) (lf 120409073868939)) (node (lf 1400875) (lf 114912656949392) (lf 119859250413626) (lf 1400875))) (node (node (lf 92919001325703) (lf 133603213615283) (lf 12839352759550854397980) (lf 92919001325703)) (node (lf 7748434236364146507923) (lf 1548349) (lf 63228495937586) (lf 7748434236364146507923)) (node (lf 213006) (lf 129207314784459) (lf 3318163) (lf 213006)) (node (lf 129204361715851) (lf 1089988771796639890) (lf 129204361715851) (lf 129204361715851))) (node (node (lf 13624369291) (lf 16443154611) (lf 133606435250403) (lf 13624369291)) (node (lf 118207768879251) (lf 178126521466952) (lf 2007229) (lf 118207768879251)) (node (lf 10847144912192706764806) (lf 7315628109) (lf 100065222246416) (lf 10847144912192706764806)) (node (lf 12685025453) (lf 9003002018649834406036) (lf 12685025453) (lf 12685025453))) (node (node (lf 5301985295) (lf 101167352135830) (lf 7047274537) (lf 5301985295)) (node (lf 1269787) (lf 127007486173319) (lf 3178789) (lf 1269787)) (node (lf 3825541159) (lf 114363102478534) (lf 102265050841116) (lf 3825541159)) (node (lf 96768768688294) (lf 118211594469526) (lf 96768768688294) (lf 96768768688294)))) (node (node (node (lf 2617434119) (lf 97318323159184) (lf 121510733373595) (lf 2617434119)) (node (lf 1812127763) (lf 32989308665898) (lf 1639370194860736556) (lf 1812127763)) (node (lf 51129237069837) (lf 1663051) (lf 3162439) (lf 51129237069837)) (node (lf 58827026554891) (lf 63227757748243) (lf 119860592590926) (lf 58827026554891))) (node (node (lf 1138699) (lf 133603213598867) (lf 121510733389981) (lf 1138699)) (node (lf 954862087519248530) (lf 4094074909) (lf 133605898215603) (lf 954862087519248530)) (node (lf 10805805200) (lf 120410416439435) (lf 3342697) (lf 10805805200)) (node (lf 1053944578930204810) (lf 6241820755) (lf 1053944578930204810) (lf 1053944578930204810))) (node (node (lf 86321394720907) (lf 16443220149) (lf 1892455) (lf 86321394720907)) (node (lf 118209782145171) (lf 14228750536) (lf 134156258083004) (lf 118209782145171)) (node (lf 100616656707719) (lf 13758980237) (lf 119856431841296) (lf 100616656707719)) (node (lf 15906349229) (lf 47834326425623) (lf 15906349229) (lf 15906349229))) (node (node (lf 96216999387271) (lf 3825655861) (lf 15638003880) (lf 96216999387271)) (node (lf 3959644179) (lf 1646665) (lf 3326245) (lf 3959644179)) (node (lf 7046897705) (lf 113813011087502) (lf 128653330300956) (lf 7046897705)) (node (lf 1450033) (lf 5973401625) (lf 1450033) (lf 1450033)))) (node (node (node (lf 10134610055) (lf 63225878470707) (lf 120960977551514) (lf 10134610055)) (node (lf 5570256915) (lf 103916399648939) (lf 7248609360) (lf 5570256915)) (node (lf 121506572230797) (lf 50033081278475) (lf 3162443) (lf 121506572230797)) (node (lf 10994736881380184383498) (lf 133605092925651) (lf 126458467762266) (lf 10994736881380184383498))) (node (node (lf 2885902347) (lf 1482805) (lf 6241853521) (lf 2885902347)) (node (lf 3691192343) (lf 12685107373) (lf 133605831098546) (lf 3691192343)) (node (lf 1417385) (lf 1053955576194228362) (lf 3285391) (lf 1417385)) (node (lf 7315234859) (lf 14564368595) (lf 7315234859) (lf 7315234859))) (node (node (lf 1140973579) (lf 30239992635415) (lf 56631426072614) (lf 1140973579)) (node (lf 963870385950048390) (lf 12027664488512367419398) (lf 3260675) (lf 963870385950048390)) (node (lf 127005875364007) (lf 8707854109071898132620) (lf 1179664) (lf 127005875364007)) (node (lf 26941189316623) (lf 47834259308566) (lf 26941189316623) (lf 26941189316623))) (node (node (lf 113811198697607) (lf 3825541145) (lf 59380809351210) (lf 113811198697607)) (node (lf 6107389979) (lf 5973352521) (lf 3244331) (lf 6107389979)) (node (lf 15637749927) (lf 5436465169) (lf 102266795671606) (lf 15637749927)) (node (lf 401455) (lf 119311441666201) (lf 401455) (lf 401455))))) (node (node (node (node (lf 1204359) (lf 401449) (lf 51133398278171) (lf 1204359)) (node (lf 114910844559497) (lf 101717040857240) (lf 129758144512202) (lf 114910844559497)) (node (lf 120407060603019) (lf 15638012103) (lf 3211577) (lf 120407060603019)) (node (lf 15637881001) (lf 114912858284177) (lf 128655075131446) (lf 15637881001))) (node (node (lf 13356032135) (lf 102816619602099) (lf 6241869853) (lf 13356032135)) (node (lf 12013756563) (lf 103366643826842) (lf 63228563054643) (lf 12013756563)) (node (lf 8117414157133615890572) (lf 12175328519691929477130) (lf 3211609) (lf 8117414157133615890572)) (node (lf 129205167038635) (lf 133605092909203) (lf 129205167038635) (lf 129205167038635))) (node (node (lf 11476787339) (lf 12416622771) (lf 63229100089443) (lf 11476787339)) (node (lf 5838659591) (lf 491576) (lf 134706416484532) (lf 5838659591)) (node (lf 56628003282983) (lf 5167996941) (lf 83572547584016) (lf 56628003282983)) (node (lf 12684992683) (lf 16443449557) (lf 12684992683) (lf 12684992683))) (node (node (lf 5301723147) (lf 100617327796375) (lf 127008761233574) (lf 5301723147)) (node (lf 7969714099905612644488) (lf 127008023060679) (lf 3162383) (lf 7969714099905612644488)) (node (lf 1035927981128999046) (lf 43985767284750) (lf 128653061865496) (lf 1035927981128999046)) (node (lf 97318524510351) (lf 118761685926086) (lf 97318524510351) (lf 97318524510351)))) (node (node (node (lf 1543626759) (lf 97318457409704) (lf 50583642456090) (lf 1543626759)) (node (lf 7674638256168252850316) (lf 33539064422427) (lf 1941613) (lf 7674638256168252850316)) (node (lf 981870491076804746) (lf 15638143177) (lf 3227973) (lf 981870491076804746)) (node (lf 58827026571307) (lf 1728595) (lf 126456320278586) (lf 58827026571307))) (node (node (lf 92919001391241) (lf 102816619585683) (lf 14832853205) (lf 92919001391241)) (node (lf 86321931657363) (lf 4094124085) (lf 134706483716307) (lf 86321931657363)) (node (lf 180238) (lf 120410282221707) (lf 3162467) (lf 180238)) (node (lf 129205167022219) (lf 1089990970819895442) (lf 129205167022219) (lf 129205167022219))) (node (node (lf 13624500363) (lf 12685090997) (lf 15705358563) (lf 13624500363)) (node (lf 100615582834823) (lf 1679561) (lf 1941693) (lf 100615582834823)) (node (lf 100617059377319) (lf 14027432139) (lf 102264245534736) (lf 100617059377319)) (node (lf 11879686285) (lf 1761367) (lf 11879686285) (lf 11879686285))) (node (node (lf 81605370723237347941498886) (lf 101167352037526) (lf 1621353597059530792) (lf 81605370723237347941498886)) (node (lf 3959660571) (lf 127008023044231) (lf 3195173) (lf 3959660571)) (node (lf 3825606697) (lf 936862535504150670) (lf 113260167282716) (lf 3825606697)) (node (lf 96768768688270) (lf 1777753) (lf 96768768688270) (lf 96768768688270)))) (node (node (node (lf 4764917767) (lf 1466419) (lf 120410684874907) (lf 4764917767)) (node (lf 3422740499) (lf 32989308665882) (lf 15906726093) (lf 3422740499)) (node (lf 51131384569883) (lf 50033081294923) (lf 3211591) (lf 51131384569883)) (node (lf 58827831861259) (lf 12470512451469814947858) (lf 1687630) (lf 58827831861259))) (node (node (lf 1812062219) (lf 837769598330101906) (lf 14832853149) (lf 1812062219)) (node (lf 1237015) (lf 4094009373) (lf 134156727894226) (lf 1237015)) (node (lf 10805772432) (lf 129206509461643) (lf 3178861) (lf 10805772432)) (node (lf 1417261) (lf 7852433491) (lf 1417261) (lf 1417261))) (node (node (lf 95118293082253) (lf 1499191) (lf 56631493189671) (lf 95118293082253)) (node (lf 118209782145159) (lf 1630279) (lf 3162371) (lf 118209782145159)) (node (lf 127005875314855) (lf 14832771277) (lf 126453501706256) (lf 127005875314855)) (node (lf 8707709976289488486540) (lf 48384350765126) (lf 8707709976289488486540) (lf 8707709976289488486540))) (node (node (lf 113809185431687) (lf 3825655849) (lf 1925227) (lf 113809185431687)) (node (lf 6107127827) (lf 5436416071) (lf 3162407) (lf 6107127827)) (node (lf 11879653543) (lf 1712209) (lf 1277980) (lf 11879653543)) (node (lf 3288719405) (lf 5973286937) (lf 3288719405) (lf 3288719405)))) (node (node (node (lf 11208351879) (lf 63225610002451) (lf 120410617757850) (lf 11208351879)) (node (lf 12013707411) (lf 103916399583387) (lf 7248609328) (lf 12013707411)) (node (lf 8117288054694580748428) (lf 58829174300683) (lf 3244363) (lf 8117288054694580748428)) (node (lf 102816082665643) (lf 118211795902611) (lf 1785946) (lf 102816082665643))) (node (node (lf 5033385995) (lf 3825639475) (lf 753752) (lf 5033385995)) (node (lf 5838675991) (lf 12685107357) (lf 2007157) (lf 5838675991)) (node (lf 1482921) (lf 1053962173263995018) (lf 3342709) (lf 1482921)) (node (lf 4094042157) (lf 14832804051) (lf 4094042157) (lf 4094042157))) (node (node (lf 1140973575) (lf 30790016974870) (lf 127008828350631) (lf 1140973575)) (node (lf 1253401) (lf 12027736546106405347334) (lf 3293443) (lf 1253401)) (node (lf 127005338427527) (lf 1695823) (lf 100065759117336) (lf 127005338427527)) (node (lf 26391433527334) (lf 119311441748167) (lf 26391433527334) (lf 26391433527334))) (node (node (lf 927820697673220230) (lf 11511025036863824265240) (lf 59380809154602) (lf 927820697673220230)) (node (lf 85232590957988797898440714) (lf 7047094345) (lf 3309867) (lf 85232590957988797898440714)) (node (lf 12416589993) (lf 663629) (lf 113261912113206) (lf 12416589993)) (node (lf 3288719377) (lf 119311374647496) (lf 3288719377) (lf 3288719377))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x152e10481fd0a95 0x165c2d3c37b06c5 0x9b425983e88b53 0x16b618582d48b57) (w 0x16be1ba83730656 0x16c61ba830306e1 0xe9c2d9c0d10015 0xb5417083e707d6)) (q (w 0x11722dac3370656 0x16842c4857b0292 0x16e607e812a8b6f 0x16f62cf85bb8b26) (w 0xdc22dfc0a1054d 0x170e03c85c1870a 0xb2a2e2c0ed054d 0x157413c85c78412))) (q (q (w 0xe1c2e4c5890ad2 0xf9c18584008b97 0x1324243836d095e 0x113423045cd8986) (w 0x741d3800a8b9f 0xc3c1b983e707d6 0x11c24545d1861a 0x34416a800b0656)) (q (w 0xfb41fe85af019a 0xff416a45d387ce 0x121c19585b50bab 0x130c26485d3095e) (w 0x7c13885c88b6b 0x174e2d783e100ee 0x6406b85cb0625 0x12cc00585d307d6)))) (q (q (q (w 0xcac16a85d1074e 0x16d42e683370986 0x28c00e800a8627 0xf9c1f684bd0b5e) (w 0x173419b84c30626 0x16c09743138b6a 0x16bc2e5c0b70b6b 0xc4c25783e707da)) (q (w 0xe142e443138986 0x2dc097805b06e2 0x15da200c40107d2 0x3cc00580ad015e) (w 0x15ec14d81ad01da 0x164c22e814904ba 0x2dc0c6859f0b12 0x144429684f284bb))) (q (q (w 0x172616685af8276 0x10042de825d0b41 0x122c17582e905ae 0x10642648487088a) (w 0xb8416a832b0996 0x9740d585b684bb 0x111424582e905ae 0xb8416a832b090e)) (q (w 0x5e4136425d8992 0x50c00580d504e2 0x592200c1a7035e 0x9b40bc81430346) (w 0x2dc2de45cd84e2 0xba412e84010b9a 0x1064264848b05d6 0xb8416a832b0996))))) (q (q (q (q (w 0xcac24384af0962 0x132418982e105aa 0x106212ec4c50986 0x9742cd43138666) (w 0x1006139826c84bb 0x10622e8c17d08e9 0x741b945d38746 0x1766024800a8baf)) (q (w 0xdcc2edc34f0b59 0x97612e85a28bbb 0xe142efc38705a9 0xdd42d882f28bc3) (w 0x121c023844d0bc7 0x179600283370916 0xb2c22e825b0b79 0x16dc2ae81ab0412))) (q (q (w 0xc4c13885a10b12 0x111425784b1070a 0xcac245848706e2 0x9c012802105aa) (w 0x132c16b82ed05ca 0xf3c2f2800b0986 0x3f409645b78992 0xdcc19585de8bcf)) (q (w 0x14e22efc07706ea 0xb3424a850f0a82 0x12841f884250386 0xe0c16484430882) (w 0x6ac0f945398412 0x17ae0a481de8bd3 0x167c16a82f50a71 0x15ea29cc3330656)))) (q (q (q (w 0x63402d807d03c2 0x82429c848b06ea 0x2c2db85df0aba 0x132412e83cf0bca) (w 0x121a29cc4c30b46 0x13241998419095e 0x8c415244af8996 0x177e0fe82ca8b6f)) (q (w 0x68c02d81e50af5 0xc340a2814306e6 0xb8c230846702fa 0x1134243832b05aa) (w 0x63426484c50986 0x16f22f2c5a103cb 0x173405b80a1054e 0x16f22e6c0070466))) (q (q (w 0x17be14685ed8192 0x15ec2f8c1fd0bd5 0x6342f785930356 0x131426685cd0b12) (w 0x7962f281e5095e 0x173622e814504e1 0x17b405b83d50b12 0x167c07e84130b7a)) (q (w 0xc5415285930b42 0x122c222844d0962 0x133429c81e50912 0x168c25784c904ba) (w 0x97606883ea83cb 0x9aa1eac5dd06e9 0x12be0ab8465030e 0x2a258c15f08c9)))))) (q (q (q (q (q (w 0x150c28044c9846a 0x140609d822309da 0x14e6181830b07d5 0x176a2e2c2ad0b89) (w 0x57423145db877a 0x179614180e48bbb 0x10722f6c2e906d9 0x17522f7c4330652)) (q (w 0x57413845d587f6 0x17d621982d48be7 0x4ec283854509dd 0x17de28582cc8a0f) (w 0x138e09d84e309e9 0x91616682450b5d 0x994005804503e5 0x67c15482a5014e))) (q (q (w 0xa9c02582a484cb 0x16be0d581ec89eb 0xdca2fcc1ab0915 0xcd420c45fb85c2) (w 0x17fe0ae81f28bfb 0x7ba13fc50704fd 0xd3c1c645078352 0x18061b983750616)) (q (w 0x180e16882d30719 0xa1a302c2ed06e5 0xcfa143c289027e 0xa261b98375069e) (w 0x106c20f83510679 0x160c0a4859c8c0f 0x18261bb83728b3b 0x182e123824f054d)))) (q (q (q (w 0x13b4306c54309ad 0x654307c13b0006 0x51422e4611831e 0x2d61e480b48c27) (w 0x135e26c84d70005 0x6d226cc02506e5 0x9e42b44615838a 0x164c0c9857a8c2f)) (q (w 0x12c026848c8c33 0x187619983748c37 0x187e02380490919 0x17d2310c18d03e5) (w 0x188e20c85f5885e 0x106a312c3c7098d 0x7340f746278216 0x5dc0f74629838e))) (q (q (w 0x148e2a185228c57 0x107a28ec5430a39 0xc14178462d8666 0xfaa317c3ed07d2) (w 0xba41ba463185c2 0x18d602283708c67 0x18de011802707d9 0x18e600f802706dd)) (q (w 0xfa231dc02707d5 0xd4420d463d860a 0x19060a082148c7f 0xfb22edc5db07d5) (w 0x85c138464385d6 0x191e09e828a8c8b 0x846109813d0421 0x142a109c17902c9))))) (q (q (q (q (w 0x142e16680030c1a 0x86610c821b0c1d 0xaaa10dc23104e1 0xe0c221460d8462) (w 0x192e02683748c93 0x972326c3a307d1 0xccc1b6425d8baa 0x18f631e83ec8c9f)) (q (w 0x15e62bc80610a99 0x4aa31fc63f083d 0x8c425e4651817e 0x195622f84508ca7) (w 0xc7618b831d0a15 0x195e186830308c9 0x106c20c804d0679 0x93425984c68cb3))) (q (q (w 0x120414884ac8cb7 0xc6c07884108523 0x197e077812a8cbb 0x7ca330c2e907d9) (w 0x13431a462b8c56 0x138428485208c6b 0x12e2192c003064a 0xab415446638462)) (q (w 0x12761bd849c8ccb 0x110a333c1af0c19 0xa0c137466986f6 0x144c166466b82aa) (w 0x19b606483da8a27 0x19be1f3802507d1 0x19c61b8802106d9 0x592339c01d06e9)))) (q (q (q (w 0x19d6135826d0046 0x4aa33bc49705a9 0x5fc13746798192 0x19f601282708cf7) (w 0xb3233fc15708c5 0xbb4233450f8a1e 0x11842e884668d03 0x95612a82a68ba3)) (q (w 0xa6a341c01f06e5 0x1444166468581fa 0x1a1e086841e8a23 0xf32344c0c904bd) (w 0xb6c1b143cd8166 0x1a3616d85a68d17 0x4b2347c2e907cd 0x33c335469180c6))) (q (q (w 0x137e26f80028cd7 0xa270c4e10005 0x137400144db89b6 0x1376276813a8007) (w 0x4ea276c4ef0275 0x13cc09d44ef89e2 0xb3628682cc8277 0x1452278c5430a5d)) (q (w 0x150c27344f38a86 0x13de2a184f689cf 0x13b227dc54309f5 0x151416644ed8a8a) (w 0x136e2a084da859b 0x143a277c54109dd 0x14f4001450d8a82 0x143e29685188007))))))) (q (q (q (q (q (q (w 0x144226fc52d09bd 0x142427245118a5a 0x138628484e089cb 0x126a284c3c10cb5) (w 0xc6c345451586b2 0x14b615982c68a33 0xaac15381c70365 0x14f626f85048a5f)) (q (w 0x150615980ef052d 0x150e25c83c10979 0xdcc1b68049067d 0x196e0c384748a8b) (w 0xb2227ac4f50365 0x1384292468b83ea 0x100610b84008d27 0x3b434ac38f0835))) (q (q (w 0xbbc1f6469787b2 0x1a6e00f800a8d33 0xc7234ec5110a65 0x284005469f8186) (w 0x138428d82de8d43 0xc54076841c8d47 0x1a9e1c783e88d4b 0xfb2354c2d707d9)) (q (w 0x10ec16a46ab8042 0xdec220443b8872 0x130c1ce83cc8d5b 0xf9c05283ae879b) (w 0x113424346af87d6 0x130c1ce84b68d63 0x1ad626284b88d67 0x1ade1a4834306c5)))) (q (q (q (w 0xd8c01d800f09c1 0x14a421646b986ce 0xec193450d8a1a 0x22a193c36706c6) (w 0x35c34c452986aa 0x1aee05b812a8d33 0x1af61a6834308f5 0x131a29ac4e30a69)) (q (w 0xc1c23146bf849a 0x424153430788ce 0x1b0e17783ea8d83 0xaa4362c2490471) (w 0x41415446c78556 0x107405483ac8d93 0xb4417386ae8d97 0xcf619e841c8d9b))) (q (q (w 0x14fa367c23104d5 0x10c416a46d189c6 0x13f40cd4431886a 0x14742fb443589de) (w 0x1a7423744fd864e 0x9bc123823a8a3b 0x30c1ee469d84e2 0xd5c2d646d3872a)) (q (w 0x1b2c20c45ad878a 0x1b56081841a8d97 0xa9415480a70471 0x1ac27085208daf) (w 0x1b4c1b3832700ce 0x13ec0cc432785b6 0x8bc13846d989ba 0x1b7601780ea8db7))))) (q (q (q (q (w 0xb5236fc3a90979 0x8c415346e186ae 0x1b9617484608dc7 0x4b2373c3bd0625) (w 0xca436546e980b6 0x1bae19582d48d97 0x6c2376c0ed0259 0x175c1f541b18396)) (q (w 0x1cc1ba45d785d6 0x1b2e16986ca8ddf 0xbcc012801b01d1 0x10c6218841c8037) (w 0xf641eb801705bd 0x1bc60238370802f 0x1742373c3c50dcd 0xb3428b46f3861e))) (q (q (w 0x80c10384e28a2f 0x1bde064812e8deb 0xfa237cc33706e1 0x170237dc3a701aa) (w 0xb4c1ff45c18656 0x8d415543ff859e 0x88628182208dfb 0xdd2281c2170959)) (q (w 0x65c24046ff85da 0x1b561d486d48e03 0x1c0e0b082ed08c9 0x1a3a382c3bd075d) (w 0x1c1e17483eb014a 0x1c2605480a10cc1 0xa62379c6f308c1 0xd6416a470b8566)))) (q (q (q (w 0x1c361c983d886b3 0xa9a387c39307ad 0x60c23a47118992 0x3cc2074713861e) (w 0x1c5e22685d08e2b 0x1c6601180a50015 0x91238dc2eb07d5 0x5bc0e0834b0776)) (q (w 0xb2208cc11b0232 0x6ac155411b8566 0xfac1de83d48383 0x1382122c64305d6) (w 0x137a1a5c0f501f2 0xb1a1ddc0f701f6 0xaaa38ec2af04f6 0xaa238fc2a90492))) (q (q (w 0xef425b47218212 0x1d40f84723878e 0x1c9e0d582a88e4b 0xdd2391c44d0e45) (w 0x59c0f9472980f6 0xec192472b8c56 0x19562528654864b 0x18560f8861503e5)) (q (w 0x1cb620e80a90831 0xcea397c15308c5 0xcee246848906a6 0x7b2398c235054d) (w 0x29c152473382a6 0x3c409647358552 0xbac03b83728e6f 0x1cee2fa841a8e73)))))) (q (q (q (q (q (w 0xf1616a83c50835 0xfaa28fc4ef0a3d 0xa9a39ec3e70e32 0x1c141f5473f89a2) (w 0x1d0e051800a8e83 0x107c20e83bf0dc1 0x93411b43038606 0xdca370c4bd096e)) (q (w 0xe8c25e45db8bb6 0x12dc12684bc8e8b 0x6ec307424d8746 0x93411b84bc8e8f) (w 0x6a4363424d8746 0x18fc18283c48e93 0x9ba1e2c3ed07d2 0x5f40b1474b82ba))) (q (q (w 0xfaa0b1c46108ce 0x11861758643077a 0x6c624681b1090d 0xdc23a6c2e908cd) (w 0x58a181c3750606 0xe3c256474f85d2 0x5e411d826c8ea3 0x1d4e34e8165027e)) (q (w 0x51e0a581470c1d 0x13720a5c1ff0a9d 0x145c16e44fb89f6 0x18cc2ed86608a2f) (w 0xf7c1ea45db85d2 0x8423343df877a 0xb9c1f5460f803e 0x1d5e21b841c8eab)))) (q (q (q (w 0x1a1c1d683bf0839 0x1d661df83ac8d0f 0x1cea3adc0a50975 0x19123aec2d50742) (w 0xa841384645828a 0x12241a9848c8ebf 0x1d8e0fe81e08ec3 0x4ba3b2c2db06cd)) (q (w 0x3241ec476780da 0x162c077856e8ed3 0x1db61bd83648ed7 0x6660cc84df09fd) (w 0x1a6a0dac1c70369 0x1a6e0f781ed008a 0x9923b7c2a90e6a 0x33c1384265839a))) (q (q (w 0x2ac20f477182b6 0x1dd617680288ee7 0x118a3bbc44d08cd 0x93c1524779889a) (w 0x5fc0bc81ec8ef7 0x1dfe15e86d68efb 0x18523c0c3bf0755 0x12223c1c1f30346)) (q (w 0x68e0d184998932 0x1e160cf86290551 0xd8a3bdc2470ef5 0xe9c31747878636) (w 0x1e2e0ad82708f13 0x3922c2c4470b09 0xcea05ac0eb016a 0x6ac24640e58356))))) (q (q (q (q (w 0xcee0af81f081d7 0x7c23c6c1510e49 0xe2a3c7c01d0046 0x1c821c4c389059e) (w 0xc6c1b2438b857e 0x1e46084841a8e43 0x11f23c9c30f08e9 0xc142e747958326)) (q (w 0x8a435a430f861e 0x1e5e19983708b9f 0x117213cc2790595 0xc3423a4799888e) (w 0x1e761fa85688f37 0x11c0f6479f8b36 0x9ac051823a8f43 0x1e840f8423b84de))) (q (q (w 0x60c0be81f08f43 0xb3c19f85b08f47 0xaa40d48742859f 0xb6428e47a5854e) (w 0x14560e8851485b3 0xf3228ec0d70f15 0xb6c16c43cd87f6 0xf3621c83cc85b3)) (q (w 0x126a21cc0090e91 0x13a403741cb8396 0x105419f474989b6 0x743554415809a) (w 0x1e2e0ad869c8d57 0x116a3d3c4210835 0x12442e447a9888e 0x16c0a281f08f57)))) (q (q (q (w 0x1ebe05484bc8f5b 0x1a6a3d8c2cf05e5 0xc1c23a47b38096 0x14d423747b588c6) (w 0x1419b85e28a6b 0x1ee619a83028f6f 0xe3c3ddc31b0825 0x1efe18d84808f7b)) (q (w 0x2c405683bd01d1 0x1f061e083e88163 0x3623e1c0a1021d 0x1e404647c58142) (w 0x1f26022807e8f8f 0x50a3e5c0d304d9 0x6ec36c47cd844e 0xaa4026810e8db3))) (q (q (w 0x1dcc15347cf8e6a 0x1f437f47738216 0x12de1d184b68dff 0x13823e8c3a30cdd) (w 0x7ca05dc5130176 0x9413747d380ea 0x1b3c011826c8fab 0x1f3413647d78462)) (q (w 0x144a3ecc02302aa 0x7413747db8dea 0x11431447dd803e 0x9b23efc2a50556) (w 0x1f8611782a30142 0x9b23f1c315083d 0x57413547e581aa 0x1e9e1c787a68fcf)))))))) (q (q (q (q (q (q (q (w 0x50a3f4c10b0d35 0xa9a3f5c77b0efa 0x95433147ed8572 0x198e0cf873484ab) (w 0x1fbe07e80ef0ae1 0x158606480bd0ac1 0x1fc62be81930b0d 0x15b23f9c0b707d1)) (q (w 0x2fc2c047f581e2 0x78a2afc5610abe 0x163c2b0c0610292 0x5242d045818a9e) (w 0xe8c1e247f78b12 0x1fe60648260878b 0x78c0ef80390e8d 0x1ff624a849e8ff7))) (q (q (w 0x12623ffc22d0d69 0x7f416441a7834e 0x1f663ec826e8933 0x2006119875b04d9) (w 0x16ca3adc7430eb5 0x60410740cd819a 0x12ea0c0c08f0116 0x28c1f448038462)) (q (w 0x50432348058156 0x201e21081228c8f 0x154a404c15103e1 0xe40ce455380c2) (w 0x202e19c848c833b 0x6760ef819d03c5 0x532406c15f0d01 0x203e0ef81e10022)))) (q (q (q (w 0x204623187a30f69 0x1d0a3efc1a90fbd 0x1e843a5826b0042 0x1ed40c181870f46) (w 0x17762ee815d08ce 0x13de26e84f7101d 0x7ba407c05b06e5 0x109c2204813835a)) (q (w 0x141e0388506902b 0x1cb240bc07b03dd 0x1f430a48198666 0x1f40ad81f09037) (w 0x207e19a8718903b 0x122a410c0f909ad 0x150c1d548238656 0x5140f54825897a))) (q (q (w 0x110a413c26300b6 0x31426b48298f3e 0x1c5621387149057 0xa5a1dbc3b70981) (w 0x3d441044c1843a 0x20aa416c4dd1043 0xedc256482b8182 0x14fc22483b78956)) (q (w 0x112626e84e309e2 0x13c6034806509bd 0x128424f82ff08dd 0xc0a0dfc1bf0386) (w 0x11be246861f0096 0xb36166852707f1 0xfe60e281d10915 0x9ac3d0878f0e85))))) (q (q (q (q (w 0x12b2293c15d0e96 0x32c005453f888e 0x19fe0c3867e8c3f 0x9aa3d0c4470901) (w 0x179a124c249049e 0x14f4112482f80da 0x14f60d486c8844b 0x3fe26d84eb01fd)) (q (w 0x15ea275c07d03e1 0x5140ee86c983e2 0x8920eec1f500b6 0x1f419d42258136) (w 0x9dc10282ca8677 0x20c603d862a840b 0x1f4a419c27509b9 0x1f40f947d38356))) (q (q (w 0x20de0308548906b 0x15461c1837b0aa1 0x7ba41cc3830881 0x162241dc19f0416) (w 0x53c0f8483d8c2e 0x125c411483f841a 0xf461e8840e9047 0x19de33b86eb090d)) (q (w 0xf4621f83d10255 0x10fc095840707b1 0x21061bf850a8dd7 0x43a27ac4f50549) (w 0x10a42894843808a 0x3f41e848458856 0x8ee0ab823a908f 0x21260a2827304dd)))) (q (q (q (w 0xb2a147c28f03c1 0x160a424c1e31092 0x21022ccc5990192 0xfcc1e8844101ee) (w 0xe04221484187e2 0xbe416f484b87e6 0x11041a08410909b 0x5843ba4411884a)) (q (w 0x1dd601580cf00ee 0x43a02bc0570245 0x1fb2087c005000e 0x15f2091c1430f9a) (w 0xb0c02b484f81fa 0x2ce059811e80af 0x168a428c4250b91 0xa0c36e48538c32))) (q (q (w 0xa0411487ca8dbb 0x215611f827e8f97 0x138a42bc14503bd 0xde4221485984ea) (w 0x210421f485b87e6 0xe461c8850a9083 0x4a427084110a25 0x1a1242ec06500d2)) (q (w 0x109c32e46858326 0x3ec19084128cbb 0x217e0e281428643 0x1baa3d4c1490f51) (w 0x153a375c3f5017e 0xdec2cb486180c2 0x1a5c09548638882 0xccc0d84697817e)))))) (q (q (q (q (q (w 0x10fc210869690cb 0x7410d43f587ea 0x219e37983ea8d2f 0x1842aa80fd0a9d) (w 0x2a434c12f0256 0x219a435c0d501ae 0xcdc377486785d2 0x21b63cd83728ddf)) (q (w 0x1a3c366881f0bd9 0x1b9437985d10f36 0x8ea2e8c7b505d2 0xba41f5423b827e) (w 0x207e0d7848c8d9b 0x131e31287c1098d 0x1632135c85704d5 0x2a2b6c56d01e2))) (q (q (w 0x9c0b246258206 0x197c2dc85708f83 0x55c0c184628ae3 0xd461a8841490af) (w 0x95220ac0a30b7d 0x1c3ad4255844e 0x4e609c81be8b7f 0xcf20dfc37d06c9)) (q (w 0x181c1d683bf05a6 0x1aac0108740867b 0x155421385488e83 0x21be0e281b28eb7) (w 0x2a2d7c14f0b5d 0x5743da4871845e 0xe001822090e7 0x1722110c51b05b9)))) (q (q (q (w 0x174216ec46d08d6 0x1b943a6886702fa 0x17261f786a682fb 0x140427c80010299) (w 0x191422e400189da 0xfac1c782d7095a 0x8bc3f2414d87d2 0x13e60cf814289db)) (q (w 0x1f92280c04f03dd 0x1c440945d18466 0x1a9e0fe81de8c8b 0x1a723f2c2ad0545) (w 0x48a409c2710156 0x48a433c2a9057a 0xb52091c867034a 0xa9a0d2c2e10bde))) (q (q (w 0x12943a9486790e2 0xc421d80568ea7 0xb520c0c08b0302 0xe1c1c2843b0166) (w 0x2ce02a80730302 0x15c09082c10285 0x2bc01780310876 0x15e09880b28063)) (q (w 0xe0403784e70bed 0x6060d6880a8167 0xaaa160c0d50db5 0x106a1c2c1ab045e) (w 0xafc433443b886e 0xedc24986d089cf 0x16942d1844708fa 0x85c118818d035e))))) (q (q (q (q (w 0x177c15382a90486 0x48c0b58499055a 0x9aa1dbc57b0b42 0x177c1518273031a) (w 0x2c1178499055a 0x9ae2bd81fd076e 0xee4236846b10a1 0xe0c32484a30882)) (q (w 0x9f40a387fa876f 0x165c02b85690172 0x16f42f3806d00d2 0xac401a857b03fa) (w 0x15742cf8593055e 0xabc158859f076e 0x164c08d85770932 0x15e2bd85df03fa))) (q (q (w 0x169c240845703bd 0xce42cb85a310a6 0x10dc20e8315066a 0x7f408d857700ae) (w 0x9ac2d085930af6 0x11b430c87fc80af 0x51c29d813b03be 0x179c208806509e2)) (q (w 0xabc158809301fa 0x15ec0fe85930932 0x168c42987a0876f 0x166c34685970666) (w 0x1b5418a83a50b4a 0x167c21b872d0836 0x7f408d8577076e 0x15c00585930af6)))) (q (q (q (w 0x48a02bc5a104d6 0x157403881eb029e 0xab416481f50412 0x15c0d481238552) (w 0x20fc3f6814283d7 0x165c2ae80791076 0x109c22086ad0706 0x9ac273857684d7)) (q (w 0x50a135c00b045e 0x32c11e8269029e 0x166c1fa856904fe 0x80c103827309da) (w 0xab40cf82c9058e 0x9ac2cf88670556 0x7ac005822f04ae 0x8fc3ed40cb80ae))) (q (q (w 0x104414b83810766 0x205438a82c7087e 0xacc213811b01e6 0x7ae236827e81e7) (w 0xe0c32484a301c2 0x26604c841284d7 0x13a402884db062a 0x9ac2ae806f00aa)) (q (w 0x9b410b829b031a 0x3f42f380b7001e 0x95c1af807b0b7a 0x15dc01a805703b2) (w 0xabc158859f01e6 0x168416582730592 0xb72028c0cb0b26 0x1ab425184250846))))))) (q (q (q (q (q (q (w 0xabc028859706f6 0x164c2d082c90562 0x50a028c59f0196 0x13a40d084ef047a) (w 0xd7c037883f03de 0x1574038803503b2 0x216c34f868c80df 0x2320d0c6ad0846)) (q (w 0xfac17885390612 0x19a41f781a10b36 0x2dc007806f0b2e 0x1c402a85bd0bce) (w 0x82410182070aba 0x3cc2bb805103ea 0x32c2c980570b3e 0x1ec3dc40518b42))) (q (q (w 0x197a037c05100ae 0x166c16b83eb016e 0x107418a868d06c6 0x10841bd85930aee) (w 0xb6c35b850c8343 0x19a435683b910b6 0xd34235850c847b 0x1072135c4a10946)) (q (w 0x8242ae80710a02 0x684089826b03ea 0x1ab41f784210772 0x1bc2cb837b0cd2) (w 0x15c2d080510806 0xe0c05940518196 0x2ce21b857680df 0x2b4089c2330b49)))) (q (q (q (w 0xc54209838f0726 0x15a402d80af0bc6 0x1bac07e85e7016e 0x166c028800b0b7a) (w 0x164c2cf80f30aee 0x3c1ee40f38196 0x1ab41f88405063a 0x216c16d87650d1a)) (q (w 0x3cc2cb837b0cd2 0x14400580930b3e 0x1b7a079c5a10b36 0x1e640d0c5a50466) (w 0x168c30a82d7028a 0x1e43cb8373089e 0x110441c83770aba 0x1a541eb42dd8b42))) (q (q (w 0x157403c837305ae 0x10841bb8383087a 0xa5c11f86f4876f 0x46c0778845058e) (w 0xccc0da43f58566 0x4c42f181ef0242 0x7d4104855d00f2 0xfd42bb826b015e)) (q (w 0x110c3cf83f107e6 0x15c16e8421076e 0x164c2cd80510016 0x3cc20185a10196) (w 0x8f41fa86ac815f 0x100c057859710b6 0x164c2d0859b01e6 0x172420740af8196))))) (q (q (q (q (w 0x11b422c40f3887e 0xac415784a709c6 0x104c14c829b072e 0x145c01d80390a46) (w 0xe0403785130bee 0x104c22383248243 0xfa42d2838f029a 0x48422183ef0df6)) (q (w 0x179c00780f30846 0xf3c04985b90822 0xa2a090c0fd01aa 0x2b40a7825101c6) (w 0xe9c2e886fb04e2 0x1cea056c0d50466 0x167c1d283ed05c2 0x3540ec835f0242))) (q (q (w 0xbd4035831c81c7 0xb5c17883670b52 0xfbc1dc859f0d5e 0x19a435683a5073e) (w 0x38c2cb862f06f6 0x24c05780d5015a 0x32c2c980510016 0x2102028c5a100ae)) (q (w 0x15e2cd812b018e 0x2b609580b701e5 0x15dc2cf842700ae 0xd40768105021a) (w 0x108c285405780a2 0x16f442380c70186 0xd4076859f0822 0x2152057c5931096)))) (q (q (q (w 0xa5c1638203040e 0x15dc32882b30236 0x3b42cd80af020e 0x3b405640af8b26) (w 0x95c0288057015e 0x25c0a340cb8b3e 0x1a140ef82b1055e 0x15ec42981fd0932)) (q (w 0x25e2d185930b72 0x19a422182f70a2d 0x5340a283ef08ba 0xf3c2d184470d3a) (w 0x179c00780b70b4a 0x114424685930b72 0x12c02680090b42 0x108c12b8057015e))) (q (q (w 0x1442cf80cb084a 0x135413985aa81ab 0x145416183ef0596 0x18d40a1844303ea) (w 0xd7c418806f03de 0x7640258045006a 0x165c3de862e80df 0x2dc2f3800f00de)) (q (w 0x3b42d085b9012e 0x15c0578593006a 0x1094211842104ae 0x168c02884270aee) (w 0x32c06a844f0b9e 0xfbc3f9406f8b3e 0xb54221839d0b7a 0x18d42d8849706ee)))))) (q (q (q (q (q (w 0x12c022804d0916 0x25c4178596812f 0x2ea071c59f0b26 0x15a422183f70172) (w 0x165c2de87cb06f6 0xfe40a780970286 0x38c2bd81ef03e6 0x108c21280d500de)) (q (w 0x13401a859f0196 0x15c057804b008a 0x1002037c25700a2 0x4ac1638297016e) (w 0x25e2c985770566 0x3b402b806f020e 0xf442cd405780a2 0x167c21380ad00df))) (q (q (w 0x3b4080810b0aee 0x2be02880570016 0xe4c05cc2af0445 0xe420982990536) (w 0x144c28284e10076 0x179c06384230a22 0x104442585bd00de 0x164c04980ed0b36)) (q (w 0x21742f3406f8b3e 0x110c2dc84230702 0x24c076857b015a 0x28405483e907de) (w 0x164c2cf825700de 0x14405780570016 0x24c0ec81208127 0x167c037862f06be)))) (q (q (q (w 0x2a405085a104ae 0x164c02880570016 0x40c04b406f815e 0x15c00580af00de) (w 0x1bc2028c05101da 0xe4c29f4057809e 0x24e1c2800a80df 0x25e02680450bc5)) (q (w 0xe42056c0a70f5d 0xccc18140af872a 0x6c417684508177 0x32e00283330c3a) (w 0x206a06ac1610d01 0x5fc27c40e382b6 0x190a079c1f103e6 0x4860038461075e))) (q (q (w 0x1a1a0a6c0070e81 0x10620d8c009021a 0x1c1c00541b5865e 0x8f61d286268447) (w 0x8ea0dac1b50cb1 0xcd40d8423b8cfe 0x9460fa81ec8363 0xfaa135c1a90e55)) (q (w 0x1652161c021003a 0x108443142dd86f6 0x155c0a4854c85e3 0xe0611684f8863b) (w 0xa9a1c2c53d0e21 0x1c921c0c2a90702 0x404005439182be 0xe7e17784b0872f))))) (q (q (q (q (w 0xebe177815f08cd 0xe1629e83970709 0x1dba1cbc1a90015 0xb2c16381f5055a) (w 0x1b8c02585b6876f 0xfd606b805087a3 0x7ca1fbc2830285 0x8bc133800b003a)) (q (w 0x10060f7857a87f3 0x1f52202c5810af9 0x7c0b3440f804e 0x4ac2dc87f488af) (w 0x1176031812e88b3 0x11860d587cf0919 0x47a0a6c01d0299 0x149c2bd44a780aa))) (q (q (w 0xb1c13981f509b7 0xdca271c2c90932 0xd3425044e780e6 0x1c6a1a6c37f0882) (w 0x3bc096437f81ae 0x1400480da89d3 0xed404e850a81b7 0x13be0b681de876b)) (q (w 0xf400a816d0e8d 0x4b40f181e1012a 0x125200ac243025e 0x5d429a40958326) (w 0x13de27784f6892b 0x5616580150591 0x1eca042c085024d 0x1afc26a41278012)))) (q (q (q (w 0x14060c9829a89f3 0x193a285c2ad0591 0x17a2182c30b060a 0x1ec005430b82b6) (w 0x2943034515906a 0xe4c20945178216 0x149e22385a28a47 0x4b229ac1f30af5)) (q (w 0x3b4095453980c2 0x15c422c858c8a77 0x14f60d583b688b3 0x128229fc2090591) (w 0x9cc16345718412 0x14f629e857a8b03 0xb601680cf0bc9 0x115e0f7845703d9))) (q (q (w 0x20d22cac2d70f31 0xe4c3dd45ab82be 0x15fe2c1857f0b0e 0x144a1a0c3410645) (w 0xf6a2e4c3f107e6 0x1141fc45cf85b6 0xf6a1fcc26703e6 0x15ea2ccc70f0b32)) (q (w 0x87414d41c18382 0xf741d983988ba3 0x20b409645e587b6 0x31413a82770562) (w 0x185609782cb0592 0x20ac14b82af09b9 0x208441941298252 0x864094812b04be))))))))) (q (q (q (q (q (q (q (q (w 0x866033806b0253 0xb2c30a82b104ee 0xccc237425f8592 0x14a61a7852888df) (w 0x16c230ac0bd0b71 0xf0426a46278666 0xafc21b879109f2 0x7bc0bb85e88783)) (q (w 0x33c30f46518356 0x196605388428c3f 0x78a042c0890109 0x89c136467f80c2) (w 0x7f436446818502 0x1e9c1ec468783ea 0x13842e44695887e 0x2340e481b28d3f))) (q (q (w 0x18cc19b84528d7f 0x6ac24446d18e9a 0x82e105857a8913 0x50a17fc2ff0929) (w 0x9ba36dc1790c16 0x1404b46398c72 0x12c2ff80968dbf 0x49c0448634812f)) (q (w 0xdd41a783728113 0x5943e08682869f 0x200436d827082cb 0x18340e382310b7e) (w 0x18d640180a90dc6 0x1a0e01380250435 0x12bc232865708e9 0x105c26686e2895f)))) (q (q (q (w 0xcfc22786530972 0x1f0a378c0050462 0x12142db82ab057e 0x12bc378861d104a) (w 0x741b9834f06ea 0x14118802301ae 0x43a257c683000e 0xaac3bd81430576)) (q (w 0x5543eb84850b6e 0x8c4138801f0c3a 0x79425c42bb8d06 0xdd437884770576) (w 0x9c400f8161069e 0xaee3418231095e 0x13d200fc01f0d2d 0x1314266864701e6))) (q (q (w 0x15ea257c2310972 0xaec2cb44c58bbe 0xaf415c81428577 0x191e20a800a89eb) (w 0x12bc227863301b5 0x11c02783f70d9e 0x92436781c7035e 0x7cc262424987a2)) (q (w 0x9cc11882ab008a 0x15ea124c2490d9e 0xb240fa812703fa 0x194a1fbc3d1055a) (w 0xdd42f1844f07ca 0x117c12a8142895f 0x13c1ba84af02ae 0x183433381c7008e))))) (q (q (q (q (w 0x55e1e8824907ee 0x71e30681c70db5 0x92611884cd0971 0x117c0a187df0425) (w 0x13402283750492 0x9b40bc824f038e 0x8c41e8815704e2 0x2c266863482af)) (q (w 0x177a124c1570427 0x924331857b04e6 0x2c31a82530286 0x9c4136817902ae) (w 0x84c32341798462 0xaec2cb815702f2 0x9c40e386e282af 0x1b2a0bcc23104da))) (q (q (w 0xa7c3f441c78866 0x9260a0877e8427 0xdd2127c1cb0936 0x94e03e82eb0652) (w 0x956168839b0e75 0x23c046802b0265 0x4ce15f86c0811f 0x6d215dc0090b7d)) (q (w 0x2428b41b58bfa 0xfde15083f887a3 0x166204bc045012d 0x6f404a43f9879e) (w 0x10ce0d581ee812b 0xb5204bc005012d 0x1f440442e585ca 0x12be00c818a8937)))) (q (q (q (w 0xcec0c1807d10d9 0x89219dc2ed0962 0x1a2415a80370022 0xb1c37b86790ff2) (w 0x145e2f087388963 0xd662d8835906e1 0x104c20680ed100d 0x1cbc0c187328b33)) (q (w 0xe9c11a84bc8b7f 0x17f60bb867a897b 0x18d6003800900fd 0x8921bec37d0881) (w 0x8961318261047e 0x1b3a11fc6690b2d 0x9860a785af02fe 0x7ca05ac1350169))) (q (q (w 0x1d6420f41358a2a 0x1a8420d4515883a 0xe8c337833907d2 0xd0c27e43398ba6) (w 0x152c164434386c6 0xf40dc843489fb 0x46201ec297052a 0x1eac2d1411985fa)) (q (w 0x128c250846d08d6 0xaa432c82a4852b 0x10d63f7856c85fb 0xa62236c2b30add) (w 0x213c2c141938326 0x160e3d1857a8adb 0x16222d7c6510af5 0x7f425046478192)))))) (q (q (q (q (q (w 0x73c04582108cb3 0xdcc02482228117 0x1e22333c5d70bda 0x5b422d466f800e) (w 0xc04251445b82ea 0x8cc05085f28cf7 0x1a0e22680ac8467 0xb9c187873d060d)) (q (w 0x16142c34689889a 0x1b9c18282d48b0b 0x1a5e1d186aa860b 0xb52350c1350af5) (w 0x592187c723061e 0xc2a0b2c15b02aa 0x9cc165430b80fa 0x1b060f881f50d57))) (q (q (w 0xdd4150802504d1 0x1f41af81570a2a 0x1682365c15b106a 0x20d40c685a30f42) (w 0x55c185845301aa 0xc542d2815b06be 0x1f40ad86c10d96 0xc8a360c35f02ae)) (q (w 0xd161a281c30a3e 0x111c27b82b70ae5 0xec0b6834508fa 0x5b612181e103be) (w 0xc8c2ab83470105 0x148422d81730682 0x12b41ca84e10c22 0x11e40ca82a5042e)))) (q (q (q (w 0xb2c121816d031a 0x52041c2c9055a 0x5ce2ad816d80c2 0xe5428140838106) (w 0x116c0c68611054a 0x155c1a0c4470f42 0x90c2cd817302da 0x20c16482ad0596)) (q (w 0x20e20181090b36 0x154c27b834102e5 0x6340d981e1036e 0xb2412182ad0552) (w 0xc542bd82570596 0x3412b80830a2a 0x1b042bd845301aa 0x15ec0fe835f02ae))) (q (q (w 0x7ec0b640838d82 0x15ec041855902db 0x51c0ce40838d82 0xadc27f8557056a) (w 0x137c17684fd03fa 0x184032861d0a92 0x166c09680c300b6 0x15ec006828d0256)) (q (w 0x145408480ed08ee 0x196c3ee41738666 0xbb438186570c3a 0x6ce199867102c2) (w 0x55c36081730105 0x1d7c246408386be 0x14542288027004a 0x55c19981b30c3a))))) (q (q (q (q (w 0x13120b9c07706be 0x9bc113827301e6 0xdd4013802504e2 0x614113828a8367) (w 0xa4138826f0056 0x6de3ce8442830b 0x15ec26a848f0cb1 0x6140a1815b057a)) (q (w 0x6dc067866b0d02 0x6161bb80770b36 0xa4139815b0989 0x1e7c067802b01d2) (w 0x6141e383cb0886 0x17d42f0837700ee 0xdac0d94185870e 0x39a0c2c077030a))) (q (q (w 0x21bc35f40e7877a 0x6cc33284988367 0x9431c41b38af6 0x9cc20741b786de) (w 0x20c03b818506e6 0x1312145c005000e 0x23c02c81c9106a 0xa2c03b82cb03ea)) (q (w 0x55c0e38005030a 0x72c1e0408f86be 0x5cc04781330716 0xd7c0ab81c7000e) (w 0x114c06a818502ca 0xd7c0ab800702e6 0x20e00380050106 0xaa40eb811d09f1)))) (q (q (q (w 0x11d427a82d105fa 0x121413881870f9a 0x1814338801d0fba 0x354229870302c2) (w 0xd3a047c35f02ae 0x1e6c1c681870fba 0x1c0c17681610cae 0x19c4241808e823b)) (q (w 0x114c1858211023a 0x20c1af815701aa 0x23c0c38472811f 0xdcc1868470823b) (w 0x23c08e87dd081e 0x19d40d387cc823b 0xd7c0ab808f08a2 0x20c1a7833f0616))) (q (q (w 0x143ee840f06ea 0x55425787d8811f 0x474108808f027a 0x20c1a7833f0616) (w 0x143ee840f06ea 0xa24113867c811f 0x1f40ad830b01e6 0x23c13984c5000a)) (q (w 0x7431c408f8106 0x1bac2cf40f3836e 0x4762b480830b36 0xa41ff83c905c9) (w 0x83c0bb802d0dba 0xac06780910116 0x17f4107402d80ee 0x1f3a045c11d019e))))))) (q (q (q (q (q (q (w 0xab4079808b038a 0x7d416582c904e6 0x23c01681310106 0x17040d9408b823a) (w 0x1dc015800500b2 0x74c0e482a88123 0x43c045808d0122 0xac041802d0262)) (q (w 0xae08e808f00ee 0x177c251824303d5 0x95c2d081fd0932 0x20e0e18658805b) (w 0xac1bb802d0932 0xae2bd811d01be 0xac3ba83771051 0x1dc0158605011e))) (q (q (w 0xa04134402b811e 0x474067885f0f9a 0x20d441f81f11076 0x23c03b802b02b6) (w 0xb6003878a8057 0x39a03bc01d09b1 0x14071408b8786 0x2460fe84a2811f)) (q (w 0x5e2067c0d70c85 0x194c41280a9014a 0x28431640e38462 0x1ec13540e7814a) (w 0x1d42bd40f3800a 0x4f63c7857a823b 0x5560fa81fd0801 0x1bda09fc13f0c81)))) (q (q (q (w 0x57c408416180b6 0x61c3da41658c1e 0x62423a417388c6 0x8c12241798622) (w 0xba41a782d4830b 0x10ca0c3c68f073a 0x1c74416418980b6 0x6de23788648367)) (q (w 0x7160fc827d0595 0x26607b80990255 0x71e011801d0bd1 0xb240fa81890259) (w 0x72612385f28313 0x74e1ba804f0511 0x75e0c1817708c9 0x1faa0f5c15f0fa5))) (q (q (w 0x7b43f382a5039a 0x7b42bd41f982ba 0x91e3bb85a4841f 0x9ae21184250bed) (w 0x165a145c7450b49 0x1572031c55d00c6 0x1d6c21f42b59072 0x3bc43042d18c92)) (q (w 0x4bc41b812b025e 0xc2e22385a485cb 0x1ca20a5c14b0809 0x1c24174800b009a) (w 0x1d1418584808623 0xa842d1844f03a6 0xc542d0818d0356 0xc2e175807d06ea))))) (q (q (q (q (w 0x1f418581851069 0x1430e8110830b 0x446175807d000e 0x12ac24784bf09a9) (w 0x111c26082ad08f6 0x9342c485a5043a 0x113c1448351011e 0x1407685a10b46)) (q (w 0x1f41ba8315000e 0x614088859305d6 0xb041cb81f28223 0x1e6405486a8830b) (w 0x6ac0d485a30016 0x7d435584ec8617 0x1ca42ca85a28683 0xd04005804d103e))) (q (q (w 0x6140a2830b03de 0xd7c0ab85a508a2 0xb2a0c2c3110b42 0x4ac39b825b03ba) (w 0xa2416b87990b3e 0x12f42d2873700b6 0x3b40d585a3089e 0x4042bb85890b42)) (q (w 0x3cc005810b0b3e 0xab40c4430b8622 0x61417941898e6a 0x16c3958289059e) (w 0x1c0768189025a 0x115408580a10012 0x62633c8588830b 0x1c242f983418b36)))) (q (q (q (w 0x28405381850b42 0x25c1a0418581da 0x3b42d5800b0622 0x2c01581888623) (w 0xc4407683cf0dbe 0x1e6407585a2868f 0x51416b85a508a2 0x3cc0f9872902ae)) (q (w 0x16841af807b009a 0x4441a3859a86a3 0x44618883510016 0xab42da868b03dd) (w 0xd1e30d87268623 0x1b6424083150e51 0x1e6422382d708b6 0x2c01a83470b46))) (q (q (w 0xb2413982430fc2 0x56c2d084510596 0x7cc2ff81f5028a 0x16940ec828d03de) (w 0xa8a1a3c3110b6e 0x1f40058185045e 0xd1e188834700f6 0x98a1a8c3110551)) (q (w 0x162418882a5042e 0x61409a8145068e 0x142c39a413586a2 0x1f400581ed03ea) (w 0x15da188c62b1062 0x18fc2cf8737057e 0x166c2b480e90baa 0x27c05580c9017a)))))) (q (q (q (q (q (w 0xaac10b874304c6 0x51402d877d0e6a 0x1f4005818502f6 0x53c2c488310c56) (w 0x3242cd40e98622 0x73422b8661026a 0x1d0c05581430b12 0x1cd4155871f045e)) (q (w 0x3a40038009030a 0x205c03e800a826b 0xaa40a181cd0c52 0x3a609a80e90e3e) (w 0x3a607481350221 0x17f43a582650285 0x44405b812e8223 0x44602d8005044e))) (q (q (w 0x4d6156868b03d9 0x804419414f8552 0xd441582c9058e 0xab42cb845d02d6) (w 0x141c2ae85890552 0x1834002816702ee 0x167a0a7c0e9029e 0x4ba0b5c5a30e42)) (q (w 0xfbc11f4177904e 0x94401383eb02f7 0x5dc05b80c90b36 0xab407482c903ea) (w 0xaa415582170b12 0xaac0a784c90c1a 0x1b140ad8134829f 0x4d61548007029e)))) (q (q (q (w 0x5de09a87350015 0x1bc2cd80e90c5d 0x4d400580ab0e86 0x85c0a785a50b42) (w 0x1bc303859e80df 0x4d400580ab0b46 0x134c11e406f81d2 0x16c1b482db0b36)) (q (w 0xc540ea81430ca2 0x1bc07580e50912 0x114407485a10b2e 0x4d4005822b029e) (w 0x48c21c406f82ee 0x1be155814f00de 0x1c7c15482bd0285 0x19443c2814281d7))) (q (q (w 0x3aa091c1ab0e3e 0x1d2c36240eb8356 0xaac03f8635038e 0x1de43be81230552) (w 0x1ccc10681530306 0x6ac07480eb00de 0x1fc088843880ff 0x1ccc0a981830ef2)) (q (w 0x1bc155812301d6 0x1fe02d86ed0356 0x1bdc13982690b11 0xaac15681e9058e) (w 0xe94055859b054e 0x24085860707a2 0x2a075c07f00b6 0x1a42038c07500e2))))) (q (q (q (q (w 0xdf421081bf0d4a 0x1c42ae859700b6 0x1bf42d2407181d6 0x16c1bd816a80eb) (w 0x1c603f80710b2e 0x1052075c66f0b49 0xe9c1f684bb099a 0x1bdc2c44111846a)) (q (w 0x166c1af8157026b 0xba422784bc829f 0x2c03f805b029e 0x5ae038807b00fa) (w 0x2c0b58111029d 0x1c402d807b00fa 0xa0c14081428223 0x16242b4822f04d2))) (q (q (w 0x53e05b80c9017e 0x157415382ad0a7d 0x166c160830b00f2 0x1ec03e800b029e) (w 0x1c407481e9033e 0x167c205812c82d7 0x85c05584ad083e 0x111c240831502d6)) (q (w 0xb04185874d0b42 0x168c02d814f0b36 0x3a40f4819f031a 0x1c403d807d0016) (w 0x1fc08884530b4a 0x4b2038c05b025e 0x9d401e407f80da 0x169201ec16f043a)))) (q (q (q (w 0x8a42d241118746 0x5ae11685a4829f 0x16920bbc4b90b49 0x11342d241838976) (w 0x6fe26485a4830b 0x16920eac4a508a5 0x129411c41e9896a 0x89e26185a48403)) (q (w 0x16920f2c1e50b49 0xe842d24229873a 0x8be25283ac845b 0x169211cc4a50761) (w 0xe9c2d2423d8752 0x99625985a484a3 0x1692118c2310b49 0x12942284235846a))) (q (q (w 0x86e10d85a484d3 0x1692140c4a50d5d 0xf342d242838d66 0xc2e2a185a48583) (w 0x1692188c6b10b49 0x1b542d243478e2e 0x93612685a486a3 0x16921b4c4a50d39)) (q (w 0x129421c436b8eba 0xe1e39885a486fb 0x16921c6c7d10b49 0x16dc2d2439d896e) (w 0xe8e36785a48743 0x16921d3c6b50b49 0x19342d243a98dc2 0xec61e285a4875b)))))))) (q (q (q (q (q (q (q (w 0x16921dec7ff0b49 0x20942d242bb8576 0xf1625286d68783 0x131a0bec4a502f9) (w 0x12940a643c7894a 0xf262528812829b 0x32a090c4a50241 0x129411d40cb894a)) (q (w 0x6c625281b08477 0x1692056c0ad0b49 0x174c2d24385870a 0xe061c085a48797) (w 0x13e219ec4a50679 0x1b8c2d243cd894a 0x93e252824e879f 0x1b1a0abc1570b49))) (q (q (w 0x129438243d1894a 0x100625286d087ff 0x92200fc01f0b49 0x129428a4249894a) (w 0xce619c85a4880b 0x1692205c4bd0b49 0x1a242d2426184c2 0x108e34185a4881f)) (q (w 0xb2187c30f0b49 0x61c2d2402d894a 0x8ce11985a4830f 0x1692071c0e30b49) (w 0x6e416444338d2e 0x96426e82b10526 0xaa20dcc27704ea 0x181a149c387072e)))) (q (q (q (w 0x20f416543878222 0x16443cc858e8873 0x128417f849e889b 0x114602d860885ff) (w 0x16442c787a90af9 0x115e10e850088a7 0xec201dc03b0a45 0x93414580ad0146)) (q (w 0x13cc1c980168147 0x135c135401784d6 0x118e05b8848849b 0xb2238c4890af5) (w 0x482239c05101ae 0xe0c2b8412181ae 0x11e60ff856088eb 0xd7c0ab81b10471))) (q (q (w 0x12262f084e68907 0xdbe03985e106dd 0xdd224fc061025d 0x9ec16544a58b96) (w 0x1204034861103b6 0x111c09781c50132 0x1554434855902ae 0x2c2ab8335066e)) (q (w 0x127c18a835f0a8e 0x100432b8186838b 0x7ee0fd867e83b7 0x76c13382ab10d1) (w 0x88c19a804f009a 0x34c2528373038a 0x2dc05283e106fe 0xa8c2dc854e838b))))) (q (q (q (q (w 0x76e2aa82c9055a 0x104c21a81370b31 0x17c0d94137871e 0xb2c097812b04fa) (w 0x4dc2b1858d0562 0x10c16482ad0546 0x7d40f9826703b6 0xcd4027804d03de)) (q (w 0x2941f0837f0016 0xc5406981c50af6 0x2942ec80b7094a 0x17e25283e106fe) (w 0xf841bf817d00a1 0xdcc2f0822903aa 0x129419b805f00e6 0x34e407812e80bf))) (q (q (w 0xf841bf805f0015 0x1e7c1ec405f814a 0x17c1c780b70b36 0x8b416a41378c3e) (w 0x1dc1a781d50cae 0x6ce00e84670c3a 0x10e021804d023d 0x7cc133844f0781)) (q (w 0x29402f82390bfe 0x4dc024804f066e 0x10c0988868838b 0x2dc0e2857b08b2) (w 0xeac1e1878101b6 0x29402f81370906 0x1ca4434857a8087 0x15429d811e838b)))) (q (q (q (w 0x10c22c81c50262 0x1e041d583c30906 0x17c09b80db016e 0xcd42524043814a) (w 0xf72021c1370086 0x2dc2cd82d7071e 0x129a021c04307ca 0x13ac2bd40558262)) (q (w 0xb2408b850c80bf 0xad410483f1069a 0x166c09583d90aba 0x2dc11682d505ea) (w 0x941a78403071e 0x10c05280dd003a 0x36c301822e81b7 0x10c05280dd00ee))) (q (q (w 0x8741e8859281b7 0x1e84223818d095a 0x8b42c485a30b42 0x18741c780db0bc2) (w 0xdd420b831500ee 0x29406e801d004a 0x9401181b30086 0x1de02180a501ba)) (q (w 0x109407d80f70d3d 0x2dc1ec840d0826 0x941ba8315001a 0x10c06e859b003a) (w 0x1dc2cf80a5071e 0x145c273800a804b 0x8a41f280a50bc2 0x16740fd4077804a)))))) (q (q (q (q (q (w 0x7940bb40db8aaa 0xdd419b800a822f 0xf9405280d10b96 0x16e406d411f804a) (w 0x69c0a140db8296 0xef410882870316 0x13d4152413781b6 0x7a410882870316)) (q (w 0x15ec09b80db090a 0x91c00c8077016e 0xb5418683750046 0x8a41f2801d069e) (w 0x10c08f80d90bae 0x6601283e1014a 0x45a06dc4851069 0x13ac23b813f046e))) (q (q (w 0xdd4011807701b6 0x71c01283e5003a 0x10c08f80d90032 0x180c0694019814a) (w 0xf9400c8281016e 0x16ca00cc02507c2 0x16ea03bc025014a 0x177a069c0b7038e)) (q (w 0x167c069857b107a 0x294021807701b2 0x941f280190dde 0x107421084408033) (w 0xddc30e8333008a 0x187400e800b0c9e 0x941f280a50032 0x941f284a48033)))) (q (q (q (w 0x34e23c855c80ef 0x4ba06dc49f0aad 0x15ec06d80d30af2 0x26c00140d3816e) (w 0x12b414880370482 0x34097812b0952 0xe00585870b0a 0x20e204dc6210901)) (q (w 0x156407f84e1108a 0x12b410f821d0136 0x13ac0fa82788137 0x159207fc56701b7) (w 0x26c07f844701b6 0x344097812b006e 0x7543a680b7001a 0x172c06980030016))) (q (q (w 0x100c052838f016e 0xca416a82f5062a 0xcd438c874d0736 0x10c00c81d500ee) (w 0xdca001c0250222 0xf9400185e10b96 0xa22001c0250736 0x1d3c0b4401d803a)) (q (w 0x15422c802306fa 0x180c0398375009a 0x1cf401180d90a8a 0x7540528043016e) (w 0xefc1e182d30032 0x941f083e50502 0x74c0f940238006 0x15422c407780f6))))) (q (q (q (q (w 0x114325405590d2 0x1dc2bd80550137 0x29405b800501b2 0xf9414083bf0786) (w 0x94011800307c2 0x2a011c0430032 0x294011833f0ce6 0xf841f2828105a6)) (q (w 0x8e00c80250006 0xf94052801d0015 0x640018025003b 0x3b402783d080ab) (w 0x4bc02d83750256 0x29405b802300aa 0x8e01283e50086 0x184034831d0449))) (q (q (w 0xd4079857b0af2 0x156095812f051a 0xc3437281e90555 0x199c1ba8187009e) (w 0xb240f487e4809f 0x1ec023874f0a96 0x15404d8005009e 0x8a41f080b70912)) (q (w 0x10c01283e50046 0x8e00180b70b7a 0x8c00c80030039 0xfec1ea4003804a) (w 0x1a4c1cc401987c6 0x173c1ee83b3013a 0x4ac01b806b05b6 0x454029401d825e)))) (q (q (q (w 0x144c2728081025a 0xee425084930922 0x192422081ff0cf6 0x7fc0ca81e08047) (w 0xb2a011c05b0046 0xc366402584b6 0x56412340438d1e 0x13e03e8244808f)) (q (w 0x14e02185ad0bd9 0x604049810b0015 0x3ec096405582b6 0xe6c16a406180ce) (w 0x17a4328816680ef 0x24e128800a8103 0x166a04dc3b507b1 0x27616b82e90cda))) (q (q (w 0x29616a830f0ea9 0x24e1f486c30125 0x14177840f068d 0x110c21382dc81a3) (w 0x5ec04940d3887e 0x125c188832b0662 0x24e0c28283014a 0xbbc37981e907d9)) (q (w 0x1b400a40a58d86 0x36e2cb80d983fa 0x1a8a07dc0b70bb5 0xfcc01b80f70026) (w 0x1c34097812b07ba 0x20ac13540ff8726 0x110c21f837900c2 0x9ac17c8786822b))))))) (q (q (q (q (q (q (w 0x3b40914117887a 0x47e37b867900b6 0xc1418983570f2d 0xa2c1d680eb089e) (w 0x3ae05480a70142 0x2ea091c3850af5 0x7d40f840bb82c2 0x171416341378af6)) (q (w 0x5d40e1827e8297 0x177c24c824301c2 0xf741eb84a30942 0xdc416b837703fa) (w 0xe3c12b833506ea 0x25c2bd80450b36 0x5b42a440978222 0x13a40b6854e81c3))) (q (q (w 0xb22070c57b01c2 0xcd43ab4167851e 0x16c03d80e082d3 0x1ee4039835f02ae) (w 0xcd42d840e182d2 0x25c31180e1008a 0xa6204bc33501c2 0xc3a940e181de)) (q (w 0xcd40048005083e 0x14c0284169812e 0x140d8810d083a 0x5a20b6c097066a) (w 0x24202841d00a6 0x5a60b68097066a 0x5d600480050ea5 0x6dc0aa885303bd)))) (q (q (q (w 0x15ec1e4814508be 0xc0ba83750096 0xcd404b816d0832 0x17d20bac169008a) (w 0x5a402281750b62 0x46c2bb4169866a 0x9a40a2846f089a 0x49c2ff81f303ea)) (q (w 0xc0c16b804b020e 0x5b40b4807b0e52 0x1caa04bc335012e 0xcd431980050096) (w 0x15720a2c09700f6 0xc0a0b4c2c90412 0x51603d8335028a 0xa1405a855f0255))) (q (q (w 0x16c42f08033027e 0x37408380ed06e2 0x49c31580970012 0x1403d81450096) (w 0x1e741ed4033866a 0x166c311808b0abe 0xcc3018089010e 0x3741b882d70b62)) (q (w 0x1ca409380970012 0xcd4002807b028a 0xce19a807b0606 0x110203dc8390a99) (w 0x1074210836d06ee 0x107c1cd81a5066a 0xe0c0114087866a 0x1cc0b0854d0b0e))))) (q (q (q (q (w 0x25c043859b0f72 0x1ea011c0330af6 0x1084011859b0176 0x1ee40398087083a) (w 0xf2a011c335012e 0x1edc1348359085e 0x12c19a846f0916 0x153a025c023008a)) (q (w 0x14e42bc855908ae 0x4b2039c57b025a 0x166c17280c90af2 0x3b404b80730146) (w 0x113c011810d020e 0x1ce019857b0096 0x15ac2be81f50235 0xbcc18480c9011a))) (q (q (w 0x8b42f0836f0256 0x14051859b0752 0x41c07683350012 0x113c0398041008a) (w 0x25c011810d0096 0x148424883228013 0x15f427087950902 0x30c2c285870fe2)) (q (w 0x1c2c2be40418192 0x41c07687f10ad6 0x12c04b8023021a 0x1e62039c0330af6) (w 0x524270846b0442 0x21e22b858f08a6 0x16442ba82b30981 0x10403980c1010e)))) (q (q (q (w 0x24095812d001e 0x3b401a840306be 0x12c019857b020e 0x2604b8023021a) (w 0x18cc2cd80ed0311 0x25c02283350012 0x206400540098046 0x44420d40238012)) (q (w 0x10620580a28067 0x1efc23d81bd0331 0x1adc2e440458636 0x1ce06b82448097) (w 0x68408984450b99 0x111430981f2810f 0x21c0058181035a 0xc7c380408780b6))) (q (q (w 0xa5c12c812a8113 0x25e2ed859a8117 0x19a412183010929 0x1d2a05ac2c90596) (w 0x46416440dd8392 0x44e21f8441058e 0x52c09640f181e2 0x9601281dd04b6)) (q (w 0xd9400982f90499 0x18407b840906c6 0x1fe03f857a81ef 0x10a08cc33b0af5) (w 0x10c200cc5db0032 0x5fc42f4127865e 0xdc20a2c1f103e6 0x18f416a414b8bc2)))))) (q (q (q (q (q (w 0x5b600183e682c3 0x51a03cc0790af5 0x59e0ef8167006e 0xfb200ac1fd0029) (w 0xd2a0bac3eb07be 0x874131417780d6 0x5be0b784ee82f7 0x5fe06183d30d71)) (q (w 0x15ea0c0c19f0af5 0xac427b41878f0a 0x62e15882c88313 0x15ea0b2c1650af5) (w 0xedc2bd411f823e 0xdc1a4809a832b 0x4bc21f82f70026 0x4e22183db0256))) (q (q (w 0x110c38782f7002d 0xc8426b4017887e 0x148c192812c8137 0xb1401e41998822) (w 0x67e11d8872807b 0xc9a0bdc0c902f5 0x1ab41bd82db0d6e 0x30c06384e0835b)) (q (w 0x5c07f84110b92 0xf7435b80ae802f 0x165c35682db00d6 0x4bc095803707e6) (w 0x5fc02586ac80d7 0x1ac2cb837b07a6 0x30c063809a8097 0x168c1c9884704d6)))) (q (q (q (w 0xfcc2c9859f0b7a 0xec2f3406b8b36 0xee2be856d002e 0x166c01d80c901fd) (w 0x26e33c857e8077 0x1462057c1450e95 0x167c2d085a306f6 0x11742ae40c78b2e)) (q (w 0x18c1b340ff8b2e 0x3fc22183d30b2e 0x168400e859680c7 0x57406e80ae803b) (w 0x4ac09680b700b6 0x3764158116815f 0x1842c485a3022a 0x324049859a80c3))) (q (q (w 0x16c07d40ff816e 0x2ba07dc5b90bce 0x165c07e807f01fa 0x137203fc5930b3e) (w 0xe410381159056 0x179c2dc82b1055e 0x87414b829b04be 0x45e2cb80fd0b12)) (q (w 0x5fe2cf807f0b26 0x1942ed80170b35 0x6c62bd80b700b6 0x21aa0d9c6e90c01) (w 0x6f62ed8633066e 0x179c2dc80af0361 0x5fc07e835f08aa 0x164a0d8c59f0b26))))) (q (q (q (w 0xd7c22a803b01f6 0xee2cf81b102fe 0x2d61bd80b50945 0x18207dc1850bb9) (w 0x16e4356858901fe 0x165c01d807f0b26 0x14dc04a40618b3e 0xbfc27b84d70822)) (q (w 0xac42ef824303fa 0x24c2cd80c30932 0x16e40348065016e 0x3f407d857b0bce) (w 0x1fe12b84550b26 0x5bc15882af0001 0x177c34281fd03be 0x2bc2bd885309c6))) (w 0x3f412b84550b46 0x167c01d807f0b26 0x3 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,127008224264375),(1,14161666199),(4,14698537099),(9,5906292758),(10,385038),(11,34760380859587025602560010),(12,1040449725315358862),(13,569517707961641409315949715604),(14,8486430078107835359254),(15,842273745229897842),(17,1058466873409659014),(18,842270990544461847),(21,963884132261617799),(22,6863013050369096867955),(24,48362825755862776908226697),(25,990912328974418034),(30,34760528289407932985385006),(32,8338914727844826472562),(33,127008090284239),(34,2170460491344405912926764312641542),(35,8671010155020405497970),(37,927804752069861463),(39,968387731083411591),(40,15436537990),(41,1040453024387555530),(42,71032730817071915745009831),(43,114363102224523),(47,932341891030114350),(48,127008224428218),(49,113259362050128),(53,8634058128875064287321),(55,1035930730377855130),(56,12550791311),(57,968387731620216967),(58,842266599142613106),(59,986406530055766216),(60,113809185431598),(61,100065222557750),(64,71032878246906568029356166),(65,43984559136813),(66,66498631664601462463430801),(67,39050514677024053900056264625248321551),(68,481939041500487691),(69,270248417060904986),(71,8634008573885799587975),(72,6979977263),(75,1040445323443552342),(76,6107512851),(77,70730204155713530599497754),(78,1040445326731444279),(81,8338914727845095194738),(82,8523364134390055624818),(86,124255217016946),(87,127005875363866),(88,527418073891008798754985894024),(89,14832853020),(90,56080395010092),(92,92487031332919954129707026),(93,8670956116771672350775),(99,1053968771273310295),(101,581898014790542441863391010931),(102,118207768879242),(103,968389382498607239),(104,1058472920454586482),(105,119860592574493),(106,1040455772629557383),(108,647215),(109,1687599),(110,264947279290085704173099343882),(112,32989308600349),(113,8338910223695779127410),(114,71032730812578761746538634),(115,1058466322848080019),(116,113812004266154),(117,69521315270104604231188594),(120,50583642275869),(121,8486434621845811880075),(123,3431504274209704108059),(125,1058472918307430514),(135,119857237680263),(136,120410953375858),(137,50581561647130),(138,2029376059480614297610),(139,927841586514714683),(140,127007485648942),(141,3959816221),(142,79724190687278),(143,1058448722608185390),(144,8043748803868984664179),(145,6936818031165765992494),(147,8080597252170094690443),(148,17833685179344263221166086),(153,120409074057373),(154,12214525966),(155,91268994965550),(156,197918938603565),(157,222104838832168),(158,96767157788718),(159,12148154512),(162,833264898855452814),(163,31131758528153741401669642),(165,954876934013198478),(166,981902925864427635),(167,100617462112370),(170,11409670193),(171,102816619053134),(176,968390482211733654),(177,8523413684433464967302),(178,127008760717358),(179,2089234281818564482653634928271378),(180,1179708),(181,102816485367922),(182,972895730905170071),(185,127008761127078),(186,968387732626915470),(187,1842015682263474191),(188,1908873),(189,517961789863288870),(190,1040455773166624883),(192,102815948431406),(193,134154512908402),(194,129208120270962),(195,842268248410013742),(196,2068956826091022210999310942068778),(197,3959816237),(201,481918149437284378),(202,102815746162734),(204,284758248927556528365346373638),(206,90068884532268669761585190),(207,8523413677836462317683),(208,1017933924591100018),(209,129207784300717),(210,8080642294766793973914),(211,129207784399021),(214,4243228575144587485263),(217,977394931881607194),(218,1053963273782313099),(219,8670987648569691291822),(220,14314939144916399505431),(222,8671010164368804864142),(223,842271545871089778),(224,1058448728715903022),(229,130307833036971),(234,15705333875),(235,127006882013353),(245,8671010148973494280327),(252,8523238035801391882410),(256,819754100241612915),(258,3691323409),(261,97318390079534),(263,96768433111086),(265,8080525187430506422427),(268,2914851306263646896143),(269,842273746773524594),(274,282267860410764114538807771142),(275,16443416690),(276,118211795902578),(280,102816619585650),(281,8523220017003292156018),(282,102816350888050),(286,120410684416114),(287,1687640),(290,968387729405624455),(292,842273197487636595),(294,3431504264859693957126),(295,8744810645413869043827),(296,118211661160562),(297,8080642292017880490119),(298,120410953392282),(302,968386083359498375),(303,43434669170736),(304,8670811988390866919538),(306,134704335839346),(308,15436898419),(321,124259244089458),(324,8634058125027579117706),(325,1017933926738837618),(329,6936818041062712983666),(330,70725960855081343542231084),(349,134150553231474),(352,968391028410359922),(353,118761685377159),(358,3283907800872843280408),(359,8634058125027780444298),(360,119857237590104),(364,31737512876698645807292456),(376,1810638),(382,8043627195683057139855),(385,986402131404865678),(387,127008761258150),(389,124259109585010),(412,8670960626972531286130),(413,127007485976711),(414,579422134970316159343226077299),(416,14362787866),(417,262471399174598938029111967814),(418,269898132273184108093777444874),(421,224854087524358),(422,630832),(424,990912325082046578),(428,1067469673812541582),(436,6863013045421294633075),(437,986400482003206258),(446,6899902034917157068915),(447,972895730905047175),(448,6936818041063652671602),(451,70730241089747271422132338),(452,14027440272),(453,120409073991837),(454,986407080079450226),(456,1040428282691068039),(459,842269349062525062),(462,1099002568590942322),(463,1044962121572802695),(464,846779546565165170),(465,842274297670320242),(467,124256962101362),(470,986407080079573106),(471,1040455773166362759),(472,986406526230118514),(477,222657211752454),(478,124257364779122),(480,8338910223695174844530),(482,6936818044912748806259),(483,1103500118286581875),(484,7785363769252576936051),(485,990912328974811250),(486,8707854111269780349043),(487,846779546565034098),(506,126458267099287),(507,6899906540717217112215),(508,8043600134497370824774),(511,981904029939548275),(514,8080637785666051260531),(517,1017931725836279922),(522,103366643605651),(529,1058472916428152946),(537,986406525491798130),(540,12215058480),(541,120410617389210),(548,34760528483059967847661608),(552,113812741693455),(555,4243233054552609906714),(557,56631425966121),(560,71032730812568866141888668),(561,824185123242172430),(566,927827290380279867),(568,1062978719843835950),(569,8486470650093142138995),(570,884753),(588,491567),(589,932341891634372743),(590,7248609359),(600,4206249493862954754077),(608,517946946456313882),(619,213856219643910),(621,1040432681274703918),(622,213308745809960),(623,222652312666118),(624,224851335921670),(625,15503646780),(632,222654258888719),(634,12685107368),(635,252556997199629658077849288746),(637,164380478373928),(640,481917599077490714),(644,16443400371),(645,1548336),(646,3431499767861029175324),(647,3318087),(648,222656742391880),(651,968390482009923719),(654,968374537145409671),(659,128650578813027),(660,7564079388915934544008),(662,3959881757),(663,8633918497494601515146),(666,93469629595694),(669,1269782),(670,129205166080046),(672,3959832605),(680,13825605713),(704,1515580),(705,128104447197230),(714,896279554946818086),(723,5302206534),(724,13825032262),(725,1040445325121503367),(727,1058448728111824942),(728,113813011112078),(732,6107389974),(734,14631256086),(735,1040455770481967273),(736,1058459725644046478),(737,932357836364963985),(739,458769),(740,224306345467980),(744,517946396431958042),(746,119311441690777),(750,127008761110703),(751,458799),(752,116562259992721),(753,8486466158039661658246),(754,102158438020456770957393938),(755,6107389966),(756,1058448728514674830),(757,463901001410535466),(759,120410416455834),(760,56628540203050),(761,1040432131183337622),(764,1062978718233223343),(765,968388282987126926),(766,100617193595030),(770,1040445877024571527),(771,8634062630277010899082),(773,102816753819802),(778,50031738937369),(779,10201014327),(780,102266259202091),(781,129207784136843),(782,1058466322848465038),(785,120410617757896),(786,986374640459923590),(787,1058466322848489614),(788,103915594293390),(789,96218677321870),(790,1058466323049865370),(791,8486470663288824971398),(792,972895730905194646),(795,118211594215559),(797,972895728220422279),(798,118211594494102),(802,1058442681200550027),(803,12214525975),(804,720913),(810,124807925784691),(812,7248412719),(814,58829979639837),(815,3959660566),(816,1040449725517127830),(817,846779546028318867),(820,720975),(821,100616656593031),(827,1058470171474780360),(828,5838921754),(835,11141234737),(837,1450044),(838,56630687948874),(842,986372986695770134),(844,1040449725516931207),(845,792729753094414482),(848,932338592495321134),(851,3154460710),(853,1515568),(854,753743),(861,1237018),(862,58830449516621),(868,96768164479022),(873,63227757641747),(884,1171482),(891,5838921742),(892,1058460275534053515),(895,1040445326933483655),(897,1044962121035997319),(900,1040449725315375251),(903,517963990832963654),(905,15638143153),(911,102816485294234),(915,1058449279075868826),(918,120960977551507),(921,1040428282691272873),(922,103366643761299),(926,972895730300936330),(927,121508585685146),(929,98416425255046),(932,23575750664013640577925126),(936,116006195052594),(944,129207784546474),(945,3154460686),(947,5301985302),(948,48384350765111),(949,927843788289327131),(950,5302206478),(951,846779546095444138),(952,824256600088977543),(953,986399381686542483),(961,6862977020473640075402),(966,792729753027223687),(969,15638143144),(971,1058466322915647630),(972,517972787932479526),(974,10201276503),(976,517972787932512298),(978,6936818041062713122950),(982,96768767614991),(984,4746653365566915461945481910894726),(994,819740354534367366),(995,62871780364736984255660168),(996,927826745054322822),(998,842273747646120104),(999,8043694750228364476572),(1006,101167351849095),(1009,120410617364555),(1012,8080516174183870578843),(1013,842274846889312426),(1014,102816485359770),(1019,126456051392551),(1021,151044402599570505968350543878),(1026,118761685672083),(1030,1040455772629491847),(1032,1040455770481934478),(1038,932345739992227975),(1039,1058470170803527819),(1040,213858971246598),(1041,129206509478058),(1044,14362542160),(1045,213858702778378),(1052,753681),(1054,12215058489),(1062,12027736552154121953286),(1065,128655344123947),(1067,1040455771018895529),(1068,1842003587367272488),(1071,98967926169768),(1080,842273747645841542),(1081,1040455771018879144)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2559980,get4 s2559980 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2559980 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x16c05b80c9012d 0x1842c485e70b72 0x62cf85930002 0x138c22a82b10169) (w 0x15dc21b872c8077 0x7b4077800b090a 0x57405783910c8a 0x8242bd855d033e)) (q (w 0x401d81f503fa 0xabc163403b8b26 0x80c103803d0892 0x162410e825f03fa) (w 0x164c23b84550076 0x3642bd403b8b2e 0x862030c03b01f6 0x97c0978203040e))) (q (q (w 0x24e0c580b480ff 0x166c323807f0b11 0x61400080610146 0xee2cb85930076) (w 0xf241b480a70c59 0x2a030c15d0be6 0x24030833b01ce 0xc0c065862480c3)) (q (w 0x5408d805b0aee 0x24199857b03fa 0x403080958b26 0x40c05d40618076) (w 0x166c064865f0aee 0x1bfc005802300a6 0xccc2c98589012a 0x401d80610012)))) (q (q (q (w 0x8f4211862c8047 0x6140db880d0016 0x401d80090046 0xee356858a8047) (w 0x15bc3b5846d0225 0x10dc210803b0d5a 0x49c03b403b8002 0x106a029c1070836)) (q (w 0x1502030c6990c4a 0x164c2c48577043a 0x164c15984e280ef 0x164c0fe8092812b) (w 0x67c049c57b0b2e 0x25e01181d508aa 0xe9417380530015 0x166c1d783e907d6))) (q (q (w 0x1fc1f780b70192 0x1624049823f00ee 0x75422a85970b26 0xec0118001012e) (w 0x164c42981888077 0x7f424c82430af6 0x95c0cf857b0bbe 0x14e01181d508aa)) (q (w 0xe3c1f982df07b9 0xd2c21d86950a36 0x19e437b801101da 0x162403b80c902f6) (w 0x5f42cd80530b26 0x8c0ea800108aa 0x182008c03b06be 0x143201dc111036a))))) (q (q (q (q (w 0xfcc1f884410d7a 0x111401d859b0cd2 0xdec2bb85dd086e 0x11542cb8093012a) (w 0x168c00880010806 0x8cc21d403b8046 0x24047800b047a 0x18141bb809080a7)) (q (w 0x1d8a030c70308d2 0xd44005806100b6 0x14c2bd8853086e 0xec00480950aee) (w 0x8e01180110002 0x3bc159808b0a59 0x3241d6859a8077 0x8fc03f83ef016e))) (q (q (w 0x164c00880010b2e 0xca029c0230b12 0x10fc095842101da 0x4441f78661016e) (w 0xec2c440438086 0x2dc29d843a80c3 0x1792045c1110cc2 0x146c29283f305be)) (q (w 0x3b407a834b0d2a 0x2c0648679001a 0x10dc04583510b36 0xd7c00480610aee) (w 0x164c011858900a6 0x4008840308aa 0x4ac07686948003 0x4bc0bb812a8023)))) (q (q (q (w 0x31406084e08047 0xbdc12640238046 0x10fc2f3870f00ca 0xacc07040538886) (w 0x3bc059841c80c3 0x1cc028408b81da 0x2dc01680508123 0x36c2de85890af6)) (q (w 0x167a049c001005b 0x24c12b8095822e 0x25e06181988127 0x13fc0dc85df0335) (w 0xe415884df09ae 0x16242e884c10182 0x16c04b859b0122 0x16f407e85e7001e))) (q (q (w 0x24c000835f0b3e 0x4b201cc59308ee 0x1374415882100ce 0x81c06282c7055e) (w 0x97c03f803d0406 0x15ec2cd84730b12 0x16842cb80db035a 0x21440e403d8b26)) (q (w 0x10dc02886230786 0xab4313879706b2 0x16c2ae85770b12 0x11d403085d10532) (w 0x22c247818d025a 0x6dc1998487091a 0x11dc1348593007a 0xe600080390806)))))) (q (q (q (q (q (w 0xb600082570059 0xb601680950b25 0x30c2c980530b3d 0x15ec2cd806b0026) (w 0x144006808f0242 0x4e01680010072 0x65c3a482050251 0x30422b85d10322)) (q (w 0x162407e85e7018a 0x164c2cf85a30b7a 0xe4016835f0026 0x11cc025859a8027) (w 0x168411f80db0af6 0x8c295402d8002 0xec04486bd085a 0x162422386ad0772))) (q (q (w 0x16842d18597047e 0x401c802d0b26 0xd12011c0130806 0x11f403282af08b6) (w 0x111c24c85df0902 0x16842d18853002a 0x14404785930af6 0xb61af84030002)) (q (w 0x2dc02d82450b35 0x4ac09686790016 0xe3c20d80ed0206 0x111c10e8437095a) (w 0x16842d1858900ee 0x8c01685930012 0x4e00980010072 0x8e1bd80f70d59)))) (q (q (q (w 0xb62c980fd0b3d 0x7f415782b102cd 0xe62bd88530932 0x17243a482090699) (w 0x23c2c487690dee 0x341a5803903b2 0x165c19980090016 0xc5407a80f90d1a)) (q (w 0xcc1a8838f0b36 0x22c2bb84370876 0x164c07780ed0b42 0xb60008013005a) (w 0xe62f085fb05a9 0x1474137814f0289 0x36c2bd80d702b6 0x6ca01ec0510dd2))) (q (q (w 0xdfc11482eb0a2e 0x12e01e8051019e 0x138411f83170b91 0x165c16d80670b52) (w 0x53c0a140538b3e 0x56c3b8866b0f06 0x112c22d4061800a 0xac429881470ff6)) (q (w 0x177c03284f1055e 0x1842bd81fd0932 0xa6a035c05b08ee 0x23c1e08619042e) (w 0x1c035844f0b46 0x167c2f3800f0b42 0x4ac05f85690186 0x30c02980510b36))))) (q (q (q (q (w 0x166c09585e7001e 0x12e2cf85a10096 0x19c10382030251 0x9642e3405384be) (w 0x17040c6855d0536 0x5d417082d51046 0x20ac0dc4077816e 0x17609585c700ba)) (q (w 0x14a400580ad0061 0x1d2401c814b006a 0xb0402d81d9009e 0xc62ae81310b2e) (w 0xc42bd88530be1 0x165c03b844f00ba 0x15a42cd82c100a6 0x304062805b0aee))) (q (q (w 0xec30a80b70192 0x12c2c4812b0bce 0x4c00085a10b3e 0x15ea018c593005a) (w 0x33c0054035809e 0x64c28280b88097 0x13e2d184f10a02 0x188c026804b0079)) (q (w 0x4441d8863d01d6 0x4b402d812b016e 0xb6c0308086807b 0x36c2cb85690af6) (w 0x4b402d80b70b42 0x1a32025c12b017e 0x138411f85c90632 0x16842cb85a300ce)))) (q (q (q (w 0x14e0da800a809b 0x4b4007804b0099 0x4ac01e859b0186 0x1684035879c8097) (w 0x188c16b838f07ae 0xccc313861d0bc6 0x15ea026c59b00b6 0x95c027800b011e)) (q (w 0x24026844f0342 0xf42cd80c30096 0x164c095812d001e 0xc401680130002) (w 0x584196844e807b 0xb0408880a30796 0x15dc2cd8569086e 0x162401d80c9017a))) (q (q (w 0x4c0188593016e 0xb4000803d0256 0xfbc21083388003 0xb52009c6690d5a) (w 0xb2a016c5d50c62 0x14a018c277040e 0x4c1f78421071a 0xee08886690d5a)) (q (w 0x110a01ec1590285 0x12e04e812f08a2 0x13609787ad04c5 0xdc0a480690449) (w 0x4b401f876c806f 0x5b4016403f80ce 0xb616a82e10baa 0xde0958037025d))))))) (q (q (q (q (q (q (w 0xdec35682db0685 0x1202027c3f307e2 0x14e256838f0fc6 0x15ea02ec1ab0af5) (w 0x1f42bd406182b6 0x1ae0af857a80cf 0x15ea03bc1510af5 0x5742bd407d8352)) (q (w 0x2160f3857a80ff 0x15ea043c1530af5 0x18a42bd4089841a 0x23e2e1857a8117) (w 0x15ea048c62b0af5 0xdf42bd40938bf2 0x25e0ec852e812b 0x15ea04ec1d902c5))) (q (q (w 0x1dbc2bd40a38e66 0x2b634d857a814f 0x15ea057c0e50af5 0x17a42bd40b38ee2) (w 0x2e628e857a816b 0x15ea05dc7a50af5 0x198c2bd40bd8f8e 0x30e3f5857a817f)) (q (w 0x15ea062c7e90af5 0xe042bd40cb90e6 0x3661d7857a819f 0x15ea070c39f0af5) (w 0x1c9c2bd40e588c2 0x3ae0d1857a81cf 0x15ea077c3f70af5 0x84c2bd40f58b56)))) (q (q (q (w 0x3e6129857a81ef 0x15ea07dc49b0af5 0x16fc2bd40fd8f1a 0x40e130857a81ff) (w 0x15ea079c0f30af5 0x7ac2bd41078466 0x44e0fc857a8223 0x15ea037c06f0af5)) (q (w 0x3a42bd407180e2 0x45e1cb857a81d3 0x15ea08dc8110af5 0x1542bd41218526) (w 0x206040857a80ab 0x15ea093c1450af5 0xbac12e404d809a 0x4c61f786488253))) (q (q (w 0x5160c781f70bd5 0x19620a3c7b10511 0x20a4c48f06ee 0xb64166414f851a) (w 0x10a425082fb02e2 0x19a435680df0856 0x15dc1bd849d0b4e 0x429e8597107a)) (q (w 0x123c1c583150666 0x1741348471091a 0x17407441518002 0x13c2cd41538002) (w 0x54c2cb86690026 0x3da009c4770806 0xa9415582ad0d16 0x1682027c00100ba))))) (q (q (q (q (w 0x1542009c1510026 0x13c3e684a10112 0x83c199800103ea 0x15424680eb091e) (w 0x4c02e826908e2 0x40c27a404f8002 0x174009804f0742 0x93c26a40138002)) (q (w 0x10dc21d85ef0a12 0x408482bf0266 0xf9c00183ea809f 0xf34210843f07de) (w 0x20f416382ad054e 0x17bc12a81a5005a 0x178405e402d8002 0xbc00181170162))) (q (q (w 0x7d4139883d01f6 0xb1c0b481430836 0xae414e84d10592 0xe0008181055a) (w 0x15618a87a10b45 0x101205ec0010ee6 0xc2d080bd00aa 0x17bc1278059005a)) (q (w 0x13c03e8181031a 0x7d421c40038002 0x91407c8129027a 0x42c005834100ce) (w 0x4c03e800301da 0x1cfc20e40038002 0x12040298315042e 0x111c2d0402d8002)))) (q (q (q (w 0x1e62016c02d009f 0x4b40958361004a 0x120400085970b12 0x3b415085a1088e) (w 0x168c000818d005a 0x2001c0130006 0xa542d0402d81d2 0x55413a82c9056e)) (q (w 0xdec1dc80710b12 0x6542cb86690d5a 0xc1c5802d0aee 0x1ea001c0010026) (w 0x108402d80790dee 0x2029c41d0b62 0x5ac00040558456 0x1ee15c800080b3))) (q (q (w 0x205ec1af0001 0x6fc000405d80ba 0x3ae086800081d3 0x207bc10b0001) (w 0xa8400040f98212 0x416082800081f7 0x2080c1010001 0xaa40004109854a)) (q (w 0x43615380008217 0x2094c2bf0001 0x8c400041518556 0x5560c0800082a7) (w 0x203ec07d0001 0xa740004159846a 0x57615e800082b7 0x20afc29f0001)))))) (q (q (q (q (q (w 0x24c00041638436 0x1d603a80008127 0x20b3c7350001 0x25c0004095812a) (w 0x29e0538000812f 0x2057c0af0001 0x61c00040b5816a 0x5b6305800082d7)) (q (w 0x205dc0bb0001 0x1054000416f8f9a 0x5d63e7800082e3 0x20bbc3a10001) (w 0x53c0ce417b8746 0x6063f6800082ff 0x205fc0bf0001 0x30c0004187877a))) (q (q (w 0x31606280008187 0x2091c1230001 0x207c00040cf819e 0x62e1e280008313) (w 0x2072c0e50001 0x70400040e781ce 0x6462388000831f 0x20c9c3cf0001)) (q (w 0x3bc00041958b5e 0x65e127800081df 0x20abc1570001 0x13d400041338266) (w 0x66e0d380008333 0x20cec14f0961 0x924000401f803e 0x68617e8000833f)))) (q (q (q (w 0x20d1c40b0001 0x3cc00041038206 0x38e071800081e7 0x2015c02b0001) (w 0x44c00041118222 0x1be03780008227 0x20d2c71f0001 0x45c000407180e2)) (q (w 0x4860908000822f 0x20d3c8710001 0x47c00040818102 0x1160a78044823f) (w 0xda000c0250001 0x2440a14025829e 0x135201bc1a502d6 0x17bc21d81cb04ca))) (q (q (w 0x3e40948133086e 0xe7426580328123 0xc442c819c8067 0x32400885770b92) (w 0x11fc24884930b12 0xcc2cd8053062a 0xd02008c5ef06d6 0x4407680fb0516)) (q (w 0x2440c6844f0b46 0xe1a008c0130006 0x72019c28b01f6 0x166c20185890192) (w 0x14e04480fc803b 0x1f400880330039 0xb4009844f0006 0x10401d85968023))))) (q (q (q (q (w 0xc009801d089e 0x19c03940038022 0x12b2008c0510056 0x2e41c78217009e) (w 0x1c03e833d0c0e 0x1aec138401d80a2 0x168c00e80ed01f6 0x20a200ec05100c2)) (q (w 0xcc01dc37b0166 0x14400e815702a6 0x4c008807d089e 0x1604137401d8006) (w 0x42c19e82ad07ea 0x3b437485348067 0x1400380610066 0xec028403380a2))) (q (q (w 0xcc0ab81530516 0xc227801d0022 0x32402640038026 0x7629385a08027) (w 0x9a407384cf0321 0x17841aa808c8067 0xbc058814b0072 0x9cc41e8079019a)) (q (w 0xab40a182c702d2 0x55404a810d0302 0x23c09282d0805f 0x13540cb835306b6) (w 0xf1c1f7843f0842 0x1543a1809f100a 0xcc04a802f02b6 0x4d2017c1170006)))) (q (q (q (w 0xbc2cd814700b6 0xbe0018033012a 0x19c02f80270511 0xc0198095005e) (w 0x2014098855c805f 0x51c02a885f0112 0x6a01cc085022e 0x166c12583f907de)) (q (w 0xe400382eb0402 0xb2413982ad021a 0xb3c0fa84390596 0xbc042828905ae) (w 0xb404a80030066 0x165c32e859e8037 0x168c094802f8aee 0x166c00985888067))) (q (q (w 0x2ec055862f0027 0xcc0868217022e 0x6c04a8269015e 0xffc31b40398006) (w 0x53436480270e7a 0x85c01c8013000e 0x9a40578033021a 0x4e001801b012a)) (q (w 0xee418080c70599 0xdec33486ad0946 0x10e406f8597069a 0x6c057801303ea) (w 0x4e001809504d2 0x2bc00980330215 0x9a400180950036 0x6e156810a8027)))))))) (q (q (q (q (q (q (w 0x4a42bb842701e1 0x101c1ee4027855a 0x166c41c80c90cf2 0x33c02982eb0aba) (w 0xa2416b80270242 0x3cc03885890b3e 0x9e009800300ba 0x1a840ae80770285)) (q (w 0x1d40d2810b0016 0x4e00980f3004e 0x8c35680dd0255 0x8fc2cb859f007e) (w 0x4c00185a30b12 0x1652009c06f00ba 0x168c09582890002 0xc03885a10b12))) (q (q (w 0x4c07d80f301da 0xd408b400180ba 0x191c2cd40238346 0x3b409580b70046) (w 0x402e8013089e 0x186c0574001805a 0x2dc31d859a8047 0x47c05a808107de)) (q (w 0x1c42c4823f0256 0x9e000801301da 0x4ac356803f01b9 0x162411f85970b3e) (w 0x3b401380010b46 0x112000c0030026 0x1402840138132 0xc1348011015e)))) (q (q (q (w 0x6640bb40058002 0x402e80050206 0x460088000800b 0x7418d803f0025) (w 0x167c028800d0b2e 0x1400080030b46 0x2e4028400d8022 0x113c006815301c6)) (q (w 0x60008003000a 0xe0a1815d017d 0x55408b80530285 0x224105816e800b) (w 0x4b4007812a801b 0xb2402d8136801f 0x59408b40118dee 0x760ea80010027))) (q (q (w 0x462cd80110b11 0x50c04380710235 0x5540008181004f 0x5a2019c18f03aa) (w 0xab40088251000a 0x21c08684cd0306 0x55401981810286 0x72008c1510002)) (q (w 0x154013401d80ba 0x7540aa8001003a 0x4f200ec01100ba 0x9e05282ef03ae) (w 0xce2a880630b35 0x33c08c8005004e 0x74074805902b2 0x44000807d02b6))))) (q (q (q (q (w 0x4634580a2800b 0x160028071006d 0x760ea817d0681 0x4002805d01da) (w 0x407b8012804f 0x4e02e800503aa 0x15dc1f483ef01a5 0x28408080358152)) (q (w 0x1400080d9022e 0x4c02e802703aa 0xdc04d859a806f 0x1407680270026) (w 0x1c241a0401380ba 0x140768119022e 0x160c3c940278002 0xd041c6843301c2))) (q (q (w 0x1407680f7022e 0xa201bc0130002 0x4ac05b812d00b6 0x1ac07082ef02f2) (w 0x48c05080348053 0x57c0768029022e 0x4c0008027000a 0x140768341006e)) (q (w 0x3dc075800a8027 0x404082800a804f 0x1ec00881428053 0x4c000819f055a) (w 0x1a8432a83748023 0x3940b381a102ea 0x3d401380290022 0x4600980050002)))) (q (q (q (w 0x1201ac0f70015 0x75c10a4037804e 0x44400280c5033e 0x4c03585350042) (w 0x62a01bc0370002 0x1f240ca4039827e 0xfb201dc0a30112 0xfe09580b70ea2)) (q (w 0xfc2cd811f0b11 0x68410b80b50caa 0x111407681990212 0xec01480370046) (w 0x400280130022 0x2b409480388023 0x440038111021e 0x4c0028001006e))) (q (q (w 0x3ac0b2800a8023 0x754002800101ee 0x4400e40238022 0x76000800501da) (w 0x59c0058105005d 0x3fc0a1807b0b46 0x3b404d859b01b2 0x140cf800103aa)) (q (w 0x4400e80230026 0x29c03d81428023 0x740a08002803b 0xe00080a3015a) (w 0xa00ec0130059 0x422001c0050026 0x82c0a180590a16 0x4c00181f50112)))))) (q (q (q (q (q (w 0xff41f340238022 0x58416a87c505ce 0xd7426a8509044e 0x73c019838905e2) (w 0x22c0ba810903a2 0x4fc29a80870286 0x7401187c90006 0x1400080270052)) (q (w 0xca001c0130022 0x8423287130586 0x1ac0568535023a 0x1400e8003000e) (w 0x136a001c0010026 0x1fc065817310ae 0x1242678092800b 0x30c2fe87dd0e86))) (q (q (w 0x4fc08581cd0286 0x174089820f001a 0x1fc00281d5016a 0x9ba003c0010006) (w 0x7d400380ef0d56 0x75402e820f0226 0x4001800500fe 0x2c26682ba800b)) (q (w 0x64c0b68127003e 0x1f403f817b02c6 0x7c34382ca800f 0x1f400381070016) (w 0x54c0bd811304e6 0x4001807f000a 0x6343fb86a68003 0x6c24c40038002)))) (q (q (q (w 0x5fa001c0030002 0x9dc35381bb09f6 0x160fe84990bbe 0xc413a825b0ff5) (w 0x1e2ef849903fa 0x409580c1001e 0xe2c4800301da 0x1a006c1fd03c5)) (q (w 0x1e034812b0182 0x3e29981390275 0x1b42cb40118776 0x3600680008027) (w 0x4bc006825b0bbd 0x200dc001001b 0x1bdc2cd401d802a 0x4009801a803f))) (q (q (w 0x1b4c42687688027 0x3c28784f1072a 0x177c24c827704ea 0x185c2ef401b80d2) (w 0x4006805b0032 0x7c006c0130006 0xc22a80010036 0x342cd801306be)) (q (w 0x363b380008007 0x1d9a001c0030b11 0x4e0fe806d08c6 0x9b200cc0db0001) (w 0x6e00581a702e2 0x2f437c81490915 0x9cc156801b066e 0xac00085df0932))))) (q (q (q (q (w 0xc00e805b037a 0x69c04b401f8032 0x2401a80010012 0x13dc1bb80828013) (w 0x90c0fe818d00ae 0x42c07680168043 0xab42cf801b0042 0x166c2ef849904e6)) (q (w 0x24032835f04ae 0x5f406a801d0002 0x6400f845503aa 0xcdc0c440098006) (w 0xc0048050802f 0x5402d82448013 0x4004802b01ae 0x272001c0030032))) (q (q (w 0xc000818505ce 0x55c00980008013 0x342cb40138006 0xc1c01e809c801b) (w 0xc2c0cd867705c6 0x55c0008185074e 0x11a00cc00306be 0x66c074814305da)) (q (w 0x61400c8187002e 0x9400040178006 0x9d400240198006 0xfc4288800e800b) (w 0x9dc13a834d07e6 0x7f42ef84990096 0x1d82007c0c908aa 0x2400582d5017a)))) (q (q (q (w 0x61406881a30506 0x32400640098006 0x1624004859b002e 0x1fdc00282ca8013) (w 0x2423b800103fa 0x36a002c0130b12 0xe00180010086 0x3243b3800f0b2d)) (q (w 0xe00080030b36 0x9d40348011000d 0x177c00a80310b3e 0xc000849908aa) (w 0x51408a40038b12 0x168413a80650032 0x168c2ef80150062 0x162400180050002))) (w 0x26 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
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
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h31 h32 h48 h55 h56 h59 h60 h61 h79 h95 h96 h97 h123 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3979 u60 60) u79 79) u124 124)
  have u17 := (R (R Z4013 u60 60) u124 124)
  have u81 := (R (R Z4014 u60 60) u124 124)
  have u33 := (R (R Z4099 u60 60) u124 124)
  have u50 := (R (R Z4149 u60 60) u124 124)
  have u114 := (R (R Z4150 u60 60) u124 124)
  have u16 := (R u48 (R u32 (R u15 Z787 15) 32) 48)
  have u47 := (R u63 (R u48 (R u15 Z2392 15) 48) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3392 u206 206)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have good : Claims4 f s2559980 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u32 Z1196 32),(R (R Z2275 u112 112) u124 124),(R u1 Z9 1)⟩,⟨(R (R Z377 u16 16) u136 136),Z1423,(R (R (R Z2726 u55 55) u61 61) u181 181),(R (R Z377 u16 16) u136 136)⟩,⟨Z650,(R u34 Z1813 34),Z3553,Z650⟩,⟨(R u82 Z1008 82),(R u56 (R u48 Z2028 48) 56),Z4039,(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1256 u17 17),Z2329,(R u65 Z127 65)⟩,⟨(R u65 Z443 65),Z1490,(R (R (R u56 (R Z2883 u55 55) 56) u64 64) u184 184),(R u65 Z443 65)⟩,⟨Z720,Z1872,Z3670,Z720⟩,⟨Z1052,Z2096,(R (R Z4156 u60 60) u124 124),Z1052⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z1297 18),(R (R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64) u176 176),(R u65 Z225 65)⟩,⟨(R u15 Z524 15),(R u126 Z1545 126),(R (R (R Z2991 u50 50) u60 60) u62 62),(R u15 Z524 15)⟩,⟨(R u82 Z910 82),(R u34 Z1906 34),Z3854,(R u82 Z910 82)⟩,⟨(R u18 Z1088 18),(R u98 Z2151 98),(R u18 Z1088 18),(R u18 Z1088 18)⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R Z2641 u119 119) u123 123),(R u15 Z308 15)⟩,⟨Z575,Z1777,Z3327,Z575⟩,⟨Z963,Z1971,Z3929,Z963⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),Z2200,(R (R (R Z1153 u31 31) u55 55) u151 151),(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u56 (R u32 Z1202 32) 56),Z2285,(R u65 Z28 65)⟩,⟨Z399,(R (R Z1445 u96 96) u124 124),(R (R Z2748 u119 119) u125 125),Z399⟩,⟨Z654,(R u98 Z1829 98),Z3613,Z654⟩,⟨(R u82 Z1012 82),(R (R Z2061 u112 112) u120 120),(R (R Z4048 u60 60) u124 124),(R u82 Z1012 82)⟩⟩,⟨⟨Z139,Z1265,(R u48 Z2342 48),Z139⟩,⟨(R u65 Z450 65),(R (R Z1497 u95 95) u125 125),(R (R (R Z2933 u59 59) u61 61) u185 185),(R u65 Z450 65)⟩,⟨(R u15 Z735 15),Z1880,Z3745,(R u15 Z735 15)⟩,⟨Z1063,Z2109,Z1063,Z1063⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1319 82),(R (R (R Z2511 u17 17) u33 33) u50 50),(R u65 Z233 65)⟩,⟨(R u15 Z531 15),(R (R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64) u160 160),(R u128 (R u126 Z3214 126) 128),(R u15 Z531 15)⟩,⟨Z935,(R u34 Z1916 34),Z3896,Z935⟩,⟨(R u82 Z1108 82),(R u98 Z2158 98),(R u82 Z1108 82),(R u82 Z1108 82)⟩⟩,⟨⟨(R u15 Z317 15),(R Z1388 u95 95),Z2647,(R u15 Z317 15)⟩,⟨Z615,Z1789,Z3385,Z615⟩,⟨(R Z969 u81 81),(R (R (R Z1984 u47 47) u55 55) u167 167),(R (R Z3938 u60 60) u124 124),(R Z969 u81 81)⟩,⟨Z1167,(R (R Z2219 u111 111) u123 123),Z1167,Z1167⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1232 u96 96) u120 120),(R (R (R Z2300 u47 47) u61 61) u173 173),(R u1 Z100 1)⟩,⟨Z404,Z1464,(R u56 Z2756 56),Z404⟩,⟨(R Z670 u79 79),(R u98 Z1841 98),Z3639,(R Z670 u79 79)⟩,⟨Z1032,Z2067,Z4060,Z1032⟩⟩,⟨⟨Z185,Z1274,Z2362,Z185⟩,⟨Z489,(R u32 Z1502 32),Z2947,Z489⟩,⟨Z814,Z1888,Z3773,Z814⟩,⟨(R Z1070 u81 81),(R Z2116 u97 97),(R Z1070 u81 81),(R Z1070 u81 81)⟩⟩,⟨⟨Z244,(R u82 Z1328 82),(R (R (R Z2538 u81 81) u97 97) u114 114),Z244⟩,⟨Z547,(R u98 Z1736 98),(R u128 (R u126 Z3219 126) 128),Z547⟩,⟨Z949,(R u98 Z1936 98),Z3906,Z949⟩,⟨(R u82 Z1115 82),Z2174,(R u82 Z1115 82),(R u82 Z1115 82)⟩⟩,⟨⟨Z329,(R (R Z1393 u95 95) u123 123),(R (R (R Z2694 u114 114) u120 120) u124 124),Z329⟩,⟨(R u15 Z622 15),(R Z1795 u97 97),Z3491,(R u15 Z622 15)⟩,⟨(R u18 Z983 18),(R (R Z2008 u111 111) u119 119),Z3951,(R u18 Z983 18)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u48 Z2224 48),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1236,(R (R Z2323 u111 111) u125 125),(R u65 Z116 65)⟩,⟨(R u1 Z421 1),(R (R (R Z1471 u31 31) u61 61) u157 157),(R u126 Z2788 126),(R u1 Z421 1)⟩,⟨(R (R Z694 u16 16) u142 142),Z1855,Z3649,(R (R Z694 u16 16) u142 142)⟩,⟨(R Z1044 u17 17),(R Z2089 u33 33),Z4114,(R Z1044 u17 17)⟩⟩,⟨⟨(R u1 Z206 1),(R Z1285 u81 81),(R u126 Z2374 126),(R u1 Z206 1)⟩,⟨(R u15 Z513 15),(R u126 Z1533 126),(R (R Z2960 u123 123) u125 125),(R u15 Z513 15)⟩,⟨(R u18 Z890 18),Z1898,Z3813,(R u18 Z890 18)⟩,⟨(R u18 Z1077 18),(R u34 Z2128 34),(R u18 Z1077 18),(R u18 Z1077 18)⟩⟩,⟨⟨(R Z298 u66 66),Z1344,(R (R (R Z2615 u55 55) u59 59) u179 179),(R Z298 u66 66)⟩,⟨(R Z559 u79 79),Z1751,Z3318,(R Z559 u79 79)⟩,⟨Z953,(R u98 Z1943 98),Z3913,Z953⟩,⟨Z1129,(R (R (R Z2193 u47 47) u59 59) u171 171),Z1129,Z1129⟩⟩,⟨⟨Z336,(R u32 Z1400 32),Z2719,Z336⟩,⟨(R u15 Z632 15),(R u34 Z1801 34),Z3500,(R u15 Z632 15)⟩,⟨(R u82 Z998 82),(R u48 Z2016 48),Z4017,(R u82 Z998 82)⟩,⟨(R u32 Z1187 32),(R Z2247 u60 60),(R u32 Z1187 32),(R u32 Z1187 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u56 (R u32 Z1197 32) 56),Z2276,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R (R Z379 u16 16) u136 136),Z1428,Z2732,(R (R Z379 u16 16) u136 136)⟩,⟨Z651,(R u98 Z1826 98),Z3559,Z651⟩,⟨(R u82 Z1009 82),(R u56 (R u48 Z2031 48) 56),Z4040,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1259 u17 17),(R u48 Z2330 48),(R u65 Z128 65)⟩,⟨(R u65 Z446 65),(R Z1494 u95 95),(R (R (R u56 (R Z2884 u55 55) 56) u64 64) u184 184),(R u65 Z446 65)⟩,⟨Z721,(R Z1874 u33 33),Z3697,Z721⟩,⟨Z1053,Z2102,(R (R Z4160 u60 60) u124 124),Z1053⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1299 18),(R (R (R u48 (R (R Z2460 u16 16) u47 47) 48) u64 64) u176 176),(R u65 Z227 65)⟩,⟨(R u15 Z525 15),(R u126 Z1546 126),(R u126 Z2997 126),(R u15 Z525 15)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1910 34),Z3866,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u18 Z1094 18),(R u98 Z2152 98),(R u18 Z1094 18),(R u18 Z1094 18)⟩⟩,⟨⟨(R u15 Z309 15),(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R Z2642 u119 119) u123 123),(R u15 Z309 15)⟩,⟨Z607,Z1778,Z3328,Z607⟩,⟨(R Z964 u81 81),(R (R (R Z1979 u47 47) u55 55) u167 167),Z3930,(R Z964 u81 81)⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),Z2205,(R (R (R Z1154 u31 31) u55 55) u151 151),(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1211,Z2294,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z401,(R (R Z1446 u96 96) u124 124),(R (R Z2750 u119 119) u125 125),Z401⟩,⟨Z663,(R u98 Z1836 98),Z3632,Z663⟩,⟨Z1021,(R (R Z2062 u112 112) u120 120),Z4053,Z1021⟩⟩,⟨⟨Z172,Z1267,(R u48 Z2344 48),Z172⟩,⟨(R u65 Z452 65),(R (R Z1499 u95 95) u125 125),(R (R (R Z2934 u59 59) u61 61) u185 185),(R u65 Z452 65)⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),Z1881,Z3749,(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1064,(R Z2112 u97 97),Z1064,Z1064⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1322 82),(R (R (R Z2513 u17 17) u33 33) u50 50),(R u65 Z237 65)⟩,⟨Z541,(R (R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64) u160 160),(R u128 (R u126 Z3215 126) 128),Z541⟩,⟨Z936,(R u34 Z1918 34),Z3900,Z936⟩,⟨(R u82 Z1109 82),(R u98 Z2163 98),(R u82 Z1109 82),(R u82 Z1109 82)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z1389 u95 95) u123 123),(R u56 Z2653 56),(R u15 Z318 15)⟩,⟨Z616,Z1790,Z3445,Z616⟩,⟨Z970,Z1985,Z3944,Z970⟩,⟨(R Z1176 u95 95),(R (R Z2221 u111 111) u123 123),(R Z1176 u95 95),(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1233 u96 96) u120 120),(R (R (R Z2302 u47 47) u61 61) u173 173),(R u1 Z101 1)⟩,⟨Z406,(R (R Z1468 u31 31) u157 157),(R u56 Z2757 56),Z406⟩,⟨Z671,Z1850,Z3641,Z671⟩,⟨Z1038,Z2076,(R (R Z4063 u60 60) u124 124),Z1038⟩⟩,⟨⟨(R Z190 u66 66),Z1277,(R u126 Z2363 126),(R Z190 u66 66)⟩,⟨Z498,(R u32 Z1503 32),Z2948,Z498⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),Z1892,Z3799,(R (R (R Z826 u79 79) u96 96) u112 112)⟩,⟨(R Z1072 u81 81),(R u34 Z2119 34),(R Z1072 u81 81),(R Z1072 u81 81)⟩⟩,⟨⟨(R Z272 u2 2),(R u82 Z1329 82),(R (R (R Z2539 u81 81) u97 97) u114 114),(R Z272 u2 2)⟩,⟨Z548,(R u98 Z1739 98),(R u126 Z3223 126),Z548⟩,⟨Z950,(R u98 Z1937 98),Z3907,Z950⟩,⟨(R u82 Z1119 82),Z2179,(R u82 Z1119 82),(R u82 Z1119 82)⟩⟩,⟨⟨Z330,Z1394,(R (R (R Z2695 u114 114) u120 120) u124 124),Z330⟩,⟨Z628,(R Z1796 u97 97),Z3495,Z628⟩,⟨(R u18 Z984 18),(R (R Z2009 u111 111) u119 119),Z3955,(R u18 Z984 18)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u48 Z2228 48),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1247,(R (R Z2325 u111 111) u125 125),(R u65 Z118 65)⟩,⟨(R u1 Z423 1),(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R Z2802 u114 114) u120 120),(R u1 Z423 1)⟩,⟨(R (R Z695 u16 16) u142 142),Z1866,Z3651,(R (R Z695 u16 16) u142 142)⟩,⟨(R Z1046 u17 17),Z2091,(R (R Z4122 u60 60) u124 124),(R Z1046 u17 17)⟩⟩,⟨⟨(R u1 Z207 1),(R Z1286 u81 81),(R u126 Z2375 126),(R u1 Z207 1)⟩,⟨(R u15 Z517 15),Z1534,(R (R Z2961 u123 123) u125 125),(R u15 Z517 15)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1900 u97 97),Z3816,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u18 Z1081 18),(R u34 Z2132 34),(R u18 Z1081 18),(R u18 Z1081 18)⟩⟩,⟨⟨Z300,Z1349,(R (R (R Z2616 u55 55) u59 59) u179 179),Z300⟩,⟨(R Z560 u79 79),Z1763,Z3321,(R Z560 u79 79)⟩,⟨Z960,(R u98 Z1950 98),Z3915,Z960⟩,⟨Z1132,(R (R (R Z2195 u47 47) u59 59) u171 171),Z1132,Z1132⟩⟩,⟨⟨Z342,(R u32 Z1406 32),(R (R (R Z2721 u55 55) u61 61) u181 181),Z342⟩,⟨(R u15 Z633 15),(R u34 Z1802 34),Z3517,(R u15 Z633 15)⟩,⟨(R u82 Z999 82),(R u56 (R u48 Z2019 48) 56),(R (R Z4032 u60 60) u124 124),(R u82 Z999 82)⟩,⟨(R u32 Z1190 32),Z2253,(R u32 Z1190 32),(R u32 Z1190 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u32 Z1199 32),Z2281,(R u65 Z24 65)⟩,⟨Z395,(R (R Z1442 u96 96) u124 124),Z2745,Z395⟩,⟨Z652,(R u98 Z1827 98),Z3560,Z652⟩,⟨(R u82 Z1010 82),Z2041,Z4044,(R u82 Z1010 82)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1260 u17 17),(R u48 Z2331 48),(R u65 Z129 65)⟩,⟨(R u65 Z447 65),(R (R Z1495 u95 95) u125 125),Z2912,(R u65 Z447 65)⟩,⟨Z722,(R Z1875 u33 33),Z3706,Z722⟩,⟨Z1057,Z2103,(R (R Z4165 u60 60) u124 124),Z1057⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1302 18),Z2488,(R u65 Z231 65)⟩,⟨(R u15 Z529 15),(R u32 Z1617 32),(R u126 Z2998 126),(R u15 Z529 15)⟩,⟨Z917,(R u34 Z1911 34),Z3868,Z917⟩,⟨(R u82 Z1103 82),(R u98 Z2154 98),(R u82 Z1103 82),(R u82 Z1103 82)⟩⟩,⟨⟨(R u15 Z314 15),Z1369,(R (R Z2645 u119 119) u123 123),(R u15 Z314 15)⟩,⟨Z612,Z1779,Z3380,Z612⟩,⟨(R Z966 u81 81),(R (R (R Z1982 u47 47) u55 55) u167 167),Z3934,(R Z966 u81 81)⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),Z2211,(R (R (R Z1155 u31 31) u55 55) u151 151),(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨Z88,Z1214,(R (R (R Z2297 u47 47) u61 61) u173 173),Z88⟩,⟨Z402,Z1447,(R (R Z2752 u119 119) u125 125),Z402⟩,⟨Z664,(R u98 Z1837 98),Z3633,Z664⟩,⟨Z1023,(R (R Z2063 u112 112) u120 120),Z4055,Z1023⟩⟩,⟨⟨Z175,Z1268,(R Z2354 u62 62),Z175⟩,⟨Z455,Z1500,(R (R (R Z2938 u59 59) u61 61) u185 185),Z455⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),Z1886,Z3756,(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1065,(R Z2114 u97 97),Z1065,Z1065⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1323 82),Z2525,(R u65 Z238 65)⟩,⟨Z542,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u128 (R u126 Z3216 126) 128),Z542⟩,⟨(R Z941 u17 17),(R u34 Z1922 34),Z3901,(R Z941 u17 17)⟩,⟨(R u82 Z1113 82),Z2166,(R u82 Z1113 82),(R u82 Z1113 82)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z1390 u95 95) u123 123),(R u56 Z2654 56),(R u15 Z320 15)⟩,⟨Z618,Z1791,Z3488,Z618⟩,⟨(R u18 Z972 18),(R (R Z2005 u111 111) u119 119),Z3945,(R u18 Z972 18)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2222 u111 111) u123 123),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1234 u96 96) u120 120),Z2311,(R u1 Z102 1)⟩,⟨(R u1 Z417 1),(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R Z2778 u50 50) u62 62),(R u1 Z417 1)⟩,⟨Z680,Z1852,Z3642,Z680⟩,⟨Z1039,Z2080,Z4104,Z1039⟩⟩,⟨⟨Z194,Z1280,Z2364,Z194⟩,⟨(R Z510 u66 66),(R u32 Z1512 32),Z2958,(R Z510 u66 66)⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),Z1893,Z3800,(R (R (R Z827 u79 79) u96 96) u112 112)⟩,⟨(R Z1074 u81 81),(R u34 Z2122 34),(R Z1074 u81 81),(R Z1074 u81 81)⟩⟩,⟨⟨Z275,(R u82 Z1332 82),Z2594,Z275⟩,⟨Z554,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u126 (R Z3228 u125 125) 126),Z554⟩,⟨Z951,(R u98 Z1938 98),Z3908,Z951⟩,⟨(R u82 Z1120 82),Z2185,(R u82 Z1120 82),(R u82 Z1120 82)⟩⟩,⟨⟨Z332,(R u32 Z1395 32),(R (R (R Z2699 u114 114) u120 120) u124 124),Z332⟩,⟨(R u15 Z630 15),Z1799,Z3496,(R u15 Z630 15)⟩,⟨(R u18 Z985 18),(R (R Z2010 u111 111) u119 119),Z3956,(R u18 Z985 18)⟩,⟨Z1182,(R u48 Z2230 48),Z1182,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1248,(R (R Z2326 u111 111) u125 125),(R u65 Z125 65)⟩,⟨(R u1 Z424 1),Z1478,(R (R (R u56 (R Z2880 u55 55) 56) u64 64) u184 184),(R u1 Z424 1)⟩,⟨Z706,Z1867,Z3661,Z706⟩,⟨(R Z1048 u17 17),Z2093,Z4127,(R Z1048 u17 17)⟩⟩,⟨⟨(R u1 Z211 1),Z1288,(R u48 Z2446 48),(R u1 Z211 1)⟩,⟨(R u15 Z518 15),(R u126 Z1535 126),(R (R Z2964 u123 123) u125 125),(R u15 Z518 15)⟩,⟨(R u82 Z906 82),(R Z1901 u97 97),Z3823,(R u82 Z906 82)⟩,⟨(R u18 Z1083 18),(R u98 Z2145 98),(R u18 Z1083 18),(R u18 Z1083 18)⟩⟩,⟨⟨(R u15 Z302 15),Z1355,(R (R (R Z2620 u55 55) u59 59) u179 179),(R u15 Z302 15)⟩,⟨(R Z564 u79 79),(R Z1768 u33 33),Z3323,(R Z564 u79 79)⟩,⟨Z961,Z1955,(R (R Z3916 u60 60) u124 124),Z961⟩,⟨Z1135,(R (R (R Z2196 u47 47) u59 59) u171 171),Z1135,Z1135⟩⟩,⟨⟨Z345,(R u32 Z1411 32),(R (R (R Z2722 u55 55) u61 61) u181 181),Z345⟩,⟨(R u15 Z634 15),(R u34 Z1810 34),Z3521,(R u15 Z634 15)⟩,⟨(R u82 Z1000 82),(R u48 Z2020 48),Z4034,(R u82 Z1000 82)⟩,⟨(R u56 (R u32 Z1191 32) 56),Z2258,(R u56 (R u32 Z1191 32) 56),(R u56 (R u32 Z1191 32) 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u56 (R u32 Z1200 32) 56),Z2283,(R u65 Z25 65)⟩,⟨Z398,(R (R Z1443 u96 96) u124 124),(R (R Z2747 u119 119) u125 125),Z398⟩,⟨Z653,(R u98 Z1828 98),Z3582,Z653⟩,⟨(R u82 Z1011 82),Z2044,Z4045,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1262,(R u48 Z2333 48),(R u65 Z130 65)⟩,⟨(R u65 Z449 65),(R (R Z1496 u95 95) u125 125),Z2932,(R u65 Z449 65)⟩,⟨Z723,(R Z1877 u33 33),Z3726,Z723⟩,⟨Z1058,Z2106,Z1058,Z1058⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1316 82),Z2499,(R u65 Z232 65)⟩,⟨(R u15 Z530 15),(R (R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64) u160 160),(R (R Z3015 u114 114) u124 124),(R u15 Z530 15)⟩,⟨Z924,(R u34 Z1912 34),Z3895,Z924⟩,⟨(R u82 Z1107 82),(R u98 Z2157 98),(R u82 Z1107 82),(R u82 Z1107 82)⟩⟩,⟨⟨(R u15 Z315 15),Z1381,(R (R Z2646 u119 119) u123 123),(R u15 Z315 15)⟩,⟨Z613,Z1780,Z3382,Z613⟩,⟨(R Z967 u81 81),(R (R (R Z1983 u47 47) u55 55) u167 167),Z3935,(R Z967 u81 81)⟩,⟨Z1158,(R (R Z2217 u111 111) u123 123),Z1158,Z1158⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1230 u96 96) u120 120),(R (R (R Z2299 u47 47) u61 61) u173 173),(R u1 Z99 1)⟩,⟨Z403,Z1455,Z2753,Z403⟩,⟨(R Z666 u79 79),(R u98 Z1839 98),Z3635,(R Z666 u79 79)⟩,⟨Z1027,Z2064,Z4059,Z1027⟩⟩,⟨⟨Z184,Z1273,(R u126 Z2361 126),Z184⟩,⟨Z486,(R u32 Z1501 32),Z2946,Z486⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),Z1887,Z3765,(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1069,(R Z2115 u97 97),Z1069,Z1069⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1325 82),(R (R (R Z2537 u81 81) u97 97) u114 114),(R u65 Z239 65)⟩,⟨Z546,(R u98 Z1735 98),(R u128 (R u126 Z3218 126) 128),Z546⟩,⟨Z948,(R u98 Z1932 98),Z3902,Z948⟩,⟨(R u82 Z1114 82),Z2170,(R u82 Z1114 82),(R u82 Z1114 82)⟩⟩,⟨⟨Z323,(R (R Z1392 u95 95) u123 123),(R (R Z2671 u50 50) u60 60),Z323⟩,⟨(R u15 Z621 15),Z1792,Z3489,(R u15 Z621 15)⟩,⟨(R u18 Z981 18),(R Z2006 u111 111),Z3949,(R u18 Z981 18)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2223,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1235,Z2320,(R u1 Z103 1)⟩,⟨(R u1 Z420 1),(R (R (R Z1470 u31 31) u61 61) u157 157),(R u126 Z2787 126),(R u1 Z420 1)⟩,⟨Z681,Z1854,Z3644,Z681⟩,⟨Z1043,(R Z2088 u33 33),(R (R Z4112 u60 60) u124 124),Z1043⟩⟩,⟨⟨(R u1 Z205 1),(R Z1282 u81 81),(R u126 Z2365 126),(R u1 Z205 1)⟩,⟨Z512,(R u32 Z1514 32),(R (R Z2959 u123 123) u125 125),Z512⟩,⟨(R (R (R Z828 u79 79) u96 96) u112 112),Z1894,Z3810,(R (R (R Z828 u79 79) u96 96) u112 112)⟩,⟨Z1076,(R u34 Z2125 34),Z1076,Z1076⟩⟩,⟨⟨Z287,Z1341,Z2610,Z287⟩,⟨Z558,Z1746,Z3317,Z558⟩,⟨Z952,(R u98 Z1942 98),Z3912,Z952⟩,⟨Z1126,(R (R (R Z2191 u47 47) u59 59) u171 171),Z1126,Z1126⟩⟩,⟨⟨Z333,(R u32 Z1399 32),Z2700,Z333⟩,⟨(R u15 Z631 15),(R u34 Z1800 34),Z3498,(R u15 Z631 15)⟩,⟨(R u82 Z997 82),Z2011,(R (R Z3959 u60 60) u124 124),(R u82 Z997 82)⟩,⟨(R u32 Z1184 32),(R u48 Z2241 48),(R u32 Z1184 32),(R u32 Z1184 32)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1251,(R (R Z2328 u111 111) u125 125),(R u65 Z126 65)⟩,⟨(R u65 Z440 65),Z1481,(R (R (R u56 (R Z2881 u55 55) 56) u64 64) u184 184),(R u65 Z440 65)⟩,⟨Z719,Z1868,Z3665,Z719⟩,⟨Z1051,Z2094,(R (R Z4131 u60 60) u124 124),Z1051⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1290 18),(R (R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64) u176 176),(R u1 Z212 1)⟩,⟨(R u15 Z519 15),(R u126 Z1536 126),Z2965,(R u15 Z519 15)⟩,⟨(R u82 Z907 82),(R Z1903 u97 97),Z3849,(R u82 Z907 82)⟩,⟨(R u18 Z1087 18),(R u98 Z2148 98),(R u18 Z1087 18),(R u18 Z1087 18)⟩⟩,⟨⟨(R u15 Z305 15),(R (R (R Z1364 u31 31) u59 59) u155 155),Z2636,(R u15 Z305 15)⟩,⟨Z565,(R Z1769 u33 33),Z3325,Z565⟩,⟨Z962,Z1958,Z3923,Z962⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),Z2198,(R (R (R Z1151 u31 31) u55 55) u151 151),(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R Z348 u79 79),(R Z1418 u60 60),(R (R (R Z2724 u55 55) u61 61) u181 181),(R Z348 u79 79)⟩,⟨Z643,(R u34 Z1811 34),Z3524,Z643⟩,⟨(R u82 Z1007 82),(R u56 (R u48 Z2025 48) 56),Z4038,(R u82 Z1007 82)⟩,⟨(R u56 Z1192 56),(R (R Z2270 u112 112) u124 124),(R u56 Z1192 56),(R u56 Z1192 56)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
