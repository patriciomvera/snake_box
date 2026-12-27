import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2500257 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 100067639189650) (lf 139103322218701) (lf 3408255)) (node (lf 114910844690577) (lf 47834058006599) (lf 139104396091627) (lf 136353267253326)) (node (lf 3959644171) (lf 14027448523) (lf 14020102025498824900668) (lf 3959644171)) (node (lf 1450153) (lf 1540279456911474710) (lf 3227973) (lf 1450153))) (node (node (lf 11208351879) (lf 170427993702422) (lf 123709823844512) (lf 113259898847256)) (node (lf 12013723795) (lf 1035941177416278150) (lf 1695919) (lf 136355146301546)) (node (lf 8117414157133615939732) (lf 114912858284177) (lf 8657969249) (lf 8117414157133615939732)) (node (lf 129205167038635) (lf 66526963769431) (lf 3473751) (lf 129205167038635))) (node (node (lf 5033385995) (lf 33539064487963) (lf 1044962122311188646) (lf 102266795671606)) (node (lf 5838675991) (lf 8560262142083443769480) (lf 1085497268139327664) (lf 5838675991)) (node (lf 6509830173) (lf 5839167571) (lf 3162391) (lf 6509830173)) (node (lf 15906250925) (lf 123709622509721) (lf 3309923) (lf 15906250925))) (node (node (lf 1140973579) (lf 68723570860061) (lf 59930565173323) (lf 131953878499386)) (node (lf 963853893275631750) (lf 7315628109) (lf 138555110105268) (lf 963853893275631750)) (node (lf 1368103) (lf 7852466261) (lf 3522863) (lf 1368103)) (node (lf 132503030849709) (lf 190221015138330) (lf 3506545) (lf 132503030849709)))) (node (node (node (lf 9799024774) (lf 7852171315) (lf 139103053652125) (lf 3539327)) (node (lf 7674638256168252850316) (lf 47834057990151) (lf 139104396091565) (lf 131955757547606)) (node (lf 3959644171) (lf 62127843434573) (lf 139104664395965) (lf 3959644171)) (node (lf 1400875) (lf 119311441649815) (lf 3162439) (lf 1400875))) (node (node (lf 84122371432583) (lf 12282388631) (lf 7181492323) (lf 138548666662936)) (node (lf 14161436819) (lf 7047028807) (lf 62129722695729) (lf 138555109113976)) (node (lf 2214813719) (lf 132506252353741) (lf 3260675) (lf 2214813719)) (node (lf 129205167022219) (lf 66526426882073) (lf 3359067) (lf 129205167022219))) (node (node (lf 13624254603) (lf 1414163272303001626) (lf 62129454243881) (lf 123157516910646)) (node (lf 3691175943) (lf 5302214667) (lf 203417436438578) (lf 3691175943)) (node (lf 10625756950164750401552) (lf 712787) (lf 3440927) (lf 10625756950164750401552)) (node (lf 26941189349391) (lf 136904298930389) (lf 3178857) (lf 26941189349391))) (node (node (lf 5301723147) (lf 103916399599773) (lf 1630362445917274154) (lf 1753174)) (node (lf 10805780631) (lf 15906513101) (lf 13872528070710125199448) (lf 10805780631)) (node (lf 56628540203047) (lf 16443416787) (lf 3424567) (lf 56628540203047)) (node (lf 1080961229026328744) (lf 8389402717) (lf 3178869) (lf 1080961229026328744)))) (node (node (node (lf 4764852231) (lf 16443154611) (lf 53332555800609) (lf 113259361976336)) (node (lf 1812127763) (lf 12027736546106405347334) (lf 1974503) (lf 131956428636256)) (node (lf 102265051635858) (lf 62127843434513) (lf 139104060407996) (lf 102265051635858)) (node (lf 32438747488267) (lf 118761685926038) (lf 3408207) (lf 32438747488267))) (node (node (lf 110512261177481) (lf 12282306713) (lf 1892455) (lf 113260167282716)) (node (lf 99516339658901) (lf 14564270279) (lf 13577380161132188991536) (lf 99516339658901)) (node (lf 1288047087359016974) (lf 123709085524113) (lf 3416479) (lf 1288047087359016974)) (node (lf 4094009387) (lf 53332287234073) (lf 3490139) (lf 4094009387))) (node (node (lf 11476885643) (lf 103366643826858) (lf 13282196226605859799080) (lf 136351656640566)) (node (lf 100615582834835) (lf 113263389532298) (lf 8121131093) (lf 100615582834835)) (node (lf 123705863905425) (lf 14363033811) (lf 3277089) (lf 123705863905425)) (node (lf 1360113478899417102) (lf 136904298930329) (lf 3457387) (lf 1360113478899417102))) (node (node (lf 81605370723237347941498886) (lf 139100905906333) (lf 68727060930667) (lf 1966192)) (node (lf 7969714099905612644488) (lf 1695823) (lf 136905641238745) (lf 7969714099905612644488)) (node (lf 127005875314855) (lf 14564368533) (lf 3506491) (lf 127005875314855)) (node (lf 3557187603) (lf 8389369885) (lf 3449251) (lf 3557187603)))) (node (node (node (lf 10134560903) (lf 16443220149) (lf 12987084341976316444704) (lf 138548129792016)) (node (lf 5570256915) (lf 118210990497927) (lf 1925327) (lf 131956831289446)) (node (lf 51131384569883) (lf 101553901283135817486237712) (lf 8658067569) (lf 51131384569883)) (node (lf 10994520702001000833034) (lf 53332287348821) (lf 3539279) (lf 10994520702001000833034))) (node (node (lf 1812062219) (lf 16711491737) (lf 1612345848116068390) (lf 128653330300956)) (node (lf 1237015) (lf 15638077641) (lf 16175177905) (lf 1237015)) (node (lf 157231907782670) (lf 8265082710607389065360) (lf 3547567) (lf 157231907782670)) (node (lf 12684992683) (lf 136903762043093) (lf 3318163) (lf 12684992683))) (node (node (lf 112709673787531) (lf 102816283967642) (lf 132506789159081) (lf 117660227125306)) (node (lf 118209782161559) (lf 6241755211) (lf 68727597867061) (lf 118209782161559)) (node (lf 1417385) (lf 5973385299) (lf 3162411) (lf 1417385)) (node (lf 1450033) (lf 5570650139) (lf 3342701) (lf 1450033))) (node (node (lf 783705509597364358) (lf 1745097) (lf 68726792478765) (lf 123159127523406)) (node (lf 3959660571) (lf 1504246261309063238) (lf 2072701) (lf 3959660571)) (node (lf 1384489) (lf 48934106587207) (lf 3350935) (lf 1384489)) (node (lf 11289668611578937106450) (lf 53332555702301) (lf 3391869) (lf 11289668611578937106450))))) (node (node (node (node (lf 1138823) (lf 102266662445202) (lf 123709890863261) (lf 3441023)) (node (lf 6493974569610265067656) (lf 56630151028807) (lf 139104127639757) (lf 138552290541646)) (node (lf 221195) (lf 936862535504150670) (lf 14020102025498824769596) (lf 221195)) (node (lf 11879653513) (lf 1540279456911376406) (lf 3260741) (lf 11879653513))) (node (node (lf 13355835527) (lf 170427993604118) (lf 123709823778976) (lf 123155503644696)) (node (lf 14161207443) (lf 1646665) (lf 1080992568866095278) (lf 138554169589866)) (node (lf 8117414157133615939724) (lf 132506252353743) (lf 3162371) (lf 8117414157133615939724)) (node (lf 102816082649227) (lf 53332287348761) (lf 3490135) (lf 102816082649227))) (node (node (lf 9597722763) (lf 33539064422427) (lf 1908841) (lf 1490998)) (node (lf 47832447000599) (lf 1663051) (lf 7852417075) (lf 47832447000599)) (node (lf 2214797329) (lf 5839167571) (lf 3277079) (lf 2214797329)) (node (lf 15906349229) (lf 136903762043081) (lf 3424615) (lf 15906349229))) (node (node (lf 3154255887) (lf 11658900734476825231388) (lf 59930564976683) (lf 136351925076026)) (node (lf 963870385950048390) (lf 14027432139) (lf 136355885252788) (lf 963870385950048390)) (node (lf 30239724216359) (lf 7852499029) (lf 3277107) (lf 30239724216359)) (node (lf 97318524493969) (lf 1810525) (lf 3391859) (lf 97318524493969)))) (node (node (node (lf 1105927) (lf 7852236853) (lf 1135030266232471756) (lf 100065222246416)) (node (lf 7674638256168252850312) (lf 56630151012359) (lf 139104127393965) (lf 138552827412566)) (node (lf 102814874558611) (lf 53331750412361) (lf 139104597410012) (lf 102814874558611)) (node (lf 32438747504683) (lf 118211661586583) (lf 3211591) (lf 32438747504683))) (node (node (lf 110511187370119) (lf 100617260679318) (lf 194620672491619) (lf 100066027552796)) (node (lf 7748434236364146507923) (lf 5973352521) (lf 70926084186193) (lf 7748434236364146507923)) (node (lf 2214813711) (lf 123709085556881) (lf 3293443) (lf 2214813711)) (node (lf 1053937981860438154) (lf 66526963769429) (lf 3391835) (lf 1053937981860438154))) (node (node (lf 10403045515) (lf 1414163272302936090) (lf 66527500755017) (lf 126456051843126)) (node (lf 5838659591) (lf 58829174300683) (lf 203416228479026) (lf 5838659591)) (node (lf 88521223381137) (lf 5839151123) (lf 3473695) (lf 88521223381137)) (node (lf 26941189316623) (lf 123709622493337) (lf 3309929) (lf 26941189316623))) (node (node (lf 3154239495) (lf 139100906021037) (lf 1630361895557480490) (lf 1835104)) (node (lf 10268893321) (lf 14027432077) (lf 1693423836756607080) (lf 10268893321)) (node (lf 56628003266567) (lf 14295916693) (lf 3473719) (lf 56628003266567)) (node (lf 1466419) (lf 6510321693) (lf 3342709) (lf 1466419)))) (node (node (node (lf 2617434119) (lf 1548469) (lf 53332555735073) (lf 126453501706256)) (node (lf 3422740499) (lf 12027736550504451858438) (lf 1974479) (lf 136354475212896)) (node (lf 102265051635850) (lf 62128917192781) (lf 1139544861982818492) (lf 102265051635850)) (node (lf 58827831894059) (lf 118761685827734) (lf 3440975) (lf 58827831894059))) (node (node (lf 900812294115631238) (lf 16711606441) (lf 57731273252903) (lf 117658213859356)) (node (lf 117108525703317) (lf 15638012103) (lf 13577380161132188794928) (lf 117108525703317)) (node (lf 157232310468630) (lf 132505178546321) (lf 3449251) (lf 157232310468630)) (node (lf 7315234859) (lf 66526963769369) (lf 3539291) (lf 7315234859))) (node (node (lf 13624369291) (lf 103366643826842) (lf 136905372803303) (lf 138550679928886)) (node (lf 118207768879251) (lf 128656552321162) (lf 8121131061) (lf 118207768879251)) (node (lf 88521156264080) (lf 14228807826) (lf 3178789) (lf 88521156264080)) (node (lf 1360113478899384334) (lf 9150593986187708924056) (lf 3506539) (lf 1360113478899384334))) (node (node (lf 96216999387275) (lf 1135011022429913260) (lf 62129722712141) (lf 2031736)) (node (lf 1269787) (lf 44535523139599) (lf 16712114409) (lf 1269787)) (node (lf 100617059360903) (lf 16443482325) (lf 3522875) (lf 100617059360903)) (node (lf 3959873587) (lf 68725987057749) (lf 3187075) (lf 3959873587)))) (node (node (node (lf 11208302727) (lf 1499191) (lf 12987084341976316379168) (lf 85772107743256)) (node (lf 5570453523) (lf 127008023109831) (lf 1925295) (lf 136354877866086)) (node (lf 121506572181645) (lf 123709085573325) (lf 8658067553) (lf 121506572181645)) (node (lf 10994736881380184383498) (lf 66526426882133) (lf 3244369) (lf 10994736881380184383498))) (node (node (lf 2885804043) (lf 136351657132200) (lf 1612345298024710182) (lf 138548935098396)) (node (lf 1677910035) (lf 14027399305) (lf 16175145169) (lf 1677910035)) (node (lf 1318945) (lf 8855378520966094717072) (lf 3383707) (lf 1318945)) (node (lf 11611234445) (lf 119311441764505) (lf 3375457) (lf 11611234445))) (node (node (lf 95118293082253) (lf 1548349) (lf 136904835670185) (lf 123157785346106)) (node (lf 118209782145171) (lf 7315497035) (lf 13724936103172250435636) (lf 118209782145171)) (node (lf 1482921) (lf 6241820755) (lf 3309867) (lf 1482921)) (node (lf 62125695688745) (lf 190221686292554) (lf 3285391) (lf 62125695688745))) (node (node (lf 927837190347636870) (lf 1745101) (lf 68727060930637) (lf 126457662455886)) (node (lf 237595) (lf 1504246261309063182) (lf 68727329366109) (lf 237595)) (node (lf 7046766631) (lf 48934106587159) (lf 3547567) (lf 7046766631)) (node (lf 102816619602099) (lf 105181121531399715324264476) (lf 3416479) (lf 102816619602099))))) (node (node (node (node (lf 1204359) (lf 1482805) (lf 139103322218653) (lf 3473791)) (node (lf 7674566190327676371080) (lf 56630687899719) (lf 139104127639725) (lf 126458199326806)) (node (lf 483355) (lf 1712209) (lf 14020102025498287898684) (lf 483355)) (node (lf 1384585) (lf 1540278906820018198) (lf 3293509) (lf 1384585))) (node (node (lf 13355901063) (lf 1396146124410372118) (lf 123709555343520) (lf 126454038577176)) (node (lf 12013756563) (lf 5436416071) (lf 1974385) (lf 136355548954736)) (node (lf 8117414155484147122316) (lf 123709085573265) (lf 3187075) (lf 8117414155484147122316)) (node (lf 129205167055019) (lf 66526426882121) (lf 3539287) (lf 129205167055019))) (node (node (lf 10403029131) (lf 32439015923739) (lf 66528037642343) (lf 113261912113206)) (node (lf 3691175955) (lf 5302231115) (lf 203417436569682) (lf 3691175955)) (node (lf 6509830169) (lf 696403) (lf 3359007) (lf 6509830169)) (node (lf 8707709976289488486540) (lf 119311441666201) (lf 3457383) (lf 8707709976289488486540))) (node (node (lf 5301739535) (lf 103916399665309) (lf 1630362445917470794) (lf 138550948364346)) (node (lf 1253401) (lf 14832738507) (lf 138554908508340) (lf 1253401)) (node (lf 56628003282983) (lf 14564368595) (lf 3326259) (lf 56628003282983)) (node (lf 132503030833297) (lf 6510321749) (lf 3424627) (lf 132503030833297)))) (node (node (node (lf 1543626759) (lf 1482931) (lf 1843297) (lf 102264245534736)) (node (lf 7674638256168252833928) (lf 56630687883271) (lf 1080994218401956012) (lf 126458870415456)) (node (lf 102814874558603) (lf 62128917192783) (lf 139104597409980) (lf 102814874558603)) (node (lf 58827026571307) (lf 118761685926086) (lf 3342663) (lf 58827026571307))) (node (node (lf 92919001391241) (lf 12282405017) (lf 1884387) (lf 102265050841116)) (node (lf 86321931657363) (lf 7047159881) (lf 70926083956785) (lf 86321931657363)) (node (lf 2214780943) (lf 132505178579089) (lf 3326211) (lf 2214780943)) (node (lf 1417261) (lf 53332287332377) (lf 3440987) (lf 1417261))) (node (node (lf 11476787339) (lf 1414162721943142426) (lf 66527500754985) (lf 128655075131446)) (node (lf 5838921751) (lf 7181262859) (lf 2007157) (lf 5838921751)) (node (lf 123705863938201) (lf 679955) (lf 3490079) (lf 123705863938201)) (node (lf 25841409253391) (lf 136904298930377) (lf 3342697) (lf 25841409253391))) (node (node (lf 5301723143) (lf 139100906021021) (lf 1062978719843958954) (lf 1884262)) (node (lf 119307280490633) (lf 15906611405) (lf 1693423836756607064) (lf 119307280490633)) (node (lf 56628540137479) (lf 14832836821) (lf 3522871) (lf 56628540137479)) (node (lf 3691421747) (lf 8389369941) (lf 3252619) (lf 3691421747)))) (node (node (node (lf 4764917767) (lf 1482901) (lf 53332287299617) (lf 128652524994576)) (node (lf 5570224147) (lf 118211393167559) (lf 1974447) (lf 138553498501216)) (node (lf 102264984453258) (lf 62128917192777) (lf 3129472) (lf 102264984453258)) (node (lf 58827026554891) (lf 118211594469526) (lf 3457359) (lf 58827026554891))) (node (node (lf 900812294652502150) (lf 16711606425) (lf 1612345848116297798) (lf 123155772080156)) (node (lf 954862087250813074) (lf 13490512009) (lf 13577380161131920359472) (lf 954862087250813074)) (node (lf 157232310468622) (lf 132506252353681) (lf 3482023) (lf 157232310468622)) (node (lf 7315267629) (lf 103972048106303450790821912) (lf 3244381) (lf 7315267629))) (node (node (lf 13624500363) (lf 103366643761306) (lf 136905372803273) (lf 1523770)) (node (lf 100615582834823) (lf 128656686538890) (lf 8389566549) (lf 100615582834823)) (node (lf 123156108116120) (lf 14363025554) (lf 3309861) (lf 123156108116120)) (node (lf 1360112928808026126) (lf 6241804315) (lf 3178861) (lf 1360112928808026126))) (node (node (lf 113809185431691) (lf 178126521466952) (lf 62129722712109) (lf 2064508)) (node (lf 1946378259) (lf 44535523106831) (lf 16712114393) (lf 1946378259)) (node (lf 127005875364007) (lf 14832803989) (lf 3178813) (lf 127005875364007)) (node (lf 3691405331) (lf 53332555767837) (lf 3219847) (lf 3691405331)))) (node (node (node (lf 13355786375) (lf 30239992635415) (lf 12987084341976047943712) (lf 102264782405656)) (node (lf 10403094675) (lf 118211393151111) (lf 1892559) (lf 138553901154406)) (node (lf 6936696433977169445004) (lf 114912858316945) (lf 8658034801) (lf 6936696433977169445004)) (node (lf 102816082665643) (lf 48934106603545) (lf 3408215) (lf 102816082665643))) (node (node (lf 5033287691) (lf 136351522816152) (lf 128108608643271) (lf 100067235512366)) (node (lf 1677910023) (lf 15638143177) (lf 132507057856721) (lf 1677910023)) (node (lf 2214830105) (lf 8855446076609772716176) (lf 3162383) (lf 2214830105)) (node (lf 15906218155) (lf 123709622509769) (lf 3490145) (lf 15906218155))) (node (node (lf 112710479126669) (lf 68723570860085) (lf 1080992019110232232) (lf 126456320278586)) (node (lf 118209782145159) (lf 6241787981) (lf 139104933028053) (lf 118209782145159)) (node (lf 1482925) (lf 7852433491) (lf 3326251) (lf 1482925)) (node (lf 62125695688721) (lf 190221686292506) (lf 3375473) (lf 62125695688721))) (node (node (lf 114908697043081) (lf 14228750536) (lf 13429788191944845393964) (lf 128656685744206)) (node (lf 3959660571) (lf 1504246261309030414) (lf 68727329366077) (lf 3959660571)) (node (lf 7046832169) (lf 48934106488855) (lf 3178821) (lf 7046832169)) (node (lf 102816485367955) (lf 139103322218709) (lf 3359103) (lf 102816485367955))))) (node (node (node (node (lf 1204363) (lf 4094074931) (lf 139103053717661) (lf 3506559)) (node (lf 7674638247921714299016) (lf 56630687948871) (lf 139104396091597) (lf 128657222615126)) (node (lf 3959644179) (lf 53331750412365) (lf 139104664527069) (lf 3959644179)) (node (lf 1908905) (lf 119311441748119) (lf 3342661) (lf 1908905))) (node (node (lf 13356032135) (lf 12282388647) (lf 1013430876934635680) (lf 131951596797976)) (node (lf 14161240211) (lf 5973286983) (lf 62129722695761) (lf 138554572243056)) (node (lf 8117414157133615890572) (lf 132505178595473) (lf 3227907) (lf 8117414157133615890572)) (node (lf 129204361715851) (lf 48934106505241) (lf 3211609) (lf 129204361715851))) (node (node (lf 11476770955) (lf 1414163272303001642) (lf 62129454243913) (lf 117659958689846)) (node (lf 5838659603) (lf 7181295691) (lf 203417436569650) (lf 5838659603)) (node (lf 6509830161) (lf 5704933395) (lf 3408159) (lf 6509830161)) (node (lf 1433647) (lf 136903762043033) (lf 3506535) (lf 1433647))) (node (node (lf 3154239499) (lf 139100906021045) (lf 1630362445917470762) (lf 1687630)) (node (lf 119307280507029) (lf 14832771277) (lf 2039929) (lf 119307280507029)) (node (lf 56628540153895) (lf 14832804051) (lf 3408183) (lf 56628540153895)) (node (lf 132503030800529) (lf 6510321741) (lf 3506547) (lf 132503030800529)))) (node (node (node (lf 2617368583) (lf 12685058227) (lf 53332555800657) (lf 1179664)) (node (lf 1204243) (lf 12027664488512367419398) (lf 1974507) (lf 128657893703776)) (node (lf 85772310036618) (lf 53331750412305) (lf 139104597278908) (lf 85772310036618)) (node (lf 58827831877675) (lf 972895731106496662) (lf 3359055) (lf 58827831877675))) (node (node (lf 110511187435657) (lf 16711606453) (lf 1917155) (lf 1277980)) (node (lf 117108257235091) (lf 14027399367) (lf 13577380161132188991568) (lf 117108257235091)) (node (lf 1812127759) (lf 132506252353737) (lf 3350935) (lf 1812127759)) (node (lf 3288703019) (lf 66526963769417) (lf 3473755) (lf 3288703019))) (node (node (lf 13624270987) (lf 846779546229620890) (lf 13282160193960348811304) (lf 131953610063926)) (node (lf 84023517546404981246148614) (lf 129206375243915) (lf 8389599349) (lf 84023517546404981246148614)) (node (lf 123705863938193) (lf 118211795902611) (lf 3522847) (lf 123705863938193)) (node (lf 1360113478899417126) (lf 123709622395033) (lf 3391851) (lf 1360113478899417126))) (node (node (lf 5301985295) (lf 139100905971869) (lf 1941613) (lf 1917034)) (node (lf 14563877001) (lf 8707854109071898132620) (lf 1693423836756508760) (lf 14563877001)) (node (lf 100617059377319) (lf 16443449557) (lf 3391803) (lf 100617059377319)) (node (lf 3959857203) (lf 8389369933) (lf 3375481) (lf 3959857203)))) (node (node (node (lf 4765048839) (lf 2007221) (lf 12987084341976316444752) (lf 131951059927056)) (node (lf 3422773267) (lf 127008023060679) (lf 1925351) (lf 128658296356966)) (node (lf 1286173) (lf 62128917192721) (lf 8658067577) (lf 1286173)) (node (lf 58827831861259) (lf 1777753) (lf 3490127) (lf 58827831861259))) (node (node (lf 1138699) (lf 16711590041) (lf 1612345848116297766) (lf 126454307012636)) (node (lf 954862087519248530) (lf 14564335817) (lf 16175177937) (lf 954862087519248530)) (node (lf 157232310435854) (lf 8855446076609906966728) (lf 3514795) (lf 157232310435854)) (node (lf 11879686315) (lf 123709622509781) (lf 3277149) (lf 11879686315))) (node (node (lf 86321394720907) (lf 846779546229620890) (lf 136905372803241) (lf 113262180548666)) (node (lf 118207768879239) (lf 5436448843) (lf 8389566517) (lf 118207768879239)) (node (lf 160532187676712) (lf 1744981) (lf 3326245) (lf 160532187676712)) (node (lf 792729753094504590) (lf 6241738779) (lf 3244397) (lf 792729753094504590))) (node (node (lf 113809185431687) (lf 1679561) (lf 68726792478797) (lf 117661569302606)) (node (lf 1946378251) (lf 43435743043599) (lf 136905574121688) (lf 1946378251)) (node (lf 1035923583082487942) (lf 1761367) (lf 3309885) (lf 1035923583082487942)) (node (lf 3959840787) (lf 68725987057741) (lf 3375485) (lf 3959840787)))) (node (node (node (lf 10134610055) (lf 170427993702438) (lf 123709823844560) (lf 1245208)) (node (lf 10403111059) (lf 127008023044231) (lf 1892527) (lf 131957099724906)) (node (lf 8117288054694580748428) (lf 123709085573321) (lf 8658034785) (lf 8117288054694580748428)) (node (lf 102815948431499) (lf 53332287348809) (lf 3424599) (lf 102815948431499))) (node (node (lf 2885902347) (lf 1531963) (lf 15638257863) (lf 1425454)) (node (lf 3691192343) (lf 14564270217) (lf 132507057856689) (lf 3691192343)) (node (lf 2214830097) (lf 1728595) (lf 3244303) (lf 2214830097)) (node (lf 12685025453) (lf 136904298930391) (lf 3514795) (lf 12685025453))) (node (node (lf 1171471) (lf 68723570860077) (lf 1925227) (lf 128655343566906)) (node (lf 819738705199775878) (lf 7315529805) (lf 139104933028021) (lf 819738705199775878)) (node (lf 12081004712) (lf 6241853525) (lf 3457327) (lf 12081004712)) (node (lf 97318524526737) (lf 190221686226970) (lf 3482023) (lf 97318524526737))) (node (node (lf 114910844559501) (lf 1630279) (lf 13429788193594314162220) (lf 131955220676686)) (node (lf 221203) (lf 1504245711217672206) (lf 14020102025498824900700) (lf 221203)) (node (lf 1384615) (lf 1540279456911474758) (lf 3195205) (lf 1384615)) (node (lf 102816619585683) (lf 123709890928797) (lf 3383707) (lf 102816619585683))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1aae30781dd0c7d 0x12d2356c2b704f9 0x18c0e846af8d56 0x15162ff85448d63) (w 0x1ace34684450d25 0x189a35ac3b30c49 0x189e35286910766 0x1a3235bc1050265)) (q (w 0x9f235ac69b0d6a 0x17f428a46b9878a 0x17fc2dd453b8a76 0x1af62ff85fc8d77) (w 0x1b0628a86bf8b76 0x14d42e246c3883a 0x17ba362c43b0b8b 0x17fc2ee46bd8d7a))) (q (q (w 0x145425a86c78bfa 0xc74190827c8d93 0x1b3629c854e8d97 0x11f42c085ed0bad) (w 0x5a40e7447d84ea 0x1b4630385148d9f 0x153c28a85390c11 0x157c2ef854a8a9f)) (q (w 0x1b5608281348da7 0x742357c4450d5d 0x97428046d78326 0x4d212ec51709b2) (w 0x6f428644d98da6 0x9b432a46d38372 0x115427b46d98cea 0x1b761a483848db7)))) (q (q (q (w 0x16f236fc26d04a5 0x177c2ca46e18b7e 0x1092371c6050b2b 0x16fc2cb46e5865e) (w 0x14ce29985688b2f 0x15a62dd85ff0b51 0x15ba2b8c5370ae1 0x15c42d8456f8bf6)) (q (w 0x9d429785868ae3 0xc7c13e45a98aae 0x1084212840107fa 0x180e30185148dcf) (w 0x9f4200831b0845 0x1b9e37383cf0796 0x1ba620083fd04f9 0x157a35cc3bb0d71))) (q (q (w 0x1c08845358a6a 0x128431f41118226 0x9f2375c6670227 0x1bbe33386ed8636) (w 0x15242cfc5f10b3d 0x1bce29985488de3 0x14542af85df0c09 0x158237ac1d30abf)) (q (w 0x167c2c945618a72 0x5d60ba822a8def 0x192432383a10ca1 0x1be62fd85f88c8f) (w 0x9d229bc5370a99 0x14bc2ab46fb8afa 0x178c264452f82ae 0x17fc2c745318a62))))) (q (q (q (q (w 0x163e19786e88aaf 0x19ca2ffc5fb0b55 0xd241ee46fd8a2e 0x1c0628e86728dff) (w 0xbf4381c5950a95 0x147429086928e0b 0x19ac28f86728e0f 0x1c2e2f885928e13)) (q (w 0x1a3a386c4450871 0x3ec31a470f8852 0xeec1a783908e23 0x181e2df86068e27) (w 0x153c09b454d8a9a 0x1a4428f86a48e2b 0xfc434a47078e0e 0x9ec19e46358c6a))) (q (q (w 0x17c42f2433d84f2 0x11c02680828bcb 0x1360ae823a808f 0x94238bc4cf0a05) (w 0x61c160471983d6 0x1c762f784ee8e37 0x1c7e106821304a5 0x154c390c5f30a45)) (q (w 0x654391c1570002 0x17ec2f14725831a 0x1c9e0c981d48bc7 0x2394c2c308c9) (w 0x15ca291c5250a46 0x5a421d45258a72 0xc5c0ee84b48a73 0x1cae240850a8ae7)))) (q (q (q (w 0xe3a396c36f09c5 0x1742397c6b901a6 0x86427147318bbe 0x11a2399c5110a16) (w 0x17ec2e747358326 0x91a39bc5670b9f 0xdcc28847398a4a 0x1cf622184348e77)) (q (w 0x141239fc4cf0d05 0xac4150474188e2 0xd4a3a1c3950722 0x11c42594745800a) (w 0x17c62f885c28e8f 0x1bbe333831f0ddd 0xb4a3a4c36d04f9 0xef413e474b80a6))) (q (q (w 0xa741ca43b7876e 0x1d361e6827c877b 0x8f23a7c1eb0455 0x64c32a423d82b2) (w 0x11b424b842c8ea3 0x13dc10b84e48ea7 0x19b4214866e8eab 0x1d661b383528eaf)) (q (w 0x1d6e27b818708b9 0x74218fc31f0dd9 0x5fc0bb46ed8a6a 0x15f20bfc22b02ef) (w 0x15f613a80010e42 0x1c861c883670841 0x9f23aec0a706a5 0xd941a9475f865e)))))) (q (q (q (q (q (w 0x8c1ca83930ec3 0x109417384208ec7 0x16a62d481568ecb 0x1d9e21182b70841) (w 0x13da1b7c36f0a15 0xc413e445b88b6 0x1da628d86748063 0x17823b5c3170839)) (q (w 0x61c27b45e18b7e 0x18f4031860a8edb 0x18f606081328c17 0x13b23b7c5fb0a8d) (w 0x133c35ec5150d7a 0x1b0636084188ee3 0xf6c3b9c5ff0c01 0xb242be47758a2a))) (q (q (w 0xefc1c84777858a 0x88437981368ef3 0x10840a7833a8de7 0x1dee13d8279083e) (w 0x91623582450995 0xd23bec47108c9 0x16aa00ec01d056a 0xd042be42b58ede)) (q (w 0xf2c13e43418696 0xf243a645ab879e 0x1d7e194875e8e9b 0x1dbe16380fb07bd) (w 0xf6c2e885df0b5d 0xe522e8c2c708d6 0x15a420c45df8536 0x153409a456987ba)))) (q (q (q (w 0x1dfe037854d8a2a 0x16c426285bf0bcd 0x16f62f085bc8f03 0x17862238315095d) (w 0x1bc61c086f1026d 0x10723c1c3eb0d81 0x181c2d147858616 0x1e1e1c186078a2a)) (q (w 0x1b023c4c6010a29 0x17ec300478b87d2 0x17ee28a85f98bf2 0x161c13a460189fe) (w 0x17f435d84168b0f 0x168e2df85a28bfb 0x93435dc5250c11 0x15ec2b6478d8a2a))) (q (q (w 0x145411086090adb 0xe3401283908443 0x14542fc85008af7 0x1e3e13082488bf3) (w 0xe323c8c56d0449 0x1d6a3c9c57b0542 0xefc20f4795877e 0x1e661cb84168f2f)) (q (w 0x107a3cdc0cd0265 0x14523cec2ed05d2 0x111421a46c78d8e 0x16062c082748f3f) (w 0x13da3d0c45309ed 0x41412647a386d2 0x1e9e08283de8f4b 0xe341ca80d907a5))))) (q (q (q (q (w 0x16162c2827487a7 0x114223ec1b508f9 0x5ee21a843b02f6 0x14523d4c3bf0f25) (w 0x16fc2d845fd8bfa 0x92435d85148b63 0x16fe38585c28493 0x170e28a86bf0835)) (q (w 0x1dcc1ee46bb87d2 0xa1c17c46bf8a2a 0x1dce14d838c8e17 0x4d2371c6e30a29) (w 0x1c4a3d5c0650e0a 0x14843b5471381a6 0x1dee1ff877a8ed7 0x2295c52b0001))) (q (q (w 0x149c000452d8a5a 0x629480008a4f 0x55a294c55302ad 0x15fc13a41578aaa) (w 0x9d62c182748aa7 0x14522aac6090a29 0x17cc2c445158c0a 0x14f62f9853c8aff)) (q (w 0x15622a0c5f30a81 0x17d42a945598be6 0x149e2f685268aa7 0x22c0c5ed0b01) (w 0x176c13a40018bb6 0x14ae2dc852a84eb 0x15722c1c5b90b09 0x15e42b2455d8af2)))) (q (q (q (w 0x14b62bc852c8acb 0x1e2a2bcc51d0d5d 0x146c35d45858a36 0xe941cd85828b13) (w 0x176e172841e8b73 0xf841c2812f05fd 0x14542ff859f0b2a 0x1c2a2f6c7890c06)) (q (w 0x3f43c745f3858e 0x14ec2f784ea8beb 0x86010822a8c0b 0x1826225844d0b51) (w 0x5fa357c0510355 0x6aa35dc0050146 0x1c2e12c82530372 0x4d23c5c6c70965))) (q (q (w 0x3ec3cd478f856a 0x1ebe38181348f5b 0x70c24647b185fe 0xa042be47b38a1e) (w 0x17fc3c447b58512 0x1ee61f8876e8f6f 0x100c195814f0845 0xc443d782fa8f77)) (q (w 0x3ec31e47af80ca 0x1e2e238878a8f7b 0x18f23dfc0d90721 0x14dc09947c18a9e) (w 0x4fc3d547c38da2 0x13142f285928f8b 0x1f1e1a687768b27 0x10d41ed85b10b8d))))))) (q (q (q (q (q (q (w 0xf722e3c2c7050e 0x11c430047c9856a 0x1f362ca82fe8f97 0x140c2fa84c307b9) (w 0x130e26185028beb 0x1f0a281c3490d7d 0x2e41c947cf8172 0x1f4e06083808fa3)) (q (w 0x1f5614482810eed 0x15322c1c5830b95 0x1cc42d0454d81f6 0xa1c214837f08ca) (w 0x18f23ebc349058e 0x12ec3d147d98286 0x1ece3d9850a8f47 0xcfc1c847db89ba))) (q (q (w 0xfc407e85f48fbb 0x3ec1f883dc8beb 0x1aee05486ba8fbf 0x94a10cc2190a21) (w 0x16b23f0c0f303d6 0x1e041ed47e38bca 0x1f961a983948f03 0xa4a3bac2c70ee9)) (q (w 0xc342fe42938022 0x1f9e21484648bfb 0x9f22c6c52d0b19 0x17623f4c4070812) (w 0xdb41b745d98a5e 0x18023f5c73306df 0x11c427f47ed899e 0xe34051835289ff)))) (q (q (q (w 0x1b429647ef8726 0xbec14982f88fe3 0x1fce06c83928527 0x1fd616e82d905f1) (w 0xbe401e800d0a59 0x9bc0af47f785fa 0x12d4170847c8ff3 0xe4a23ec445095e)) (q (w 0xb6423247fb84fe 0x133c27f47fd85c2 0x954107820089ff 0x43412a420f84b2) (w 0x108a400c1a90fff 0x11bc26048038ebe 0x201e143837e900b 0x202613c82af0fdd))) (q (q (w 0x202e13c82970fdd 0x1f72402c4431009 0xcfc264480d8172 0x121c399480f83d6) (w 0x204e38182fa9023 0x80a40ac4870a15 0x9f2101c22b041a 0x1b02106c3c30772)) (q (w 0xdcc3aa4817872e 0x1e8622987a11033 0x1ab61b682e70d59 0x206e13c84550ea9) (w 0x2076242826b0a21 0x207e26f82670a1d 0x94412a80a50401 0x14a42ac81989043))))) (q (q (q (q (w 0x180c2f284c48ab3 0x8aa412c4291047 0x20a606d882783fe 0x8bc415c23302bd) (w 0x11740ad84e4905b 0x9bc138815e88bb 0x1f1e1a287c6905f 0x181c418c349100d)) (q (w 0x20ce2f286028c0f 0x143a41ac1e50981 0x16c04148378386 0x20ee244850c9073) (w 0xf722fac2610be9 0x10d241ec3810252 0xf7241fc27f0852 0x13743ad4841820a))) (q (q (w 0x1f6c13e484384f2 0x211605082528fb7 0xe041bf80150521 0x211e08281388523) (w 0x13aa399c4830e65 0xa543f74849899e 0x2bc055484b84f2 0x5c2c5828e8157)) (q (w 0x162a057c4370aa6 0x59c21b458b8aa6 0x33409b4167889a 0x158e2b181f8909b) (w 0x177a427c1eb0995 0x179a2efc0a7013e 0x9ec40848518b46 0x214e13d848c9023)))) (q (q (q (w 0xc5c3b585bd0969 0x21561a483808b7b 0x12d242bc34906fd 0xd243784859888a) (w 0x15c412546f18182 0x7e42b285868ae3 0x13cc28641f98412 0x108c1e686e889e7)) (q (w 0x141c27b4565884a 0x21762cb85d290b7 0x1ee607d878f0f71 0x1e3e07d878f0edd) (w 0x1494125485f80ca 0x218e2b6822290c3 0x1432432c31b0e99 0x27c07048678382))) (q (q (w 0x21a607e83dc81c3 0x194214ec29d0725 0x40c295486b899e 0xffc13e486d81fe) (w 0xc94211486f8806 0x21ce2d1885490e3 0x21404481830039 0x48c04e8126803b)) (q (w 0x21d603a8008813b 0x21de12a80a504a1 0x13da43cc0fb0269 0x11743ad48199032) (w 0x11bc233445d8eaa 0x846108820090f7 0x87a43ec4790a01 0x5dc101487f83e6)))))) (q (q (q (q (q (w 0x5ac0b287229103 0x220e0f984c88e47 0x73a2c5c58b051d 0x5a421548858ac2) (w 0x1fee1cb87fa910f 0x222621283ff063d 0x1d3a445c48b0a21 0x1cf427b474f82c2)) (q (w 0x223621484c68e7b 0x184603780630c21 0x1c52447c28705f9 0x3341c0489180de) (w 0x19ac0a3860e9127 0x225e09d808d112b 0xbea379c0cd0de5 0xa1c17f4899861a))) (q (q (w 0x199a44dc67f0d32 0x1ce42aa489d861a 0x227e03786668e73 0x22860cc852b0ab5) (w 0x93a2b4c3a10ad1 0xdcc271424f8402 0x57a451c5110a1a 0xd2433448a5833a)) (q (w 0x19b41438668914f 0x15a61a485689153 0x138a455c26b1041 0xac078473b8e76) (w 0x110424b842e8057 0xa8413c8352915b 0x1cec27048af8726 0xc3c18b867e89c3)))) (q (q (q (w 0xfa41f5863a8e77 0x22be3b088ae8c77 0x18b2458c1730405 0xbe2459c65b07d6) (w 0xb1c17d48b5858e 0x9fc3e685ae916f 0xa1c32245af87b6 0x22e6214864a8f9b)) (q (w 0xd0245dc1b704a9 0x123245ec2c9058a 0x99c128448d85da 0x18d631d8634917f) (w 0x1236286848d0a1d 0x18ee195833104f9 0x12c2460c30d0835 0xbc07844b1888a))) (q (q (w 0xdfc37b82f89187 0x120410c872a918b 0x231e22a84c08433 0x232626f82670a19) (w 0x1374465c75f083d 0x233e16383de919b 0x10d2468c33304f9 0x1415045bf8b7e)) (q (w 0x119a469c3530fde 0x14c08a48d58326 0x1da63b4866a91af 0x1b1621486c50a29) (w 0xcea46cc34910d1 0xf8246dc27904f6 0xb1c35148dd8692 0xe34159879291bf))))) (q (q (q (q (w 0x238e1b4835291c3 0x1b92472c2bb0065 0x132a473c2770b56 0x21461a4885510a2) (w 0x23a6327830d0c89 0x1912475c3b70849 0x19c29648ed80de 0x14643a348ef8b0e)) (q (w 0x1c5e28b87168e8f 0x20223a0c5190e81 0x4f43de4809856e 0x230629088c08f7b) (w 0x17f23b8c5170ee1 0x145c30245fd8a42 0x178629085e08c0b 0x13fa1e1c3c31095))) (q (q (w 0x147423e44ff8a3a 0x149c29f807088fb 0x14fe21484368a4f 0x23c633a847108cd) (w 0x23ce34e84450d51 0x9ec1b3833b083d 0x111435048f584f2 0xf8c46c48f78d2e)) (q (w 0x23e616383e091b3 0xe4247dc2c708d5 0x1408748fd86d2 0x4c4163881291ff) (w 0x204e24485108263 0x20ea480c3490989 0x942270c48909c2 0x57a41dc1d7044e)))) (q (q (q (w 0xda4272490383f6 0x241e26786a6920b 0x21dc12a8053021d 0x242e06088549213) (w 0x1172486c4290f3d 0x1114275437386e6 0x3dc07a852c88bb 0x2f605e852c81eb)) (q (w 0x1efa07bc3170835 0x9a44814317867e 0x1d223dfc25904aa 0xac61c883950562) (w 0x138a3a4c3110e8d 0x214e24688a310a6 0x171a487c48d042e 0x17ec38b45c78692))) (q (q (w 0x99c12945fb8a2e 0x1b442cb82fe9223 0x24562a786d49227 0x67443b491780ca) (w 0x19ec0b486449233 0x247616386789237 0x87a48fc6e90841 0x10a40b488d50e6e)) (q (w 0xd742c1473783e6 0xaa40be845105b6 0x10ec23584cb098e 0x64c39b81cf086e) (w 0x1cc42e285350852 0x87c2b385e30ad6 0x18fa2b3c16903e6 0x2e41c8456b892a)))))))) (q (q (q (q (q (q (q (w 0x1cde28f85c28b07 0x18b2490c51f0d85 0x2496082892381f6 0x21fa493c5ff0edd) (w 0x22142aa492982d2 0x24ae28c8514910b 0x88a496c06f05fd 0x137c384492f819a)) (q (w 0x1bc33c49318ed2 0x211e03788469267 0x48408e805d0815 0x24de033852a926b) (w 0x19c2441c3491105 0x5a434b49398d56 0x24ee0e986d70c9a 0x7a249ec18103d1))) (q (q (w 0x7a604480850306 0xf7a11ec15d0479 0x18c09a45718ae2 0xebc3c2493f820a) (w 0x250608580088f0b 0x94a4a1c0570239 0xfac39b49458216 0x119e3988466928f)) (q (w 0x15524a4c4711256 0xc94212486190c2 0x141423183de9297 0x253e0b081d6929b) (w 0x16aa4a8c0c90a45 0xfac43445ab8636 0x25561ae84da92a7 0x255e40183c90841)))) (q (q (q (w 0x18ea1b8c371024d 0x256621084230796 0x11724adc1f30491 0x1b3435b445d8a3a) (w 0x257e064813692bb 0x10dc21d82a908a1 0x2546062895092c3 0x17ea4b1c3af082d)) (q (w 0x64c39c496587d2 0x1e463c885548e73 0x100c18f874d0849 0x100c3a6496787fe) (w 0x132a201c423084a 0x24da4aac4c712aa 0x20cc263493780d6 0x153e2a781389067))) (q (q (w 0xed62a985a70769 0x91a2a9c32d11a1 0x16c04442478326 0x234621489488b4f) (w 0x252610b82130a19 0x1b024b4c4290995 0x25742aa496b87c6 0x17662ec847e92bb)) (q (w 0x1b224b6c2c30605 0x173c235496f888a 0x25ce21489718f12 0x1b524bac5cd12c1) (w 0x53c201497780de 0xb1c39a4979864a 0x25ee3a684208e6b 0x25624bec4050a21))))) (q (q (q (q (w 0xfa4354495982a2 0x26061f4841892ff 0x1ffa4c1c3490991 0x4343df47ff8346) (w 0x261613f83028f7f 0x261e31f889f0e29 0x4da1bec37d05f9 0x260a4c4c0c100de)) (q (w 0x21524c5c7890bc6 0xdec1ee498d8b3e 0x18c30b437b8b62 0x263e11a86428c2f) (w 0x23ba37ac1690de9 0xd341ac82d700d6 0x1b341ee83df10f2 0x155436085ff0556))) (q (q (w 0x3ec1f587890b86 0x1e0e1d0878291df 0x1b04368837b0f85 0x168c1ea838086f7) (w 0xf5636886c10f86 0x8024c8c30d0d85 0x12c087499382ba 0x265e29185d4932b)) (q (w 0xfd61fc83f50b0d 0xfe612a8877021d 0x1e321bdc10506f5 0x9c440949998326) (w 0x21860c988609027 0x169a4cdc0ff0af9 0xb5c1ef45a783ca 0xf9c3c485c30bfe)))) (q (q (q (w 0x25060868940933b 0x23fa4cfc05b0245 0x240c48848ff8006 0x25ac09149a182be) (w 0x169e19385a692d7 0x267a4d1c05d023d 0x27446b499f84e2 0x2cc08f409d85de)) (q (w 0x26961f4837a91af 0x25122afc55f03a9 0x15c042494583fe 0x27604e8122934f) (w 0x1f1e1ef87c707b9 0x19fa4b1c30b12c5 0x132a4d4c67d08e2 0x161a4d5c1f30692))) (q (q (w 0x26be1f389ad87ca 0x18ba4d8c3e90d45 0x133c41146d98db2 0x26d626688229367) (w 0x18fa4dbc169125d 0x50431749b9913e 0x1e960c987a49377 0x23ba4dec3eb0c5d)) (q (w 0x26fe31788ef8282 0xf8241ec3491079 0x14fa4e0c103059a 0x20c434b49c382d2) (w 0x10a447d49c58cfa 0x272607c8134938f 0x1ebe16380fb0f5d 0x1eba4e5c06f0cad)))))) (q (q (q (q (q (w 0x51430f47af827e 0xe8c06083d4939b 0x273e1d9866287ab 0x18a631483b30d51) (w 0x4da30ec9cf0c39 0x26a434149cf80c6 0x1a0c4d4850493a3 0x4d415a88ce8a0b)) (q (w 0xf560a283d49353 0x1832332c1050cc9 0x4dc0998063020a 0x2756249874293a7) (w 0x22024ebc7710d4d 0x276635d8203004e 0x1c7214dc29b0725 0x4144e5471d8a76))) (q (q (w 0x12324e5c1370266 0x111438e486790ce 0x1cb447e84e293b7 0x15ce222857291fb) (w 0x7422dec1dd0b79 0x1b1c2b944d989b2 0x1d2e172874a8d8f 0x12c249cc1c71271)) (q (w 0x147c4b144b18a3a 0x15ce28e857292c7 0x23d2270c15d09c1 0x147c3c2436586ca) (w 0x1e2e28c878a8f0b 0xb463a9849905a1 0x23ce38e877111e5 0xdc61ff83710841)))) (q (q (q (w 0x200a1ffc3e312b1 0x18fa1e5c4210796 0x7fc0044803893e 0x23ce47989d691eb) (w 0x196632c83a10cb5 0x1a2a2b1c0010ac5 0xd4a345c6950742 0x774309436586ca)) (q (w 0x3ec09846138d32 0x1a5613f87d08263 0x21223e8c49b0c7d 0x1c824ebc4450bde) (w 0xcae195863b076e 0x1a02390c3970fb9 0x7ac3d247dd8926 0x1a241d0869093bb))) (q (q (w 0x196433146898d4a 0x9fc0b0870c8cb3 0x132c3a7843a8cc7 0xe441c9833f04fe) (w 0x277e250867a8e9f 0x1e7a0a3c1470ed5 0x10a43a749e184fe 0x2126222884893c7)) (q (w 0x1ad431489d70c4d 0x223a313c8f30a76 0xc144c24629861a 0x189e20686268d6b) (w 0x26160ff80db02fd 0x209a4ebc8550cd1 0x209e068817782ee 0x3641c8880f02fd))))) (q (q (q (q (w 0xe5c33a8669099e 0x1e242f1880f8742 0x19d24f2c8f30c4e 0x278a424c66d1092) (w 0x17bc42449e381b2 0xcfc41248498a76 0x126c06c83910d3e 0x212434c89070d12)) (q (w 0x1034479839713ca 0x2a410146278c4e 0x9ac4d046898456 0x2444452482584aa) (w 0x2514004484984b2 0x19b23ffc26d0ffe 0x187c1d988a593b6 0x241e08689be91e7))) (q (q (w 0x9b40a5805712d5 0x183c00488ef0c5e 0x16f633684450b7a 0x7fc129826d137d) (w 0x26fa2dec63f0b7a 0x16f448380090216 0x1b1c30745bd8c7e 0x52c4a146c78c7e)) (q (w 0x23bc1b5862f04da 0x2682477c90706a6 0x1b1a412c825033e 0x3641c8800911de) (w 0xe5c1d08669104e 0x16f6336863f0b7a 0x24400819f10a5 0x95412981ff03f6)))) (q (q (q (w 0x1b1e0a0862f04da 0x209e0a089410c5d 0x189c47985bd0d8e 0x1b1e47a82528b7b) (w 0x19522dec5bd0ce1 0x214e2de80b912ba 0x14b4477c3151359 0xecc05d841d0832)) (q (w 0x23d6003888091e7 0xbc483c7e9133d 0x23d2488c08503d2 0x275a429c5bd10a6) (w 0x9f247ac0b901b2 0xc8418e87e911ae 0x235e02b80751222 0xe4a488c3e508f9))) (q (q (w 0xb1c48880b90f32 0x226413f88a90506 0x199c09c830d05fa 0x41431788d7113e) (w 0x15cc30789cd0282 0x16ec2ee85370b2e 0x19b432a853b0da2 0x214c09d863f09f2)) (q (w 0x10722b9c5bd0c4e 0x33c1d0837b11de 0x23cc29680010a86 0x14dc36a806b00ce) (w 0x14ec368899d0b76 0x86c1bdc10512ba 0x2404786550c7e 0x267c3fc81208a87))))))) (q (q (q (q (q (q (w 0x1e66016802f0fd2 0x57c02d82710239 0x18bc056822d0462 0x4ec4e688950282) (w 0x189c20680090a86 0x19ba2a1c5730b7a 0x199c24c8303107e 0x11144908991060a)) (q (w 0x11f22b9c6030be2 0xf7420784af08c2 0xebc1d5844507c2 0x187c06c888088c3) (w 0x15cc1d083b30cd2 0x14c02580070cda 0xdee047837a8ff3 0xe5c1d083910cd1))) (q (q (w 0x1fe41bd8008907f 0xdee32a863f0436 0x1b442d188f51101 0x19a418b83dc8ff3) (w 0x1fe41cb83a10822 0x1c4e686d10b62 0x1c7218bc37b01e6 0x2404f80a7107e)) (q (w 0x150c3368445062e 0x251a18bc6710b7a 0x18bc2508667061a 0x18cc1f588c086f7) (w 0x9b41bd45438cee 0x1bea0d1c1a304aa 0x1c418a83e50a7a 0x264449086c10ed6)))) (q (q (q (w 0x2782038c53b0b76 0xdee19f839308c2 0xe5c1d0883f0cd2 0x2e4006899d00e2) (w 0x19544ae86d5020a 0x16c429b853b0bba 0x1c630185f10da2 0x11861c986630405)) (q (w 0xdc27c80710cd9 0x36435b861c80e3 0x71c038453d8172 0x1c618b86270346) (w 0xe420d1c4a10a85 0xe843e781a306f6 0x16c42f889db072e 0x1b4430185bb0bba))) (q (q (w 0xc344ef41a38a76 0x68c31b83eb0e6e 0x68e07984f9021a 0xe5c1d084610cd1) (w 0x1f0c2f880b90ae6 0x12c003866d0c06 0x189c0d180f300a6 0x19a2038c071062e)) (q (w 0x1baa0d1c3a11052 0x21240b781a31322 0x68e0e3800903fe 0x20fc1c986630d11) (w 0xe84334800901b6 0x180c2f889db072e 0x189c0d1837b8cda 0x1b020d1c071062e))))) (q (q (q (q (w 0x15040674461937a 0x21e43e186fb001a 0x1b4429b8633133a 0xeac1d78391019f) (w 0x276c1cb83a10766 0x15a434245418436 0x150c40b83908a87 0x42c2a0863707d6)) (q (w 0x29c04f808f01e6 0xdec0d180710012 0x1ffc4dd407180e2 0x19a41d089da8347) (w 0x10e43fd89da86f7 0x17c4222820302c2 0x241c0af42038c06 0x9fc1c98541878a))) (q (q (w 0x4ec0b0816f0872 0x3644dd840d112a 0x3641014543939a 0x19b44e681a306f6) (w 0x80e13686c68347 0x276c2a18689107d 0x180c2f8837b045a 0x19b44e680d1088a)) (q (w 0x68c00389bb0406 0x34603883170c4e 0x68e33788f90ccd 0x9fc0ec894f0871) (w 0xe5c20a8393096a 0x17c41bd80d913b6 0x111429d86030bba 0x12c028866d139a)))) (q (q (q (w 0x29c41f88a480a3 0x3440288009013e 0x212028c071062e 0x1443384071805e) (w 0x34604a83e080a3 0x16c4360872107b9 0xc5e3e180b90da2 0x18ba028c0510ce5)) (q (w 0x26ba1bdc6690f06 0x215c20c852d050a 0xe8442a80cb018e 0x1b842d1866d0cd2) (w 0x31c142857c8873 0xa1642a88570196 0x56c451818910f5 0x56e412826d04aa))) (q (q (w 0x10e601b84390da1 0x186c31b89e30c71 0xc5c1cb83b301f6 0x17c42f289bd0d82) (w 0x10e4028848f0c06 0x19d4214815a862f 0x16140adc66d0cde 0x203a21cc7890b9e)) (q (w 0xecc0ad861f09f2 0x1e242f285cf0872 0x1420adc3170c06 0x56e0ad8317892a) (w 0x10e61d9880f0c3d 0x56e028848f02b5 0x161225ac9850011 0x180c2f286750872)))))) (q (q (q (q (q (w 0x150e1a489688873 0x12d41bd82030871 0x1b14337415b82b6 0x12540ad42038cda) (w 0x272c31f415b80a2 0x2e424986d10a6e 0xdee02880071102 0x22bc3a1443982b6)) (q (w 0xc5e18b8438896b 0x132c41182a503f1 0x1b442d1834910ae 0x27520fcc6030bca) (w 0x19a421cc0db0d76 0x10741f283e703f2 0x14ec2dd821b0832 0x197432f8429011e))) (q (q (w 0x14f43a741f980a2 0x10340fc83970cb2 0x17942f886d10a6e 0x197c21480090c06) (w 0x270414241f98cba 0x16c42498349138a 0x16ec20c83e707ca 0x1b442d186690a76)) (q (w 0xb2c1f0456980a2 0x15fc29182910212 0x215c00a82a50df6 0xd2434b808f10aa) (w 0x168c33485690012 0xc5c0fc86d10b62 0x10641f383e5083a 0x4260ad853b0b76)))) (q (q (q (w 0xc5c08484390011 0x276441f410980a2 0xe84334853d0726 0x1b4429b8109072e) (w 0x1254028848f02b6 0x22a4333410980a2 0x116401882c082b7 0x7e61d086688063)) (q (w 0xfac31982850c6d 0xb7436885a307ca 0x12d2142c6c10d86 0xa14148c7cf0926) (w 0x240798037021a 0x1182142c10900a2 0xa1608482850216 0x1f0c2d8809507b9))) (q (q (w 0x18cc36880cf07d6 0x240868291019f 0x14408480f30436 0xebc1d583b30742) (w 0xe440674291850a 0xa4404f80a70216 0xe5c08480f30436 0xebc1d583b30742)) (q (w 0x12541bd40cf850a 0x33c084811500a2 0xa1624a817e819f 0xa4633686070ccd) (w 0x33c052809f0509 0x2202067c0510212 0xa443344109892a 0x7e60fc80510926))))) (q (q (q (q (w 0xa161d084930521 0x214016822d02bd 0x15c19380750b4e 0x225409d8009096a) (w 0x273406c89bb081a 0x96c4b286748523 0x103444a813b126a 0x8c42a042cb9376)) (q (w 0x3643cc80f1045a 0x2b438982cb015a 0x22544dd81f90522 0x4ec028840d139a) (w 0x2940bf41f9819e 0xa1614286688523 0x273406c88270211 0x273414280d90522))) (q (q (w 0x33e067805103f2 0x19bc084c9c70ccd 0x14424a80ce83f3 0xa1639f888c819f) (w 0xe32148c0050ec5 0xa5437442cb86d2 0xdce1b9875a862f 0x109210fc1ed043d)) (q (w 0xa641c7437b8276 0x107613f87ee8767 0xe4a21cc2af0719 0x2102011c023003e) (w 0x187a15ac6b7056a 0x1d0209ec62f027a 0x17dc23488cf0486 0x1b4429d87310b62)))) (q (q (q (w 0x90e23885191256 0x90a22cc1690abd 0x14643384243858e 0x14f6163877c88c3) (w 0x150619881510849 0x19aa2afc7010ce1 0x34c07845699376 0x14843384573815a)) (q (w 0x16f60c985d08b4f 0x18322e8c6fd0ce9 0x195c32f862d10be 0x15c02d81aa8c1b) (w 0xe4c19f85ae8c3b 0xf0421245af8722 0x118623086748c4f 0x195e1b3836d0f25))) (q (q (w 0x196634c81690c9d 0x198e317878f0cdd 0x195e3c9865711a5 0xbfa35dc73f0d01) (w 0x183a2dfc2870b7e 0x3f42b846c78286 0x1bf614383848ae3 0x1a1634286f30c95)) (q (w 0x1a12379c8630b49 0x1a16325865d03e6 0x248a15ac0c10569 0x232a35bc1330d6e) (w 0x1ea432b87970f46 0x1b72380c4910926 0x19409b471d850e 0xa4600f82908e7f))))))))) (q (q (q (q (q (q (q (q (w 0x47a34ac69505f9 0xec42c3474180ae 0x37414e43ad875a 0xec603782fc853b) (w 0x1d3e18383e70835 0x15f23b1c0bb0a59 0x1c204cc35b0132 0x1c620387e90aa6)) (q (w 0x1dae07886ad0119 0x1d4a03fc07f024d 0x1d44d3478385d2 0x47c076808c8f1f) (w 0x774358479980ba 0x1ac6484875283bb 0x962010c02102fd 0xf823d1c1ff013e))) (q (q (w 0x19ca3d4c4cb0fc6 0x1bdc41847cf819e 0x12643a546f7911e 0x7e4336474b8606) (w 0x41407d86d88ff3 0x1ffe3de862e8db3 0x187a3e2c3110f89 0x203e06080cd131e)) (q (w 0x11fa40bc4290d41 0x18c3754827932e 0x4ec30786f10e7e 0x1ef431784030f76) (w 0x30442a85a50d9a 0x187c1df8669072e 0x17443a6832907a2 0x183a194c76908c2)))) (q (q (q (w 0x124c23046f18f76 0x21260e9863e9053 0xc141a485931169 0x206427b841f099a) (w 0x20a433382870652 0x124433684290cd2 0x1744230848f0cde 0xf8c2e345938ed2)) (q (w 0x164c22184bb083e 0x123c336866f0852 0x19a441486670922 0x12ee194876908c2) (w 0x164e03287050e7d 0x1c022e3c23502a5 0x174419484bb1036 0x19aa194c76908c2))) (q (q (w 0xc5c3f744618b4e 0x124c230831f083e 0x127442144bb8652 0x190a2e8c55f0652) (w 0x159e336866f0ace 0x12ee25d84930ba1 0xefc380c49308c1 0x9ac0af44bb8976)) (q (w 0x1c1619488c90a1a 0x12ec3b4c4930abd 0x1bbe37784608977 0x57a22bc4570e09) (w 0x15c4317481b8426 0x20a649884f68ae3 0x107c20285c70849 0x1da4194849308c2))))) (q (q (q (q (w 0x17fc45383dc8b8f 0x1eb407d88538a8e 0x19a431785c70c86 0x107c20283e30976) (w 0x1184212813b0652 0x9ac12a45c78926 0x171c2e886ee8f5b 0x11822e3c49305e2)) (q (w 0x124c1e6c55f079a 0x225409a45d18b8e 0x151c2e787e68ddf 0x217e117815e8fcf) (w 0xe022b3c82d0acd 0x190c0b480c30de6 0x157c109815f0466 0x1004287850b0916))) (q (q (w 0xd24336832908c2 0x179c2d1890a8187 0x10a406184cd098a 0x19b4375866f0692) (w 0x9f41cb82f10932 0x12ec33485d10792 0x171c23083d10c3e 0x30e24e84930abe)) (q (w 0x15242cf88a70701 0x19a407d80c10c7a 0x1da41df862f0c3e 0xe5c09d814f02a2) (w 0x1c04061841f0846 0xc9c19284608917 0x214c31e45c78186 0x174630f83e30cd2)))) (q (q (q (w 0x150409d80fb0976 0x9f431783cd0aca 0x100420284930abe 0xca4245870107fa) (w 0x233a061c5c70186 0x7e407e85d30b62 0x834204862f0cce 0xf8c38480c30652)) (q (w 0x199a0fcc66f0326 0x7dc3d4448b8186 0x63c41344bb869a 0x41c25d418f832e) (w 0x122c1cb87d6820f 0x121c10684bb8cd2 0x1c2427385668b8f 0x18fc2478491094a))) (q (q (w 0x159e32a8461092a 0x174e38481810e09 0x20522b3c1bf0acd 0xca425d820d03f2) (w 0x19bc248866d0e12 0x118424a863f091e 0x7e638484f50caa 0x174a25dc4f50e11)) (q (w 0x130225cc4610972 0x115e230870908ae 0x7e425d84b90b8e 0x124433687090652) (w 0x7e6230848f0cde 0x19540c982c70ae1 0x9f412d83e30812 0xaf4286850b08ae)))))) (q (q (q (q (q (w 0x122c38484c109e2 0x125431f848f0cde 0x7e4237836f08c2 0x159c28642bd8652) (w 0x184222bc3290972 0x13d422b44b98186 0x1c240fc846f057a 0xaf60f2815e83f3)) (q (w 0x118424886f70cd9 0xee433483050916 0x11841cb87090aa6 0x217423543b983f2) (w 0x10a4163819305f6 0x118432a848f0cde 0x3cc37744578916 0x131c0c481eb04b2))) (q (q (w 0x1b342e785e308d6 0xb1c17d85990b22 0x1334247866f0852 0x124433684570a16) (w 0xca41dc833905d2 0xc1424584610186 0xade0fc82b70d5a 0xdbc23084b703f1)) (q (w 0x118419481f90aa6 0x11842b582b70972 0x1fac1f183da83f3 0xd242ce846f0bfe) (w 0x19a416388310fae 0xe5c19483b70cda 0x19bc061866703f2 0xce62008810856f)))) (q (q (q (w 0xce42478491056d 0x1d3415bc1f90652 0x13d440a433983f2 0xadc19483390802) (w 0x56c46242b783f2 0xefc33483970186 0xb1c15b81f90abe 0x3c04b88a08673)) (q (w 0x214423582450366 0xa1c3eb843b0072 0x165434c889b0852 0x178c2d087310b8a) (w 0xe042ce85ff07c2 0x19b2007c2c70692 0xce400784ab0fae 0x71c1cb80c3093e))) (q (q (w 0x157c1df86690692 0x19a406082b703f2 0x157c1e8861f077e 0x187a007c2b703f2) (w 0xefc33483d10182 0x91615b81f90abe 0x64c32a86d904a9 0x18fc19484f90312)) (q (w 0x17fc1f080f3001e 0xe5c12283810b3a 0x157c1df86690692 0xce616382b703f2) (w 0x30c255889f05f5 0x1cc419c84690ce2 0x9141c085a10b2a 0xefc33483970692))))) (q (q (q (q (w 0xb1c0fc82b70abe 0x18ba007c00f0c7e 0x1b343de87d90de2 0x30436c88550b4a) (w 0x3c33784830a22 0x187c13e84010916 0xefc1e883c90cd2 0x7e415b855f079a)) (q (w 0x3e19484f9072e 0x7e6202814f0841 0x1ef430f83ff07b9 0x16942ce86cd0bfe) (w 0x18bc07d834910aa 0x1184007832903f2 0xe0445e82fa848b 0xa24140859f0b2a))) (q (q (w 0x4dc2c985490a96 0x101431742b780ca 0xadc09d813f0842 0xca4122860f0622) (w 0x9163388461001e 0x91215bc2350c3d 0x1742122c55f101e 0xddc3748541027a)) (q (w 0x11840fc862f01f6 0x19b219cc329001e 0x4c4447866f092e 0x107c210813b060a) (w 0x1ef42a585950182 0x18bc19c89590c3e 0xca4007846103f2 0x127c0ad86dc8263)))) (q (q (q (w 0x167c098806f0c7e 0x187c06087bd0a92 0x7e4317833912b2 0x118400780c30652) (w 0x125c0ad413186ee 0x3ec3d787c50cde 0x183c1bb86710186 0xfec1ee41f98262)) (q (w 0x1ddc2c080ff0b6a 0x17fc2ca82fb058a 0x151c2a583790512 0xe9c1ce81370b26) (w 0x18bc0a6861f0182 0x13e4210813b03f2 0x11842d3800f0652 0x1943388311048a))) (q (q (w 0x1f220fcc1310c1e 0x3ec3e2887906f2 0xf8c202862f027e 0x4c4307806503f2) (w 0x19c42308329048a 0x18fc24d866e8263 0x4d4262806f0852 0x16cc2d686cd0bca)) (q (w 0x18fa0fcc0fb07ba 0x62424d84ad09b2 0xb0c036846d05fa 0x233c1ef87c70cde) (w 0x151c2a585ff0b2a 0xcfc1c880b90266 0x13dc266850703f2 0x9fc15980fb0276))))))) (q (q (q (q (q (q (w 0x18bc21685650cda 0xa8c404880b0fde 0xf8c37483fd080a 0x19c4230800f0652) (w 0x7e62af81310cd2 0x165445a84970cdd 0xabc15081330a96 0xe342bd80b904fe)) (q (w 0x4c433480c30722 0x108409d841f060a 0x3ec230800f03f2 0x183c20e87c4848b) (w 0x4c433486710c76 0x118400781f9083e 0x125c0d142b381f6 0x10fc1c942c58186))) (q (q (w 0x16cc36681330172 0x137442184f7058a 0x3ec122833f0566 0x157c09886690652) (w 0x3c0fc84210276 0x10743d5424588c2 0x107c18281310cd2 0x183c061877b0276)) (q (w 0x1084122862f029e 0xace230800f03f2 0x2024288879d04f9 0x18bc3bd82b30db2) (w 0x19a40fc841f048a 0x30c19484f90262 0x220a098c461001e 0x13da0fcc8d90fc6)))) (q (q (q (w 0x1b9448f424591c2 0xb1646983508567 0x1f8c1ee433989ba 0xd460f580f30992) (w 0xf8c1b7c48f0cc5 0x4c438482b30276 0x1caa1cec329001e 0xb1c165c66f0596)) (q (w 0x152c13f859505f6 0x4ec07d88790f56 0x232c03283290566 0x4c4007841f060a) (w 0x18bc032839d0e12 0xacc0a8814d0c1e 0x1c24194800f0262 0x18fc037839c874f))) (q (q (w 0x4c43848405092a 0x12dc288439d8652 0x9fc16543b984da 0x165417d82fd058e) (w 0x232c09d86d50a96 0x54c1dc8655060a 0x3c20f82b3066a 0x4c438483a7073a)) (q (w 0xcd430780650652 0x4c4384839d083e 0x53431742cb801e 0x4dc43c80c10c3e) (w 0x19b21cec13b0e12 0x152c2ca888f0922 0x1c241598305073a 0x19a4194800f0262))))) (q (q (q (q (w 0x123c09842cb8596 0xf8c2028663073b 0xacc09d82cb083e 0xca400781310e12) (w 0xb2c037856a8597 0x125409842cb8262 0x13021d3c06f0c7e 0x273433543b990b6)) (q (w 0xe9c42686428793 0x19ba1e6c2cb0466 0xbfc1ffc48f058e 0xa1c1e6854b0b2a) (w 0x19a43368131074e 0xbfa1e6c1310922 0x2fc16381370e06 0x187c13f86430cde))) (q (q (w 0x1db426e82390fde 0x8cc1d383cd091e 0xca4165800f0262 0xb2c11c83c8879b) (w 0xf3409d82b3079a 0xf36098800f0652 0x4c400782b30651 0xaf41dc441d8276)) (q (w 0x1fa422a8333046e 0xb2c098800f0652 0xf242b48895079a 0x204c0af42bd883a) (w 0x4c41948237085b 0xf242b483cd0596 0x1f9a15ec2bd083a 0x144c16386d508de)))) (q (q (q (w 0x207c137866f0caa 0x19b40af89310432 0x4c419484531026 0xaf41e683a70596) (w 0x10b40078828883b 0xb2c0988329083a 0x1ff40c7441d879a 0xa2c083846508d6)) (q (w 0x26a43d884290b9e 0xb1c36a81050a8e 0x86440f866f0caa 0xe9c252832909f2) (w 0x4c4229866d057a 0xce428541078596 0x10a42df86690f26 0x1224247866f058e))) (q (q (w 0x114c336810702be 0x30c194844308aa 0xe9c1658131001e 0x3ec3174107879a) (w 0xd243f786688433 0x3c3d8827f07c2 0x86409a85470bfe 0xffc15e83a7083a)) (q (w 0x3c19484f709ba 0x41e08382cb0262 0x866165800f09ed 0x115419cc7e906dd) (w 0xb2c09883290432 0x41c1f182bd074e 0xe9c19c81308433 0xca408383e3057a)))))) (q (q (q (q (q (w 0x202445d83b88673 0x10a43c083490cd2 0x133400784910cda 0xf3426f815f0a12) (w 0x864098833908aa 0x3cc16382cb0652 0x19bc4d481050caa 0x41c1f182bd073a)) (q (w 0xd242de4107874e 0x1a14334860d0852 0x3a411a85af1156 0x6dc0f081530c7e) (w 0x12441f1840503ca 0xcbc37288cb0772 0x3c061827908aa 0xb2c08382bd074e))) (q (q (w 0x117c098832902ba 0x41430641e1858e 0x204c19a826b1352 0x30c374841f0a22) (w 0x41c15e83a7001e 0x117c09883290912 0x233428540c383c2 0x3c06183e303c3)) (q (w 0xca424482cb020e 0x24ec32f40c38262 0x54c11a85351156 0x7940db863f0a96) (w 0xee424a887903b2 0x123c22a84910c72 0xff420286e90ebe 0x57416582bd074e)))) (q (q (q (w 0x4c408380c30566 0x12240f08329001e 0xb2c083800f0652 0x206c28940c38262) (w 0x13da0a9c8cb09ba 0x54c25e815f09be 0x25240af4153883e 0x141c36d827c83c3)) (q (w 0x54c1fe840103c2 0xb2c08383cd0186 0x122c194800f0262 0x30e1d186c2801f) (w 0x24ba083c4930ccd 0xea43e941319236 0x78628c868282a7 0x222a10cc5a30709))) (q (q (w 0x3c36842b384d6 0xb2e2988788857b 0xfb41f089c11335 0xa2414085ff07de) (w 0xb1c2f687890eea 0x1bc09c42818692 0xe12194c63f0513 0xcbe1f0813905ee)) (q (w 0xce6473886f0795 0xdbe09985370579 0xcb4046439d8172 0x125403d432d80ba) (w 0x9601282c08747 0x17e205bc375016d 0x802160c4710a32 0xf3c2a042018152))))) (q (q (q (q (w 0xc7a1bac9590dd2 0xe9e20f850f09ba 0xee60ae84df0919 0x145439882c708d1) (w 0xce60a683388797 0x4d409b80c901e9 0x94c357825081eb 0xfb61a481a2879b)) (q (w 0x1914326834911f1 0xd6401e857c87ff 0x267443487a7012a 0x14dc09a800d0b62) (w 0xaac07c87c30da2 0x19b21acc5c30d82 0xe7c2c3441d8f3e 0x1b8c2f9442d8732))) (q (q (w 0x10fe14387868877 0x1e22229c23102bd 0x1dc43394457801e 0xf441cb86e70cea) (w 0x7cc3c644619296 0x27e04f884488d3 0x230a235c0bf12b9 0x1dec19b44718296)) (q (w 0x10140a684228917 0x12b605289948957 0x1fa25bc10b0239 0x10a4419407f8102) (w 0x19ec2a186768103 0x51431244b98cfa 0x1c3c34641458d1a 0x1eec0a7897a8977)))) (q (q (q (w 0x219442144bd90de 0x100415944d9863e 0xb8e17187828567 0x7120d4c1a90d61) (w 0xb3c3a941c5833e 0x22540868740859f 0x225226ec13b0ad2 0x20aa041c13b0106)) (q (w 0xc4417e41fb83f6 0x7860f0867e89bf 0x27e3d181b9013d 0xc7a070c0e102fd) (w 0x4f4041840306e2 0x7c3e183718276 0x3cc00780b90032 0x187c3e086688033))) (q (q (w 0x6c079800f06e2 0x38400c822b0042 0x6ec333849d046a 0x661298251036e) (w 0x19bc33685430cd1 0x19bc040866c8037 0x5744554021801e 0x3864c981aa8103)) (q (w 0x4fe317813f0c1d 0x26120d5c0e50791 0x148407b41bb800a 0xdc628d898081ef) (w 0x5da067c51f019d 0x5442304177800a 0x13c600787ce88c3 0x1412283c0a90721)))))))) (q (q (q (q (q (q (q (w 0x14643e541e183c2 0x142628e896e8a0b 0x1e62018c2790061 0x9e4245450f8296) (w 0x1c60a580708917 0x33a0d4c8010351 0x14744ed40cf89ce 0x80e00782028a33)) (q (w 0x1fb2050c0a10a0d 0x14844c845078a2e 0xc619980308a2f 0x261a245c27b0915) (w 0x33437e451b801e 0x147e12f887c8a3b 0xd241f185ff10d1 0x5bc31f45218f12))) (q (q (w 0x14c60eb84a282df 0x4540888045024d 0x142e41b850a8223 0x1924311846b0cb5) (w 0x456025811488d7 0x141216ac04f05a9 0x48c2b4450587d2 0x1acc27545418276)) (q (w 0x151e38386910d26 0x15ca1acc3eb06b1 0x245c32a45498d72 0x152e00786670c1e) (w 0x4822afc3e90d05 0x12b43a541118222 0xc5e18b838c895b 0x19c22b3c0cd0c95)))) (q (q (q (w 0x1f342b34571913a 0xdfe1c0837f1126 0xb022b3c26d0279 0xcc425e42c1899e) (w 0x2b425b44038806 0x18ec19a848a896f 0x1eec47583b7064a 0x10141ba813c866b)) (q (w 0x216433944bd827e 0x164600786710cda 0x164e0df81c10a21 0x13ce0df81c109e5) (w 0x13dc26681f90c85 0xb2a0fcc59309e6 0x7e4315834903e6 0x13dc2668593080a))) (q (q (w 0xad20fcc00f09e6 0xf8c1a4861b027a 0x7e411a8593080a 0x7e62c9800f0a42) (w 0x17944c187190ca9 0xd2407d83dd0b5a 0x13dc26683e3036e 0xad627981bf0b26)) (q (w 0x954128834906a1 0xf8c0db82b50c5a 0x13cc27b84cd080a 0x19a40fc81bf0b26) (w 0x18bc493866683f3 0x146a15ac00f0f12 0x126c00384b50172 0x19ba1a8c40105a2))))) (q (q (q (q (w 0x10141f18351056a 0xa5414c84250276 0x1fbc37482af052e 0xff40db81c103f2) (w 0x1edc46741b78b26 0xa56143890c83f3 0x186a10ac21501e1 0x1bc43c86331312)) (q (w 0x3c3db83ec852f 0x1a40368340856b 0x61e0c388ac86a3 0x2321aac0a306a9) (w 0x1a1a1f6c02d0302 0x19da1e5c3cb1316 0x1cc423244019316 0x3c33782c70a2a))) (q (q (w 0x110402f853089e7 0xabc15c8135044e 0x1d343b3841f0276 0x1b4429b842f0fb6) (w 0xe9a113c2f1001e 0x3c11384010e9a 0xacc471877903d6 0x70440e850b099a)) (q (w 0x95407988770912 0x14440de82510452 0x122c47f422784d6 0xa5a15cc021093a) (w 0x127446d840106ea 0x1b4429b863f0042 0x22841e54297801e 0x4d403682cb069a)))) (q (q (q (w 0xa5c0e384a10802 0xdc3df86d10a6e 0x6b40ac82b90012 0x11bc266823f001e) (w 0x3cc12881eb10ee 0x122440e81bd04aa 0x107c271826b0a22 0x89c39684210276)) (q (w 0x23f201bc15d0a16 0x108409d8037073a 0x142c0ae82270e5a 0x14440de825501e6) (w 0x140c334403784d6 0x95407983e3001e 0x89e01b81bd04d6 0xac418b83890959))) (q (q (w 0xff41a982b3044e 0x9ac43b825504a2 0xc7c01b8405037a 0x82113c03707fa) (w 0xc5c00c829783d6 0x1334178817711c6 0x1434250874d006e 0x9ac0ae82271146)) (q (w 0x6215cc2b3093a 0x27c11488e3062e 0x1434250874d0572 0xacc0ae82271146) (w 0x1264178803704d6 0x6840d482d08033 0x27e13582b3090a 0x1143a681b70389)))))) (q (q (q (q (q (w 0x954087826b0566 0x228c2518919033a 0xdc202826b02ba 0x128a022c019013e) (w 0xfe412a804b1076 0x6402281c1037a 0x9ac01b8405013e 0x12e1db880a808b)) (q (w 0x1b4c0f584cd0801 0x140c079825504a6 0xacc374804b0cee 0xb2a087c3e304d6) (w 0x9ac1a485030fc2 0xdc266800f07c6 0x7e434341a18cd2 0x9540798503001e))) (q (q (w 0xf8c13581a10da6 0x6404f8045021e 0x1ba200cc037001e 0xacc02280190096) (w 0x1d7c4634019806e 0x1d340db83fd0dd2 0xdc00c84e10912 0x10d200cc26b0566)) (q (w 0x24e43a44037815e 0x1192022c6710c1e 0x1932025c2d705be 0xe84361409f9172) (w 0x43e0c986ce815f 0x11420d0c00f0aa9 0x156c0cd41a98b9a 0x6de22289c28337)))) (q (q (q (w 0x30e00781ab0185 0x6ae11581eb0035 0xc1425387290605 0x103406182b6837b) (w 0x65423983408187 0x3044b984650702 0x8d4181861f0586 0x2c061866b064a)) (q (w 0xaa436885a30cd2 0x6f422286730d8a 0x9c2e281610a7e 0x10a400785150e62) (w 0x9e03b866f0ce2 0xe5c1bc89b509ed 0x110c2228673004e 0x19a40b0853f0d8a))) (q (q (w 0x171433784290ce2 0x2402013c00f0a2a 0x19bc21484f7099a 0x136a060c3970cda) (w 0xb0c297877d0bd6 0xc840af8303035a 0x8241b0875b08b6 0xde441184cb099a)) (q (w 0x14fc21a816504fe 0x139c11780c10886 0x124c33886eb00ee 0x1274336866f0852) (w 0x178c28a87310b8a 0x3c17884990f12 0x5444a540c1872e 0xea4335861f0187))))) (q (q (q (q (w 0xe5c06086730742 0x59605c89d68183 0x59424e84990355 0x168c2f180270182) (w 0x1bac33686d10f12 0xbc424c849d0926 0x9e3348009001e 0x183c24981dd0ce1)) (q (w 0x3c28a85350326 0xbc4375866f0caa 0x31c09c40c18932 0x18c4e08563012e) (w 0x6c1a488230412 0x178c24e866d0852 0xaf43c485370b62 0x2c007821b0c7e))) (q (q (w 0x30411f860f0012 0x12643378669004e 0x9e00180050942 0x22c204bc3e90a0d) (w 0x1d841de40c1800a 0x14013829d01ba 0x3c41b6807e804f 0x6fc04286cb0166)) (q (w 0x8b4229883900b6 0x225403b80290ad2 0x1de1e480d50276 0x4fc09d832b0849) (w 0x1fe2b4813d0782 0x4fc09e84610ad1 0x108c2d5842081ab 0x6ae1df842482cb)))) (q (q (q (w 0xcd20dec4390f25 0xc2c2c341c1829e 0xeb436086c307ca 0x71636886e10e9e) (w 0x16c407f80d10f85 0x6404040d18da2 0x31c19741dd833a 0xc341be41f98696)) (q (w 0x6240eb42098a2e 0x94e3b183ac844f 0x16040f883470995 0x17642ea85d70a46) (w 0x6d40be84a908fe 0x2214154803d0022 0x15542b0853f03aa 0x1e242f185150b8a))) (q (q (w 0x7c6214897105b6 0x1082159c6e31169 0x10a429e42b9880a 0x19434a873e85a3) (w 0x105445e82f885b7 0xa1c21f8385073e 0xb7e36885a30b2e 0xc5e17c841307bd)) (q (w 0xcae1f283e70df5 0x187a197c1891041 0x13ec4114335817e 0x145439884650eea) (w 0x19c21a3c00f058e 0xd2e33a866f0582 0x92435f85f70985 0xfc4124c00f0a76))))))) (q (q (q (q (q (q (w 0xdd433a826101f2 0x18bc2b4813d027e 0xd86007877e81f3 0x224207cc0f90ca9) (w 0x3c364436d801e 0xdf6007871486f3 0x1a7a1c4c79b07fd 0xd244d9439d91ee)) (q (w 0x11ec300439f801e 0xf821d3c00f07de 0x7e2164c1030592 0x107433841f981fe) (w 0xeb63ea82fa8753 0x11a40f981cd0f21 0x3c20c43b7801e 0xf2e00784ec877b))) (q (q (w 0x13a21f3c00f09dd 0x3c27543ef801e 0xff600784b287f3 0x14021ffc00f095d) (w 0x3c20d4401801e 0x104e0078416881b 0x88220bc00f0d81 0x3c2f64221801e)) (q (w 0x106e007853a8833 0x180a20ec00f0d79 0x3c28a442f801e 0x110600787748873) (w 0x17d2228c00f0f19 0x3c3034453801e 0x118600786c288b7 0x208a23dc00f0d89)))) (q (q (q (w 0x3c2e1447f801e 0x122e0078600890b 0x2532253c00f1225 0x3c39c44ad801e) (w 0x12ce0078884895f 0x2672261c00f0de9 0x3c1ea44db801e 0x13a6007895a87ab)) (q (w 0x142275c00f1229 0x3c4ae4051801e 0x1166007845889db 0x1d3a277c00f0d7d) (w 0x3c28144fb801e 0x11a600784688a03 0xa0221fc00f087d 0x3c2a64281801e))) (q (q (w 0x142e00789708a07 0x10ea1acc00f06b1 0x3c2a7443b801e 0x148600787868a2b) (w 0xb2a297c00f1349 0x3c28f42cb801e 0x14c600789988a3f 0x2182235c00f08d5)) (q (w 0x3c0e2453b801e 0x34600780d0838b 0x7c2057c00f015d 0x3c15941f1801e) (w 0x3e00782de8567 0x19ba16fc6ab1091 0x19b22a6c6550f4a 0x133c1fc41098212))))) (q (q (q (q (w 0xe441a787548a9f 0x984256824a8aab 0x57a125c0fd07e2 0x8820efc1e303be) (w 0x10a423341e383e6 0x19ec33e82218872 0x10761cb841c84c3 0x7bc123820b0595)) (q (w 0x14fa123c1a10a4a 0x270c32042cb888a 0x82233c65f0cba 0x190a256c64303e6) (w 0x156e336866f1386 0x1f1a2c3c06d0271 0xaf42d886e112c6 0x166643982bc8b27))) (q (q (w 0x9ca076c0ed0109 0x165421c41bf837e 0x1676444842084e7 0x168620d85ef08b9) (w 0xb6e2a2855705b5 0x9b425582e90a21 0x13040f2860e8957 0x11542428305061e)) (q (w 0xcce1998834861f 0x1360ac821b0099 0x4ec4ab858f0ac9 0xcce22a83328983) (w 0x122419987e91025 0x13040268569112a 0x12244be404d809a 0xc3c335433384e2)))) (q (q (q (w 0x1343f481070912 0x13640983e30666 0x136026827109c1 0x41c337832f11f5) (w 0x1954337826b0852 0x1cc40ae821b091e 0x124c33d41078872 0x14441f1876f04e3)) (q (w 0x197434b863704d6 0x115c2ff848f020e 0x12b2083c04d0912 0x96c247850d099a) (w 0x122410d80fd09d2 0x1244026862f020e 0x199c220866e809b 0xf8c4a484810692))) (q (q (w 0x1fa401785490cd2 0x10241e4813b112a 0x16c04640fd8926 0xe8c045410783ca) (w 0x3f4083815f03ce 0x1fa42a9802f0926 0x1409d88950792 0x3f62b48407000e)) (q (w 0x15c07880d70011 0x250408a41e58236 0x2c410a811d01ae 0x1c40f3815f04de) (w 0xbc08381e5112e 0x22542a9813b0792 0x101c20480fd04fa 0x12fc01240718ad2)))))) (q (q (q (q (q (w 0x8b410a894901c6 0x41c07e81e702be 0x9609d8569005e 0x15c078801f0011) (w 0x9444b808b0236 0xf24017813b00e2 0x3f413e88950aa6 0x962b484070812)) (q (w 0xaf42d185b11079 0x941cb83c50cd2 0x101c1f183c904fa 0xe32012c5690812) (w 0x76042801d057e 0x14a40b181db03a5 0x131a038c12d12a2 0x1704105887f110e))) (q (q (w 0x62c0c8852b00e2 0x4a429884e908d2 0x17940f180c9018a 0x68421785610ada) (w 0x12f42b4407183e6 0x10cc456866c8117 0x165c22182df09be 0x68415e83790ac2)) (q (w 0xc4431f84a51272 0xd8c23f40e38c1e 0x9fc26f40fd8686 0x62e27a872c820f) (w 0xaf20c8c5ff08ad 0xd2c33941e58432 0x8b637c84568433 0x30215fc2c71259)))) (q (q (q (w 0x9fc15f40c181ba 0xafe43a889481bb 0xda43ad80510cd5 0x127419286cb0642) (w 0x21d414e84930606 0xb7e1c3829d0146 0x183c0a1806306f9 0x50e250863f0c3e)) (q (w 0xb7e06c80b905be 0x50e06c80b90285 0xe1c14e80a30011 0x212c471875a861f) (w 0xd2197c49d0926 0x24f404381851096 0x10941e44087847a 0xc041978086847b))) (q (q (w 0x1d414e84a10926 0x3641c380a30092 0xd5416f830f0286 0x124029811e80eb) (w 0x1d41c583548093 0x1d60a5874080a7 0x21e10780e10e15 0x1862070c9cf0c29)) (q (w 0x4dc03186170f16 0x50e34586a8826f 0x6842b681690445 0x274c03a86b6853b) (w 0xc0c249833c85bf 0x47c03a80490086 0xf741db88b28087 0x190c02189250272))))) (q (q (q (q (w 0x25fa024c2df0276 0x1ecc3ad84ef088a 0x197432d84670cc2 0x4e42498643076e) (w 0x16c42f8804901e6 0x18fc15e842f0a6e 0x2e400180df0942 0x28c471884b067e)) (q (w 0x1fbc1b3836b04f6 0xd5424e83870716 0x18fa024c0530932 0x35c2508145053a) (w 0x127405c86430012 0x28c024835500a6 0x1ecc2c48664828b 0x124c182836f08d6))) (q (q (w 0x2e400f80d70606 0x12416981450012 0xd9c13d80a311c6 0xd541c3838b0fde) (w 0x21a024c0530932 0x2e4250836f01e6 0x126402480530146 0x2406b83c8810f)) (q (w 0x21e1aa80a3010e 0xdbc0798055041d 0x10343d9863480ab 0x1541818493060a) (w 0xdbc20d85bb0e22 0x10a02ac37d00be 0xdbc079805501d2 0x21c00180df09ba)))) (q (q (q (w 0x9ec1b583670092 0x28c05c87ef11c6 0xd541c5838700a6 0x176c16940438932) (w 0xa7430540498606 0x38409b837d0c26 0x4ec31f82bd0a6e 0xd9c24e87b30842)) (q (w 0xc7c191831b06d2 0x1260248305064a 0x7c06f80c300f1 0x28c05c84a10092) (w 0xd541c5838700a6 0x1d6420f401f8086 0x28c0218355070e 0x7e24c801e8093))) (q (q (w 0xc7c1b380e90841 0x10c1aa83870092 0x14c00f800301be 0x2e428a40038146) (w 0xf9c2678142803f 0xeb417e404387f2 0x1dcc001829a8093 0x14e2e284388007)) (q (w 0x12ac21183390675 0x10143b383750dce 0x1a4081813480ab 0x21e05d80bc80f3) (w 0x4cc1be80ff0fe1 0x21e0e28079010e 0x1b34335861f0792 0x1d5c28540a38342)))))))))) (q (q (w 0xad433440bb88be 0x2ae1a780aa817b 0x30e20583670561 0x141206fc6c70c3d) (w 0x19cc33a866f099e 0x10d415383ee81c3 0x1fd42be40e98896 0x129c1ed83e10072)) (w 0xd241d2839b0eee 0x26f 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(1,127008090284239),(7,31133418915283601407000582),(12,1139534413333717165),(13,1666460520424325170),(14,4361238062473167932601977978077324),(15,10133651470),(16,128658296438834),(17,118761685377159),(18,1139543211910078497),(19,13893034119),(21,65289410570967669760229511),(24,72845750544066088493457553),(27,7261360160768925175141195976376392),(33,113648325319804159288877160),(34,111230030490288337657126959),(35,6494024117452704669832),(36,100948516049636716015927310),(37,1630361895557537869),(38,139104395567159),(40,9150666050926625734753),(41,359),(42,9335065914028267380889),(56,508939197177258017),(58,66496713050082214595928203),(59,1008920128266493985),(60,157235464634379),(63,118207970197537),(64,1139513522277163178),(65,8264934056631018258465),(67,1288082825043771417),(69,139103053250593),(75,68727597793377),(76,28110587807869520008265734),(78,4787193422950786419182440184782988),(79,1053968768856514614),(80,118761685672083),(81,15033630799),(85,64987621918987124745617555),(87,544988887064903712),(91,995394484165582994),(93,126451018448938),(94,128657223434266),(96,968376186748395655),(97,9298167940976609951894),(103,1035928528602734689),(104,4966318099),(106,13892812833),(110,1504311684130005039),(111,10201727009),(112,1135043461243609185),(113,59848248285538505636569102),(116,113652235457531251960594505),(118,537328847096122236276697055372),(122,15090724712026558668814),(123,12987016787981905428497),(124,12483526689),(126,53882311598165),(131,12323321319691535917070),(132,1630429522770616362),(135,91277847448039477437923375),(136,66497856892333821558685842),(137,1695790),(138,102264984453263),(152,767592345192441872949510070319),(155,7018540703383010556353637383290886),(158,10470228001),(159,10470162465),(163,1585329197751664657),(169,1540297598853333017),(171,222104838832168),(173,126458200178759),(178,1013430876330262681),(179,13208413748962376736809),(183,100616656707630),(186,1040432131183337622),(187,8486344547653704138899),(189,891425031574052344718489616454),(191,8486326530506415587462),(195,127006881947814),(197,16443449524),(199,2515296122368783587787465577086982),(200,347),(205,14905446625006609326090),(208,432),(209,1558374127755739162),(212,15053083657681976754216),(213,1121520016703488160),(219,108203325476540737525309487),(221,8486470650642897944723),(222,8486475169637500330190),(223,1135011022429913265),(224,123709487816849),(238,1139534413333651629),(239,98967926202513),(240,940910601039015841510602686524),(241,3959873558),(242,47834259308566),(244,594274089419844137426158207116),(248,307042076919425948391274004518),(252,12766687287315572318227),(253,1121499123834839212),(256,116010692018355),(257,128658296061990),(260,826978101976098343806891646990),(262,136903762043084),(263,842273197286178962),(264,134702389682322),(266,7969808679346279465096),(268,1135043461647253564),(271,170427993727014),(272,59380809392170),(275,792729752825872427),(278,381),(286,972891879459979297),(289,4612194984015327518779),(290,75264635318065312367788238),(291,481930244065239087),(292,563000534983204890),(293,114860719424487788259008541),(295,56826413423925238221193362),(297,29319734988387194905903110),(302,14020088512500382261301),(304,8634112167667311427626),(312,132506587021390),(313,335),(314,220457719136328),(320,68726658097231),(322,916151798998420677817390448690),(324,1288072927291588630),(328,14429577351),(329,827042477460455760500823244872),(330,108203325476540737525571663),(331,128658296954996),(345,58829241442374),(347,16711606296),(348,1139534415279685789),(350,428),(351,8265073670418691309601),(352,563016481458970684),(354,8486475167988299972808),(356,190221015179275),(357,13208413754460539248678),(359,1062978718434410635),(360,13356005721448725143631),(362,128656686538895),(365,124829560836968210466340881),(369,129206643695786),(395,856755456070445147123125329946),(404,1288125156241391638),(405,213311766110280),(406,72845344589573134576918664),(410,10200997911),(412,132506251927705),(416,3210107309380807507974),(419,563008783870738511),(424,3210107311030343893007),(428,53330273632285),(432,43433863675930),(434,8855450581309045489808),(438,43433863675926),(439,2147696662),(440,1585335794821431328),(441,76171514195260714602135752),(442,139103321661585),(445,123709555343393),(446,2147663886),(447,103371644007166285533864018),(452,856740954015589664296890794010),(462,9150666053128802877545),(463,68727597711447),(467,68727262289997),(468,13208949747138566045766),(472,1504246261309030447),(473,7969961829224621981831),(474,36271058496239748084465688),(476,9335174029561348718773),(478,1585320401323098144),(481,136903627759817),(484,15033630753),(485,206716307144792),(486,8633923006042299809964),(489,614085967264501865862003212471),(490,6510272537),(502,7674606730971398152332),(503,1693419988130267224),(506,1837521980522823709),(508,206716307144808),(510,1657386792527724592),(511,1657386792527921232),(512,1711436585663037500),(513,1121520013012082833),(518,1585320401323032608),(521,1585320401323098192),(523,53332488683552),(524,391858252860178502),(525,413),(526,14563614836),(534,1837521980254511180),(535,420),(540,424),(541,481941790816600143),(543,463919145969901590),(544,58830046773327),(552,32438948806682),(553,14021083914122044071965),(555,416),(556,463901001343385614),(557,56630755123279),(558,1693419988130340967),(560,53332220182560),(564,32439284351002),(568,65289410557456870878118033),(573,58830784872486),(574,61147003124512628533347499552801423432),(575,7785431122),(578,53332488618016),(581,68727262249052),(582,9335151511563211866284),(595,43435675926542),(598,1053968768856653883),(599,481918149437308975),(600,13577348635934797389872),(601,26391433527334),(602,8486470661086043586694),(603,56826413324833400894414988),(604,111834272426525270594928690),(605,1053968771675086944),(609,463901001410535438),(620,76473745650164372164190415),(621,53331481591834),(622,8265132239754171080737),(628,32989308706842),(629,3959685134),(630,3959685142),(631,6174687258),(632,1117019163707097185),(633,128650109009999),(637,1585320400450592800),(639,14020088512500718198876),(640,6174728218),(641,2147721230),(643,68727597793372),(644,544997684231667760),(645,58830449360938),(647,4462667441652123926058495919726737),(650,1745010702),(651,508960090113040416),(652,66528037625944),(653,113261374865430),(654,12618036865013211848759),(655,14020088509751536082989),(656,48384350666774),(657,213856219643910),(658,3547451),(659,23575750664013640577925126),(660,213308745809960),(661,222652312666118),(662,224851335921670),(663,563003285574213664),(664,481917599077490714),(665,3449143),(666,3481903),(667,3514655),(668,13208332681418425950255),(669,481918149437284378),(670,13356005721448725102671),(671,1612347497450889254),(672,8265132240304329556001),(673,1666390692912095282),(675,113648177709826071799431264),(676,64987289796530653948436616),(677,113262181089312),(678,1414258938337443887),(679,206716575621224),(681,132505379938449),(682,76171514159224220598583443),(684,17531343052985563827470346),(685,13208922725544895512623),(686,3350827),(687,1135020362305347662),(688,3547439),(689,17531416866987303042629638),(691,1139514622124163105),(692,15033663521),(693,1974318),(694,3547447),(695,3416379),(696,131955220553809),(697,65289927079803932852248712),(700,111227595520068409375907920),(701,118761685926023),(702,3099395317538511470598),(703,3187015),(704,218258695880776),(705,118761685925911),(706,68725987016736),(707,1288072925882269703),(708,68725986951200),(709,25995004526041467670028294),(710,179771359182854),(712,13577920662914648899632),(713,4464548965584403120134),(714,3481935),(715,3514703),(716,5906292758),(718,1013428677307007133),(719,3449175),(720,66528239034471),(721,3514711),(724,3099395317540793450536),(728,3514715),(732,1824024375511933004),(738,3481959),(743,3416427),(751,1040449725315375251),(752,13577312604388663763017),(753,3416435),(754,3449203),(760,3449191),(765,68727597662268),(766,508960090381549647),(767,3416411),(770,68727597858920),(772,36573880323514957748928556),(782,8633859946850014077069),(787,1013428127618302105),(788,100949475365906288218857486),(798,1288077324331466777),(803,9150593984536427307062),(811,8486497688185728516296),(812,8855473083357954695207),(836,950361788238839958),(854,14832836817),(858,932356183070220359),(859,1288131758478589974),(860,119311441690777),(861,1135043459364593742),(869,116562259992721),(870,3547423),(875,11142315338119512449038),(876,12684591131),(879,1139513522008596634),(880,3514721),(883,1139534414675706009),(884,139103322218696),(885,639022),(886,1914056233065988110),(892,3416445),(893,213310893555784),(895,190221686333466),(902,13208413754460270542886),(905,118211795427475),(907,1711436585998450748),(909,7969930299079226892424),(910,1540287703248658454),(911,12550840474),(912,118207567044691),(913,31131758528153741401669642),(914,32340684347767820887670790),(915,11142315338119445266446),(919,7933045819780329840787),(920,3481963),(921,9335169523212002951373),(922,13355929156954645553199),(923,544988887400448032),(925,1080977166776803345),(926,108208048433055081740124230),(929,8486470663288824971398),(930,14228807815),(931,13577366650333239574576),(934,136904298930380),(936,102261762416683),(938,1135044010866049236),(939,15705358435),(942,14228807835),(944,14564352146),(946,123709555318944),(949,4482848325663525781442146834940040),(950,136905573990569),(952,8389599320),(955,3099408829990284967942),(956,1121520016703504534),(957,8855450584058294812829),(958,13356005721448725102666),(962,12987052816778052313120),(967,62871780292669494613074056),(970,75264635363109005894017224),(971,1121520017039089872),(975,13208413754460270772294),(976,9298280541963484373208),(979,190221686227003),(982,1139513521673158810),(986,26297235985448724523532298),(988,4612167947020373565454),(989,123708816728209),(991,6899906535768945041547),(995,12765561273608269152262),(1000,1925166),(1006,136355616063566),(1007,190223900885021),(1010,968390481405984914),(1012,139103053611165),(1017,972895730301067417),(1018,1504253408134668358),(1019,123624987840968476690931730),(1020,1630431723405295658),(1021,118207567044679),(1022,1630361895557636173),(1023,157240632467481),(1025,1892398),(1026,1085481871217631337),(1027,12618036865563303231567),(1028,14430118089),(1029,127008090284233),(1030,118761684885527),(1035,1117021358502240355),(1036,1135044010866090200),(1042,9334894775043940892811),(1046,16711606444),(1047,139100905865373),(1054,12766687180663011598369),(1055,945838393240854617),(1056,190221686292539),(1057,9335174029561080512725),(1059,1288072928097067030),(1062,1288077325875019790),(1063,203421664428114),(1066,188022394642454),(1067,188022394642502),(1071,136901479989416),(1075,9335151511563211866289),(1077,1116992771535577142),(1078,27179311110),(1079,123709890822301),(1080,1013430876330262673),(1083,103366643761299),(1084,157232310493198),(1095,12322888959833724805134),(1097,1540279456911474743),(1098,15033565217),(1100,12322934001327489499150),(1103,13824811023),(1104,17531121683048928624328710),(1115,1504261104783187982),(1119,1139513522210095274),(1120,12987016787981905813536),(1127,1558304301116940314),(1128,563012083009773610),(1130,13355929156955920621615),(1133,1080981022584717456),(1134,190221350682650),(1135,1135035757279961163),(1136,8597218685024632193230),(1137,16443400338),(1138,941344690761965702),(1140,8855364996965891448886),(1141,1013428127618662560),(1142,927841582420713487),(1144,13356577678601401155626),(1149,1630361895557521450),(1153,842273747646120104),(1154,138554908500148),(1159,9335169525961721348268),(1164,846779546028318867),(1166,1008919573410086987),(1172,1396172513293557807),(1175,170430141227046),(1177,1008919572671488015),(1179,222654258888719),(1180,131951059410991),(1183,1288061932175360017),(1192,213858702778378),(1193,1558298802887548957),(1194,112443752373287389384572978),(1196,123709823328401),(1199,1288059732145324039),(1200,891425031574052344718489354278),(1203,9187491980133442781341),(1206,936862535235256395),(1210,1010267275345448851108805279782),(1211,1288072928097067040),(1212,1121520016166199441),(1220,10551929466763308433433),(1222,231453103939606),(1233,66498483964537087903039633),(1237,1666385744035799095),(1240,1135035756072149085),(1243,1396172515172605999),(1244,13825851407),(1246,10469777501),(1249,13208350699117684908079),(1251,1630361895893065770),(1252,1288061931168702478),(1256,9298240005716868702286),(1259,188030850367510),(1262,1414228696466153519)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2500257,get4 s2500257 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2500257 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc2c03c89510655 0xaf423084170a6e 0xcac15382b28287 0xa0434e4145881e) (w 0x57c48188be838b 0x9ce13983b08537 0xf040a681850ae5 0x148417a8460830b)) (q (w 0xc140ec808c853b 0xac6214869e811b 0x12215ac3cf10dd 0x592169c2bd0b2e) (w 0x5360a6859d056a 0x23aa0b2c3e30a01 0x61401982770576 0x18418c40338ae6))) (q (q (w 0x16044a8859b00f2 0x62a030c3e50656 0xc8c26c418b842e 0x5060a08358842f) (w 0x195415ac4e90c85 0x14643fd870c85bf 0x11940d988a085eb 0x14fa0d9c2c711f6)) (q (w 0xb7404c405380a6 0xa741be42a5854a 0xb764a88528853b 0x882180c7510cdd) (w 0xf64427430f83e2 0x215420885008633 0x129a095c12d0256 0xebc2be412d850e)))) (q (q (q (w 0x103416b803d068a 0x4d43d38953077a 0xfac29b85b10dc2 0xaf429b808685af) (w 0x4d403687c6810f 0x5c60b881868637 0x61e036828b05fd 0xc6a17fc1050ca9)) (q (w 0x1861b7813500c2 0x4415385230655 0x3fc1eb82f905f6 0xeac37d42f980f2) (w 0x14dc03c89510286 0xc340304143857a 0x16c429b83070616 0xa410a4061857a))) (q (q (w 0x17ec33942fb81ae 0x1c60388642860f 0x21ba18dc93702ad 0xf0421084251012) (w 0xf1406b802a863f 0xe4405983528057 0x57c14c871a8647 0xa6602e805b04fa)) (q (w 0x4ec01480230109 0x8c21288948047 0x8e09d823d0276 0xaa11ec13b0479) (w 0xae213886f0236 0xbec07880b30531 0x35c01588950052 0x8e09d8023047a))))) (q (q (q (q (w 0x4ec01184250ad1 0xa414880848047 0x15a435c805d0276 0x8e01183c1112a) (w 0xae09e81c101bd 0x8e011811b8792 0x4fc1e0886f0841 0xaec09d80df112a)) (q (w 0x70409e423d8046 0x8f401482998792 0x21bc1a983b28053 0x3c400280b30842) (w 0x4ec01583c101ae 0x2dc210423d8052 0xf0410a80f1047a 0x1409d802b01ae))) (q (q (w 0x1d142bd40b78052 0xa406b80f10166 0x2dc09d85690792 0x19b414f87e48053) (w 0xe5c06b80050a32 0x154c33883c70ce6 0xa401188950776 0x6fa002c0b70792)) (q (w 0x15c03a81230162 0xbf404681d28047 0xaf40d085970ac2 0x2240c180348053) (w 0x70407c4035810a 0x15cc0c288e4811b 0x2de1e080050276 0xd4c157801f071d)))) (q (q (q (w 0x19446d87650676 0xf0409d82ff0c1e 0x37c09f80b70672 0x18fa00fc08d0cce) (w 0x29c1c8406583ae 0x1f413e82e7023e 0x34c09d857308e2 0x9cc401408d815a)) (q (w 0xc14002827f0542 0x7c1e483c50cce 0x2dc1e982de816f 0x49c08f825b014e) (w 0xf1c35c86ad05d6 0x4ec056808d078a 0x225417f85690792 0x2c4271408d803e))) (q (q (w 0x19d412d81110a26 0x17f41e983e905be 0x19ac2b4813b0ec2 0xf1c1e2839705fe) (w 0x199c2a986710792 0xba43568895011a 0x2de00f83c90d72 0x19bc31f81a705c5)) (q (w 0x2dc13f82b304e6 0x199c1e483050d72 0x1400f808d0012 0x3640f18642816f) (w 0xd4c1c880d78172 0x7c04686550792 0x195c088408d816e 0x2de2b4813b000e)))))) (q (q (q (q (q (w 0x2dc004834f0e5d 0xa843f982df04b6 0x9ec13c82ff000a 0x15a41e480b30776) (w 0xebc2c38776816f 0x104c33980b9069a 0x1e84061884107be 0x1b8429b83e3004a)) (q (w 0xe4406c82de804b 0x19541e48841067e 0xb40f380828187 0x30c1f48675105e) (w 0x44408f825b022a 0xbfc33583c90276 0x15a4002800900ae 0x9415e4083912a))) (q (q (w 0xbfc33586550106 0x199c05b87130322 0x2cc1dd835704f6 0x9ec19b85690792) (w 0xc1400f808d04f2 0x96c1b98110803f 0x1c4c33a83e90492 0x2cc32a813b1086)) (q (w 0xbfc33585690792 0x19ac24c80e0804b 0x49c03e85488107 0x96c04187e90222) (w 0x19c4012805105be 0x1409d866b05fe 0x1b2c0598321064e 0xc7435c80030ad2)))) (q (q (q (w 0x9600f83c9112a 0xc9406f814d027d 0x225200fc01f004a 0x9609d80df0c4e) (w 0x5fa03ec01f06f5 0x24a432140838142 0xafc041c0d30106 0x19b40d0856d000a)) (q (w 0x14041408d8c7e 0x27740bf40838c7e 0x764087864301b2 0x15c24c80890cde) (w 0x18fc04680830012 0x15bc2b0856d0942 0x1409d84570342 0x19542b4801f004a))) (q (q (w 0x19c2041c07d0cda 0xe5c33684930a32 0x9414c80830ce6 0x4ec3134025803e) (w 0x23608d801f0107 0x19cc26785a10cd9 0x25e04b866a8143 0x19d4050848f0ce1)) (q (w 0x2de30483f88143 0xd1c263834503de 0x19bc214847708f2 0x19cc26784570bc6) (w 0x19d433980970142 0x199c336841b0bde 0x2860468655004a 0x131c26984d10b51))))) (q (q (q (q (w 0x1fcc32181f302ce 0x11d43cf827f0506 0x10bc2f8842908e6 0x30e21482c708ca) (w 0x1c2070c08d0cd5 0x126c31f80e1019e 0x19bc3398655000a 0x178c2e786730186)) (q (w 0x1954333866d08ae 0x1c633880250236 0x19bc4e381930ad5 0x19b422b85cf091e) (w 0x77c04440c38cce 0x274177826f05aa 0x11940c9846f0c7e 0x19bc21482c7138e))) (q (q (w 0x17433386550276 0x1fa43998569112a 0x1c41dd83c50d72 0x115c2e780a10186) (w 0x2342b486550cda 0x9608d8025003e 0xf0c3f4849306e5 0x6ac1e483c70ad2)) (q (w 0x35c25a40718276 0x9dc0178549011b 0x15a400280710cae 0x6ac1e483c7112a) (w 0x14046402f8276 0x1d0c23882c480e3 0x1c406980ad0e26 0xf1c44a8569000a)))) (q (q (q (w 0x29c4d140718792 0x2b4389839104fa 0x9fc39e408d81a6 0x3ac1c8839311c6) (w 0x19bc214842f0be2 0x23400484990f1e 0x15a400280710786 0xf241e3866d112a)) (q (w 0x4ec0d58655005e 0x222012c01f004a 0x44403a81bf022a 0x10f42aa402f80ae) (w 0x8ec220866f08da 0x6e4044807b02ea 0x474109815f037e 0xb419f80a70152))) (q (q (w 0x4ec2b983910726 0x1c012801f000a 0x1c633380ad01a6 0x19cc267841d0ce5) (w 0x12740388075878e 0x19d402e82ed05ca 0x9438987e904fa 0xf14238407187c6)) (q (w 0x19d424381e88113 0x190c0ba809700f6 0x4ec23781c309d2 0x24ca03dc25b000a) (w 0x129c2cb85b1062e 0x5d415a4097857a 0xbbc16180970c7e 0xe54333827f00f6))))))) (q (q (q (q (q (q (w 0x177c12d86550ce6 0xf1c07980a7014a 0x23408f81270782 0x22413e807100ba) (w 0x34c003801f0276 0x1c605680250e26 0x1c444a83c10065 0x34c03f80050276)) (q (w 0xcfc2c181388067 0xaf4277806d0a6e 0x1c633586730b26 0xb0c237843d08d9) (w 0x19bc1ef83ff071a 0x6242d885dd067e 0xaf420d84ef0486 0x110c11a864308d2))) (q (q (w 0x124433885711032 0x19d433582ff00e2 0x15a41f1880b0fd2 0xc03e86670caa) (w 0xc8c0934003804a 0x13a40f1825b0172 0x195432181050276 0x14019800900ae)) (q (w 0x1f400188950ad2 0x84c417802e80e3 0xe441a980b30222 0x7c09d80d90462) (w 0x1f400488950ad2 0x1c400180050066 0x49c08a80ec8007 0x22542b4813b0a82)))) (q (q (q (w 0x164c0098028805f 0x9fc33582ff0512 0x39c15e83950a6e 0x1cc08a863f023a) (w 0xd4c077808500be 0xbc1f1849d0cce 0xeec012801f0276 0x2402b83c70ce6)) (q (w 0x22542b480050066 0x19d2009c0030782 0x15a41f187e90e2e 0x120c39a866e804b) (w 0xbbc287802308de 0x115c2e786f9004a 0x15a402b86550276 0x454333863f112a))) (q (q (w 0x7c15f804f00e6 0x19cc1dd83c504fa 0x140198009078e 0x96c00183c1112a) (w 0x3bc04240138026 0x225400480570026 0xcc00183c10ad2 0x46c00f80050276)) (q (w 0x2c4132811c8007 0x67c3df824e8027 0x9a425b8009021a 0x4ec0ae815900b6) (w 0x15a41e48003000a 0x8c4127401f912a 0x8e09d80030026 0xf22012c1e70659))))) (q (q (q (q (w 0xc136867500ea 0x8b420040298ad2 0xb0433782cf08de 0x1db4339402f899e) (w 0xb40128671005e 0x225400f815f0792 0x9ec272813b0ad2 0xf8c18340258cea)) (q (w 0xbe1e484dd0472 0x2cc13e82af07d9 0xa40128675005e 0x57c011825b04da) (w 0x4c44a8007003e 0xc1e48569021a 0xfa42a340338276 0x139c26785fb1016))) (q (q (w 0x13c11c8672809f 0xcc018841b0bde 0x9401780b304fa 0x96c13686750052) (w 0x57c00388950046 0xf242b4810d0026 0x1e00f813b0006 0xb40038181008d)) (q (w 0x4ec086801302be 0x22542b483c90006 0x6043b54007803e 0x4c08f815f005a) (w 0x2408580d3015a 0xc002813b000e 0x7c44a85690792 0x57c0fe80aa800f)))) (q (q (q (w 0x2b4238802d04fa 0x1ae42a4810b01a6 0x1c02b805d0012 0xf242b48895003e) (w 0xe00180050276 0x1600180e50055 0x187a003c1c10005 0x4e00180050106)) (q (w 0x195c05c849f0651 0xaf407d853700fe 0x4c19283310cce 0x187c003862f0782) (w 0x187c4ac8003000a 0x4fa003c003000a 0x1430f8007063e 0x4fa001c13b0006))) (q (q (w 0x7401a400586ea 0xdbc40684ee800f 0xfc020850a8027 0x7e0ce863e803b) (w 0x1182011c2ff0a01 0xe40088417054a 0x168c1c0836f06fa 0x168c33c8383057a)) (q (w 0x1a32012c2bd087e 0x96012867b053a 0x4b2014c0110a4d 0xd0403481350082) (w 0x16543fa830b100e 0x118406586cd0b3e 0x6842178439082e 0x1914015c287087e)))))) (q (q (q (q (q (w 0x145c34c402d819a 0xc54230402f8cf6 0x94016802e8063 0xb611a8672804b) (w 0x19c4307810701c5 0x74c0b082bd0b2e 0x6842b0863f1272 0xd6066871c8067)) (q (w 0xe5c0948165084d 0x168c09d885703ca 0x199a01cc349057a 0xbcc1ef404792ee) (w 0x344291404f890a 0x1e432686fb058e 0x200a02bc2bd0a6e 0x53c438405b86c2))) (q (q (w 0x16c333405d880a 0x12202dc49d05fe 0x19a4186812b07ca 0x3f402440718006) (w 0x17040a4842b0622 0x32c000852b0aa2 0xd24164806f108e 0x68436681f900e2)) (q (w 0x168c00186690b62 0x54c40182bd0b2e 0x117c15e80230b46 0xbfc2188667017a) (w 0xc33483490caa 0x127402d80f9022e 0x633984910ce2 0x4ec0a6887101bd)))) (q (q (q (w 0x1ce06080ce80b7 0x142c23280d1031d 0xb8427684eb001a 0x18fa03ac4650f4e) (w 0x58417a407b844e 0x1f606087430d12 0x23043c283ab08f9 0x162a03fc30d0a2e)) (q (w 0x1cdc1ab83af0ffa 0xc143658461015e 0x11cc1ff408385e2 0x13cc333404b8096) (w 0x422042c7570926 0x21403a84630926 0xaf42d884a50caa 0x43ab84570b9e))) (q (q (w 0x26e203ac48f0cde 0xbfc09a84990936 0x190a042c2bd0a6e 0x1e140a1863f00e6) (w 0x16ec333889f02b6 0xebc0a340738836 0x65c291832b0a4e 0x2ec06887a70326)) (q (w 0xaf42d8841b0b76 0xc1404185788113 0x22416183030942 0x12c32a807305e2) (w 0x177422b85cf0cde 0x10dc00b827f0836 0x17c433684450eae 0x1baa039c05f085e))))) (q (q (q (q (w 0xf40fb81ef0e46 0xbc433680bb08a2 0x19c403983a88107 0x4d41b7842f0be2) (w 0xaf429b875705fe 0x8840ec807a80e7 0x15a03dc4b111aa 0xdd41ad807d066a)) (q (w 0x68c14188cf0c7e 0x199c44f815b0a96 0x115c2e7804b0b62 0x10dc00b841b0bba) (w 0x10bc2f8866d088a 0x2e415e8537026a 0x1d5c33782ff06de 0x20c0c986ea802f))) (q (q (w 0x1ec23a801705e2 0x14dc17f813500be 0x111421b8161057a 0x173c3ab842f0be2) (w 0x19b420d85dd08ae 0x1cc335866f0caa 0x17c404287570752 0x19d403a8671085e)) (q (w 0x2da00bc0010ce6 0x9741fb83f304be 0x133c32a85070802 0x12e20d85f70bde) (w 0x17ea02bc45d0ce1 0x1ce08082410132 0xef41f783f30c11 0x1cc1b780b9107e)))) (q (q (q (w 0x12c06784770016 0x147c2f785bb0cda 0x7bc20d85f7099e 0x18fa025c33f0caa) (w 0x7043078495127e 0x92c1cf862f0cd2 0x14942d8866f0caa 0x12b4025866b0342)) (q (w 0x17c42f780e90cde 0x1d5c23f866d085e 0x17dc26780850042 0x195433980170836) (w 0x15c00082bd0a6e 0x4336841b0bde 0x5e3398017099e 0xc34025c2f91181))) (q (q (w 0x16141cb801280af 0x16c4027407387d2 0x1d633384eb057a 0x7e438e80cb026d) (w 0x165c29b845b050e 0x1ee15e85b10b46 0x1f61fd82750b6d 0xc041c07b0cd1)) (q (w 0x19ac03b84f0810b 0x190c066898c80ef 0x10bc042866700ee 0x19ac1d080010cda) (w 0x5c00186690ce6 0x19b40418672810b 0x5c00180838cce 0xf8c02d40018002)))))))) (q (q (q (q (q (q (q (w 0x21407c86690046 0x600b80030002 0xb1200bc06d12bd 0xe441da88430546) (w 0xae216802a810b 0xaf42cb820906f9 0x23636b866e8113 0x1a7204bc52b0aed)) (q (w 0xb5c131409d80e6 0x82c2ba85e912aa 0x6c40cb84c712a2 0x13a40f984690852) (w 0x31415e842f0bca 0x1c32050c36f0192 0x3240b6837d0022 0xc2052c42f0be2))) (q (q (w 0x16341474031875e 0x29e06680c9018a 0x2a60fa81ed0e49 0x14cc1be822500d6) (w 0x14ac0cd40ab885e 0x1164261803f035e 0xfe06280c9025e 0x1a409a80411131)) (q (w 0x1a60f885388083 0x7bc12383d90499 0x1a02057c1a10a4a 0x2352059c67b050a) (w 0x15fc149406980d2 0x162432940b7828a 0x30e0d2863e8183 0x128a067c1730c7d)))) (q (q (q (w 0x71c0bf40d3838e 0x36648c863e81af 0x6ea070c1c70a35 0x71c0bb40e3838e) (w 0x39e0e3861c81cb 0x18fa075c1c70799 0x71c01940ed83ba 0x3be00186688067)) (q (w 0x4ec15c808b0841 0x834421827c8117 0x24a433640f18786 0x1f440d0856d0caa) (w 0x37c3dd813c81f3 0x3f604583d10e9a 0x16a080c14f0805 0x3a02dc13b12ce))) (q (q (w 0x19c431480cd00da 0xaf42cb80ef0cd6 0x19d41f48074801f 0x107a03ac66b05fe) (w 0x125c07c41058dd2 0x19bc17f80a081f3 0x13e407c866d0cd6 0x44c32a80750caa)) (q (w 0x195421489aa80eb 0x1d4077866f0cda 0x1d607c842f0bca 0x1a8433e807f0d2d) (w 0x17742dd868f0d3e 0xac434c407f8836 0x19a41e187948143 0x42638543099a))))) (q (q (q (q (w 0x1794336866f0eae 0x7cc03a80f9085e 0xefc12241078caa 0x134c14185a88217) (w 0x42c339879f02ce 0x11d4239833f06ba 0x13cc00d84cb099a 0x199c3378757095a)) (q (w 0x17c410d866d0ce2 0x41c21785e503e6 0x1d607c80750caa 0x19c433382d10cdd) (w 0x2352083c66d0cea 0x1d5c2ad810f0952 0x86c33686710cde 0x17c40d085610caa))) (q (q (w 0x3e422b85cf085e 0x153203ac80300ea 0x684292865503e6 0x109203ac0f900ea) (w 0x15ac03a410b87a2 0x64c0b48068821f 0x17c4337866d0eae 0x1a621784570b9e)) (q (w 0x1a425784fd11a9 0x173c33780210eae 0x43c32a81f308ae 0x124403a406981f2) (w 0x14bc334406980d2 0x195433a82ff00e6 0x19d43ab877c80eb 0x43e33880f98cde)))) (q (q (q (w 0x41203ac0750cd5 0x4161df83c3042e 0x1b9c06f805d0279 0x1a4321405d8276) (w 0x183c4bc862e8223 0x149403185ff08a6 0x68427584570bee 0x44c00086750836)) (q (w 0x8d41e441158caa 0x47608880010237 0x7dc131806b012d 0x50427582cd08ea) (w 0x88429d8531015e 0x19ac3ab82ff0a16 0x19c4336866f0602 0x13e408984990caa))) (q (q (w 0x76c0ab407580ea 0x1c8c39381cf126e 0x1d624e8074812f 0x158423a80c7012d) (w 0x884334836f015e 0x41417f82cd0342 0x403a80bb0cda 0x1264180866f0caa)) (q (w 0x1d204bc49d0226 0x1d63388097022a 0x406a805b023a 0x19a202dc49300ea) (w 0x2e41cb827f0726 0x38428b82730112 0x1d602d889f0cce 0x1f44338866b0ae2)))))) (q (q (q (q (q (w 0x94c15b409780b6 0xbfc1b78135001a 0x173c3fe80410002 0x115c24285370b2e) (w 0x200c3ab82bd08c2 0x15c433786670ce2 0x19ac2b8807500b6 0x16c04b81110ce2)) (q (w 0x1aec302868280eb 0x10e42e28445052a 0x5843e88202812f 0x1de41c9868904fe) (w 0x1d40008111077e 0xd944708754815f 0xefc35b81c10ef6 0x1ada063c05b00ea))) (q (q (w 0xd4c0de8797080a 0x2e406d80c71086 0x4440d086cd015e 0x1d400083bf00b6) (w 0xf8c4ac861e815f 0x1d417f80230c7a 0x2bc0d086cd0cd2 0x18ba011c05b0a96)) (q (w 0x16c32a889f1392 0x16c0238654815f 0x8c023c2bd0a6e 0x40401940239006) (w 0x1d4333889f015e 0x8c00082bd0a6e 0x8d409e402380b6 0x8d406f40758806)))) (q (q (q (w 0x1a401186430002 0x8c08d8642815f 0x2bc03a800100d2 0x8c32180010276) (w 0x8e2b5800180d2 0x201421a4047808e 0x23421488d503b2 0x123c32a80010cde)) (q (w 0x19b4143888f060a 0x115c2e782bd0b2e 0x6842b084390b8a 0x11c333806f01de) (w 0x124402d80230002 0x54408540018002 0x11e11f80008047 0xfd202dc2110919))) (q (q (w 0x1e1446082f701ea 0x2ec333862f0752 0x190c338866b0eae 0x1b3420d85bb0ce6) (w 0x1a621c85c50342 0xfd40da855d0331 0x1114460859107fe 0x1a431780410062)) (q (w 0x19ac33686670ae2 0x17742dd86730ce2 0x16540d086cd0836 0x1a602385690872) (w 0x1a84351839d0a9d 0x203ac41b0bde 0x30c000408d84ce 0x2ee0868000815f))))) (q (q (q (q (w 0x2061c2510001 0x95c00040c784aa 0x36e136800081ab 0x2070c2590001) (w 0x7fc000401f803e 0x42e135800081eb 0x2282086c8770001 0x93c0004111808e)) (q (w 0x46e38f8000822b 0x156208ec9030001 0x364000411f808e 0x38e071800081b3) (w 0x2093c8250001 0x3ac00040e581ca 0x4a60fd800081d7 0x2095c20f0001))) (q (q (w 0x6400040818102 0x4be2b380008033 0x209bc0470ac5 0x15400040ed81da) (w 0x4e63d6800080ab 0x6ca0a0c29b0001 0x1b7c0004143808e 0xfe023803e8003)) (q (w 0x11d40d7857107f9 0x132a023c41b0bba 0x3140498095013e 0x11e02381108127) (w 0x1a0204ac10b0281 0x191c1d0869b0a3a 0x1312088c66906fe 0x50604f865310d6)))) (q (q (q (w 0x1fa0a3c8170d35 0x1fe20a4c4f90212 0x1f4421c87310312 0x1a403f41518226) (w 0x54406380db0ad2 0x1a627c81130fa2 0x41a088c3490221 0x41a0aec4390e62)) (q (w 0x1f4421c87310226 0x314293406980d2 0x21e41ef836f007a 0x18bc05286d901ee) (w 0x1b34321866d137a 0x16c420d85bb0342 0xf627c80db057a 0x36c01e89bd1181))) (q (q (w 0xf6338841b0b76 0x19fa052c8e90181 0x572060c699138e 0x1cc40c480af0292) (w 0x30a057c1130872 0xf402dc10d00b6 0x24c0a1403d8102 0x51c1b780c90082)) (q (w 0xf435286510d02 0x1b3407984f900fe 0x1cc415e85970342 0x2bc21785e50872) (w 0x57403481130fa2 0x44201ec1130fa2 0xc07782bd0b46 0xf63358113007a))))))) (q (q (q (q (q (q (w 0x10a400083190a15 0x10bc2f2867d0c62 0xc34025851680d3 0x16ec0d086cd0097) (w 0x20615e85970836 0x31c33d818900d1 0x193a034c63101b6 0x28434f8143002e)) (q (w 0x40c07d80690102 0x68436687d101fe 0x18c2057c4390e62 0xe441f582010002) (w 0x18841e382370026 0x68436681330172 0xf941cb80848003 0x139c000804f0a2e))) (q (q (w 0x4d41bb82bd0b62 0x68436681330172 0x21c322401389b6 0x50c34f404f817e) (w 0x400980790142 0x4d4049800d009e 0x1b343e880af0266 0x179421c87310342)) (q (w 0xd43274001885e 0x3ec03480570d32 0x433480250712 0x16ec2cb85a30b62) (w 0x68420d82bd0d9a 0x601e81130fa2 0x361c888430eb9 0xf1c23080610c41)))) (q (q (q (w 0x13c00683970c86 0x4cc1c480b90cd2 0x16c40d086cd01e6 0x408987d1057a) (w 0x17240bd4001807a 0x50a009c951014e 0x10400b802581a2 0x1a8c34188df0852)) (q (w 0x1b343e886a70d3a 0x1cc415e85970342 0x274413040358872 0xc34060869e807b) (w 0x112401b404f807a 0x6c410584d5023e 0x19f40f0848b0852 0x204189867b13a2))) (q (q (w 0x171420d85f70fa2 0x40c1f485890872 0x1a7c00b8142806f 0x40c01b80a10cfe) (w 0x1f441bb807301fe 0x10e439881a10d9a 0xe14179802880af 0x213407f810307b6)) (q (w 0x19a41c48349019a 0x1cec155804f00ae 0xd41b8858907d2 0x16ec2d185b10e62) (w 0xaf421c80a50d9a 0x44c3e881a10836 0x3c33340018002 0x4321866d0226))))) (q (q (q (q (w 0x34425d81428003 0x19e448e8079002e 0x10e436687310226 0x19243e8868f0342) (w 0xc241a8400f8002 0x10fc09684190556 0x19e448e82870876 0x3343e8868f0226)) (q (w 0x1a44346800f01de 0x492000c0010c92 0x15ac000400f8fd2 0x237c21480248003) (w 0x10e4398869d0d46 0x5e0d086cd00f2 0x271c02080d1008d 0x6843668667058e))) (q (q (w 0x10e439882bd0b2e 0xa6028800b0ce2 0x230418683a1016d 0xa433d802f058e) (w 0xaf42cb85bb0062 0x92014c41b0ce2 0x1a040a382c70082 0x165c0d086cd0052)) (q (w 0x19c421c8731057a 0x1fc005c0510016 0x26c4460402589f2 0x9400580298cfa) (w 0x2e338841b0b76 0x19b433382950ce5 0x19c400580ef0cde 0x42b584390b8a)))) (q (q (q (w 0x129a005c1130fa2 0x1e40a1806d0516 0x19e403d80ef01a2 0x1a3c34984bb123a) (w 0x1b34398800b0d1a 0x1f4408981a10872 0x96c07980d48017 0x7c42f40258312)) (q (w 0x3cc070401f8466 0xbe05c822906de 0x194006818b10cd 0x33c14880950272) (w 0x7c01784b5105a 0x362006c7d10466 0x8bc006815f0216 0x7e43fb400d8466))) (q (q (w 0x13ec143871d0056 0x1a5c33e8687061a 0x165c2dd81a10d9a 0x106c15e85b10b46) (w 0x4e407980bc8057 0x343e8801f105a 0x1cc2f08036801b 0xddc34189d1007a)) (q (w 0x5a00fc41b0bba 0xc3429e82b30516 0x10e43988429003e 0x5e20d85bb0052) (w 0x5c33d80810139 0x78401286fe802f 0x12e42af803d03d6 0x44291401f8cee)))))) (q (q (q (q (q (w 0x230445b814501a2 0x145c16382b300f2 0x16c42f2801f061a 0x1b342dd85f70b2e) (w 0xaf421780170056 0x19c400681a10836 0x400587d10226 0x10a40c381428003)) (q (w 0x15ac000400b858e 0xd2416384188003 0x19bc3368667050e 0x1e4005400d81de) (w 0x14dc2cb87310023 0x19e415e80d10872 0x4346868f123a 0x63e88113001a))) (q (q (w 0x199c33680110cdd 0x14dc0a8812b011e 0x10e439882bd0b2e 0x2a006c1130fa2) (w 0x19b433786670076 0x1cc415e85970ff2 0x4d404987d10872 0x179415e853706de)) (q (w 0x3407987d1085e 0x53406f400d8226 0xf44e381c48023 0xe5c045856b00ea) (w 0x3bc00080cd131a 0x1cc4217800d0c86 0x5e3e881130872 0x16c06d8005025d)))) (q (q (q (w 0x3400080ed0ad6 0x1600b81890fa2 0x19c404b81c50cf5 0x1f4400280ef00ea) (w 0x342b586730226 0x1cc407e8106800b 0x44c3e8856b0872 0x160008005001a)) (q (w 0xc05c86d906dd 0x6041488064801b 0x6c0b7800d096a 0x3840f580f5023a) (w 0x427c8019018e 0x140a8842f0bca 0x44c0ae87d10226 0x34400540018fa2))) (q (q (w 0x19bc33382c700f2 0xaf42cb85370cda 0x2002c4390e62 0xc05e40018ad6) (w 0x40798113000a 0x2340af40018fa2 0x2e478866e800b 0x19d433782810ccd)) (q (w 0x64018000801b 0x4d200bc659125d 0x227a00dc37d007e 0x19b4321801b0932) (w 0x7e15e853708be 0x6dc33740258002 0xa633686730c86 0x9433884390b8a))))) (q (q (q (q (w 0x12640ad402b8002 0x19cc01481690e1a 0x5c21c85c50cda 0x3bc321842f0a66) (w 0x5e000802b0006 0x187c33483c70725 0x2ac05c80bf019a 0x80c224827f061e)) (q (w 0x5a4012866f0ab6 0x13e400b866d0c86 0x19c400084390b8a 0x2ac16880a6802f) (w 0x11ec2238449032a 0x19bc2ad816911a2 0x10e42e2866d0cea 0x7c22b85cf0c86))) (q (q (w 0x5e00080170ce2 0x10bc29989b70cd9 0x7e000864301de 0x1124112828d0151) (w 0x156c0b488d108f6 0x33433686750cde 0x171432180ef0002 0xa621785330872)) (q (w 0x123c00bc01f002d 0x7b426980208057 0x2ac04980c90e4a 0x5a4226847b061e) (w 0x19cc321866f0ab6 0x179421c85c50cda 0x427c802b085e 0x25844a885c8805f)))) (q (q (q (w 0xc3c0bc80ab032a 0x5a4026853902be 0x19b4321866f0eae 0x10e42e284f9094a) (w 0x401784e7091e 0x14dc00d402f802e 0x59c0ab401b857a 0x6540c684290a56)) (q (w 0x116400d80930192 0x179421c85c506fa 0x10bc2998169043e 0x12cc0da831a8063) (w 0x7d40b387250442 0x124c33e80b30852 0x87c018806b00de 0x179429984390b8a))) (q (q (w 0xc60008169085e 0x5f40ca852d12e9 0x130c22c80930192 0x10dc21785e506fa) (w 0xd621c85c502d2 0x1a8401a806f0fb9 0x42528031028e 0x113c43685ca8063)) (q (w 0x58c3b883f9055a 0x324267841b0bde 0x1c940be83f8806f 0xdc10f81d303aa) (w 0xdf409a80930192 0x106c2f782bd0a6e 0x179429984390a6a 0xde2678697085e))))))))) (q (q (q (q (q (q (w 0xdc01dc06f04e1 0x4018869b0d3a 0xb8404c4031894a 0x4dc10385fb0802) (w 0x5423d40378136 0x4d400e803702d6 0x17dc15e853706fa 0x3a421785e5098e)) (q (w 0x106c2f784390b8a 0xdc24988ec806f 0x27c328886b0c9a 0xc432581410ca6) (w 0x4015842f0bca 0xd2018c02f002e 0x88a00dc01b0852 0x270c23d82a90026))) (q (q (w 0x19c249867d0852 0x12940b4801b00de 0x14cc21c85c509ce 0x156a009c001085e) (w 0xe4448284f70886 0x2fc3348625078e 0x14dc1be884d0172 0x421c85c5057a)) (q (w 0x4009803b0026 0x5c018802f0056 0x5f429681a88027 0x14c0e980150552) (w 0x4c321401588f6 0x29a009c11b003e 0x25b428540178552 0x14240e6827f060a)))) (q (q (q (w 0x10e42e282cb0f3e 0x1bb421c401b80be 0x6540b182dc803f 0x7c0e9837d031a) (w 0x227a00fc4390a6a 0x111c053402b8926 0x10da017c9c308f6 0x17140508539002e)) (q (w 0x11ea018c1690872 0x5e33e89c3002e 0x5a01ac30f08f5 0x5a4017401782d2) (w 0x5c24980310cde 0xd8409a80670cda 0x68436680f306de 0x4c000842f0be2))) (q (q (w 0x199a00bc643004a 0x400b806f093a 0xdd4025866a804b 0x16ec30f8671005f) (w 0x2fc15e85970836 0x68449c86cd026a 0x74c333837d0002 0xc600081a10ac2)) (q (w 0x8040af810b01a9 0xee1e383910472 0x134c26487210795 0x624102803b0ce6) (w 0x106c2f781d1003e 0x4d407985610172 0x33433481a10d9a 0x2fc30f842f0bca))))) (q (q (q (q (w 0xbc49c401f86fa 0x199c30f8671003e 0xaf42cb841b0b76 0x1b3409a8001017e) (w 0xdf4018821d0342 0x200fc66f093a 0x124400f402f81ba 0xe4a00fc017004a)) (q (w 0x7c321402581ba 0x5a00fc017092e 0xf1c0124031892e 0xaf42cb866f0c3e) (w 0x14dc42686690002 0xdf405c80bf057a 0x444f86670062 0x2b40738114804b))) (q (q (w 0x52c09081230162 0x96c1f181190c5e 0x187c022821909fe 0x3cc339866f0ce2) (w 0x106c2fb85dd0cea 0x14dc09a837d017e 0x227c3338001057a 0xc4000801f004a)) (q (w 0x5c24e80170922 0x2e43fd40178c86 0xc341b6851704e6 0x433886670cd6) (w 0x140c0e0862e803f 0x4333889f0066 0x224334401f803e 0x19c4333889f0cd6)))) (q (q (q (w 0x8a012c01f0002 0x2624447861f060a 0x199c44f86690066 0xaf42cb85370cda) (w 0x9424b801f0002 0x7e24b801f0106 0x6408e800501d5 0x4043dc862e800b)) (q (w 0x8e337800100de 0x183c2ee831105b5 0x19d41df8023008a 0x19bc0008233000a) (w 0x8c00686688047 0x7c0128233000a 0x8e3338001002e 0x94002802f02e1))) (q (q (w 0xaf42cb86670cde 0x1600f8001002e 0x53c09180e7018d 0x96c1f181190c5e) (w 0x1433a821909fe 0xcc20d80f30bee 0x227c337867306c2 0x9400f80010cce)) (q (w 0x7c00080d30046 0x7e01b847e800b 0xee2002c0050ce1 0x12440024023811a) (w 0x199c11a80a2804b 0x64416402f802e 0xa5a017c017005e 0x584391822b09ae)))))) (q (q (q (q (q (w 0x2e400e8091002a 0x6841b683610ac2 0x1d5c33a882d035a 0x1bc273866f0cda) (w 0x199c00084a5091e 0x1400b8025005e 0x62436c80c6803b 0x115c07985cf0212)) (q (w 0x4247866f06c2 0x1d5c00f402f8cce 0xbc267848f0cde 0x86c44f866d0ce6) (w 0x940008005002e 0x72c01a4005803a 0x1264002401d8392 0x133436c848c803f))) (q (q (w 0x7ac093802102b2 0x3cc07280d70012 0x9c1be81350172 0x124c27c82bd0a6e) (w 0x2ec0074025893a 0x164003815501b6 0xc7400480b506a6 0x3c407183c304f6)) (q (w 0x124c0138001046a 0x1e0028017093a 0x1c33483d5056d 0x17c24980230cd6) (w 0x7c01280630c1e 0x1e00b8001000a 0x40433487ff0c3d 0x183c003810506ea)))) (q (q (q (w 0x7c000802500c6 0x5c24e82bd0a6e 0xc6406b4007800a 0x14dc1be81350172) (w 0x2621785e5057a 0x72410186b50e8d 0x2344004805f039a 0x43c33687570586)) (q (w 0x9c0008671093a 0x115c2e7841b0bba 0x1c8a007c66f0cea 0x4a401081ad09ae) (w 0x40c06b801503d6 0xdf409a80b90122 0x158415e853709ce 0x19b433786750342))) (q (q (w 0x3c252849d0056 0x1400f80270002 0x12003c007002e 0x1b64487400f893a) (w 0x13e415e8537026a 0x5400e801a802b 0x19bc33984f90032 0x73400440158ce2)) (q (w 0xb2c00a80f90016 0x19b433887570cd6 0x10bc2f886730cde 0x402884570b9e) (w 0x14003800f0932 0x5c0028027002e 0x1ed2002c0050926 0x40c16981e50612))))) (q (q (q (q (w 0xa241cd834903f2 0x227c3398671131a 0x168c29b80cd0cce 0x1e21782bd0b62) (w 0x3f43358415116d 0x199c44f866f13ae 0x3340778003001a 0xaf42d185970c86)) (q (w 0x400280ef092e 0x140778643000e 0x4c2003c4910002 0x68428a856d00de) (w 0x140778643019a 0x1c00980f30002 0x1241cc883c800f 0x199c077857100e2))) (q (q (w 0x1f7c33a40098ce2 0x4f409f862f06ea 0x3f424b800c8017 0x32c2cc400d81de) (w 0xe9c2e0852b0b72 0xa04267839f0856 0x54c30f80550cea 0x19ac005800d0ce6)) (q (w 0xd240fc82c90012 0x4ec333889f0ce2 0x168c2cb85370862 0x3bc00082bd0b62) (w 0xb2004c491000a 0x19b433383c900f6 0x9cc182803901de 0x243368667050e)))) (q (q (q (w 0x140778001000e 0x13ba003c49d0003 0x18bc1a480fb07e2 0x402e80ef0cea) (w 0xb6403e4009800a 0x2374153841106be 0x224c07981e50dfe 0x168c3218013019a)) (q (w 0xd2400382bd0b62 0x8d4005c00501de 0x15a408b83c909f2 0x1264014400d800a) (w 0x1433880070002 0x141e48235001a 0x13e403b800a801b 0x15a408b80070002))) (q (q (w 0x11140218005001a 0x19b4338800d0ce6 0x1c001841b0bde 0xf8c4384003800a) (w 0x4ec2ce8397107a 0x3bc15e85b10b46 0x400180090022 0x8493000a)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h31 h32 h45 h55 h57 h59 h61 h79 h92 h95 h96 h97 h109 h119 h123 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
  have good : Claims4 f s2500257 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1285 u81 81) u121 121),Z2369,Z3882⟩,⟨Z399,Z1751,Z2781,Z4112⟩,⟨(R u15 Z632 15),(R u119 Z1987 119),(R Z3199 u61 61),(R u15 Z632 15)⟩,⟨(R u92 (R u82 Z1007 82) 92),(R (R Z2193 u47 47) u59 59),Z3635,(R u92 (R u82 Z1007 82) 92)⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R Z1364 u28 28) u31 31) u59 59),(R (R Z2484 u111 111) u128 128),Z3928⟩,⟨(R u65 Z446 65),(R Z1795 u97 97),(R u127 (R u119 Z2852 119) 127),Z4160⟩,⟨Z720,Z2044,(R u63 Z3272 63),Z720⟩,⟨Z1058,Z2229,Z3721,Z1058⟩⟩,⟨⟨(R u1 Z212 1),Z1453,(R Z2644 u123 123),Z4034⟩,⟨(R u15 Z519 15),Z1850,(R Z2911 u128 128),(R u15 Z519 15)⟩,⟨(R u15 Z781 15),(R u45 Z2065 45),Z3422,(R u15 Z781 15)⟩,⟨(R u82 Z1115 82),Z2256,Z3773,(R u82 Z1115 82)⟩⟩,⟨⟨(R u15 Z302 15),Z1510,Z2706,Z4061⟩,⟨(R Z560 u79 79),(R u34 Z1922 34),(R (R Z3013 u114 114) u121 121),(R Z560 u79 79)⟩,⟨Z917,(R u34 Z2131 34),Z3543,Z917⟩,⟨Z1212,(R (R (R u45 Z2302 45) u47 47) u61 61),Z3831,Z1212⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u18 Z1297 18),Z2375,Z3886⟩,⟨Z403,Z1764,Z2794,Z4120⟩,⟨(R u45 Z638 45),Z2014,Z3222,(R u45 Z638 45)⟩,⟨Z1023,Z2205,Z3642,Z1023⟩⟩,⟨⟨Z172,(R u92 Z1370 92),(R u57 Z2499 57),Z3939⟩,⟨(R u65 Z452 65),(R u34 Z1802 34),Z2872,Z4167⟩,⟨(R u15 Z725 15),Z2051,Z3323,(R u15 Z725 15)⟩,⟨Z1069,Z2233,Z3733,Z1069⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1470 u31 31) u61 61),Z2654,Z4041⟩,⟨(R u15 Z529 15),(R u45 Z1867 45),(R (R (R u57 Z2935 57) u59 59) u61 61),(R u15 Z529 15)⟩,⟨(R Z803 u32 32),(R u57 (R u45 Z2076 45) 57),Z3463,(R Z803 u32 32)⟩,⟨Z1132,Z2261,Z3793,Z1132⟩⟩,⟨⟨(R u15 Z315 15),Z1534,(R (R Z2724 u55 55) u61 61),(R (R Z4068 u32 32) u96 96)⟩,⟨(R u92 Z597 92),(R u98 Z1943 98),(R Z3092 u59 59),(R u92 Z597 92)⟩,⟨Z935,(R u98 Z2151 98),Z3575,Z935⟩,⟨(R Z1230 u96 96),(R u45 Z2332 45),Z3842,(R Z1230 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1323 82),Z2448,Z3906⟩,⟨(R u1 Z417 1),(R Z1769 u33 33),(R u127 (R u119 Z2837 119) 127),Z4137⟩,⟨(R (R Z667 u79 79) u109 109),Z2021,(R (R Z3227 u125 125) u128 128),(R (R Z667 u79 79) u109 109)⟩,⟨Z1037,(R (R Z2219 u111 111) u123 123),Z3682,Z1037⟩⟩,⟨⟨Z186,(R u92 Z1428 92),Z2594,Z3949⟩,⟨Z497,(R u98 Z1827 98),(R Z2881 u55 55),Z497⟩,⟨(R (R u15 Z746 15) u47 47),Z2055,Z3331,(R (R u15 Z746 15) u47 47)⟩,⟨(R u18 Z1081 18),Z2241,Z3739,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1495 u95 95) u125 125),(R Z2673 u50 50),Z4048⟩,⟨Z541,(R (R Z1900 u97 97) u109 109),(R u57 Z2968 57),Z541⟩,⟨Z821,(R (R (R Z2111 u97 97) u109 109) u121 121),Z3472,Z821⟩,⟨(R (R Z1153 u31 31) u55 55),Z2268,Z3806,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z323,Z1546,Z2755,(R (R Z4075 u32 32) u96 96)⟩,⟨Z613,Z1958,Z3111,Z613⟩,⟨Z952,(R u98 Z2158 98),Z3595,Z952⟩,⟨(R u57 Z1245 57),(R u45 Z2339 45),Z3861,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1332 82),(R Z2458 u47 47),Z3917⟩,⟨(R u1 Z424 1),Z1781,(R u127 (R u119 Z2846 119) 127),Z4154⟩,⟨Z681,Z2034,(R u63 Z3266 63),Z681⟩,⟨(R Z1044 u17 17),Z2224,Z3688,(R Z1044 u17 17)⟩⟩,⟨⟨(R u1 Z205 1),(R u92 Z1440 92),(R (R Z2619 u55 55) u59 59),Z3956⟩,⟨Z512,(R u98 Z1837 98),(R u119 Z2889 119),Z512⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z2059,Z3339,(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨(R u82 Z1107 82),Z2252,Z3756,(R u82 Z1107 82)⟩⟩,⟨⟨Z277,(R (R Z1499 u95 95) u125 125),Z2692,Z4054⟩,⟨Z548,(R u34 Z1910 34),Z2978,Z548⟩,⟨(R u82 Z906 82),(R u34 Z2119 34),Z3517,(R u82 Z906 82)⟩,⟨Z1182,(R u45 Z2294 45),Z3817,Z1182⟩⟩,⟨⟨(R Z347 u79 79),(R u98 Z1736 98),Z2762,Z4105⟩,⟨(R u15 Z621 15),(R (R Z1979 u47 47) u55 55),Z3177,(R u15 Z621 15)⟩,⟨Z970,Z2172,Z3613,Z970⟩,⟨(R Z1256 u17 17),Z2344,Z3874,(R Z1256 u17 17)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1286 u81 81) u121 121),Z2370,Z3883⟩,⟨Z400,Z1752,Z2787,Z4113⟩,⟨(R u45 (R u15 Z633 15) 45),(R Z2006 u111 111),(R Z3200 u61 61),(R u45 (R u15 Z633 15) 45)⟩,⟨(R u82 Z1008 82),(R (R Z2195 u47 47) u59 59),Z3637,(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1366 u28 28) u31 31) u59 59),(R (R Z2485 u111 111) u128 128),Z3931⟩,⟨(R u65 Z447 65),Z1799,(R u119 Z2855 119),Z4161⟩,⟨Z721,Z2045,Z3317,Z721⟩,⟨Z1063,Z2230,Z3722,Z1063⟩⟩,⟨⟨(R u65 Z221 65),Z1455,Z2647,(R (R Z4035 u32 32) u96 96)⟩,⟨Z522,Z1852,(R u57 Z2922 57),Z522⟩,⟨(R u15 Z782 15),(R u57 Z2067 57),Z3427,(R u15 Z782 15)⟩,⟨(R u82 Z1120 82),Z2257,Z3787,(R u82 Z1120 82)⟩⟩,⟨⟨(R u15 Z308 15),(R Z1526 u32 32),Z2710,Z4063⟩,⟨(R Z564 u79 79),(R u98 Z1932 98),(R (R Z3015 u114 114) u121 121),(R Z564 u79 79)⟩,⟨Z922,(R u34 Z2134 34),Z3559,Z922⟩,⟨Z1214,Z2329,Z3835,Z1214⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z1306 18),(R Z2376 u109 109),Z3901⟩,⟨Z404,Z1765,Z2799,Z4123⟩,⟨Z650,Z2016,(R (R Z3224 u125 125) u128 128),Z650⟩,⟨Z1025,Z2211,Z3644,Z1025⟩⟩,⟨⟨Z176,(R (R Z1393 u95 95) u123 123),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3944⟩,⟨Z455,(R u34 Z1810 34),Z2873,Z455⟩,⟨(R u15 Z726 15),Z2052,Z3325,(R u15 Z726 15)⟩,⟨(R Z1072 u81 81),Z2235,Z3735,(R Z1072 u81 81)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1471 u31 31) u61 61),Z2655,Z4044⟩,⟨(R u15 Z530 15),Z1868,(R (R (R u57 Z2938 57) u59 59) u61 61),(R u15 Z530 15)⟩,⟨Z814,(R u45 Z2077 45),Z3464,Z814⟩,⟨Z1135,Z2262,Z3799,Z1135⟩⟩,⟨⟨(R u15 Z317 15),Z1535,(R (R Z2726 u55 55) u61 61),(R (R Z4070 u32 32) u96 96)⟩,⟨(R u92 Z599 92),(R u98 Z1944 98),(R (R Z3093 u28 28) u59 59),(R u92 Z599 92)⟩,⟨Z936,(R u98 Z2152 98),Z3577,Z936⟩,⟨Z1235,(R u45 Z2333 45),Z3849,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u92 (R u82 Z1325 82) 92),Z2450,Z3912⟩,⟨(R u1 Z420 1),(R Z1770 u33 33),(R u127 (R u119 Z2840 119) 127),Z4139⟩,⟨(R (R Z668 u79 79) u109 109),Z2025,(R Z3229 u128 128),(R (R Z668 u79 79) u109 109)⟩,⟨Z1038,(R (R Z2221 u111 111) u123 123),Z3683,Z1038⟩⟩,⟨⟨(R Z190 u66 66),(R u92 Z1429 92),Z2604,Z3950⟩,⟨Z498,(R u98 Z1828 98),(R Z2883 u55 55),Z498⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z2056,Z3333,(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨(R u18 Z1083 18),Z2242,Z3741,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1496 u95 95) u125 125),Z2678,Z4049⟩,⟨Z542,(R (R Z1903 u97 97) u109 109),(R u57 Z2969 57),Z542⟩,⟨(R (R Z824 u79 79) u96 96),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3488,(R (R Z824 u79 79) u96 96)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2275,Z3808,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z329,(R Z1548 u96 96),Z2756,(R (R Z4077 u32 32) u96 96)⟩,⟨Z618,Z1962,(R u92 Z3112 92),Z618⟩,⟨Z960,(R u98 Z2160 98),Z3596,Z960⟩,⟨(R u57 Z1248 57),Z2341,Z3866,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1341,(R Z2459 u47 47),Z3918⟩,⟨(R u1 Z426 1),Z1789,(R u127 (R u119 Z2847 119) 127),Z4156⟩,⟨Z715,Z2039,(R u63 Z3267 63),Z715⟩,⟨(R Z1048 u17 17),Z2226,Z3691,(R Z1048 u17 17)⟩⟩,⟨⟨(R u1 Z206 1),(R (R u92 Z1442 92) u96 96),(R (R Z2620 u55 55) u59 59),Z3960⟩,⟨(R u15 Z513 15),(R u98 Z1838 98),(R u119 Z2891 119),(R u15 Z513 15)⟩,⟨Z777,Z2060,Z3341,Z777⟩,⟨(R u82 Z1108 82),Z2253,Z3758,(R u82 Z1108 82)⟩⟩,⟨⟨Z287,Z1500,Z2693,Z4056⟩,⟨Z554,(R u34 Z1911 34),(R Z2991 u50 50),Z554⟩,⟨(R u82 Z907 82),(R u34 Z2122 34),Z3524,(R u82 Z907 82)⟩,⟨Z1189,(R (R (R u45 Z2297 45) u47 47) u61 61),Z3823,Z1189⟩⟩,⟨⟨(R Z352 u79 79),(R u98 Z1739 98),Z2767,Z4108⟩,⟨(R u45 (R u15 Z622 15) 45),(R (R Z1982 u47 47) u55 55),Z3194,(R u45 (R u15 Z622 15) 45)⟩,⟨(R u18 Z974 18),Z2174,Z3620,(R u18 Z974 18)⟩,⟨Z1262,Z2355,Z3875,Z1262⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1288,Z2371,Z3884⟩,⟨Z401,Z1754,Z2788,Z4118⟩,⟨(R u45 (R u15 Z634 15) 45),Z2011,(R Z3201 u61 61),(R u45 (R u15 Z634 15) 45)⟩,⟨(R u92 (R u82 Z1010 82) 92),(R (R Z2196 u47 47) u59 59),Z3639,(R u92 (R u82 Z1010 82) 92)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1367 u31 31) u59 59),(R (R Z2486 u111 111) u128 128),Z3934⟩,⟨(R u65 Z449 65),(R u34 Z1800 34),Z2859,Z4163⟩,⟨Z722,Z2046,Z3318,Z722⟩,⟨Z1064,Z2231,Z3724,Z1064⟩⟩,⟨⟨(R u65 Z225 65),Z1464,Z2652,Z4038⟩,⟨(R u15 Z524 15),(R u45 Z1854 45),(R (R (R u57 Z2933 57) u59 59) u61 61),(R u15 Z524 15)⟩,⟨(R u15 Z784 15),(R u57 (R u45 Z2070 45) 57),Z3460,(R u15 Z784 15)⟩,⟨Z1126,Z2258,Z3789,Z1126⟩⟩,⟨⟨(R u15 Z309 15),Z1532,(R (R Z2721 u55 55) u61 61),Z4064⟩,⟨Z565,(R u98 Z1936 98),(R (R Z3016 u114 114) u121 121),Z565⟩,⟨Z924,(R u98 Z2145 98),Z3561,Z924⟩,⟨Z1224,(R u45 Z2330 45),Z3837,Z1224⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u92 (R u82 Z1316 82) 92),Z2435,Z3902⟩,⟨Z405,Z1766,(R Z2802 u114 114),Z4135⟩,⟨Z652,Z2019,(R (R Z3225 u125 125) u128 128),Z652⟩,⟨Z1027,(R (R Z2217 u111 111) u123 123),Z3651,Z1027⟩⟩,⟨⟨Z184,(R u92 Z1423 92),(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z3945⟩,⟨Z486,(R u34 Z1813 34),Z2879,Z486⟩,⟨(R u15 Z729 15),Z2053,Z3327,(R u15 Z729 15)⟩,⟨Z1076,Z2236,Z3737,Z1076⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1473 u31 31) u61 61),Z2656,Z4045⟩,⟨(R u15 Z531 15),(R u45 Z1872 45),Z2965,(R u15 Z531 15)⟩,⟨Z816,(R u57 (R u45 Z2083 45) 57),Z3465,Z816⟩,⟨Z1141,Z2266,Z3800,Z1141⟩⟩,⟨⟨(R u15 Z318 15),Z1536,(R Z2751 u125 125),(R (R Z4073 u32 32) u96 96)⟩,⟨Z606,(R u98 Z1948 98),(R (R Z3094 u28 28) u59 59),Z606⟩,⟨Z937,(R u98 Z2154 98),Z3579,Z937⟩,⟨(R u57 Z1239 57),(R u45 Z2335 45),Z3854,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u92 (R u82 Z1328 82) 92),Z2453,Z3913⟩,⟨(R u1 Z421 1),Z1777,(R u127 (R u119 Z2841 119) 127),Z4140⟩,⟨(R (R Z670 u79 79) u109 109),Z2028,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R (R Z670 u79 79) u109 109)⟩,⟨Z1039,(R (R Z2222 u111 111) u123 123),Z3684,Z1039⟩⟩,⟨⟨(R Z191 u66 66),(R u92 Z1430 92),(R (R Z2615 u55 55) u59 59),Z3952⟩,⟨(R Z509 u66 66),(R u98 Z1829 98),(R Z2884 u55 55),(R Z509 u66 66)⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),Z2057,Z3335,(R (R (R u15 Z748 15) u31 31) u47 47)⟩,⟨(R u18 Z1089 18),Z2247,Z3745,(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1497 u95 95) u125 125),Z2690,(R (R Z4050 u32 32) u96 96)⟩,⟨Z546,(R (R Z1904 u97 97) u109 109),(R u57 Z2971 57),Z546⟩,⟨(R (R Z826 u79 79) u96 96),(R (R (R Z2116 u97 97) u109 109) u121 121),Z3495,(R (R Z826 u79 79) u96 96)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u45 Z2283 45),Z3810,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z330,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2757,(R (R Z4078 u32 32) u96 96)⟩,⟨(R u15 Z619 15),Z1965,(R u92 Z3113 92),(R u15 Z619 15)⟩,⟨Z961,(R u98 Z2161 98),Z3598,Z961⟩,⟨(R u57 Z1251 57),Z2342,Z3868,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1355,(R Z2460 u47 47),Z3924⟩,⟨(R u65 Z437 65),Z1790,(R u127 (R u119 Z2849 119) 127),Z4157⟩,⟨Z718,Z2041,(R u63 Z3269 63),Z718⟩,⟨Z1051,Z2227,Z3718,Z1051⟩⟩,⟨⟨(R u1 Z207 1),(R (R u92 Z1446 92) u96 96),Z2623,Z4017⟩,⟨(R u15 Z517 15),(R u98 Z1839 98),Z2897,(R u15 Z517 15)⟩,⟨(R u15 Z778 15),Z2063,Z3382,(R u15 Z778 15)⟩,⟨(R u82 Z1109 82),Z2254,Z3762,(R u82 Z1109 82)⟩⟩,⟨⟨Z288,Z1507,(R Z2696 u114 114),Z4059⟩,⟨Z558,(R u34 Z1916 34),Z3003,Z558⟩,⟨(R u82 Z910 82),(R u34 Z2125 34),Z3525,(R u82 Z910 82)⟩,⟨Z1192,(R (R (R u45 Z2299 45) u47 47) u61 61),Z3826,Z1192⟩⟩,⟨⟨Z392,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2778 u50 50),Z4109⟩,⟨(R u45 Z628 45),(R (R Z1983 u47 47) u55 55),Z3195,(R u45 Z628 45)⟩,⟨(R u18 Z983 18),Z2179,Z3632,(R u18 Z983 18)⟩,⟨Z1267,Z2367,Z3880,Z1267⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u18 Z1293 18),Z2374,Z3885⟩,⟨Z402,Z1763,Z2793,Z4119⟩,⟨(R u45 Z637 45),Z2013,Z3220,(R u45 Z637 45)⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2200,Z3641,(R u92 (R u82 Z1011 82) 92)⟩⟩,⟨⟨(R u65 Z130 65),(R u92 Z1369 92),(R Z2487 u128 128),Z3936⟩,⟨(R u65 Z450 65),(R u34 Z1801 34),Z2871,Z4164⟩,⟨Z723,Z2047,Z3321,Z723⟩,⟨Z1065,Z2232,Z3726,Z1065⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1469 u31 31) u61 61),Z2653,Z4039⟩,⟨(R u15 Z525 15),(R u45 Z1866 45),(R (R (R u57 Z2934 57) u59 59) u61 61),(R u15 Z525 15)⟩,⟨(R u15 Z786 15),(R u57 Z2074 57),Z3462,(R u15 Z786 15)⟩,⟨Z1129,Z2259,Z3791,Z1129⟩⟩,⟨⟨(R u15 Z314 15),Z1533,(R (R Z2722 u55 55) u61 61),(R (R Z4067 u32 32) u96 96)⟩,⟨Z595,(R u98 Z1942 98),Z3071,Z595⟩,⟨Z926,(R u98 Z2148 98),Z3574,Z926⟩,⟨Z1227,(R u45 Z2331 45),Z3840,Z1227⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1319 82),Z2446,(R (R Z3903 u32 32) u96 96)⟩,⟨Z406,(R Z1768 u33 33),(R u127 (R u119 Z2834 119) 127),Z4136⟩,⟨(R (R Z666 u79 79) u109 109),Z2020,(R (R Z3226 u125 125) u128 128),(R (R Z666 u79 79) u109 109)⟩,⟨Z1032,(R Z2218 u111 111),Z3680,Z1032⟩⟩,⟨⟨Z185,(R u92 Z1424 92),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),(R (R Z3946 u32 32) u96 96)⟩,⟨Z489,(R u98 Z1826 98),(R Z2880 u55 55),Z489⟩,⟨(R u15 Z735 15),Z2054,Z3328,(R u15 Z735 15)⟩,⟨(R u18 Z1077 18),Z2240,Z3738,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1494 u95 95),(R Z2670 u50 50),Z4046⟩,⟨Z536,Z1888,(R u57 Z2966 57),Z536⟩,⟨Z818,Z2094,Z3467,Z818⟩,⟨(R (R Z1151 u31 31) u55 55),Z2267,Z3803,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u15 Z320 15),Z1545,Z2753,(R (R Z4074 u32 32) u96 96)⟩,⟨(R u92 Z611 92),Z1955,(R (R Z3096 u28 28) u59 59),(R u92 Z611 92)⟩,⟨Z948,(R u98 Z2157 98),Z3591,Z948⟩,⟨(R u57 Z1242 57),(R u45 Z2337 45),Z3858,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u92 (R u82 Z1329 82) 92),(R Z2456 u47 47),Z3914⟩,⟨(R u1 Z423 1),Z1780,(R u127 (R u119 Z2843 119) 127),Z4153⟩,⟨Z671,Z2031,(R u63 Z3265 63),Z671⟩,⟨Z1043,Z2223,Z3686,Z1043⟩⟩,⟨⟨Z194,(R u92 Z1436 92),(R (R Z2616 u55 55) u59 59),Z3955⟩,⟨(R Z510 u66 66),(R u98 Z1836 98),(R u119 Z2888 119),(R Z510 u66 66)⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),Z2058,Z3337,(R (R (R u15 Z749 15) u31 31) u47 47)⟩,⟨(R u82 Z1103 82),Z2250,Z3746,(R u82 Z1103 82)⟩⟩,⟨⟨Z275,(R Z1498 u125 125),Z2691,Z4053⟩,⟨Z547,(R u34 Z1906 34),(R u57 Z2972 57),Z547⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2117,Z3496,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R Z1176 u95 95),(R u45 Z2285 45),Z3813,(R Z1176 u95 95)⟩⟩,⟨⟨Z333,(R u98 Z1735 98),Z2761,Z4103⟩,⟨(R u15 Z620 15),Z1971,(R (R Z3118 u123 123) u128 128),(R u15 Z620 15)⟩,⟨(R Z966 u81 81),Z2170,Z3603,(R Z966 u81 81)⟩,⟨(R u57 Z1254 57),Z2343,Z3873,(R u57 Z1254 57)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z1363 u28 28) u31 31) u59 59),(R (R Z2482 u111 111) u128 128),(R (R Z3925 u32 32) u96 96)⟩,⟨(R u65 Z443 65),Z1792,(R u127 (R u119 Z2850 119) 127),Z4158⟩,⟨Z719,Z2042,(R u63 Z3270 63),Z719⟩,⟨Z1057,Z2228,Z3719,Z1057⟩⟩,⟨⟨(R u1 Z211 1),Z1447,(R u119 Z2626 119),(R (R Z4019 u32 32) u96 96)⟩,⟨(R u15 Z518 15),(R u98 Z1840 98),Z2898,(R u15 Z518 15)⟩,⟨(R u15 Z779 15),Z2064,Z3385,(R u15 Z779 15)⟩,⟨(R u82 Z1113 82),Z2255,Z3763,(R u82 Z1113 82)⟩⟩,⟨⟨Z300,Z1509,Z2700,Z4060⟩,⟨(R Z559 u79 79),(R u34 Z1917 34),Z3004,(R Z559 u79 79)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z2128 34),Z3540,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1211,(R (R (R u45 Z2300 45) u47 47) u61 61),Z3830,Z1211⟩⟩,⟨⟨Z395,Z1746,(R Z2779 u50 50),Z4110⟩,⟨(R u45 (R u15 Z631 15) 45),(R (R Z1984 u47 47) u55 55),(R Z3198 u61 61),(R u45 (R u15 Z631 15) 45)⟩,⟨(R u92 (R u82 Z998 82) 92),(R (R Z2191 u47 47) u59 59),Z3633,(R u92 (R u82 Z998 82) 92)⟩,⟨Z1273,Z2368,Z3881,Z1273⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
