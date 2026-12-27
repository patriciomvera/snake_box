import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2577435 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16241680498) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 127005875314855) (lf 12322848423588720623686) (lf 139104933028083)) (node (node (lf 25839664226311) (lf 16913031292) (lf 25839664226311) (lf 25839664226311)) (lf 1450033) (lf 1630359) (lf 3195173)) (node (lf 30238247673875) (lf 66524279136309) (lf 9298167940976408625308) (lf 3342697)) (node (lf 8043618171440365453450) (lf 56630151028807) (lf 1630362445917470762) (lf 128653061865496))) (node (node (node (lf 4764917767) (lf 16107552814) (lf 4764917767) (lf 4764917767)) (lf 15637749927) (lf 123709085573325) (lf 16712016057)) (node (node (lf 113810124972175) (lf 16107913306) (lf 113810124972175) (lf 113810124972175)) (lf 1466419) (lf 16711950489) (lf 3473719)) (node (lf 100615985488007) (lf 16711622809) (lf 1859683) (lf 3424633)) (node (lf 10551960966121102950414) (lf 7047028745) (lf 139104127639725) (lf 10469810204))) (node (node (node (lf 92919001325703) (lf 136351656640566) (lf 92919001325703) (lf 92919001325703)) (lf 102816082665643) (lf 8855446076609906966672) (lf 8658067553)) (node (node (lf 936845489248256140) (lf 1966181) (lf 936845489248256140) (lf 936845489248256140)) (lf 133603213598867) (lf 53332555817045) (lf 3293509)) (node (lf 32437673631771) (lf 2072763) (lf 1941733) (lf 83572547584016)) (node (lf 53328528777233) (lf 113813212455051) (lf 1925295) (lf 123155906297886))) (node (node (node (lf 13624270987) (lf 13826023502) (lf 13624270987) (lf 13624270987)) (lf 1417357) (lf 8929206032956583854226) (lf 3178765)) (node (node (lf 12013756563) (lf 138554169589866) (lf 12013756563) (lf 12013756563)) (lf 2007221) (lf 121510733455517) (lf 3244381)) (node (lf 120407194837147) (lf 1630403) (lf 66527500755017) (lf 136349106503696)) (node (lf 1482921) (lf 7315496973) (lf 133605898215603) (lf 1335363)))) (node (node (node (node (lf 1597575) (lf 16912769148) (lf 1597575) (lf 1597575)) (lf 8486322024707362447522) (lf 14027448523) (lf 139104933028053)) (node (node (lf 43433863553039) (lf 15369617486) (lf 43433863553039) (lf 43433863553039)) (lf 11879702701) (lf 1745049) (lf 3309867)) (node (lf 30238650327059) (lf 11511025036863824265240) (lf 6376087631) (lf 3244397)) (node (lf 10478164982626875817996) (lf 13893181639) (lf 15772442827) (lf 138548666662936))) (node (node (node (lf 13355786375) (lf 102266795671606) (lf 13355786375) (lf 13355786375)) (lf 12416524425) (lf 132506252353743) (lf 14020102025498824900700)) (node (node (lf 113810124955783) (lf 15033213024) (lf 113810124955783) (lf 113810124955783)) (lf 63225475784723) (lf 51133398278171) (lf 3359035)) (node (lf 6715326495144419672198) (lf 172627285393450) (lf 106994141370980030466244642) (lf 3219847)) (node (lf 10671571094) (lf 14027399305) (lf 132507057627309) (lf 16107405340))) (node (node (node (lf 900812294115631238) (lf 113262180548666) (lf 900812294115631238) (lf 900812294115631238)) (lf 129205167022219) (lf 63227623530515) (lf 3195139)) (node (node (lf 1812111379) (lf 16643981413) (lf 1812111379) (lf 1812111379)) (lf 8929061900174174208146) (lf 68725718605853) (lf 3244363)) (node (lf 50031738724379) (lf 2072757) (lf 1612345848116297798) (lf 95667175669776)) (node (lf 352291) (lf 120410416439435) (lf 1080992568866095278) (lf 128653464518686))) (node (node (node (lf 15944059559947) (lf 1876035) (lf 15944059559947) (lf 15944059559947)) (lf 26941189349391) (lf 6241820693) (lf 3424537)) (node (node (lf 1220629) (lf 136355683172466) (lf 1220629) (lf 1220629)) (lf 1396146674501828630) (lf 139103322218709) (lf 3440993)) (node (lf 120409073885339) (lf 11953940565911115726914) (lf 136905372803303) (lf 10200834072)) (node (lf 1876149) (lf 13758980237) (lf 1099011914909499570) (lf 14630469667)))) (node (node (node (node (lf 1335443) (lf 13087653934) (lf 1335443) (lf 1335443)) (lf 3825541159) (lf 113813078204559) (lf 9298276040562678857908)) (node (node (lf 25840603750407) (lf 133054732320846) (lf 25840603750407) (lf 25840603750407)) (lf 11879686289) (lf 2040009) (lf 3506479)) (node (lf 87421443301511) (lf 12416639145) (lf 53332555735073) (lf 3482023)) (node (lf 14832345237) (lf 13893165191) (lf 1941613) (lf 95667980976156))) (node (node (node (lf 11208417415) (lf 119858981978166) (lf 11208417415) (lf 11208417415)) (lf 32438747504683) (lf 132505178579089) (lf 139104664527069)) (node (node (lf 7600842271574514024582) (lf 16107962464) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 92487031319405306755432466) (lf 12765570287405265141786) (lf 3506491)) (node (lf 10330428900450345598984) (lf 12550824107) (lf 8929278099347788546210) (lf 3539325)) (node (lf 18144022470681) (lf 1663051) (lf 9298226494919463764140) (lf 10603487262))) (node (node (node (lf 1812062219) (lf 15369453626) (lf 1812062219) (lf 1812062219)) (lf 1417261) (lf 14698586323) (lf 3326211)) (node (node (lf 5570256915) (lf 128658296356966) (lf 5570256915) (lf 5570256915)) (lf 7852204085) (lf 53332555702301) (lf 3490127)) (node (lf 50029859659787) (lf 1135009372759752860) (lf 15638257831) (lf 113259361976336)) (node (lf 1400995) (lf 8634058124478159274122) (lf 64329148555347) (lf 138549069316126))) (node (node (node (lf 95117487743115) (lf 15436636262) (lf 95117487743115) (lf 95117487743115)) (lf 1360113478899384334) (lf 14295916693) (lf 3522845)) (node (lf 10182981059645553156114) (lf 100617327796375) (lf 139103322218653) (lf 3162467)) (node (lf 120407194820747) (lf 1679561) (lf 136905372803241) (lf 102264782405656)) (node (lf 56628540153895) (lf 15906611405) (lf 68727597867123) (lf 1335397)))) (node (node (node (node (lf 2617319431) (lf 11677769774) (lf 2617319431) (lf 2617319431)) (lf 7046897705) (lf 1712209) (lf 1693423836756607032)) (node (node (lf 87420906365067) (lf 14630559834) (lf 87420906365067) (lf 87420906365067)) (lf 16174686377) (lf 15101239449) (lf 3424565)) (node (lf 12282175639) (lf 12416622745) (lf 106390194929471084095471648) (lf 3309941)) (node (lf 18144022454295) (lf 5436416071) (lf 13429788191944442740780) (lf 13087506460))) (node (node (node (lf 40133852274697) (lf 126456051843126) (lf 40133852274697) (lf 40133852274697)) (lf 58827831894059) (lf 132506252353681) (lf 139104597410012)) (node (node (lf 114910844559503) (lf 15435874405) (lf 114910844559503) (lf 114910844559503)) (lf 133603213615283) (lf 120960977617050) (lf 3178821)) (node (lf 828746454143238280) (lf 102816283967642) (lf 893029) (lf 3441023)) (node (lf 53328528793625) (lf 58829174300683) (lf 1974479) (lf 102265185058846))) (node (node (node (lf 9597722763) (lf 133053390143546) (lf 9597722763) (lf 9597722763)) (lf 7315234829) (lf 16309248211) (lf 3482023)) (node (node (lf 12013707411) (lf 138553901154406) (lf 12013707411) (lf 12013707411)) (lf 16443154611) (lf 123709890977997) (lf 3359067)) (node (lf 85232590957988797898440714) (lf 581699) (lf 127008828350631) (lf 126453501706256)) (node (lf 1384611) (lf 7315497035) (lf 1666395641519685682) (lf 12215148598))) (node (node (node (lf 112710479126669) (lf 16241279043) (lf 112710479126669) (lf 112710479126669)) (lf 11879702671) (lf 16443482325) (lf 3473695)) (node (lf 954862087519248530) (lf 101167352037526) (lf 8265136760400524181660) (lf 3457383)) (node (lf 6862900449933387776138) (lf 1876173) (lf 9150666052578913616040) (lf 123155503644696)) (node (lf 56628540137479) (lf 44535523139655) (lf 68727597867093) (lf 15704809578))))) (node (node (node (node (node (lf 1138823) (lf 16643981347) (lf 1138823) (lf 1138823)) (lf 100617059360903) (lf 12322848423588720623630) (lf 136905641320629)) (node (node (lf 43431850270727) (lf 119860592590926) (lf 43431850270727) (lf 43431850270727)) (lf 26941189365777) (lf 14094483606) (lf 3309861)) (node (lf 17044108140551) (lf 31339772715033) (lf 6510338139) (lf 3391851)) (node (lf 1286173) (lf 56630151012359) (lf 1630362445917274154) (lf 16107372568))) (node (node (node (lf 9597689991) (lf 133052584837166) (lf 9597689991) (lf 9597689991)) (lf 12416589993) (lf 114912858316945) (lf 136905574121656)) (node (node (lf 96217938911371) (lf 133055537627226) (lf 96217938911371) (lf 96217938911371)) (lf 32439284441139) (lf 16711753881) (lf 3506487)) (node (lf 10671546503) (lf 9150418326558640242840) (lf 63229100089443) (lf 3449251)) (node (lf 10551960965571011592206) (lf 1646791) (lf 130307900154029) (lf 15369207836))) (node (node (node (lf 92919001391241) (lf 138550679928886) (lf 92919001391241) (lf 92919001391241)) (lf 129205167038635) (lf 8855446076609906933904) (lf 8658034785)) (node (node (lf 936845489248256136) (lf 1966309) (lf 936845489248256136) (lf 936845489248256136)) (lf 6863008549520194945170) (lf 53332555817037) (lf 3342661)) (node (lf 50029859676187) (lf 16980074669) (lf 2007269) (lf 85771570872336)) (node (lf 53328528744465) (lf 129207314784459) (lf 1892559) (lf 10604027934))) (node (node (node (lf 11476885643) (lf 14630469699) (lf 11476885643) (lf 11476885643)) (lf 1941677) (lf 1744981) (lf 3244301)) (node (node (lf 14161240211) (lf 16242311282) (lf 14161240211) (lf 14161240211)) (lf 1499191) (lf 139103053766861) (lf 3318163)) (node (lf 120407060603027) (lf 1663171) (lf 66527500754985) (lf 138548129792016)) (node (lf 1876137) (lf 14027432139) (lf 134156727894226) (lf 1597603)))) (node (node (node (node (lf 1204363) (lf 100067235512366) (lf 1204363) (lf 1204363)) (lf 8486285992611741450374) (lf 114912858267791) (lf 139104933028021)) (node (node (lf 25840603750411) (lf 126457662455886) (lf 25840603750411) (lf 25840603750411)) (lf 11879702697) (lf 1843401) (lf 3408175)) (node (lf 30238650327047) (lf 12416639157) (lf 6376087583) (lf 3309933)) (node (lf 10537361557) (lf 15503794375) (lf 15772442795) (lf 86871887822876))) (node (node (node (lf 10134610055) (lf 12214362166) (lf 10134610055) (lf 10134610055)) (lf 15637881001) (lf 123709085573265) (lf 1711438235534524524)) (node (node (lf 113811198828687) (lf 15369764960) (lf 113811198828687) (lf 113811198828687)) (lf 32439284424723) (lf 12765570287955625001034) (lf 3391803)) (node (lf 1253401) (lf 172627285393434) (lf 133606435250403) (lf 3375485)) (node (lf 10671571086) (lf 1908937) (lf 139104127393965) (lf 133051376877596))) (node (node (node (lf 900812294652502150) (lf 119859250413626) (lf 900812294652502150) (lf 900812294652502150)) (lf 6862972516324592599178) (lf 63228026183699) (lf 3227907)) (node (node (lf 3422740499) (lf 16644874360) (lf 3422740499) (lf 3422740499)) (lf 1482805) (lf 68725987057749) (lf 3342667)) (node (lf 32437673615379) (lf 1417373) (lf 1612345848116297766) (lf 100065222246416)) (node (lf 417827) (lf 129207314768011) (lf 16175145169) (lf 16107421726))) (node (node (node (lf 24740957921293) (lf 1597541) (lf 24740957921293) (lf 24740957921293)) (lf 25841409253391) (lf 1745107) (lf 3490073)) (node (node (lf 15944596496403) (lf 138554706460786) (lf 15944596496403) (lf 15944596496403)) (lf 1396146674501730326) (lf 123709890928797) (lf 3490145)) (node (lf 102815008776339) (lf 1646787) (lf 136904835915977) (lf 10939990040)) (node (lf 1026919682631073954) (lf 14832771277) (lf 1099011914909499570) (lf 14631067738)))) (node (node (node (node (lf 1597587) (lf 113261375242286) (lf 1597587) (lf 1597587)) (lf 7046766631) (lf 13893197967) (lf 2039929)) (node (node (lf 43432789794823) (lf 136353267253326) (lf 43432789794823) (lf 43432789794823)) (lf 16174686381) (lf 1646745) (lf 3522863)) (node (lf 100615985504407) (lf 12416639129) (lf 12987084341976450695248) (lf 3359091)) (node (lf 14832345229) (lf 15503777927) (lf 68726792478797) (lf 100066027552796))) (node (node (node (lf 13356032135) (lf 123157516910646) (lf 13356032135) (lf 13356032135)) (lf 58827026571307) (lf 132506252353737) (lf 16980549869)) (node (node (lf 1187857) (lf 133055940280416) (lf 1187857) (lf 1187857)) (lf 102816619602099) (lf 121510733439131) (lf 3522875)) (node (lf 10268893333) (lf 12550824091) (lf 1876069) (lf 3359103)) (node (lf 18144022470673) (lf 50033081294923) (lf 9298240007367613317292) (lf 10940039198))) (node (node (node (lf 5033287691) (lf 126456320278586) (lf 5033287691) (lf 5033287691)) (lf 3288703019) (lf 16309199059) (lf 3350935)) (node (node (lf 5570453523) (lf 16108011622) (lf 5570453523) (lf 5570453523)) (lf 11363716797751741530132) (lf 68725987057693) (lf 3162451)) (node (lf 50031738740763) (lf 1515697) (lf 128108608413863) (lf 119856431841296)) (node (lf 1466531) (lf 1679437) (lf 64329148424243) (lf 11677319203))) (node (node (node (lf 112710479093899) (lf 15705071722) (lf 112710479093899) (lf 112710479093899)) (lf 1360112928808026126) (lf 1810645) (lf 3359007)) (node (lf 86321931657363) (lf 828762948696850582) (lf 139103053717661) (lf 3309923)) (node (lf 120409073901723) (lf 1745097) (lf 132506789159081) (lf 13087473688)) (node (lf 30239724199943) (lf 14832738445) (lf 66528306159701) (lf 1876131)))) (node (node (node (node (lf 4764803079) (lf 15369355310) (lf 4764803079) (lf 4764803079)) (lf 11879653543) (lf 53331750412365) (lf 1693423836756508728)) (node (node (lf 113809185431691) (lf 15369715802) (lf 113809185431691) (lf 113809185431691)) (lf 132503030800529) (lf 16711852185) (lf 3359031)) (node (lf 100615985488019) (lf 16711622837) (lf 12987084341976450596896) (lf 3252619)) (node (lf 17044242358287) (lf 7047028807) (lf 139104396091627) (lf 113260167282716))) (node (node (node (lf 84122371432583) (lf 128655075131446) (lf 84122371432583) (lf 84122371432583)) (lf 58827026554891) (lf 8855446076609906966728) (lf 1056863)) (node (node (lf 792713258540826760) (lf 15436914790) (lf 792713258540826760) (lf 792713258540826760)) (lf 102816619585683) (lf 120960977551514) (lf 3195205)) (node (lf 1269787) (lf 1532085) (lf 958565) (lf 3473791)) (node (lf 53328528793617) (lf 99739700883462732043010058) (lf 1974447) (lf 13087522846))) (node (node (node (lf 10403029131) (lf 136351925076026) (lf 10403029131) (lf 10403029131)) (lf 1417387) (lf 14698569875) (lf 3514795)) (node (node (lf 10403111059) (lf 16108044394) (lf 10403111059) (lf 10403111059)) (lf 1515701) (lf 139103322218715) (lf 3391835)) (node (lf 87421711769747) (lf 614467) (lf 15503777959) (lf 128652524994576)) (node (lf 1417379) (lf 6241787981) (lf 1666395090623021106) (lf 12482723875))) (node (node (node (lf 918828892453707914) (lf 16241942642) (lf 918828892453707914) (lf 918828892453707914)) (lf 11745452175) (lf 14832803989) (lf 3490079)) (node (lf 954862087519273109) (lf 100617260679318) (lf 9298167940976811344028) (lf 3178857)) (node (lf 8043492070650799079562) (lf 1876181) (lf 1925227) (lf 10201374744)) (node (lf 88859811084653856798556166) (lf 44535523139599) (lf 68727597867061) (lf 1966115))))) (node (node (node (node (node (lf 1204359) (lf 16644333688) (lf 1204359) (lf 1204359)) (lf 127005875364007) (lf 12322848423588720590862) (lf 139104664576213)) (node (node (lf 25840603766799) (lf 123159127523406) (lf 25840603766799) (lf 25840603766799)) (lf 26941189333009) (lf 1843413) (lf 3326245)) (node (lf 30238650343447) (lf 66524279136297) (lf 6510338127) (lf 3457387)) (node (lf 51129237069845) (lf 12027628456416746422278) (lf 1630361895557480490) (lf 133051108442136))) (node (node (node (lf 10134560903) (lf 136351119769646) (lf 10134560903) (lf 10134560903)) (lf 11879653513) (lf 123709085573321) (lf 2072701)) (node (node (lf 113810124955787) (lf 136354072559706) (lf 113810124955787) (lf 113810124955787)) (lf 63225610018867) (lf 1117015867118911640) (lf 3522871)) (node (lf 12282224791) (lf 1531963) (lf 106993846205060452603936802) (lf 3506553)) (node (lf 87421577519247) (lf 13490512009) (lf 139104396091597) (lf 126454307012636))) (node (node (node (lf 110511187435657) (lf 12482797626) (lf 110511187435657) (lf 110511187435657)) (lf 102816082649227) (lf 1728595) (lf 3162371)) (node (node (lf 936845489248239752) (lf 16241279077) (lf 936845489248239752) (lf 936845489248239752)) (lf 8929061901273753084066) (lf 68725987057755) (lf 3211591)) (node (lf 50029725442067) (lf 16980074653) (lf 1892455) (lf 86871082516496)) (node (lf 1335331) (lf 120410282221707) (lf 1892527) (lf 15369224222))) (node (node (node (lf 13624369291) (lf 14631329882) (lf 13624369291) (lf 13624369291)) (lf 15906218125) (lf 6241820755) (lf 3178773)) (node (node (lf 14161436819) (lf 16644964472) (lf 14161436819) (lf 14161436819)) (lf 31339772698647) (lf 121510733389981) (lf 3375457)) (node (lf 102814874558603) (lf 1728707) (lf 13282128667113555558440) (lf 85772107743256)) (node (lf 1482925) (lf 14832738507) (lf 134156727894194) (lf 13825064995)))) (node (node (node (node (lf 1335435) (lf 102266258800686) (lf 1335435) (lf 1335435)) (lf 8486322021408760414342) (lf 14027448463) (lf 9150688575524852891828)) (node (node (lf 43432789794827) (lf 128656685744206) (lf 43432789794827) (lf 43432789794827)) (lf 11879702673) (lf 2040033) (lf 3440943)) (node (lf 87421443301523) (lf 101717107974297) (lf 6375989279) (lf 3342701)) (node (lf 14832345243) (lf 13490512007) (lf 15772246187) (lf 10469269532))) (node (node (node (lf 11208351879) (lf 13087719478) (lf 11208351879) (lf 11208351879)) (lf 15637749897) (lf 132506252353741) (lf 1711438235534524508)) (node (node (lf 7600770206283894702214) (lf 126458870415456) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 63225878470707) (lf 12765570287955625000986) (lf 3440955)) (node (lf 31338296188951) (lf 172627285327898) (lf 8634112179769926238370) (lf 3391869)) (node (lf 10671538318) (lf 1646729) (lf 9298240007368016167084) (lf 136349911810076))) (node (node (node (lf 1138699) (lf 123157785346106) (lf 1138699) (lf 1138699)) (lf 8633859947400709554314) (lf 12470404363979179180050) (lf 3260675)) (node (node (lf 5570224147) (lf 16912449637) (lf 5570224147) (lf 5570224147)) (lf 3825639475) (lf 53332555767837) (lf 3359055)) (node (lf 50029859659795) (lf 2072749) (lf 1612345298024710182) (lf 102264245534736)) (node (lf 811043) (lf 8634004080183119200394) (lf 1085497268139327664) (lf 133051511095326))) (node (node (node (lf 9887797121270329483274) (lf 1876163) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 1360113478899417126) (lf 14832804051) (lf 3244315)) (node (node (lf 29139004497941) (lf 138555109113976) (lf 29139004497941) (lf 29139004497941)) (lf 1396146124410372118) (lf 139103322218701) (lf 3514795)) (node (lf 120407194820755) (lf 1679555) (lf 136904835915945) (lf 95667712540696)) (node (lf 1368103) (lf 15906513101) (lf 133605831098546) (lf 15033172003)))) (node (node (node (node (lf 873787397950750854) (lf 119858445107246) (lf 873787397950750854) (lf 873787397950750854)) (lf 3825606697) (lf 13893165199) (lf 1693423836756607080)) (node (node (lf 43433863536647) (lf 138552290541646) (lf 43433863536647) (lf 43433863536647)) (lf 132503030833297) (lf 2039961) (lf 3178801)) (node (lf 10671562903) (lf 16711622839) (lf 12986944728738600452128) (lf 3391859)) (node (lf 990878240020267148) (lf 8486430125394151096454) (lf 68726792478765) (lf 102265050841116))) (node (node (node (lf 7305658333200028598407) (lf 12214640694) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 58827831877675) (lf 123709085524113) (lf 16980549853)) (node (node (lf 114908697059469) (lf 136354475212896) (lf 114908697059469) (lf 114908697059469)) (lf 133602945179827) (lf 120960977617098) (lf 3350935)) (node (lf 10268893321) (lf 12550758555) (lf 827491) (lf 3383707)) (node (lf 53328528793629) (lf 58829174317131) (lf 1974507) (lf 95668115193886))) (node (node (node (lf 2885902347) (lf 128655343566906) (lf 2885902347) (lf 2885902347)) (lf 7315234859) (lf 14295916691) (lf 3416479)) (node (node (lf 10134659219) (lf 133056342933606) (lf 10134659219) (lf 10134659219)) (lf 12416622771) (lf 105181121517887267174711324) (lf 3277139)) (node (lf 50031738707987) (lf 1507504) (lf 15504007367) (lf 123154966773776)) (node (lf 1859747) (lf 5436448843) (lf 1666395641519816786) (lf 11678277678))) (node (node (node (lf 112711552835723) (lf 1966147) (lf 112711552835723) (lf 112711552835723)) (lf 11879702699) (lf 2007253) (lf 3408159)) (node (lf 99516339658901) (lf 101167352135846) (lf 139103053652125) (lf 3342691)) (node (lf 120409073868947) (lf 1876169) (lf 8855486620552901755048) (lf 113259898847256)) (node (lf 56628540203047) (lf 8707854109071898132620) (lf 66528306159669) (lf 15436374118)))) (node (node (node (node (lf 2617368583) (lf 126455514972206) (lf 2617368583) (lf 2617368583)) (lf 12416524455) (lf 53331750412361) (lf 16712114409)) (node (node (lf 87420906365063) (lf 126458467762266) (lf 87420906365063) (lf 87420906365063)) (lf 16174686353) (lf 16711950537) (lf 3408183)) (node (lf 10671546515) (lf 12416524441) (lf 15101305041) (lf 3375481)) (node (lf 10551960966121102983190) (lf 7047094345) (lf 132507057873101) (lf 119857237147676))) (node (node (node (lf 92918464454791) (lf 16107618358) (lf 92918464454791) (lf 92918464454791)) (lf 58827831861259) (lf 8265082710607389065360) (lf 25636634718)) (node (node (lf 936828446616682632) (lf 15704342629) (lf 936828446616682632) (lf 936828446616682632)) (lf 133603213631667) (lf 120410617757850) (lf 3227973)) (node (lf 17044376608787) (lf 1532077) (lf 1876195) (lf 3506559)) (node (lf 18143888220177) (lf 99740291233316286277107722) (lf 1925351) (lf 113260301500446))) (node (node (node (lf 10403045515) (lf 138550948364346) (lf 10403045515) (lf 10403045515)) (lf 1450157) (lf 16309182611) (lf 3547567)) (node (node (lf 12013723795) (lf 133056611369066) (lf 12013723795) (lf 12013723795)) (lf 16443187381) (lf 123709890977949) (lf 3490139)) (node (lf 87421711769739) (lf 680003) (lf 1044962122311188646) (lf 16107307024)) (node (lf 1482915) (lf 7315529805) (lf 134706483716275) (lf 12483584058))) (node (node (node (lf 1171471) (lf 16643981379) (lf 1171471) (lf 1171471)) (lf 11745419407) (lf 1728711) (lf 3522847)) (node (lf 1237015) (lf 1515577) (lf 9298167940976811278492) (lf 3211625)) (node (lf 8043618172539944263826) (lf 1026937276964864194) (lf 59930564976683) (lf 15369175064)) (node (lf 100617059377319) (lf 44535523106831) (lf 112434676543674628493180980) (lf 1966243))))) (node (node (node (node (node (lf 1335431) (lf 16912449571) (lf 1335431) (lf 1335431)) (lf 127005875298439) (lf 12322848423038629232654) (lf 139104664576181)) (node (node (lf 43432789811215) (lf 13825253454) (lf 43432789811215) (lf 43432789811215)) (lf 1369121227708629008) (lf 2040021) (lf 3211559)) (node (lf 30238247673863) (lf 66524279136281) (lf 6510338079) (lf 3178861)) (node (lf 10478164982626875818004) (lf 12027736542807803314182) (lf 130307900137643) (lf 136349643374616))) (node (node (node (lf 11208302727) (lf 138550143057966) (lf 11208302727) (lf 11208302727)) (lf 15637815465) (lf 114912858284177) (lf 68727329366109)) (node (node (lf 96217938911367) (lf 138553095848026) (lf 96217938911367) (lf 96217938911367)) (lf 63225878454323) (lf 1794139) (lf 3211577)) (node (lf 12282159239) (lf 32439015923739) (lf 106994141352965631956762658) (lf 3187075)) (node (lf 87421510402190) (lf 1712329) (lf 139104396091565) (lf 128653330300956))) (node (node (node (lf 110512261177481) (lf 13087752250) (lf 110512261177481) (lf 110512261177481)) (lf 129205167055019) (lf 63228026200147) (lf 3187075)) (node (node (lf 1204243) (lf 16242221170) (lf 1204243) (lf 1204243)) (lf 8929043885775664726162) (lf 53332555816989) (lf 3162443)) (node (lf 32437539397643) (lf 1482909) (lf 57731273482311) (lf 10939924496)) (node (lf 319523) (lf 129207314800843) (lf 1695919) (lf 126454441230366))) (node (node (node (lf 13624500363) (lf 15033983072) (lf 13624500363) (lf 13624500363)) (lf 1433647) (lf 7852433491) (lf 3375385)) (node (node (lf 7748434236364146507923) (lf 16913399932) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1396146674501828646) (lf 139103053766813) (lf 3408225)) (node (lf 120407060603019) (lf 1859779) (lf 13282196222757233557544) (lf 86871619387416)) (node (lf 1876141) (lf 15906480331) (lf 134156727763122) (lf 13825761358)))) (node (node (node (node (lf 1597579) (lf 11677491246) (lf 1597579) (lf 1597579)) (lf 1384489) (lf 13893198023) (lf 9298262528114529304756)) (node (node (lf 43433863536651) (lf 16107814990) (lf 43433863536651) (lf 43433863536651)) (lf 16174686383) (lf 1843353) (lf 3457327)) (node (lf 10268893331) (lf 136901614297269) (lf 1843297) (lf 3285391)) (node (lf 10537312397) (lf 15503843527) (lf 1062978719843958954) (lf 10940022812))) (node (node (node (lf 13355835527) (lf 113261912113206) (lf 13355835527) (lf 13355835527)) (lf 1400875) (lf 123709085556881) (lf 1711438235534458972)) (node (node (lf 7600842263877932630150) (lf 128657893703776) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 63225610002451) (lf 12765570287955624935450) (lf 3473723)) (node (lf 10330428900450345598996) (lf 1414162721943142426) (lf 8929260084949279064226) (lf 3416479)) (node (lf 87421510402190) (lf 15638012041) (lf 8855504637150434525356) (lf 138548935098396))) (node (node (node (lf 2885787659) (lf 12483076154) (lf 2885787659) (lf 2885787659)) (lf 8633913990596238000266) (lf 12470512450370236071954) (lf 3293443)) (node (node (lf 3422773267) (lf 16913309820) (lf 3422773267) (lf 3422773267)) (lf 7852171315) (lf 68725987057741) (lf 3457359)) (node (lf 32437673615371) (lf 2072733) (lf 15638257891) (lf 13087408144)) (node (lf 1368227) (lf 8634058123378647646346) (lf 1990771) (lf 136350046027806))) (node (node (node (lf 86321394720907) (lf 15435874371) (lf 86321394720907) (lf 86321394720907)) (lf 1360113478899417102) (lf 16443416787) (lf 3490077)) (node (lf 46731190542357) (lf 101717107957911) (lf 123709890863261) (lf 3539297)) (node (lf 102815008776331) (lf 1745091) (lf 136905372803273) (lf 100065759117336)) (node (lf 30239724216359) (lf 14027432077) (lf 2007157) (lf 15033720928)))) (node (node (node (node (lf 1105927) (lf 123156980039726) (lf 1105927) (lf 1105927)) (lf 7046832169) (lf 936862535504150670) (lf 13872528070710125199416)) (node (node (lf 43433863667727) (lf 123159932829786) (lf 43433863667727) (lf 43433863667727)) (lf 11879653521) (lf 16711950549) (lf 3309875)) (node (lf 10268893319) (lf 136901614297257) (lf 12987084341976450695200) (lf 3424627)) (node (lf 1302559) (lf 1646665) (lf 13429720636300764741676) (lf 10469531676))) (node (node (node (lf 13745036271623) (lf 15369420854) (lf 13745036271623) (lf 13745036271623)) (lf 32438747488267) (lf 132505178546321) (lf 16980484317)) (node (node (lf 97316511015049) (lf 138553498501216) (lf 97316511015049) (lf 97316511015049)) (lf 102816485367955) (lf 990912328639266970) (lf 3547567)) (node (lf 12416393353) (lf 102816351084699) (lf 860261) (lf 3408255)) (node (lf 18144022437905) (lf 58829979639883) (lf 1974503) (lf 100066161770526))) (node (node (node (lf 5033385995) (lf 16107651130) (lf 5033385995) (lf 5033385995)) (lf 7315267629) (lf 133605361361107) (lf 3449251)) (node (node (lf 10403094675) (lf 136354877866086) (lf 10403094675) (lf 10403094675)) (lf 1482931) (lf 123709890978005) (lf 3342675)) (node (lf 50031738707979) (lf 1597507) (lf 15504007335) (lf 15369109520)) (node (lf 10773348927599370633250) (lf 6241755211) (lf 1666395641519816754) (lf 12214255651))) (node (node (node (lf 95118293082253) (lf 1966275) (lf 95118293082253) (lf 95118293082253)) (lf 11879702695) (lf 1745045) (lf 3440927)) (node (lf 954862087250813074) (lf 101167352135830) (lf 9298167940976811344076) (lf 3424615)) (node (lf 120409073868939) (lf 1745101) (lf 9150634525732254580904) (lf 119856968712216)) (node (lf 56628003266567) (lf 1695823) (lf 68727329415221) (lf 15704342563)))) (node (node (node (node (lf 4764852231) (lf 128654538260526) (lf 4764852231) (lf 4764852231)) (lf 11342766217) (lf 53331750412305) (lf 16712114361)) (node (node (lf 96217938927759) (lf 128657491050586) (lf 96217938927759) (lf 96217938927759)) (lf 8855234388183685070992) (lf 15101141145) (lf 3424567)) (node (lf 12282159251) (lf 16711622825) (lf 15101296848) (lf 3408249)) (node (lf 10551960966121102983182) (lf 5436416009) (lf 139104127639757) (lf 123155772080156))) (node (node (node (lf 110510650499207) (lf 133053121708086) (lf 110510650499207) (lf 110510650499207)) (lf 90068884532266470469812234) (lf 8855378520966094717072) (lf 8658067577)) (node (node (lf 7674638247921714299016) (lf 15705350250) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 133602945163411) (lf 1810525) (lf 3260741)) (node (lf 17044376608779) (lf 1532061) (lf 1908965) (lf 3539327)) (node (lf 53328528777241) (lf 120410416455883) (lf 1925327) (lf 119857371365406))) (node (node (node (lf 11476787339) (lf 13825065027) (lf 11476787339) (lf 11476787339)) (lf 11879686285) (lf 133605361344659) (lf 3383707)) (node (node (lf 14161207443) (lf 136355146301546) (lf 14161207443) (lf 14161207443)) (lf 1482901) (lf 139103053766869) (lf 3539291)) (node (lf 102815008792731) (lf 811075) (lf 1908841) (lf 133050571571216)) (node (lf 1417385) (lf 7315628109) (lf 134706483585203) (lf 1597475))) (node (node (node (lf 25839664226315) (lf 16644595832) (lf 25839664226315) (lf 25839664226315)) (lf 792729753094504590) (lf 1728663) (lf 3178789)) (node (lf 17044108140563) (lf 31339772813337) (lf 9298154428528259072156) (lf 3309929)) (node (lf 8043618172539944263818) (lf 1630279) (lf 1630362445917470794) (lf 126454038577176)) (node (lf 100616656707719) (lf 43435743043599) (lf 112434676557187076642734132) (lf 16241279011))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x19ca477c3a706f9 0x1c8c34646738e6a 0x23ce391872091e3 0x129247ac1531099) (w 0x124c1be48f7874e 0x1c8439186e891f3 0x22740a988528e43 0x23f633986e491f7)) (q (w 0x1ccc31e48ff8342 0x1cd439949018cbe 0x240e31e86e50e67 0x1cd435449058a36) (w 0x1b0437186828d53 0x1be2483c36903ae 0x24262a686f98cb2 0x1c72485c21d05ed))) (q (q (w 0x243631e87338e66 0x12d2487c3c70969 0xf8c477491188b2 0x108c213837c9227) (w 0x109e07085ec8847 0x9b233ec65d0cf9 0x131c3d4491583ea 0x1cf431e49179142)) (q (w 0x246e33d865b1233 0x247634787110cf1 0x1efa48fc153033d 0x1f02490c5030a0e) (w 0x248649088970a16 0x52491c23904dd 0x6ba492c1d30582 0xb743084927824a)))) (q (q (q (w 0xcc1c5820a85bb 0x24ae48e819e9253 0x244a496c2d50585 0x12ec25c851f08d6) (w 0x24c630085e6925f 0x6a2499c31903d5 0x4540d64935822a 0x24e649a87b4926f)) (q (w 0x1f4249dc0a30029 0x1bb4375493d869e 0x1b3e38886ce8dd7 0x1284465493f8e76) (w 0x250e14c83549283 0x1a7a368c6ed0da1 0x1cd436c49458cae 0x1ac24a3c6e50db3))) (q (q (w 0x1cbc35549498cb6 0x1b724a6c6751297 0x1fac00a49499292 0x220400a47eb90ca) (w 0x219c00a494f9012 0x1f7400a47ef8fde 0x56c0ae87dd908e 0x254e12e835092a3)) (q (w 0x1ce431e495586aa 0x147a32bc6570e73 0x12641be84ed0842 0x13a41be4957893e) (w 0xc74499495989da 0x138c1df84ba9267 0x23e624488f892b7 0x25763f580a51105))))) (q (q (q (q (w 0x221232cc6590d1d 0x5f24afc7ef014a 0xdf20bec17f0016 0x4c0bc417f8842) (w 0x1fcc00a4961801e 0x5c400a496386fa 0xd9425a496582da 0xa84195496786c6)) (q (w 0xbac32d86a292d3 0x150c31c496b8cf6 0x12d4489896d8a82 0x19da4b7c4db0a3e) (w 0xfb431c4971928a 0x25d61be860d12e7 0x25de41687d90029 0x18f434787110e75))) (q (q (w 0x1a4a4bcc2710d1f 0x138c1be46938cba 0x1cb6397872c92f7 0x6aa4bec65b0cf5) (w 0x26060b7897f814a 0x24ba4c1c28903d5 0xcf4499498592da 0x24ce41488370fb2)) (q (w 0x1f6441789810029 0x196c3484987905a 0xda24c4c67b04e2 0x20240f5498b8d72) (w 0x194c3424809919e 0xf2425d465383ae 0x263605181aa8d0b 0x5ac4c7c10d0351)))) (q (q (q (w 0x260e14589829323 0x264e29e85430bc9 0x26560e781d305f5 0x5cc0b7816b0fd5) (w 0x5bc05181ae932f 0xd841b284829333 0x5bc0b580149337 0x267e05581ae933b)) (q (w 0xbdc02e80e10029 0x268609281ad0352 0xcac4d1c94b0d39 0x18042f249a585da) (w 0x6ac08e893a934f 0x5b40d4493b8352 0x1b9439a86cc9353 0x1b6a4d5c4050d9b))) (q (q (w 0x18fc3e849ad8e5e 0x19e63678678935f 0x26c6320863f1169 0x26ce3e086430f9d) (w 0x26d641986431081 0x147a478c8f10d3d 0x74c17a49b787ca 0xb5c17a49b9839e)) (q (w 0x260e4dc898304ee 0x12d24dcc18b01f1 0x143444949bb8792 0x204400a49bd8f9e) (w 0x265400a49bf8faa 0x1f9c00a49c19336 0x148c3e447e790c2 0x6524e2c7cd1387)))))) (q (q (q (q (q (w 0x50c44b49c789ca 0x190c46b49c98f3e 0x150c2f149cb915a 0x24740d049cd8a7a) (w 0x73c10549cf84e2 0x19ec376873c8417 0x1cf648d81a08cf7 0x2746458864311c9)) (q (w 0x274e29f85430c45 0x1e7c45b84c9112d 0x15041f685b293ab 0x276611c832c93af) (w 0x276e0ef81e50645 0x1ab438bc7230e2d 0x1c4e39a871293bb 0x5239ac3910069))) (q (q (w 0x7d444e49df8152 0xb6c1a849e19062 0x2796354871c93c7 0x279e091811d0029) (w 0x1c7a4f4c5410b61 0x23c4173471f8e5a 0x23c413949eb84e6 0xab411c89ea93db)) (q (w 0x2214284889693d7 0x27c6393864493df 0x27ce0eb80010cfe 0x1f3a4fac2330476) (w 0x1cbc38a49f78be2 0x1c4e389871c93f3 0x4e24fdc23904e5 0x11dc07c49fd816e)))) (q (q (q (w 0x27fe1d6804888ef 0x24fbc9f70fa1 0x1762322c6470c8a 0x268c17646478be2) (w 0x280e0b687ee9403 0x1aac502c72f0d15 0x28262368500940f 0xd42104c1cf0411)) (q (w 0x2092505c1df03c2 0x2242506c85b0472 0x20ba507c8b30a0a 0x12e2508c8330a0a) (w 0x14144414a1382e6 0xcba4f7c9ef0a06 0x7d41394a15855a 0x197632e86b2942f))) (q (q (w 0x1862359c731142a 0x3f40d74a19860e 0x28760fa854c9437 0x14be0ea853d0a5d) (w 0x6b250fc6a90e55 0xce44264a218152 0x18aa511c2a1055a 0x48c3f74a258b22)) (q (w 0x28a60b68171144f 0x28ae28285070f79 0x28ac442850d0f81 0x28b62f786389457) (w 0x1eda517c9a305cd 0x6aa518c8330a0e 0x28d60318a3380be 0x12d426fc4df12f5))))) (q (q (q (q (w 0x28de06f81a892f7 0x1c5251cc1f513d5 0x16445164715940a 0x5d425c4a058baa) (w 0x1c1638887049477 0xb8430647118d5e 0xab41954a3d8c72 0x290611c8582947f)) (q (w 0x1c462c187110659 0x1a74381c72f0e05 0x1fbc28287e69487 0x1954355832c948b) (w 0x1aae32e83288cab 0x1f6450880a513bd 0x140c4ae47d9905a 0x27bc1fb80a912be))) (q (q (w 0x277e0fa82e692bb 0x5ac42585031099 0x140c44e4a4782da 0xd9425e4a49915a) (w 0x14144454a4b86c6 0x293e50b8a4d915a 0x1ae4369c7270da5 0x1b1e39386c694a3)) (q (w 0x26fa529c5f11129 0x31252ac0a90156 0xa8417b4a57875a 0x296e242837c94b3) (w 0x12f252ec4830712 0x1c8c37b4a5f88b2 0x242e485820a8def 0x120a530c4d906f9)))) (q (q (q (w 0xdf2531c0310066 0xfac1d38a6588e6 0xb4019841694cf 0x29ae1df837c94d3) (w 0xdf2536c16d035d 0xdf2537c475075a 0x120a538c4850916 0x12741be4a738722)) (q (w 0x1c4e389861894eb 0x105c53bc42114e1 0x298626b8a6094f3 0x15fa53dc0e30351) (w 0x1c142c14a05940a 0x5fe212817e8b07 0x21c2212c26313ad 0x16e443b49d783ea))) (q (q (w 0x29fe10e820a94fb 0x52485c90b05f5 0xd523b5c7730ed6 0x1ff400a4a818502) (w 0x2a0e2dc8a7d0ffb 0x4743f585090fce 0x105c461817e950b 0x6ac0328481090a)) (q (w 0x2a1e00785b9014a 0x2a2644485091135 0x9bc545c6550d15 0x14244504a8d8472) (w 0x2a4616d8354951f 0x2a4e0f081e5053e 0x10b4547ca8f111d 0x2a1c544837d152b))))))) (q (q (q (q (q (q (w 0x122c542800f090a 0xa5c02580bc952f 0xbaa54cc0990182 0x8e40fa8a1711e2) (w 0x205444f889d0112 0x22842dd85b50b6e 0x27c435c4a9b8a12 0xdc35cc3690002)) (q (w 0x4c407780eb0072 0x197c3338037825e 0xce415082e90d36 0x212c4cb81ab00be) (w 0xc1c3a981bd1536 0x20c43bb879d114a 0x142443188990fd2 0x6f401b4039809a))) (q (q (w 0x17c42f38890806f 0xba430c82a10bde 0x197c32d869b0e4a 0xc1c01b86670cd6) (w 0x1d44449879b112a 0x217c443882f0eea 0xfcc54c80390fca 0x2a5c28f895909de)) (q (w 0x1214245837d07a6 0x49407e863b091a 0x2a24026800f022a 0xb0a01bca85150e) (w 0x1704296403985ae 0xaac4f940ef8b8a 0xb84308465b8546 0x1424452465f8c6a)))) (q (q (q (w 0xe42f2469b9126 0x1c9649d80ef133a 0x29c201bc47f006d 0x76400a485f9336) (w 0xb6c19180e31277 0x9e41ca83550906 0x10bc057848f0b8a 0x10341d38a8910be)) (q (w 0x1c92206c05d1336 0xb74071846103b2 0xd5424182db0646 0x6a42e28279072a) (w 0x14243f341d99336 0x287c19442798fd6 0x17c415682390c5a 0x2054425889f114e))) (q (q (w 0x1c9631d88311146 0x17c411c86b30c59 0x204c44688951092 0x1c94284882f1122) (w 0x120c2f383950b7a 0x38c0b580e10cbe 0x1a6c4ac81d904f2 0x4ec4cd863b1512)) (q (w 0x147c23984bf00ba 0x6a4206848b091e 0x1ff20ecc037035a 0x16e420a848301c6) (w 0x6a402e899b03b2 0x82a0ecc037035a 0x120c17d855b04fa 0x268407180e10622))))) (q (q (q (q (w 0x1744cd89c1132a 0x76213ec1ad0352 0xde01b827d091a 0xe9c246897506a1) (w 0x76c0ee87f30a3e 0x5cc0b089650966 0x766228845906ca 0x276c13ec25d06a9)) (q (w 0x10cc1be440d86a2 0x1ace0f48a930d37 0xdc0ec847f0351 0x1c9604c81aa83b3) (w 0x6a40d5806113cd 0x29c43f98965097a 0x279419547f389b2 0x21ec2f882ad0c32))) (q (q (w 0x211c01c83070bce 0x5cc41687730cbe 0x12f409281150276 0x21b44cd887f1102) (w 0x1fcc00987e306c6 0x123431d84d709b6 0x258a3f9c03703b2 0x1940b683a7090a)) (q (w 0x12d425c851f07c6 0xdc0ec87f312ce 0x103416482fa806f 0x29c4359896d03b3) (w 0x762359c48f091a 0xde42168a9312ea 0x1164259851f0d66 0x11ac0d4817302c2)))) (q (q (q (w 0x766245848f091a 0x2a245388a950a3d 0xb404e848303b2 0x140038009014e) (w 0x48c0d680a9005e 0xccc2f246b3806e 0x2a3c2da85b70a5a 0x13bc0c08a890cbe)) (q (w 0x2a242308a710d66 0x120c235848d03b2 0x29c016809d005e 0x48c0d681a90152) (w 0xc00280070012 0x16bc31c4037806e 0x26da0ecc37d08ea 0x10262df83cf0812))) (q (q (w 0x152c17e855f0c45 0x36c0d646b385d6 0x244c28f47f38356 0x259615e833892c7) (w 0x18e24bac3a70a3d 0x14f4296499588ea 0x78c023837c8a5b 0x223428288ae808f)) (q (w 0x13ec1bb84fc933b 0x13f605281ac89f7 0x268627183c30975 0x120a4dbc4790bc5) (w 0x23f428b49e58746 0x4ec25f89f1833a 0xf9425c4a85896a 0xaf42f64a87897a)))))) (q (q (q (q (q (w 0x1cbe3978674951f 0x147a54ac48d11c9 0x1ccc30c4a97885e 0x2a6e2f887338c7a) (w 0x1cda54ec9030a2d 0x18f42558a9f935a 0x12d403283cc8957 0x25c40d04aa18972)) (q (w 0x177c3064aa385d2 0xfc42d84aa585b2 0x161419385da8b63 0xa41d2804a954f) (w 0x2aa60a9819c874b 0xdf236dc72f0db5 0x29d2397c49f0932 0x10b434d4a75892e))) (q (q (w 0xedc0a184ae8d37 0x67c47e851a9557 0x67247ec087083e 0x6cc3b24aad8282) (w 0x8c0254aaf8e82 0x120a558c0c50182 0x1314257438f871e 0x12b44a385169567)) (q (w 0x18f433d819e928f 0x2ad615e85e48cf7 0x1a7a55bc1610355 0x69a32bc2e90cae) (w 0x246c0ce41a78132 0x2ae620e851a8d3f 0x82a55dc29706a9 0x6e43b64abd8436)))) (q (q (q (w 0x1cde39b863c957f 0x1e42560c4d31539 0x13142638827068a 0x2b0e2628a9c868b) (w 0xd52361c6c306d1 0x2940d74ac58452 0x2b2632e873e958f 0x1a92565c63d065e)) (q (w 0xc1c32b46a58d6e 0x2b3e17e8354959b 0xbb2568c22b06a9 0xc41054ad38d4a) (w 0xbd256ac2f505ee 0xad42f24ad78622 0x1af41b44ad98c06 0x2b6e11383548d7b))) (q (q (w 0x140c26289030a25 0x2b7e300863895bb 0x43c55fcabf0f69 0x20443ea801513ce) (w 0x279e0a9832e8fab 0x2b861e184d90969 0x12ba571c2210ae9 0x4642524ae582a6)) (q (w 0x1b041b44ae78906 0x2ba61e184b48d83 0x178c2f682d90c21 0x2436486861a95d7) (w 0x84c2b34aed860e 0x2082109c5490a9a 0x29441b44aef8b6a 0x26ae4d5851a94a3))))) (q (q (q (q (w 0x1b72578c29d0e91 0x11cc25a46dd8dda 0x2bd60bb84bc95e7 0xcac564cac90c79) (w 0x2be6274863895ef 0x12fc2628639104d 0x2bf6481851895f7 0x2a7e31e8a9f0959)) (q (w 0x18e257fc4730a3d 0x1740d64b0192b2 0x21c39e4b038352 0x2c1e2468824960b) (w 0x67a49fc93f0c79 0xd9c2974b09810e 0x14b60ea852c8a5f 0x1832164c1d30591))) (q (q (w 0x150c307460d8a86 0x14c60ea85308c1f 0x1182163c1d3058d 0x744125446186ca) (w 0x93e0e8824e8497 0x832126c1d10499 0xd841ca420d839e 0xb160e982c4872b)) (q (w 0xb72161c1d30585 0x150c30842dd8a86 0xf3e1b183ce8c23 0xf322d7c5410b5d) (w 0xd8c1e843cd86c6 0x244e1b1891287a3 0x15e22bac53f0ae9 0x15042d945798a7e)))) (q (q (q (w 0x16b62a085ac8b67 0x24b22bbc53f0aed 0x2574490492d83a6 0x25760528a549243) (w 0x3ba52ac54314dd 0x150c55240ef83aa 0x197e23c865e94df 0x1592494c1cf1251)) (q (w 0x14ec2fe45658a6e 0xe1e1ac83868bfb 0xeea1dec35b0779 0x72411f435b86b6) (w 0xeee29b8566847f 0xac22b3c53b0bfd 0x14e42cc42b18396 0x165e29c85968b33))) (q (q (w 0x113a226c35d0899 0x71c0fd444f86ba 0xe161ac838483f7 0x1492293c1cd0a4d) (w 0x7342944525839a 0x17fe18989328a53 0x28c2499c6431431 0x142c55447d98fb2)) (q (w 0x28c62818ab29433 0x258a01cc1d30071 0x266c52e496386c6 0x27d60e489f494bb) (w 0x2b0a47ec50d11f9 0x140c4a34aa58a06 0x2aa60db8a18928f 0x2327c64f0001)))))))) (q (q (q (q (q (q (q (w 0x192400046518ca2 0x192e32580008c93 0x75a000c64d0001 0x1a040eb464d8cfe) (w 0x75e34181d68cff 0xda2169c69905a5 0x1afc1b446818d76 0x1a0e39f863c86d3)) (q (w 0x19a231ec73b0c79 0x1c8c16946698e46 0x19ae376866a85a7 0x19c2337c6ed0cdd) (w 0x1c9c37846718d6e 0x192639486488d33 0x1a0233fc7290cfd 0x1c6c32546818e52))) (q (q (w 0x1ade38d86bc8c97 0xda2000c70f0001 0x1b8c32743698e1e 0x1aee37186c08c9f) (w 0x52328c6b50ca1 0x77400a41cf839e 0x7560ea801483bb 0x520e2c1c50029)) (q (w 0x74c00a41d183a2 0x76e0ed801483a7 0x5235ac7e10029 0x1ecc00a46bd8fe2) (w 0x1b063fa80148d7f 0x52371c8010029 0x201400a46ed8f1e 0x1c3e3fc80148de3)))) (q (q (q (w 0x7aa00ac7470029 0x340f54007800e 0x4600881ea801b 0x149a0f5c7e303d5) (w 0xd7c292452786be 0x14a61af85288a4b 0x1492293c5350a4d 0x14d429445258a6a)) (q (w 0x1c6e1b3852c8a53 0x3ba298c53d0a61 0x11bc53740ef8a7a 0x197e2a1865e8e47) (w 0x7120eac36703a9 0xd5c35a41c58fbe 0x1ad643586bc86af 0x1afa0f5c86d03d5))) (q (q (w 0x21c436046bd8f76 0x1b0643d86e28d7f 0x1bb2371c8770ff9 0x21fc37846ed8f32) (w 0x1c3e439870e8de3 0x260a00ac74f0029 0xd8c204472786a6 0x1ca60dd88fc8813)) (q (w 0xcaa39dc6411549 0xbbc496473f8292 0x204429685e28e8f 0xdf423a878f95de) (w 0xdf422988111036 0x74a3d9c8111036 0x20823f0c00d000e 0x13bc3f1c51f085a))))) (q (q (q (q (w 0x1cdc4a5873f0f22 0x12b425f851e8fe3 0x6a4410813b085a 0x195c36e81050f6a) (w 0x29e23fac3071232 0x1ed427e895d0812 0x2044284850b1026 0x202a204c8151036)) (q (w 0x1fd615082bd0fea 0x20323fcc3ed0a3d 0x1db420487f50fe2 0x205423e848f08fe) (w 0x179407282a1088a 0x1ecc57788110a5a 0x102624688250f1e 0x12aa3c7c9ad0e6d))) (q (q (w 0x169458044ab876e 0x204431f88271042 0x1ecc2048b071036 0x10b421085c88813) (w 0x15842b189068fe3 0x1406f890a8feb 0x200632f851e8ffb 0xce4402c25b0499)) (q (w 0x23f600580e310db 0x2bbc3f8848d1001 0xbda204c4090f66 0x193c34b47f188fe) (w 0x12d41f1851e9003 0x1ecc204845909b2 0x1ece23689b68813 0x260e2f2846f0bd9)))) (q (q (q (w 0x26de408881b14b5 0x2be452dc2630b5d 0x6ac02c819494df 0x13245554a7982ba) (w 0x2ace2db8820954b 0x65406a82df01ed 0x13bc54b4ac38352 0x2c2e02f824c95f3)) (q (w 0x2c360d58339067a 0x102641085b70811 0x340088007137d 0x2c4622285e6961f) (w 0x140c04b138542 0x6a458180af162b 0x1e3c2574b17835a 0xafc08d82f69633))) (q (q (w 0x2c760b087b49637 0x120a58fc21b05e9 0x18fc5834b218726 0x2c8e396862c960f) (w 0x20e04183830809 0x206c18d831f161d 0x2c9e1408ace964b 0x12b2591cb230e6d)) (q (w 0x174e316873f0ba6 0x1c2a594c6bb0dfd 0x20722cbc5970d76 0x2740d6470b8b6e) (w 0x2cb607e81ac9657 0x2cbe1aa825d053d 0x2cc60b8816d137d 0x18e2599c13b0339)))))) (q (q (q (q (q (w 0x5242e94a5b94b6 0x132425645d38992 0x3943fe4b358286 0x1836170860c8ffb) (w 0x120a59bc33b058d 0x17c45914b39805e 0x26dc3f184bf1677 0x1f8e2048823104a)) (q (w 0x1fe2306c60d0c71 0x206c51e89b709da 0x26dc276840906ee 0xe1a3f1c7e3104e) (w 0xd3c3c843878d8a 0x16624dbc4c70ff3 0x161459ec57f04aa 0x2d0614e85cc967f))) (q (q (w 0xd24587c81b161d 0x2946528844e9687 0x16442bf85230e15 0x1c2e2cd881f076e) (w 0x18542b2c2190ac9 0x23cc29185d10e66 0x1bf43848b3f0e72 0x12ac22386810d6e)) (q (w 0x174639b8703076e 0x13ce27984f506f9 0x2c3a340c1b50ff1 0x1bf61a48355063a) (w 0x2652386c6530e19 0x2cfe306899588e6 0x1742553caa70961 0x1746289841d0836)))) (q (q (q (w 0x17445a2c5f10c59 0x1bac39685b5103e 0x203c40c89190e6e 0x12b22e8c821104a) (w 0x2d2609d8b47888a 0x209a3fcc1bf0ff1 0x265451e470b8e16 0x209c2e7881b0e16)) (q (w 0x131425f87370e06 0x2c3a2e8c8210ba2 0x209a385c31d0632 0x119c1be86290b4a) (w 0x164440d881108c6 0x1fe4249876c88c7 0x119c2318629104e 0x34420e841b14a2))) (q (q (w 0x1cb437584af0a26 0x1cdc48c8a9d135a 0x16d440f83b70956 0x118e40788190b22) (w 0x119c30a855f1681 0x106c20f8a510e92 0x144c0688419083a 0x23cc4d686eb095e)) (q (w 0x12ac39c87371232 0x118c577881f076e 0x1744412880f1032 0x14ac57544639042) (w 0x13144db88268ba3 0xb442fe446388c6 0x114c2f146298c36 0x26da51ec475136f))))) (q (q (q (q (w 0x18a430a49b78c0a 0x181e30385e48c53 0xddc528c5b51541 0x1bf25a5c8110c1a) (w 0x1db40e08749053a 0xf9c1e646fd8ff2 0x18e4237860c969b 0x159430c446f9696)) (q (w 0x37c4df45658c2a 0x12ec0d48061013a 0x2c3a5a5c1ab0972 0xd341aa8349052e) (w 0x13525a7c1c10e92 0x113226ac6b70dc2 0x34e2eb85d501a6 0x120a370c3470019))) (q (q (w 0x2d4e1c98b51822e 0x1d245aac29d06a9 0xef25abc2fd083e 0x148c202840100a6) (w 0x1b4c5ab80d30a8e 0x158435b898b0d92 0x206454d85f10c2a 0x1ce44798717101e)) (q (w 0x132c26789190da2 0x2d5e1f480bc8d93 0x3fc014876d11f2 0x23407e86510906) (w 0x1b0c0cf819d00fa 0x204420c841d0a22 0x1f4c40788191036 0x2d6600b84cb099e)))) (q (q (q (w 0x6e41bf8b510ed9 0x1d245ac851b0802 0x58c3da89bf0e52 0xec409d816100ca) (w 0x12fc22c84b50972 0x20725a8c4d30f22 0x208c41285b70d92 0x246436886eb16a2)) (q (w 0x118c40a86830cfa 0xfc01a46c99042 0x2cc4091809d071a 0x15340cf81ed0f6a) (w 0x107c1fc83fb0e92 0x135409d86fd0a36 0x17cc1d883b50976 0x207429185d50afe))) (q (q (w 0x11441be83970b6e 0x169440f8aa1088a 0x11bc2c8859b0b4e 0x203c40c881b1022) (w 0x19f425f882507ee 0x1ce438b86f70d06 0x246437587370e06 0x118c40a86c9104e)) (q (w 0x1c2c3b640358b9e 0x208201fc1bf169e 0x16945a04035806a 0x18a42af85b51542) (w 0x206440886bb0e32 0x209c40a84bf101e 0x120c01480bc876b 0x2a8403e80fd07d2))))))) (q (q (q (q (q (q (w 0x1ed42da819f033a 0x1e440b18161137e 0x20843a483b5099a 0x107420d841f0a22) (w 0x20941fb88110832 0x12e425a80650276 0x20544118459097e 0x48c08b8abe876b)) (q (w 0xdfc24183e98faa 0x1941da851b0802 0x116425a84b90762 0x1bac36480351046) (w 0x246433e88f30da2 0x205425f86830e72 0x49c590403588c6 0x13563298700876b))) (q (q (w 0x178c2db85b50a59 0x17c441184590a23 0x18a64088b230bde 0x204423785a511f1) (w 0x173c3fc876d1036 0x1e441a686fc88df 0x2c72237c46f09ce 0x12e45a787910d02)) (q (w 0x18c45a044e788b2 0x16d429685e309ce 0x16dc30a82fd0abe 0x1ce447988110e66) (w 0x17bc28844e788b2 0x11bc411845909ce 0x107c3a48629104e 0x2a7437585130832)))) (q (q (q (w 0xfdc40888211232 0x118c40a8035104a 0x118e57885cc806b 0x1842237c3cb0975) (w 0x3f424144e785c2 0x18a616b82c68a23 0xbda318cb370671 0x1a6c28f465381c2)) (q (w 0x179c09d89688d93 0x16442e646fd8972 0x1f5607288fc8e17 0x1f8a479c4850d91) (w 0xd601a88170916 0x1f8e1f683770c19 0xbd247ec48b12b1 0x13841be4abf857a))) (q (q (w 0xc845aa44e189ca 0x7040df87490eda 0x2640e1874895e3 0x24e40d583e90eda) (w 0x6a21f4c7b50352 0x189c2bf4b1d82c2 0x2c860b08b4a8c4f 0x9842e6856f1561)) (q (w 0xc7c592832104c6 0x107c3a4829d06aa 0x17522b7c0350832 0x12ec22283b10c4e) (w 0x134c3c881610972 0x14642b788209683 0x1c5c38186eb1682 0x148c39c87371232))))) (q (q (q (q (w 0x1ed440a8ab3103a 0x26fa2b7c827103e 0x6ac0158099023a 0x11c45614b418352) (w 0x16453c8939096e 0xac20180af0762 0x6a40d58b4100fa 0x11c63da816107ee)) (q (w 0x2bbc40b856f1045 0x2bc459087908adf 0xd420f88210e92 0x2bc441049398f6a) (w 0x18f436784710f22 0xfa2238c0351272 0x2084578879102c2 0x2054238856e9273))) (q (q (w 0x169431c4471902e 0x175c22285ef1542 0xec4502456f8bb6 0x281625c84bb088a) (w 0xab440581210359 0x5cc598880d013a 0x1c5c381856f140a 0x207429187390e6e)) (q (w 0x107c41087490b6e 0x15be40f83f71022 0xbec17c82d50591 0x1d26090820705ab) (w 0x2054411856f1209 0x1e441a6803e8adf 0x1c5c3818a0502c2 0x207429187390e6e)))) (q (q (q (w 0x208c238856f1566 0x207c40a87b5102e 0x24e43da403f95de 0x11c625f8035153a) (w 0xfa2b7c4bf1539 0xfe40a881708e2 0x11c60dc84950ed9 0x1ed6248848706f9)) (q (w 0xdf2405c0630495 0xd5224dc4a30936 0x189c06944a38642 0x1b4c313c21307f2) (w 0x132c35d898b0dfe 0x146c54e841d0836 0x1bdc48086e50a46 0x1cdc38187390e2e))) (q (q (w 0x209c559881d08e2 0xd4309880f1032 0x207c01f88171046 0x1194361493995de) (w 0x2342ea841d0ca2 0x146c54e810301fe 0x1a0434f819f0bde 0x1f4c40788190c72)) (q (w 0x24644be89010dca 0x2082340c7390e2e 0x1db409d86810b4a 0x1ed424a8a0507a6) (w 0x1ce439b87170e06 0x24e4559881d0a46 0x205441180351036 0x207c408803f102e)))))) (q (q (q (q (q (w 0x11c454e468195de 0x205c34084bf006a 0xcd42c7403f807e 0x11c61e189a10b3e) (w 0xfa340c5bd0a5d 0x1ae201fc035091a 0xe0c1c080550b26 0x148c2a485850afe)) (q (w 0x28c44108569103a 0x112c36e86f70e06 0x246439c8737088e 0x1f4c40788190956) (w 0x207c1db8823006a 0x164e2af803f098a 0x2a9c11e844b0ca1 0x13041a286c3101a))) (q (q (w 0x1f4c40788190986 0x1fe428b43458b0a 0xe0c1c083450fa7 0xedc29188270a92) (w 0x157c577881f0b26 0x1b7448086e5102e 0x1c0c39c87170dee 0x246424a876d0e6e)) (q (w 0x208c01f8ab3103a 0x10642314593806a 0x1cec28984638386 0x1b9440b84c51042) (w 0xd424a876d1202 0x148c2bf85910b26 0x207441187370e06 0x2bbc40f83b71566)))) (q (q (q (w 0x1f4c40b4593807e 0x12543b689010dca 0x164e01a8593104e 0xedc1c183810689) (w 0x741a247d38a46 0x1004203854d083a 0xedc29185930fa6 0x1c5c3818aef103e)) (q (w 0x1cdc36886dd0dee 0x2acc40e89190e72 0xfe411803f102e 0xfa1a2c13b0351) (w 0x17b201fc035091a 0x137c56f440188be 0x2bec2d285c88b27 0x20842b4852c8fa7))) (q (q (w 0x1fe6408861d0bc6 0x12d2406c1050339 0x2b7a1f3c3f107ce 0xf9c3da481989c6) (w 0xfac1be43e788b2 0x28c409d83e8903b 0x246439d86dd0372 0x1db42da881f076e)) (q (w 0x205c4108035092a 0x144c231882087d3 0x1b445a88a9d0ff2 0x240448c86e512fa) (w 0x12541f38aef0eda 0xd440d881108b2 0xfc1f48815102e 0x6fc54e43e9904e))))) (q (q (q (q (w 0x2b7c25f84f50f22 0x1ed424a859f0eda 0xd440b881b1022 0x12aa231c03f07d2) (w 0x14b42f184450fa6 0x206c40887b51566 0xd4300881707ee 0x118c40f803f07d2)) (q (w 0x1ed41f3881888c7 0x20441f48463102a 0xf9e01a803f1036 0x12b21f4c2bd15a9) (w 0xc09444638336 0xf9c24e84088a5b 0x6aa01ac035007e 0x89c2ba403f8142))) (q (q (w 0x4740ad81a887cf 0x15c42b4820a8f23 0x1fe627084ba8fa7 0x17de2fb82a50bad) (w 0x145a40cc11f071d 0xd345a147218e42 0x24e61b984f8903f 0x7c62b181f10a95)) (q (w 0x12e21f2c3e514c9 0x54c58c4a0581c2 0x2a9e16083389463 0xd440985b91041) (w 0x12605b8048806b 0xe3a05bc46b08c1 0x1832559c0e301b6 0x6a2577c3770b4a)))) (q (q (q (w 0x25241964af18236 0x2bee4ac851e9293 0x147a590c2a105e9 0x15c440f4b3189b6) (w 0x2c3c3058622903f 0x182e1498299164a 0x169c59286330c45 0x2d065338638964b)) (q (w 0x190c412861f06a9 0x182c59285cd1682 0x20944108827103e 0x204440b86430c82) (w 0x2c1c01a460b9036 0x2c1e0828aa2903f 0x122c538840915dd 0x23f4410881b1022))) (q (q (w 0x209c40d8811091a 0xd601a860b103e 0x183a305c65d0659 0x2046311860f88ea) (w 0x6b240fc2e10c45 0x52425648278142 0x2d0e0ad8976964b 0x116c24184110979)) (q (w 0x2d3e12383389697 0x2d0a5a8c1230359 0x92419c4b4382ba 0x52c0a7865096b3) (w 0x5340a8864e96b7 0x13bc275837c96bb 0x2d7e0b984bc89d7 0x20dc008800d12ed))))))))) (q (q (q (q (q (q (q (q (w 0x14ac51e4b61800e 0x12ec07184b496c7 0x2d8641b8b6096cb 0xd525b3c42b0a3d) (w 0x2dae14b8b69863a 0x2db61a5834716c1 0x31411683af1561 0x25dc4928400845b)) (q (w 0xcec5b04925905a 0x5244ec4b6f867a 0xc6418e8b6096e3 0x50c285819e96e7) (w 0x2dde2dc87ca96eb 0x8941aa4b799456 0x2df60e0878a96f7 0x12e223ec47d082d))) (q (q (w 0x7b41384b7f89be 0x2e0e15685d69703 0x22c25c0c6931701 0x2de42838a2b0b72) (w 0xb6c18f80069457 0x2e16349826e96f3 0x2e1e1be84730971 0x29b24d4c11d1351)) (q (w 0x2dc5394a6d823a 0x291c0b78a269713 0x213451581ad0356 0x2e2e06e81d2948f) (w 0x12f425d846d1039 0x2e360b881aa903b 0x17b42f182d90585 0x109e22e8426971f)))) (q (q (q (w 0x6aa5c8c5950c55 0x5c45224b9382ba 0x29b40d681ab0246 0x29125cac9ef1456) (w 0x2e5405180a71352 0xe525cbc9ef1456 0x2e6e2418b998746 0x11642f64b9d88b6)) (q (w 0x178c16c85ec973f 0xb0c2f64ba188b2 0x2e5a5d1c4591742 0x9143184b978b8e) (w 0x5c40b68a44974b 0x2e1a5d3c9ef1456 0x81417c4b87950e 0x48c08e87ea9753))) (q (q (w 0x2eb62e189ee9757 0x248405480e11215 0x28ac09281ad0352 0x2ebe5d689ef172e) (w 0x105607184150905 0x2944908bab0352 0x227a5d8c9ef1456 0x212c50b82390b7e)) (q (w 0xbf417586a10cb2 0x2ece0fa81ad01fa 0x9b2134c2690659 0x16fc134889f0472) (w 0x1a7432c894b1766 0x7d417e82eb0d42 0x4ec0d680fd102a 0x9b25d9c84b0356))))) (q (q (q (q (w 0x227c545c2391516 0x2ecc1aa82810b7e 0x48c09d89971096 0x7d45d881ad0356) (w 0x2eb45248baf1062 0x27bc5cb8a2b102a 0x16fc54588ae902b 0x205c4f783550502)) (q (w 0x20542818a47172e 0x2a2e51581ab0276 0x8e41368269142d 0x19644a585bf115e) (w 0xbf417586a10d3a 0x6ac523813b1516 0xfdc091811d12be 0x205c0fa8a2b13de))) (q (q (w 0x9a65cb88150a06 0x6b40d484151241 0x28ac4f78269082b 0x9a407e841484d3) (w 0x2ebc4198a2b13de 0x20542818bad1492 0x10560b88a0284d3 0x284240aca2f0655)) (q (w 0x16d4458492185f6 0x27be503832892bf 0x257c4ce823904de 0x283c5118b97102e) (w 0x28e45264a0394be 0x16d42db82fd133a 0x205c14088b106aa 0x283c508807d172e)))) (q (q (q (w 0x18452f8631109a 0x2e540918a4500be 0x28ac0d48125023a 0x18c44268a0304d2) (w 0x2914030805f14be 0x4945088123023a 0x28ac5ca807d0352 0x28e44904a0384d2)) (q (w 0xbf416d8a4d0592 0xa0445883550b6e 0x5b403e8b97102e 0x283c0168173109a) (w 0x2e9c017848308b2 0x28ac5ca8a03034a 0xa844904a0784d2 0x1a2c4a5832f142a))) (q (q (w 0x205c11c8a0704de 0x213409d807d172e 0x1164507802d02e6 0x6945d3802f0906) (w 0x9a45158b951406 0x205c4af88ae902f 0xab45008a14902f 0x9a451481aa9243)) (q (w 0x6a2500ca2b035a 0x9a420a8a03823a 0x280405480a50fde 0x1f7240bca2b102e) (w 0x2c340fa82fd13d6 0x1b0438786bf165e 0x16e42e1893b03a6 0x2944ae80a10b7e)))))) (q (q (q (q (q (w 0x25760d4802b00fa 0x7d450b88f105d9 0x27ae2db888e91e3 0x204c11c88f1149a) (w 0x280640b8505172e 0x2674503c5b5111d 0x18c442482ad1402 0x25743f38a0f00be)) (q (w 0x37c52f81250fb2 0x205c2828b97097a 0x3f41348a4b00fa 0x257651581a90056) (w 0x104c030811d1489 0x28ac0d4802b12ba 0x205c2828a068827 0x19642db8a4e92bb))) (q (q (w 0x8e450a86af111e 0x283c3ec895d133a 0xbc241845905aa 0x204c5d38849005a) (w 0x1f440b8505172e 0x9a40b681730276 0x1f665158413034a 0x5b43ec80a91505)) (q (w 0x9a4515841302e2 0x1f6608e876a8827 0x204e51584130359 0x2e8c11c89210d81) (w 0x4ec0b981f50fba 0x170c0d5870f0d7e 0x26fc4bb81d50b7e 0x48c09280fd171a)))) (q (q (q (w 0x2e5c5158813172a 0x104c536841304d2 0xbda134c2691456 0x82c0f0821d0592) (w 0x274c465441385aa 0x205e4fc85d89027 0xb9a490c69304d9 0x170c45d495d855a)) (q (w 0xd7c29a89f2933b 0x192c331806c937f 0x120c0178b988cc7 0x16ce13185b2805f) (w 0x2806209802d05a9 0x2e1a4f7c9ef04e5 0x281e4cd84830716 0x9b419481ed1641))) (q (q (w 0x22b2507c6930cba 0x115c5bf4a1183ea 0x77c1a84a1586fa 0x484505820a942f) (w 0x27ca511c2f705ea 0x175a034c06900d6 0x180455a406b8a46 0x28ae1b287b49453)) (q (w 0x28be04480970e89 0x28bc3de80850ea1 0x291624682689473 0x1cf2347c68f04e5) (w 0x7d44bc4a47812e 0x2846508883292f3 0x29261e184d90975 0x178a526c9df0069))))) (q (q (q (q (w 0x5043cd4a4f88b2 0x1ea2541c8490f7a 0x2a2e42b87cb0282 0x1a0a55ac4d30a2d) (w 0x1c36046ab8d56 0x1a586c8c7001a 0x1f82590c28b0512 0x93a5bfc28b0512)) (q (w 0x1c3ee4b8784b6 0xce25cac851001a 0x29c0d64b9782e6 0x5b44c74b998222) (w 0x9fc2e2820c974f 0x2e560088b94841b 0x11b6259846d08c1 0x1f14003800d0d79))) (q (q (w 0xb72259c7c50022 0x14625d6c5e51306 0x18625d7c4d3083e 0x38457847218e42) (w 0x87413f4bb185f6 0x107c4474bb38446 0x131426387ae976b 0x5bc0b587ee976f)) (q (w 0xed40174bb9909a 0x5ac42880109777 0x2efe22c8180977b 0x17925e0c1250359) (w 0xeac2bb4bc381de 0xdd41a58006978b 0x171c5cd4bc7894a 0x1e525e5c5c51793)))) (q (q (q (w 0x93a5e6c84d098e 0x93e0d58bb300c6 0x8325e7c45d1735 0x5ac501420d9766) (w 0x12f454383cc9407 0x48c05381ae9767 0x2f4e09289c097a3 0x6aa5eac20305f5)) (q (w 0x11541be4335866a 0x26404e89c088ab 0x2dc5dd4bd7824a 0x5bc0b989c10152) (w 0x1e7426988a69777 0x107c3b04bb7976e 0x294c4484bd99126 0x1d8c2f8875e97b7))) (q (q (w 0x16d42db871a97bb 0x2f862da883c97bf 0x1ea5f1c5231071 0x2f9605d80c307de) (w 0x21025f3c05f0c61 0x11dc09c4be9891a 0x2d4223bc1110082 0x89409c4beb814e)) (q (w 0x2fbe14581ea97db 0x2eca588c5ef1621 0x13fa51bc00b146e 0x27525f8c37106e6) (w 0x2fc44ba49d5976e 0x2fd618f835497e7 0xdf25fbc3411085 0x2b8a5fcc42f086a))))))) (q (q (q (q (q (q (w 0x183c5fdc6230756 0x11041b884428c1f 0xa5414d84b28883 0xa6e0328178852b) (w 0x110e2e685b70aed 0x12ba5fec3b70f7d 0x10dc1be4bff876e 0x300618a8354886f)) (q (w 0x188411583ab0af1 0x300e11c85808af3 0x23b2602c4c50f7d 0x301e4d888b70c86) (w 0x18f2604c31505e9 0x2c62484c5231212 0xc441aa4b198292 0xbe2606c28b1817))) (q (q (w 0x46c5d84c0f824a 0x177c07282c89763 0xddc21f4c1185b2 0x1c6c2f64c1386e6) (w 0xbd406e82c8982b 0x46417c4c1785f2 0x12ca60dc21b1833 0x1cba60ec34b068e)) (q (w 0xa4c2594c1f86e2 0x6c44064c218532 0x34008870e901b 0xc7c18d88bf16f2) (w 0xa641498b6096f3 0x30960a087929847 0x309e148829716c1 0x147a614c4dd125d)))) (q (q (q (w 0x13645384c2b94ee 0x30be247876e985b 0x25da618c097105d 0x14c2619c10d0222) (w 0xd9c077453186ce 0xde01b826881df 0x16c2236c0e308d9 0x14fc57145b18a82)) (q (w 0x2dce1898b7295c7 0x30ca1f2c36307c9 0x142c57241138226 0x1f8600887e095cb) (w 0x2caa5a2c63f1689 0x49c5ea4c338222 0x2aae2848aaa97ab 0x2c2259ac50b1669))) (q (q (w 0x14245524b098a1a 0x247e285891e954b 0x26fa61ac2690069 0x259c55049bf839a) (w 0x2bae4e68aea9543 0x20723a4c0050e91 0x274c5fd481d9496 0x11de0f0847697f7)) (q (w 0x2a6251bc16d146d 0x18fc54d4a998006 0x1fd629b87f49537 0x2e923f0c1eb0fc1) (w 0x1423b4ba58016 0x12ae28484aa88ef 0x30de45b81b50f5d 0x17925cac8511729))))) (q (q (q (q (w 0x2ce261cc9830c22 0x140bc4b398056 0x2e1c13f41798006 0x286e03e8a1a84ff) (w 0x152a61dc4bf0971 0xc58a4c3d8a46 0x1bac28b4b15835e 0x1d8a620c4d3187f)) (q (w 0x1e6a621c895083e 0xbda622c743083e 0x141054c4785ae 0xac17c4c498592) (w 0x31360ad8af09897 0x178a627c20517f5 0x7ac0e74c5188fe 0x313c17c4c53801a))) (q (q (w 0x19fc353830898ab 0x19fe1f2851e8613 0x46e08d865315e1 0x12ca329c0a31725) (w 0x155c2f246a78692 0x315e04f81ac95e3 0x316631182d905ed 0x1c00680110de1)) (q (w 0x4944cd4c5b9196 0x317e1858c4698bb 0x2a3a630c3b70b09 0x46417b4c6388fe) (w 0x319e15e8bac98cb 0x31a661c82010e35 0x2afa635c4ef14e1 0x233a636c3e90436)))) (q (q (q (w 0x31be46588c70be2 0x1bc44a785f11619 0x31bc003800d0022 0x3400881d498df) (w 0x1f82638c53d000e 0x440e74c738566 0x239c2f888e298eb 0x1eac26488a298ef)) (q (w 0x31ee145835498f3 0x1a263ec5f11081 0x6240c380eb01da 0x3ae081865080d3) (w 0xcec076c2970965 0x7043a28355067a 0x31fe1e58af4830f 0xbda340c6810b1d))) (q (q (w 0x320601881ff18e6 0x120c4cd83a314c9 0x312e0168c4a94cb 0xd52641c4810ab9) (w 0x111461d4c858436 0xbe41008c729877 0x18fc59d4c8785ee 0x12b4588862c9677)) (q (w 0x240436e872b1623 0x15c44084c899232 0x61c18e87669917 0x12cc19f878b037e) (w 0x75a0c3c33d0676 0x61c54e4c8d8bf6 0x1f04269864104d2 0xcfc3c583410fa2)))))) (q (q (q (q (q (w 0xc7c2b68810830f 0x324618f8622991f 0x31c2649c2ad05d1 0x32463118c910636) (w 0xc3e187831718e1 0x18e031806714bd 0x1daa18bc1230fb1 0x1c3be800d0022)) (q (w 0x1c38747d98efa 0x325645f8011001a 0x325e008800703a1 0xc541888c711871) (w 0x3400387e69933 0x20ba64dc8890022 0x1e7264ec88b03ea 0x67c48f8c9f8282))) (q (q (w 0x175c38a826c9943 0x15341ff85848e2b 0x196437c870504e6 0x7d411c83290d5e) (w 0x1afc64a8c9b0a46 0x16dc2da85b9161e 0xd045ca82ad0b76 0x31c43f089a7161a)) (q (w 0x204c008800d000e 0x328e1a4834d0c26 0x73c65182f516c1 0x343f08011000e) (w 0xd340f586131026 0x5043d34ca38692 0x252c194832b0472 0x188a652cca10cea)))) (q (q (q (w 0x8e43884ca78c02 0x1b3636685148e23 0x32a644283b7112d 0x2fd264fc153193d) (w 0x328e6518cab8532 0x1a6a656c51d0c71 0x173465685430c12 0xd341a981eb0c42)) (q (w 0x1826651831f0636 0x169c2d281eb14e9 0xc7c18d86090a82 0x290c17345a59946) (w 0x2c3a304c1f51806 0xc6c2d386218b76 0x1822521cca3063e 0x2e52304c2ad0a46))) (q (q (w 0x16dc35f86090682 0x32544d386c11486 0x343f08011000e 0x166c2d38b6118e2) (w 0xc6c17e85410b22 0x166e651831f062a 0xeec1ec84671651 0x176c2eb839b042e)) (q (w 0x9b42a5854d0b0a 0x196429182390c12 0x27e435087050df2 0x7d415682e70d3a) (w 0x169c2da8b788b4f 0x2c341a08b950c13 0x1ad41ab86bf134e 0x2d8417e861303a6))))) (q (q (q (q (w 0xc7c0f58c71062a 0x2c321abcca30636 0x182649689a70c12 0x2d8417e8613064a) (w 0xc6c18f8c71062a 0xd044284a439946 0x14cc43488bb1486 0xc7c18d8357000e)) (q (w 0x18245ca43579946 0x14cc43488bb0682 0xbf43098357001a 0xc7c638831516c2) (w 0x231a1abcca30636 0x18e42d384f9149e 0x184c1a785b5192a 0x31c418a8b6105fa))) (q (q (w 0x22ec434853306f2 0xd045ca85a506f6 0x166c1ab80110a86 0x16dc651831b063e) (w 0x328c18f831b0c42 0x2244484357869a 0x20a411c883a8b37 0x169e3218afc8b4b)) (q (w 0x9a442686431539 0x1fbc26387ea8c13 0x4400386218dda 0x1c3f74a43801a) (w 0x52587c00d0022 0x1d02594c6ed0382 0x24125bcc1c1037e 0x54c3c54cad8c86)))) (q (q (q (w 0x142c3de4caf8292 0x50c3ca4cb18a12 0x6dc0dc87549967 0x9bc48e891e996b) (w 0x32e60068014996f 0x2c3a65dc6430a25 0x1c35f4b0f9156 0x32f645d800d0022)) (q (w 0x1a0a586c0111619 0x7d446b49219242 0x299425c4cbf9082 0x2032660c459150e) (w 0x11d416e4cc38282 0x331e01581a8998b 0xb440eb4cc98356 0x2342168c53b0422))) (q (q (w 0x248c41d8ccb83ea 0xdbc5754ccd84e2 0x202a667c36706ca 0x11c62c784710b82) (w 0x12ba405c2bd0bcd 0x19a437449499292 0x54c042819e8dd3 0x334e26586ba99a3)) (q (w 0x335626784cb0d85 0xfa267c4cf19a5 0x56c4c7403f82be 0x335e04f81aa99a7) (w 0x1c9266cc7050b01 0x53c3224cdb82ba 0x182e305868299bb 0x12ba66fc3f90a91)))))))) (q (q (q (q (q (q (q (w 0x2c422bec62f0afa 0x1912588c72d135a 0x30fc3584ce18216 0x141c0a084d30656) (w 0x9c4ff45078c82 0x30fe16d82df0272 0x2d1a36dc6db1555 0x125c3644b47935a)) (q (w 0x147c24c8bf899c7 0x15341cd83ba99cb 0x149c6014ce78a96 0x33a611685cc8a4f) (w 0x33ae18281ef05cd 0x338266ec14b19b9 0x7bc32d4ce18212 0x33b6118823703e6))) (q (q (w 0x1aaa677c4c50c59 0x1f41384cf18472 0x147c2778a7499e7 0x6b41408cf299eb) (w 0x33de1508cf099e7 0x75c29285f50bad 0xa041384cf98de6 0x244045864e99f7)) (q (w 0x33fe07282c299fb 0x1572680c4390a3d 0x2c42681c5bd0a62 0x54c4b484c502a6) (w 0x34161db8ae492d3 0xca221bc431086d 0xad456a4d078472 0x2fec16c860e9a13)))) (q (q (q (w 0x329c1d583e69a17 0x3436044840287cf 0x1662303c2b50c0d 0x1c04673470d8e1a) (w 0xb5c16d82f499cf 0x344604b891e9a1f 0x305a520c3b71481 0x10bc53a4d1383fa)) (q (w 0x7b407e82f89a2b 0x147a68bc2730342 0x30fc1794d159a2a 0x198a179c2d703c2) (w 0x40c1f0804f04b2 0x624196862f01fe 0x19c432e872d155a 0x50437786e70cfa))) (q (q (w 0x15a41478ad4809f 0x20041584259862a 0x23b426288a487c3 0x198e47f851a8ad3) (w 0x566325866d02b1 0x192e0d0891d04e5 0xf860e580cf07c1 0xac635d86970561)) (q (w 0x1d72336c0850e85 0x50c4f84671976a 0x131420f88828d2f 0x2c8a400c5170a36) (w 0x30c43db491d898a 0x2c8e04b81a093e3 0x2ed60f5800d192d 0x30c6008800d02f5))))) (q (q (q (q (w 0x1e9c61fc4c71539 0x1a5e2638696992f 0x2c3268cc9cd118d 0x161c5a64b0d918e) (w 0x73c17a406780ce 0x2d3627c896c8b0f 0x1d4a68dc4c50955 0x1f4268ec763098a)) (q (w 0x50c4504c05980a 0x2ed419c4d1f8f52 0x131c36d4d218fc2 0x228446d8097033e) (w 0x348e3d487cb1a3e 0x349626386db16e9 0x349e26884cd0d85 0x2dd25c0cb8105f1))) (q (q (w 0x54c34f4d298cfa 0x1a0c07e8b809a57 0xa8457b4b818e7a 0x34be1008c169a5b) (w 0x1852698c2390c15 0x3192699c53b0a6e 0x25f45ba4d358542 0x34e66398ad49a6f)) (q (w 0x32e600380111971 0x305a69dc1531051 0x74c2c34d3d8442 0x283650688de8b0f) (w 0xc3618682b518c9 0x4e269fc2ad15ed 0xfcc05e4d418086 0x351620e85129a87)))) (q (q (q (w 0x1bb26a3ca670329 0x352600680070022 0x1b8a0d3c15d034d 0x352e00680070022) (w 0x22643f48863120d 0x2384262889e90c7 0x5540ab864e920f 0x180e30186229a9b)) (q (w 0x279a2eec5dd0c45 0x131c55549e78472 0x35460da87949a9f 0x22326a9c1f51879) (w 0x33ec1aa4d55812e 0x6d40a0819e99f7 0x6d469486de9aaf 0xd5c46f4d299a9e))) (q (q (w 0x1d6a6a7c8e111b6 0x356642a87c919a2 0x33463de8cd10ea1 0x1f243d380971aad) (w 0x32826abc855111a 0x1efc3ce8097036a 0x31c26adc84b1106 0x15b46aec34d0692)) (q (w 0x6d40dd87429abf 0xd341a48c5a9ac3 0x359617085e49ac7 0x1f3c6b3c14113b1) (w 0x356a6b4c85b0f5a 0x6ec3a64d6b96ea 0x35be32088e69adb 0x236a61bcc370fa1)))))) (q (q (q (q (q (w 0x1f426b8c8570472 0xa7a6b9c85d123e 0x1d1214fc1e103ca 0x1ee25becd6116fa) (w 0x2cba6bac849012e 0x27ba6bbc3551836 0x246c65049ef8472 0x35ee0da8aac9af3)) (q (w 0x32846b5cd6b0f29 0x309661288289afb 0x1e7a227c6d3089d 0x5043a146d38366) (w 0xf2c49d4d7f8e9a 0x356444f43cb86c6 0x36061858c5a9ab3 0x4400680070fd5))) (q (q (w 0x229434b87ac9b07 0x6e40da87648d2f 0x1d9c0df878a9b0b 0x230c6a54d879b0a) (w 0x1d3468887529a97 0x22940a9885a9b13 0x360e44d8d829b17 0x1d0a6c6c7571971)) (q (w 0x2de65bc87650386 0x363e3ec81bf1a91 0x35aa6c8c0850e99 0x2a726b5c7b91aea) (w 0x134c3d64d9393aa 0x1e6c26988949b2b 0x145c2628c429b2f 0x134c3d44d998a36)))) (q (q (q (w 0x1f940274d9b91ce 0x19f4688879b112a 0xa746a5404f8dde 0x36544764d9d8522) (w 0x367e14b8bf49b2b 0x211442d8b5d1919 0x67c48f81030fb6 0x20425aec53b0342)) (q (w 0x78410d8227157e 0x50c3cd4abf8622 0x225404b8b74991b 0x70c3b34da18f5e) (w 0x6e43a04da38376 0x250a6d2cda30e8a 0x13143c449438622 0x369e68e81c30eee))) (q (q (w 0x1ea26d4ca9b1619 0x1e8a6d5c783037e 0x363e6c787d9037e 0x1f826d6cd0f182d) (w 0x16dc5ef8ad515b2 0x36be40987e095b3 0x360a6d8c3471619 0x198a6d9c34b068e)) (q (w 0x2282331ca390ce2 0x1f844d34db5898a 0x2a0c34f4d5d9aba 0x9f43f04db7948e) (w 0xad452785431b73 0x16d42db871b15aa 0x36f66628a4e9b77 0x16d438d8dbb062a))))) (q (q (q (q (w 0x27346dc4dbb8b6e 0x16f456a82b508b2 0xcc5cd4dbf84ce 0x17b2019c2f90906) (w 0x370e6048dc18aae 0x120a2eec54f0bb9 0x371e17c8dc58ab6 0x293c30e82f11905)) (q (w 0x372622c8dc30bba 0x12f26e0cdc105e9 0xad46dc4dcb950a 0x373e4e68dc11b9b) (w 0x374613385c908b2 0x6840ce80971505 0x375651e8aea9ba7 0x99c6dd8dbf1ba1))) (q (q (w 0xb7423c84b49b77 0x36fe5d685e70b12 0x28f46e8c5890969 0x5e41c684a509c2) (w 0xbbc66084831736 0x273466785bd1b7e 0x33142f34dbf88b2 0x28f42524dd788b2)) (q (w 0xbbc241838b0aaa 0xddc23c8aa09bb3 0x1c6c6de4ddb85ba 0xc542db8dbd8b6a) (w 0xc542878dbe9bbb 0x19457984a49b7f 0x330424189c10716 0x1c6c15f82ef076a)))) (q (q (q (w 0x36fc6ed85e30bce 0x36ec18a8459139a 0x372a1c5c12b0a1e 0x3f4093811f0796) (w 0x2bce22c85bd0066 0x2aec51c4dbb8622 0x145c377867d0342 0x2e2c03284b9097e)) (q (w 0x3f46e48dcb199e 0x17241da8dc71b82 0x36ec22c831104ce 0xe2e0dc838b1286) (w 0x2e7a535c36314d5 0x2e8422c89cd1b72 0x1c6c51e8aeb062a 0x37262df84590b86))) (q (q (w 0x116452f818d0969 0x2bac2488a0b14d6 0x16fc2e1871b147a 0x2e2a535c459139a) (w 0x29ac6e44ddf9376 0x12442ba438b8716 0x28646ad4a6b8c46 0x3786377867d1ad6)) (q (w 0x274c6e6cdcd15a9 0x378e2de8267062a 0x37961488261017d 0x36e625283751b71) (w 0x37864ea8de10a2d 0x99c56a82b51b71 0x378c2de8db98a1e 0x143c6f04de788a6))))))) (q (q (q (q (q (q (w 0x35f42318d5a9bc3 0x1bbc372867d0db2 0x143c4ea8de10a2e 0x37861a58d4a88c7) (w 0x11146f3830b08c6 0x6e41c585b50256 0x37361338dcc9bcf 0x28e433889ab111d)) (q (w 0x35ac0278d5a9357 0x145c1ae86ef0cfa 0x2fc03b89d508c6 0x10ec4d580b30522) (w 0xe341d284a506ee 0x2e6c017848306fe 0x178c2f38c7105de 0x27346e6830b198a))) (q (q (w 0x16d42de8de31bce 0x6e41c5812b0a1e 0x82c00183d0809f 0x172c27d82f907ea) (w 0x984131847f1456 0x2b5460886230696 0xc544e985b715b2 0xe3618a87f080ef)) (q (w 0x188c23f855105f1 0x1dc2e4838d1822 0x9f456c4077862a 0x320a1e8c31513a6) (w 0xbc42ee85e30c3a 0xf442e48dc71b82 0x1de287831500ee 0x20221e8c4531b71)))) (q (q (q (w 0x360c64d8c951a36 0x347440088a68b97 0x251a2eec5171b32 0x6e4231461d82a6) (w 0x155c6b28c3888c7 0x131430e480185ea 0x6e46c18809172a 0x200415a827d0c3b)) (q (w 0x13c1338077088a 0x35cc45348018716 0xc2c1a5861c9357 0xe2c22284631002) (w 0xc2c1a585ca8c3b 0x1114231861d07a2 0xe2c02780770256 0x118e6e783d184ce))) (q (q (w 0x179c2e5c4750c21 0x143c231830b1bb2 0xe2c02780770256 0x3752231c3d104ce) (w 0x1dc1e884630e36 0x13e1c58267009e 0x1de51c88ff0bb9 0x17a21e8c267165d)) (q (w 0x2aec03b446388ea 0x3044311407781fa 0x1de18880768c3b 0xc4403b8c8505f1) (w 0x13e1c581b9009e 0x1de28b8db511cd 0x314a400c34b1b25 0x13a47fc34b068e))))) (q (q (q (q (w 0x240c03b404f8b72 0x12a03bc38b0372 0x13c03b438b875a 0x1d4c0a9874c809f) (w 0x1de0d0819d010a 0x2b5a515c3770949 0x326256cc1e118d2 0x2ccc4b24c698616)) (q (w 0x2a3c377858b0cfa 0x275407e847f0a2e 0x16f41f48dbb067e 0x31a417b850f0b7e) (w 0x370a1f4c2bd067a 0xaf418a8ad5071a 0x162e09381d4871b 0x259661c833d18e1))) (q (q (w 0xe3615e833b071a 0x318a2c5c11f0b15 0x804599c2f70e36 0xfa41c6831115ae) (w 0x6e4133804f057a 0x154440f8810809f 0x302418a826715aa 0xf14542438d809e)) (q (w 0xb5c164481f950e 0x13c1c680dd150b 0x6e451c873c871b 0x20246d48c5a98c7) (w 0x200628788011933 0x237a68dc34b0dc1 0x291c4444d699ad2 0x35cc47f8db69ae7)))) (q (q (q (w 0xc407e81b9023e 0x99c17a8ad50b86 0x1d8454d87628063 0x23fe0d080850ebe) (w 0x6e464c834b1b6d 0xe342dc80fd1b27 0xc418582fd009e 0x6e448d88fe9b33)) (q (w 0xe9405f48ff81fa 0x1c44828419082e 0xa4437183c90136 0x49c6c98c991002) (w 0xc2c6cc88ff023e 0x6e4095803105fa 0xc61c680fd009e 0xb221c6c167096d))) (q (q (w 0xc406e82f11a1e 0x31644084031809e 0x107c3af4801862a 0x1454248ff9122) (w 0x1f4e13387d31237 0xbdc24180e51509 0x1f4c6858553062a 0x274c17b82f91002)) (q (w 0x33444414553862a 0x2d7467747d39092 0x9c414282831b66 0x35f44d587d31b12) (w 0x1b9c349867d0e5a 0x6e451c85dd0dde 0x116c0708bb28dcf 0x1b9c62382c90016)))))) (q (q (q (q (q (w 0xbe40f682f70aa6 0x2d5402785b50062 0x16e45cd46e78b72 0xbec00280e50b6e) (w 0x1ca444947d385aa 0x12ec54d813b0ec2 0x146c25f8c4311fe 0x99405f89030a2e)) (q (w 0x16e41b885cd079a 0x11ac23084a511ee 0x9c0168a630526 0x2f1464c8003000a) (w 0x16d43e985b70416 0x99c37382fd0616 0x13c01885530a1e 0x3792013c12b0372))) (q (q (w 0xdec1bb87e10876 0x120c1d28929094a 0xb2400580e50162 0x2a6c471402d85ee) (w 0x19c4482426591ce 0x145c1328d94874b 0x6e401383a4879b 0x81c62f802c874b)) (q (w 0x9c133850f05f2 0x4ac02780310aa6 0xd2c48183cc8877 0x118617e830b1932) (w 0x6e401885530876 0x170c1d28027009e 0x217411c88e0874b 0xbe448d820a8877)))) (q (q (q (w 0xe94230826705ee 0x6e40188553004e 0x291c4474027809e 0x191420e898a8063) (w 0x1fec460888f0996 0xe961ed88e710ea 0x118616a82071381 0x1a4c1398055033d)) (q (w 0x22c48c868312fa 0x1b9e17e8a9a8aa7 0x53c17c885d10b2 0x22c2a9819f03da) (w 0x3fc081897d074a 0xc448c8905153a 0x34ba018c1b911ca 0x250c013455383c2))) (q (q (w 0xc407e8c628fa7 0x20066b882728063 0x1a0c349875d010a 0x2aec30780310b7e) (w 0x7b42a987d303c6 0xc4402781e1182e 0xcf469c4027804e 0x1292018c31513a6)) (q (w 0xcf4639837506f6 0x32623e9c03115aa 0x240e17e830b067a 0xc4095850f0fa6) (w 0x13c13380270b6e 0x246e19e8c728fa7 0xc5419d85511021 0xc544e9891b1812))))) (q (q (q (q (w 0xbd419e8c529253 0x240c6b9833b1236 0x24a407e8127023e 0x26ae02780270372) (w 0xbdc48dc8c31235 0x9c49489ab1206 0x2392481c7d3009e 0x170c481426584ca)) (q (w 0x20441d585749207 0x15d618a8ad50566 0xf3248dc91b15a9 0xbf41858c990696) (w 0x15d448c86eb1236 0x6e43e9890304ce 0x322a027c027009e 0x27a21e6c31103c2))) (q (q (w 0xaec49d85cd078a 0xbdc25d81ff0442 0x3f42da813b05f2 0x25c5238967033e) (w 0x12fc6cb89d512fa 0x241454e89190832 0xa6419f81df0a1e 0x365c54e42218622)) (q (w 0x170c3e9c33f148e 0x78c0ef8c8701fa 0x3f43e949038622 0x3fc08183a49237) (w 0x6e43e98905153a 0x7fc15d89c1009a 0xc4448d82f905ee 0x6e4013804f1286)))) (q (q (q (w 0x1ec01280be809b 0x1ff41e483bf1276 0x27544b384b90976 0x2143ae8297067e) (w 0x1a7c39e813b00fa 0x10640ef850f01fa 0x99c54e84bf120a 0xccc34289d4804b)) (q (w 0x7fc15d89c1067e 0x12fc01282f905ee 0x143c481804d153a 0x9c02789430622) (w 0x291c64d40258372 0x2f7c30380fd069a 0x1c48540278b72 0x13e1a6804d8fc2))) (q (q (w 0x40e2db8bdf0c0e 0x25b4527834f09f1 0x26dc081854306f2 0x2f7c2878267004e) (w 0x40e07e8db6804f 0x35ac6ad89e71aad 0x2464341897d0cba 0xbdc150803308b2)) (q (w 0xe9622c80328577 0xc441a781030575 0x16e42db85b5004e 0x1c63a40278682) (w 0xb22081c00d03d6 0xd3c6db42bb8692 0x240e07e85b90fa7 0xb243fe85b90065)))))))))) (q (q (q (q (w 0x13248dc2f70692 0xc2c188834d12da 0x2a7425f89031236 0x9401382670b6e) (w 0x9e01283410372 0x15442a78c5105f1 0x2e2a481c601194e 0x246e6e584b900ca)) (q (w 0x3f44b384591b82 0x145c25f8917024e 0xd3c6e986730dca 0x1f82494c5c301fa) (w 0x26dc2528375069a 0xbe415a82010aae 0x143c481892905ee 0x29541d380be8aaf))) (q (q (w 0x1c40328061142a 0x372c40f85e70522 0xd9c29e858b18e2 0x1c607e8b9f08b2) (w 0x25c6ba81531105 0x290a40fc1a1033a 0x12fc4b6834f069a 0x207c33986e50a2e)) (q (w 0xbbc33180711207 0xc2c2e1850f01fa 0x1292038c5570622 0x120c1d18555136e) (w 0x326c1a78d229253 0x1c44948459069a 0x155c18583150622 0x4ac28785bd0b86)))) (q (w 0x1c601280270372 0x11644b3891b15a9 0x49c2e480fd15e6 0x1b9428b84bf122e) (w 0x99c1a78dd30ce6 0x259c6ef455781fa 0x2e7c52786010cbe 0x91b88b2))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(18,5111620353931892074176886505463833),(19,4888513848291723699513466741317657),(22,102033436494237837977510186441845366924979253846592756290212208774),(23,1035943376841785487),(24,9187514479438271463592),(25,8486448143090188738710),(26,11677712430),(27,1302623),(28,102266796662930),(31,932347937874485393),(35,7822338328240803946633),(36,7379494858986439647366),(38,569521333595312034896233693334),(39,626467181525569815587591618710),(49,133605361016971),(51,130305953980587),(52,3166841946425577551089311086220187494791651334),(53,13651113095330943262770),(56,330792845878511796023112042048912217071641),(59,5801308944721869864786460504481814),(65,100949106390483070995275783),(91,133055538421906),(105,111838108835827811588194388),(117,1012654900665982928595003260938),(118,6641625098238087536670),(119,1859759),(129,1026919682631073959),(137,716156463526002742),(141,101167351980179),(172,1825580289944514897476308764278790),(188,837756402579759239),(190,981886983952629915),(191,8412728724089973891266),(195,123157852962846),(211,716158662482206859),(226,80273610948643),(231,873790146729820294),(232,873792345753075846),(233,873796743799586950),(234,124804368777350),(235,14905419600110310195234),(236,5132043911673302753448106061742252),(237,873793445264703622),(238,873797843311214726),(245,107214464712872),(248,13208413748962376736809),(253,10847144907794660253702),(260,1035927981531660455),(261,1035923583082487942),(262,55919534564749182701256838),(265,891425031574011810672575840326),(272,2810221961447984455706882002248850121930571807),(278,8597119583838369095820),(287,10994736881380184383498),(293,837765199746654346),(294,1053937981860438154),(295,579412160262253580686080598158),(300,75264524651093524567433384),(306,9298276038914215755832),(308,1835103),(316,8043708237934213775455),(318,1507501),(319,70729023428980979499384970),(330,8892141388778314014750),(333,7490215850328657715346),(335,1080963428250927248),(344,18943527388892315203066625550404968466),(349,1139543759115411602),(353,837769598330101906),(354,1089973376620331187),(355,1089971177462849682),(356,1089973376486105234),(360,14905496164052754554914),(361,15532680958410100195348),(362,8929061901822569136274),(366,1135043461982617785),(377,6789226077372994994320),(388,247605237042488134778759692312),(390,133602945179801),(391,1121521114201645228),(395,716155913770188824),(410,102815814115470),(418,10671538203),(427,16980582641),(429,12175256455500821782538),(436,14794739153262386675778),(450,1468216364308684806),(451,1765467133854670854),(453,92369178402950),(454,8117553796212875042955),(455,127007687565462),(458,1035941177416278150),(466,73450730030264209198473366),(474,127007687368839),(477,1621361843598065704),(478,12175328519691929477130),(485,8670956114573656211590),(486,9298280542513910964393),(487,1053962173263995018),(488,1080965076914143279),(496,282270278373146871828672757766),(498,125359158288584),(499,76473745663680668939780273),(500,343045005923507239738332630102115289923615),(512,1094498968963268755),(516,1094498417932353582),(518,76171477058551796274004120),(521,599232499111764944048062873734),(522,8265127720761850642528),(529,8412670175645416308881),(530,138554573168849),(531,133605830647955),(539,8892357580805304238225),(541,9298212957725321977899),(544,1080987069898670224),(545,74962293209714411527602344),(550,1522266157712302098),(551,1751962932847730706),(554,8412665669296540106899),(560,73148535320217264954949770),(561,1094498968560877746),(566,133055739748507),(567,1058466873409224843),(568,5132034008455146133830219586699419),(571,6789163014883785252999),(574,950373884477653134),(589,1121521665232617625),(593,16711549081),(597,4722848418613416312911),(601,810742502202261534),(615,122408351372412926619615298),(618,13318999609771288756258),(623,9335079443522806939842),(624,8412710713539151020189),(627,138555110105300),(629,8412728729037172129949),(633,9335079443521531822237),(637,1135030266232520860),(638,113810125013131),(643,37782510797047329315872797),(648,14094483479),(658,194620672491619),(659,896375582583995310105178890287),(660,194621209395299),(662,6715326495144419672203),(663,16242229475),(664,16242262243),(681,8929264565456276480169),(683,12706343677698696088461900529800014180587950797608550494634015),(690,113652309276035493841911880),(691,13724936103172250435636),(692,9298276025712023183453),(695,995365892903387168),(698,5111783787408652625982783657197736),(699,1117020816129196200),(700,16108036281),(702,63145347830456800377844449370605707290),(705,1914089222441615402),(707,7158165463545855164550),(709,124806851911818),(713,626472924476854024459007885506),(715,269902968788159846498022473772),(716,1639378441399271468),(717,8929151935873978343439),(722,8633913996085943459883),(723,4464548966684787605536),(726,1135039063399415980),(727,1080994218401956012),(728,1135037413930541228),(729,138554573168844),(741,138555110105268),(744,623996742166823858302160109778),(745,63145348290971402350547985950191345693),(750,7140032168159245697032361563897888),(763,13651153627726985224245),(766,13724936101522781667380),(767,101715093700662),(769,1121529913448792245),(771,1139544311555612853),(772,8264979081079198007328),(773,576512433309696026),(774,9335169527061367455956),(775,5111783787408652626005323712725159),(776,1135043461982617780),(782,9187523499831867146419),(784,67707889381477186628796509),(787,1247046469598402444111371694857564723497525701960879218163743306932296),(788,133053122240658),(792,8929066404872709161106),(798,28455207006),(802,14351864145614343323654),(803,13651153631026661179442),(804,14499438098204019736582),(805,232746933813729620145547165710),(806,14315123789751604543522),(807,14942159955973048975366),(808,15089733908562725388294),(809,96217939026059),(810,229252134158362),(811,4722789852024635015190),(812,3481903),(813,16616688732438838669006218255830958086),(814,3547451),(815,16645005533),(817,326705303069969669306050332051775240265750),(820,3449113),(821,3514649),(822,5756032695184325312527),(823,3514653),(824,1080977169931051089),(825,3383583),(828,2744607),(829,4722789838828884672526),(830,3547423),(831,1026944424058904776),(832,1090000867967975594),(833,28992077918),(834,990912328437547147),(839,4722789847075960176654),(841,3547439),(843,41210489820901970435092231804929957910),(844,3187043),(845,8892357587952331268290),(847,4722789838828884672534),(850,3547447),(851,1139505275000307742),(852,3383611),(853,576512433309761578),(857,7261870236196289693586831184281622),(858,80273610948709),(859,14647165200672710262850),(860,2028448957264014187361744988487686),(861,14942313105852063088706),(862,711649014735487006),(863,1035908187906162790),(864,1089951383434608754),(865,15052993570294320398402),(867,3187019),(868,8892357587952868163778),(870,12359755430232475697184),(871,3481935),(872,3514703),(873,8264843959342521901073),(876,3383643),(877,86744375574962615928217629),(878,3514715),(880,1026915284316037259),(881,131951194357894),(883,833234658661392478),(884,2892057),(885,3514721),(886,702641815480746012),(888,1116972981198831736),(891,3449191),(892,3481959),(894,94909679945352030904270907),(897,3416427),(898,3481963),(901,1085495067505197165),(902,307042076661049923723839471650),(903,1053922586415644778),(904,3984978645767281827866),(905,1670905838619754552),(906,287236849347309189185243791398),(907,3449203),(909,15705358563),(911,3121529),(912,316949224343182218854402555936),(913,136355885244595),(914,87421510361227),(915,125356607938735),(916,4722803375466290036753),(918,3416445),(919,1026944423790395545),(921,576527280542302264),(922,7637699726526800527495),(923,27918336094),(924,28186771550),(925,68725987041312),(926,4722789838828884639758),(927,1414180314733232157),(931,837771247530205330),(932,8929264565456209174663),(949,684627416971264024),(967,23287824478),(968,10671595667),(985,133605831188693),(986,136904500150466),(1001,42041014003637768631516318605294952470),(1002,1053958323832209555),(1004,810742502202212376),(1006,837749804301860922),(1008,1026919683100868776),(1009,9335169527060293624013),(1011,927821796849270862),(1013,981864992377716826),(1015,1008886590141939808),(1016,116010826260658),(1017,10671513742),(1018,2454431560583041301546289728946210),(1020,68916852301775236653883546),(1022,1035943925054292115),(1024,91282754872004453815599118),(1026,128654538793098),(1028,1135006073687965820),(1029,1099011913835569335),(1030,86441664338046867269173273),(1032,9298280542513306992820),(1033,15369437304),(1034,2176968032516785356826),(1035,1878064824006098994),(1036,1040446976536535187),(1038,8412701700842472407194),(1039,47524322924691855586246767918727815190),(1043,113810125013137),(1071,125359426732182),(1073,539769061058762446553242501160),(1078,8633918497494601515146),(1143,1026937277300441282),(1144,31131869222130632009891854),(1145,1085492869623152834),(1146,8264979067335235330075),(1147,1117015867118985368),(1148,125358017364121),(1149,8486484160886587252763),(1150,1139536065151606978),(1151,8929151952371149709393),(1152,27717009502),(1153,1551053123971318769841523077310410062621735576025574924310),(1154,576514084926259232),(1155,9298212975316300472413),(1156,38689869460746878073749542),(1157,8486326530506415587462),(1158,576527279736995896),(1159,1058466873409683663),(1160,133605428519114),(1161,125358554357963),(1162,11142297321521979711530),(1163,1080983767806124125),(1164,28723642462),(1165,76473524226179044343996550),(1166,4722929496601251266651),(1167,10551947470165694996494),(1168,4722789847626051567654),(1169,11142315338119512449038),(1170,601707171482019217629267410998),(1171,100615985512590),(1172,626472622245376600603949727894),(1173,11179150264627227738126),(1174,837771247731761298),(1175,8412728728488691384474),(1176,1139547611231568050),(1177,13872496542762679066649),(1178,10671571097),(1179,10671562894),(1180,8265136760399987286172),(1181,873791246241448070),(1182,86871955701790),(1183,22482518110),(1184,125909182128248),(1185,16174735529),(1186,3449143),(1187,38689205310399632243949594),(1188,28413151371721600143802394),(1189,3416379),(1190,2580767),(1191,1134987379708313724),(1192,6862904954082770862138),(1193,1135009372759793820),(1194,1135009373028253852),(1195,9335079445721024839833),(1196,9335079445721964413122),(1197,1139531116141191322),(1198,11437499272096421175334),(1199,15772418144),(1200,878304192523108507),(1201,1026944424864284875),(1202,76171477315259723813372072),(1203,14765744323),(1204,69292378558581835830669463462978478111),(1205,1292563883072208918),(1206,16980418780),(1207,9335065931623943520450),(1208,2547999),(1209,1139544860908986573),(1210,15101296841),(1211,819735405792378934),(1212,38689426680315922522431502),(1213,76472970792326687528386754),(1214,3514655),(1215,113810125045899),(1216,113812004135051),(1217,133605831123122),(1218,9335065932174168965274),(1219,56523997397979358288265270),(1220,1292559484488826894),(1221,14315123807345938333762),(1222,96217939001483),(1223,87421510426771),(1224,102815008759955),(1225,16309330098),(1226,16980476117),(1227,842260551895662682),(1228,842269348257251467),(1229,1597590),(1230,15369625702),(1231,932341340804694166),(1232,1139539913039519898),(1233,2580791),(1234,2176963526167573512214),(1235,1139547611231699122),(1236,14698143891),(1238,3416411),(1239,1134993976173994014),(1240,136354475286653),(1241,1117015863494451230),(1242,1117015865105063990),(1243,139104530219221),(1244,954862087452139666),(1245,990912328639307915),(1246,1117005967889727583),(1247,29922832695026112912244742),(1248,824241204979908742),(1249,8633787858466026315806),(1250,8929278060856559296542),(1251,8080597228530393317516),(1252,8265123215508995563547),(1253,1117019166458519654),(1254,16309330130),(1255,232747236229651964539936358414),(1256,136355549806721),(1257,16711983288),(1258,1135030266030686301),(1259,1035935120370294823),(1260,1414189110826229786),(1261,1116994424628682904),(1262,3039547),(1263,11437445227251558137903),(1264,8486484158686758821927),(1265,1135009373095297180),(1266,14094508182),(1267,94904624852840169098043423),(1269,15503835214),(1270,1400645325454360590),(1271,3947868971642804027406),(1272,7600878300365559554063),(1273,2028404384168011861222355525255174),(1274,2170465435547780508135207559380998),(1275,9298275992726473170974),(1276,3416435),(1277,11142315338119445266446),(1278,55617118538808251510825103),(1279,92368641532038),(1280,599232499111764944048062873743),(1281,12550660243),(1282,990912328639078547),(1283,8523422703179470684310),(1284,9298167940976341516444),(1285,138550948733084),(1286,9150639005139001606187),(1287,130873009199293903900368938),(1288,8486511180284925698087),(1289,990912328639144095),(1290,626471110534645705914879328410),(1291,1135009372759728284),(1292,10551947470165694996502),(1293,87421509361679),(1294,13208332681418425950255),(1295,3121467),(1296,113810125013127),(1297,5111736728760132059917142681968796),(1298,1711498159119638644),(1299,8264857500385557954656),(1300,9335174031210079281335),(1301,1117015866649149592),(1302,139104060407925),(1303,711647911263723535),(1304,38689094629935189449990175),(1305,94018915745931),(1306,11476918411),(1307,1053962723153666195),(1308,927828394320977935),(1309,990912328639144083),(1310,16309305557),(1311,1414193508872806426),(1312,109411771653779054783848495),(1314,2039903),(1315,38689094571364202219560982),(1316,1058469622188712090),(1317,14698438810),(1318,93698170950993854387904562),(1319,134156727894235),(1320,72845898185577620919910594),(1321,9298086821201158496334),(1323,936859235224002700),(1324,101167351906355),(1325,9335151511563212128460),(1326,8412728722990328021142),(1327,133605361270938),(1328,8412728729038447247554),(1330,1026942225169875094),(1331,125359158337730),(1332,936862535503896711),(1333,9187577558973266985128),(1334,120407194755214),(1335,76473561182725834091962572),(1336,125359426732226),(1337,115462613680263),(1338,1121521666641985730),(1339,1026944424126046402),(1340,990879339733221515),(1341,116009148268691),(1342,1695939),(1343,1035929630799093894),(1344,1507377),(1345,7600896314770914394139),(1347,120410617782426),(1348,125908712800351),(1349,1080966175754780699),(1350,3947868970543292301326),(1351,1094498968359362743),(1352,1482928),(1353,131953543463056),(1354,16107970680),(1355,123709823754385),(1356,62871522033746114272919691),(1357,563016481593081912),(1358,576514084926357536),(1359,4722789871818260496410),(1360,8634067138824709456076),(1361,232749654376493142173167042574),(1362,104576695564619044209549341),(1363,1094477525197996179),(1364,86441553675596823252877329),(1365,104576031414278396255133725),(1366,86441664356061815668711446),(1367,5756068777307792465944),(1368,62871522110316104501043340),(1369,127007485812883),(1370,106390195055573523063111709),(1371,120407194837134),(1372,106390194929471083222999072),(1373,12349415569),(1374,1035925232752582790),(1375,9298280512273448837289),(1376,4722929486155688968221),(1377,66498742214450520209424524),(1378,11812544649),(1379,932332544376094859),(1380,21140340830),(1381,4722789853673566847002),(1382,38690090763102576200327190),(1383,1441849),(1384,15637807273),(1385,1950088878576943126),(1386,8486331036855090659496),(1387,100617260703910),(1388,76171477315285562537951401),(1389,15637872809),(1390,576529478290464848),(1391,1139547611231781084),(1392,1058469622188753101),(1393,1080992019110232231),(1394,12765561280205473407007),(1395,74961665912330613857763511),(1396,1058466873409683661),(1397,9298276039463033012434),(1398,4722911475605470371865),(1399,9335169527061703000269),(1400,1099011915244781735),(1402,986403780672577675),(1403,576512433309761562),(1404,123708816728209),(1405,9335079445721091997890),(1406,4722803383716721328160),(1407,15101239504),(1408,76473561164708137047490754),(1409,10671538315),(1410,38689094571355955815170065),(1411,232749654376493142173167067150),(1412,10551893412126692425745),(1413,1053937981860438159),(1414,1089970077414260850),(1415,1008905284121591904),(1416,8458366497383761163935109322858522),(1417,134156726722611),(1418,65893320073950822701056135),(1419,539804123671108462435275817104),(1420,38689094629935189449990173),(1421,1094475876803010707),(1422,120407194837142),(1423,828762948696940713),(1424,1026919682966675591),(1425,86441664446142054620454934),(1426,104575551798932480008347677),(1427,466993),(1428,47153494062834282639663137),(1429,87421241925767),(1430,10671472663),(1431,1080965077316993168),(1432,139103322202320),(1433,73450877653745949415497906),(1434,12765709898993713274909),(1435,1089973926376136850),(1436,14094033031),(1437,563016481593081948),(1438,901329760961706433388141428779),(1439,1139547061408858332),(1440,9335151509363786129602),(1441,6715331001493094449206),(1442,1711436585998639196),(1443,15385534868678362488858),(1444,12766097243746845032539),(1445,8080606234080112173199),(1446,76473007708337231801974940),(1447,1058448728716075162),(1448,10671472775),(1449,127007687123079),(1450,16174743697),(1451,7674768884196946591880),(1452,1058448728715903115),(1453,123615100291544634567647238),(1455,986403780672577695),(1456,819754099772031030),(1457,133606435250389),(1458,120960977551507),(1459,123709823770769),(1460,11812544665),(1461,11342651537),(1462,100066833702966),(1463,102816552386614),(1464,11585037213481465929757),(1465,101716369547318),(1466,10551947455322220896270),(1467,13892829214),(1468,702645114417979425),(1469,12349415561),(1470,711654512695975969),(1471,68915929865480813361356946),(1472,3732416491815380238939521087168526),(1473,13651113095330338922551),(1474,1950085030084952078),(1475,128655344099466),(1476,8929206030203710750855),(1477,873796744135131270),(1478,120407194714251),(1479,8966135548799832473746),(1480,14020102025498824892461),(1481,87421711663243),(1482,837768498281513018),(1483,986391134678106271),(1484,96217938993287),(1485,1035943376841785478),(1486,8486488675484553076870),(1487,133605831172274),(1488,133605831172277),(1489,8966135553747634798738),(1490,8929066404873044705419),(1491,120407194804371),(1492,1040432681274695830),(1493,981872140075745370),(1494,9298276039463032791218),(1495,7139725130917956001269065820905489),(1496,100616455315603),(1497,8634062630277010899082),(1498,1026919682631098536),(1499,1135026963334570077),(1500,8264857502583775559738),(1501,599219503048415525505760116879),(1502,54408008319311827923263546),(1503,73450028905343130795131018),(1504,12282224782),(1505,1099011912761753775),(1507,614085967153677263139039805575),(1508,1035943374761410694),(1509,115460466196614),(1510,8264979100320718872634),(1511,8966153560996902494342),(1512,96217939001479),(1513,824246152782233734),(1514,100617260753031),(1515,824246152782291087),(1516,9150512881256066981969),(1517,9298248997517256466510),(1518,9298248963432396005392),(1519,1974499),(1520,15772074038),(1521,8486321992267675230262),(1522,53199082445646305766228104),(1523,73146911988708436817862795),(1524,123707272921142),(1525,11745353863),(1526,6789199049178161004692),(1527,878300895263449260),(1528,1135028616763613340),(1529,1135030815786868892),(1530,16711549097),(1531,102816552026166),(1532,8412728724089973784721),(1533,9187577558973266985127),(1534,8043492043707663343646),(1535,104576031423286146071388186),(1536,16711606448),(1537,13355929156955920621615),(1538,9298140884736309698590),(1539,138555109933185),(1540,136901480038566),(1541,12282364073),(1542,12282355881),(1543,101167352037535),(1544,134704335896755),(1545,1080981022584717456),(1546,1094503367748239538),(1547,8929061902373466046630),(1548,101167352037529),(1549,828762948629766297),(1550,92369581219870),(1551,1026944423589068953),(1552,1085466478122352670),(1553,1085467577835462710),(1554,6863008536317665730587),(1555,819754100107386934),(1556,8412728727937257545882),(1557,1026944424864243906),(1558,1026944424931451074),(1559,123707272380440),(1560,564566551012904980684949651611),(1561,87421443252359),(1562,15033810990),(1563,9298167906338033598497),(1564,9298276039463032750258),(1565,120406858768467),(1566,13208386729564038815782),(1567,4722803383716653826077),(1568,129662017083155134676205597),(1569,9298086833846011830353),(1570,7600761199081552486428),(1572,599232499111751435999570624679),(1573,101167351849095),(1574,100615985537171),(1575,75264635363083714307678375),(1576,134156727894167),(1578,75264635363083714307678358),(1579,96217938968721),(1581,1116991675178483832),(1582,13087727775),(1584,13355924648408021327914),(1586,101167352135833),(1587,76171477315281164759933111),(1588,9298253489576172994732),(1589,1026944424931246237),(1590,73450729886136926427553966),(1591,76171477310752275358351477),(1592,124806650757288),(1595,1135040163111444597),(1596,8929206002164486258781),(1597,12349464745),(1598,9150404784419448447030),(1599,1058466323049701515),(1600,68915671629080378624761991),(1601,1044962122310926487),(1602,12349415591),(1603,69823878640316744065187990),(1604,601692661014597149105536589850),(1606,7600761169943218872347),(1607,9298280542513239851177),(1608,1121530463204958380),(1609,11437499272096421175318),(1610,1053941280395296874),(1611,579403091215366856953373089824),(1612,623996742129682639735615111224),(1613,927840490828922958),(1614,8486430115490425069607),(1615,981870484633411611),(1616,708167594684214036332414230542),(1617,139104932995256),(1618,38884340828268089537329373087879389198),(1619,1139547611231748280),(1620,8265123242997524987979),(1621,16712081577),(1622,544988887534665760),(1623,711654509138894875),(1624,113260301639771),(1625,6862891406993494630427),(1626,1008885483583037465),(1627,225322920576877649162462814222),(1628,8412526040113757683728),(1629,12987052816779059101776),(1630,1035926881885814886),(1631,9150620988537844391975),(1632,1094500068474699926),(1633,86441664356074460052430873),(1634,138555110105273),(1635,87421510344839),(1636,10671571079),(1637,8634112112688173015079),(1638,747786514375139103323181146126),(1639,138555110088899),(1641,87421711753363),(1642,123315045737123898500644930),(1643,96217939001489),(1644,1914089222441812010),(1645,87421711687819),(1646,117570471193471488694116358),(1647,108202698242201285848326219),(1648,117570471175457090184601610),(1649,9187564041576979857602),(1650,8412728728487013326993),(1651,123323642009937538569273382),(1652,72846488431829688402452620),(1653,11437526291494759424041),(1654,2028404386284037923464322595741730),(1655,14020102025498824810587),(1656,4722848419710780194863),(1657,11142630645075854876710),(1658,9187505493131415535773),(1659,6604510897970503704623),(1660,549957784193497929607120731413282958934050),(1661,1360188245690073102),(1662,122406174417886809864421391),(1663,950361788171845811),(1664,132506252443793),(1665,1089998668676251814),(1666,104576031414278396255363103),(1667,1414189110826254383),(1668,73450729872625577655386280),(1670,100948774286038799349047313),(1671,12282405030),(1672,86441553765684210439553055),(1673,73146875104243433854066857),(1674,9187505493132220842129),(1675,50184158065644464861326854018845368334),(1676,15369650290),(1677,125355601141899),(1678,9298140877039728304144),(1679,1080983767805583387),(1680,8412557569709464420506),(1682,264948488215860256965866528782),(1683,123314123386407213708361757),(1684,32342344752912628957028366),(1685,38689094625413994817773590),(1686,806214708352213018),(1688,4722848419710780170266),(1689,206716776947813),(1690,101167351930931),(1691,15827716260403152658446),(1693,6863008500583537827867),(1694,73148609107194111763841193),(1695,4722884448507799199770),(1696,6789163011584847675537),(1697,8154397742011788673160),(1698,106390194929471084095463497),(1699,68916483330841323259461772),(1700,8412526040113757782044),(1701,131953476337832),(1702,122407096840672632358789126),(1703,128651182932074),(1704,6862891410292029530143),(1705,108203104088588605979025455),(1706,8634004026296579121167),(1707,47524647443245514013252806691600973871),(1708,47524647472956074956047890093449797664),(1710,76473745663674068514472104),(1711,1139547610560651491),(1712,702640713216827423),(1713,139104865288312),(1714,133605830860978),(1715,11585037195888474447901),(1716,777501306705948902544131424303),(1718,6862837367096501084191),(1719,138554572284001),(1720,1080992565912002603),(1722,7600896314764337471503),(1723,8855265918329013084304),(1724,539789009958180624066190499854),(1725,86441775194167088290963478),(1727,6862891436128740794384),(1728,9150418327107859185784),(1729,981883686357368922),(1730,702645111263338527),(1731,711654513232846881),(1733,9150566947541339070491),(1734,810742502202146832),(1735,54408008319310178454085665),(1736,6862837345655286128655),(1738,9298275991627162722397),(1741,1135039057962475613),(1742,98967926145169),(1743,16711491729),(1744,5801393130689613225708247631265823),(1745,711652310518079505),(1746,711652313672720417),(1747,76170370100764090078830625),(1749,1080949682677227553),(1750,1089973376754573478),(1751,6789212565475876470904),(1752,1089965679099224178),(1753,119858043002970),(1755,34231393810884068181906870472183898134),(1758,76171477315289413983101113),(1759,343045005923586474852613335834057673736289),(1762,127007687237782),(1763,1040446974993031318),(1764,9298253508269481320616),(1765,4442367699071692376482391680868374),(1768,1058470721767563474),(1769,47524079486250547640262190856686264342),(1770,1135043461848514770),(1771,9298276039462563029170),(1773,623996742240606324399093170361),(1774,9298253520364914548919),(1776,131953476305053)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577435,get4 s2577435 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577435 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a724d5c60118a1 0x246c4f4c34f122e 0x155c2df871b024e 0x2e7c2c48dca8aaf) (w 0x99c2e4890308b2 0x240e07e81b90a1e 0x352c1a587330d2d 0x1c6c2f285ef173e)) (q (w 0xc4417789030b7e 0x155c17e830b062a 0x9401381b901fa 0x251c450455780e2) (w 0x11141a78a8b122e 0x9c0dc83a50066 0xe962ab8071004a 0x1a5e24183a30949))) (q (q (w 0x293c22c89b70c02 0x18045fd49038e36 0xdc41e78a689237 0xf3e00184a511ee) (w 0x246c1e78c850415 0x16fc38d8903136e 0x143c13382f9074a 0x1c401280270256)) (q (w 0xdd402743a58aae 0x114c133850f094a 0xc4418585570256 0x1c41d28315004a) (w 0x16844ca84a491ef 0x2734241804d0746 0x143c13385c911ee 0x1c401280270256)))) (q (q (q (w 0xc4418a830b0aae 0xf3c48545a1874a 0xde45a643cf85f6 0xf3c1a7834d0fc2) (w 0x1c6c4db869708b2 0xc5418885a10b7e 0x1c42ab83a50616 0x94095850f04ce)) (q (w 0xe9632a867480e3 0x940dc80fd0fa5 0x245c28b43cf8b86 0x207c1a786730dca) (w 0x371c2a8861c8aaf 0x15461e782f905ee 0x154c1a4802d165d 0x99c2a882f9040e))) (q (q (w 0xf3c038812b0a1e 0x352a016c027004a 0x154618883cf869a 0x9c01685a18616) (w 0x2fa016c5c3004a 0xf2c25d805d00b6 0x2b5410f821b039e 0x10644b382bb05ea)) (q (w 0x1b9428b851b097e 0x155c1a78dd30ce6 0x3f4093811f0cc6 0x1ff415d43cb84ce) (w 0x99c1e582f70066 0x168413385c90797 0x1c401380250372 0xf240e74557805a))))) (q (q (q (q (w 0xaec09d82f50976 0x3f4093811f0d3e 0x1ff450245a192ce 0xaee2d082f70576) (w 0x27a22d0cbcd1095 0x99c54e84bf0576 0x11fc25c461d8372 0x13c07e869f0276)) (q (w 0x6e44f4404f92da 0x6e454e84bf009e 0x1874188830b04ce 0x94038802d0aae) (w 0x960128341004e 0x1d12013cc410d61 0x13e20f802d96aa 0x943de8315120a))) (q (q (w 0x107c6ee802c80e3 0x1f4439d89050f7e 0x13a016c0250f7a 0x1f3454d890505fa) (w 0x1f4403887cf005a 0x943e580250f7a 0x13e6cf8c1c805b 0x1c60128abb1839)) (q (w 0xc2c188834b0965 0x368c3a2802500e2 0x94095802d1b0e 0xb601287cb0b72) (w 0x1c656a82b50965 0xcaa2abc34d0d4d 0x328c3e5461d995e 0x19560168025062a)))) (q (q (q (w 0x94353c5b70f95 0x23de1a78d868fa7 0x32bc1508b9f0f7d 0x8e41a7860b19e2) (w 0x1ee42da8bdf0f92 0x240e012802d0f96 0xc2c188834d0965 0xa6469e85cc9217)) (q (w 0x300c2c8855703c2 0x1ee42da87c9138a 0x32b420c87cb0f8e 0x240c39b8703005a) (w 0x9432a87cf0fa6 0x242c016812b11ee 0x61a016c025005a 0xf3401845578a1e))) (q (q (w 0x942ab802c8063 0xb61a38de0804b 0x2a2c3d4802713b1 0x239c42b88db005a) (w 0xd1c1a58c94804f 0x440e78c08879b 0x1f641a38d86839f 0x1f4e18683508cab)) (q (w 0x9e2de85b7004d 0xa6414b85c30cc5 0x80417c80fd06aa 0x2aec32a4027804e) (w 0x19561aa825d0e82 0x198e3ab83471971 0xb247bc1bb1ac2 0xd5412e88f7053a)))))) (q (q (q (q (q (w 0xb41008c18805b 0xd5412e86550fa6 0xb601280270376 0x212a32acb550e81) (w 0x24823e9c7950286 0xa040f689038472 0x242e60b8b95192a 0x246e1a3834b06aa)) (q (w 0x251e0a080850cf5 0x16dc4e2c4950f05 0x28160da87a893d3 0x16f42db891b004e) (w 0x345a013c02d0aa6 0xb632a81bb010a 0x276232acac91ad1 0x1e0a521c6751296))) (q (q (w 0x298e0128a558b6a 0x2a164e9860f182d 0xd52564c2d715a9 0x99c6bb4af39836) (w 0x3672531c5b514c6 0x2d761aa8b4d852e 0x34241a84bc5868e 0x2f361aa827d052e)) (q (w 0x298c0138267178a 0x2b546248c169837 0x311e1a38abb1883 0x2b54624c2d71881) (w 0x306c6238c519416 0x298e531802704ce 0x25f4349802d0f05 0x1e0411c89190d06)))) (q (q (q (w 0xb653180250ee2 0xd2c60dccf11729 0x2b5415a82a1079a 0x32521e6caf304ce) (w 0xa8415a8af39836 0xf3260dc26715aa 0xf360168a63004e 0x282c1aa825d1835)) (q (w 0xf365318027079a 0x238c46d8c7700d5 0x311e07981389837 0x87c63282c905e2) (w 0x298c48d81e1182e 0x3142016c3cd005a 0xb41e6802704ce 0xbe410087e0804f))) (q (q (w 0xb608c8c65061a 0x16d43e48d3519e1 0x1f2c3dc80250ece 0xd2c3ec4027804e) (w 0x9c18983110616 0x37246df421f804a 0x2cec3c28c890eee 0x5041508d310f02)) (q (w 0x36143b284d30a0e 0x1dc43c48787043e 0xc4c18a83110ece 0xd3c013c025004e) (w 0xc441a687d8843f 0x16fc3c042c98616 0x25c19787750472 0x197417b819f0542))))) (q (q (q (q (w 0x246434180fd12fa 0x1d940a08d850d3e 0x943b88767043e 0xb2601380250592) (w 0x239418983e70945 0x9b2178c5b50b7a 0xcbc35786591502 0x319417c82a103da)) (q (w 0x99c1788a0d0232 0x125442d87ad0282 0x50433d42f18626 0xb2410f82f0879b) (w 0x311465642f1804e 0x2df433d8b7d0282 0x4ec08c8cc08a0f 0x2124692884b0e52))) (q (q (w 0x214442a87950e9a 0x16e45be8a390a0e 0xc4c10f8b550b6a 0x2b2a178c2f10592) (w 0x7b411c82730336 0xbdc17c8d570542 0x1a0c07e897d0d26 0xcaa283cdb71232)) (q (w 0x215c341865d1516 0xc4c10f8c650542 0x3522178c2f10592 0x1e8c1a4867b852e) (w 0x6d46b0835504fa 0x1eb44a387609237 0xc4c1ab8b5510b6 0x154c24a8d62928f)))) (q (q (q (w 0x28643ce4a638626 0x325c44f4c53955a 0x87c2e1850698b3 0x317e2de82c90626) (w 0x9c16482f114c5 0xd2410d8dae94c7 0xf2a631c35504fa 0xbc44a383130b7e)) (q (w 0x9c531821f0592 0x251c53185c918e7 0x99c013821f0592 0x3f452c832e928f) (w 0x328462982390336 0x1e5461f884a865f 0x24644be8c59065e 0x126a197c6830cba))) (q (q (w 0x4ec3d6895b1496 0x24644be869f1af6 0xbe224dc3131026 0x126c07e82f718c6) (w 0x216a24dc313065e 0x87c4a3849b092a 0x126e63980270592 0x251e2db8c5f10ad)) (q (w 0x251c16483130795 0x9c2df82f10b6a 0x194469385a68797 0x4fc55c841f0106) (w 0x214c424874d027a 0x1f6c42788450f2a 0x16e451c8507033e 0x25f448086e516aa))))))) (q (q (q (q (q (q (w 0x251c1e589190da2 0x87c16483130936 0x17242b782ba827b 0x9c133832f027a) (w 0xf2c1648313043e 0x9c48d82f1128e 0x4f61648313043e 0x1ef209fc41f1959)) (q (w 0x1d1409f82bb8b72 0x12543e7831316aa 0x3b209fc13d0592 0x3b61aa834d0692) (w 0x3b45be813f0f95 0x87c1648313027a 0x3b619f8027804e 0x9409ec5b70f05))) (q (q (w 0xaf41f48b32827f 0xc43c1421f862a 0x99c3c3813f043e 0x2a7209fc027004a) (w 0x1254472421f9b36 0xd52164c13f0b6e 0xc4c164826718da 0x3062178c027027e)) (q (w 0xc42ba81e10c1e 0x9c189826713a6 0x2d542dc8bd88063 0xc46ca8afd11ca) (w 0xc4c013833f05e2 0x3612018c2c9027e 0x2afc6a4413f867e 0x274c251833b067a)))) (q (q (q (w 0x1eb2164c313067e 0x6d409f82c9067e 0x2e02018c0270062 0x2b643ec413f810a) (w 0xb2615e833b067a 0xb22178cb3b0f09 0x1d9426982f107d2 0x184c013826701da)) (q (w 0x9601880250f12 0x9601280ed1b09 0x9c19f85b7043d 0x1d5c3728bae8063) (w 0x1f844808c9b0f46 0xcf45aa85b91012 0x9f46a540ed867e 0x99c56a82b301da))) (q (q (w 0x9c01283130062 0x3b619e8d4a8063 0xc401385b90441 0x9c19f821e8063) (w 0x306c46940318062 0x886495826e843f 0x22ea164c7a31a91 0xcfc5be42f180d6)) (q (w 0x19ea197c0270062 0x1e8c1aa833b067a 0xc40da832f067e 0xd0401380250626) (w 0x960138557004e 0x2e5464a8cf715a9 0xd1c1aa834b0532 0x604493402784ce))))) (q (q (q (q (w 0x116410580031896 0x2c6c092803305f2 0x16dc01382670b72 0xad450b80250b6a) (w 0x16d42db80271446 0x6a2013c02504ce 0xf242c34031824a 0xa64620403386c6)) (q (w 0x3112197c34706aa 0x31221e5cc4309a6 0x99c1978a231416 0x9e2db8027004a) (w 0x303a197c15d12fd 0x941aa8b2f0436 0x92a013c267004e 0xa5c0f543e9946a))) (q (q (w 0x141e04c8b8c8937 0x2a722abcbd71781 0x46c2ab456f9b56 0x2702013c027004a) (w 0x31345e945759896 0x57401845a7804a 0x2ce42298bc68063 0xc54189830b0a1e)) (q (w 0x169c09081ad0622 0xc601280270062 0x120c34b855908c5 0x1e9c520879a8243) (w 0x182442d44638f3a 0x5c44e68cc08b4f 0x17842ae460988b2 0x2bc55989c08bc3)))) (q (q (q (w 0x2efc1da467b80ba 0x6b402e867b000a 0x9413381250352 0x82c5d848458062) (w 0x1740c0491b800a 0x251e22c8b389257 0x6b402e81811382 0x211448d81250352)) (q (w 0xc4401282670062 0xea40254031804e 0x2ec2025c0bb0182 0x155c15f845d0242) (w 0xc54189850f024a 0x4860128031004e 0xc4090891b0aad 0x9c188802504ce))) (q (q (w 0x6a433d81ac8063 0xea63a48121824a 0x246c422ca010359 0x99c2db895b824a) (w 0x9401880270622 0x288e6268556942f 0xc540188a1704c9 0x1d7a013c02705fa)) (q (w 0x45418b40318b36 0xb460e382d0862f 0x323a2cdc36b183d 0x141455c4a1783c2) (w 0x9662b88258946b 0x165a520c6431a89 0xb6c17945978a72 0xbce0e58cec85b7)))))) (q (q (q (q (q (w 0x1fe2386c5390e19 0x72c32d47f99496 0x2476320891c8cb7 0x93a523c50d148d) (w 0x274c307424f83be 0x29663208a9c8c1f 0x25a2034c1bd00d1 0xdd42cd49698a06)) (q (w 0x28d63218a348b37 0x33ba282c5051481 0x14245ff4a418c82 0x298e3028a6e8a13) (w 0x11c2281c5031239 0x19044b444718b3e 0x25a620f8402923b 0x32545868c6f05e1))) (q (q (w 0x1732178c2a10fc2 0x6b2537c3f107d6 0x2ae650181a91776 0x2ce210fc21f11c9) (w 0x2ae40134b1b816e 0x31a255cc025024a 0x2ae415e82f7067a 0x9e0128027024a)) (q (w 0x1d34424808912d1 0x2cce14b8c0a9573 0x2c560178b151735 0x33c457b81490f4d) (w 0x2804188811a971b 0x256e09281ad12b6 0xc4c34b837b0021 0x46c071834d1666)))) (q (q (q (w 0x256c3a484610cf6 0x6b402e83490682 0x15d2230c1250352 0x6a40d6805d0236) (w 0xd3c0c04575824a 0x270459c84590cf7 0x4940d481ad00ba 0x1174494891a8e93)) (q (w 0x49423083410e92 0xc542ba83130622 0x143c01280270aea 0x16e4442402584ce) (w 0xafc14d4461812e 0x2ebe2f684b9096a 0x19d44a58d710659 0x2f0666d87ee9777))) (q (q (w 0x250c19e833b161d 0x2f5e0a487ae978f 0x1d0a5ecc05d015d 0x275459d4bff836e) (w 0x302e45a88b3116e 0x1eba557caaf0ecd 0x1ea2607c7d10362 0x316a60cc7cb0362)) (q (w 0x2c3260dc33d0676 0x2c3a60fc33d0676 0xd1c62d4c3f868e 0x2abc0d88bfe988b) (w 0x25f40d98aac97ff 0xb6c48c879f01fa 0x1d54587884d068e 0x2d544a187c1178e))))) (q (q (q (q (w 0xb6e189835504ba 0x73a556c4990d91 0x7ac6d78007001a 0x274c309833b157e) (w 0x188a0e7c25d062a 0xc5416b82e104b2 0x6b45ec81a884b3 0x2f1e26d8b3e957f)) (q (w 0x2ac24c2c4db1309 0x2e3444f4a5794ae 0x52444e4b8d99e2 0x1b4c3e04bd98f4a) (w 0xd2369cb7d0eaa 0x2aa43e54b7d8b76 0xa2c1448c449553 0x2b6456a4c4586aa))) (q (q (w 0x1c6c15e8c670b76 0x4fc3ae4c498b6a 0x4fe1408b4d0f96 0x4fc60ccc190f05) (w 0xcfc1a985750676 0xc446a54c599042 0x31645488355067a 0x317e04b8b8098b3)) (q (w 0x30e2631c1b10f3d 0x319e15e871b0676 0xcec634c28b1a95 0x316662c8355067a) (w 0x3164188830b01d9 0x208401288b081db 0x31b6076848f18b3 0x31b419e81fd1a95)))) (q (q (q (w 0x319408c82f90566 0x3102076c0ed0626 0x2b22159cc170436 0x31061aa82b303c2) (w 0x1c9a634c28918d1 0x3b46208c6903d2 0xbf4132472786aa 0x283a393c7271883)) (q (w 0x31b601a8a0f8472 0x1e0c07e81251551 0xc343ae82f71142 0x31a414682b51742) (w 0xa0463688570e36 0x215c341867d11b6 0xc3639380ed06aa 0x293c22c85c71bb5))) (q (q (w 0xa845cf88a09553 0x182a5b8ccf116e2 0x228426481490afa 0x239c5b888211552) (w 0x1cac341865d11b6 0x208639b89ad1202 0x352c410834b0f51 0xc34185831110ae)) (q (w 0xc3639380ed0e36 0xd4416b85c115a9 0xd546d6825d0436 0xd42393c0ed061a) (w 0x17045e6827d1526 0x1c9e18680ed0e4e 0x1c9a410c4bf1675 0x2c4c59247279882)))))))) (q (q (q (q (q (q (q (w 0x1aa635486d90656 0x1164554cae114e1 0x3224150873e9627 0x2c4c45084c90292) (w 0x1ea445886830cba 0x9466788c310ae 0xc3439385c1006a 0x344a076c8e701da)) (q (w 0xd1c159472783c2 0xc2c1888de0964b 0x86c2478b0e96e3 0x4fa08cc11905f2) (w 0x2d343c1875d036e 0x9f41a381190f96 0xd4012857506aa 0xc342e080ed16e2))) (q (q (w 0x3114592835481db 0x6a45818180827f 0x154e1888552861b 0xaf456c833b12c9) (w 0x50419549658b7a 0x2c962aa848295b3 0x375c6ed82ef0bc6 0x89c6418c86979b)) (q (w 0x97459781e30402 0xcec1aa8b4d06aa 0x311607685bd0a62 0x240e3dc89030f91) (w 0x1dc46ba81b11701 0x35541384b818f2a 0x1eaa507c693141e 0x1a0a634c7850362)))) (q (q (q (w 0x170c4818b81141e 0xb5c63285bd006a 0x31146d6835103da 0x15d41aa828104ba) (w 0x25c546490381da 0x325464d8b950282 0x283e14082910592 0x182a42fc42f10bd)) (q (w 0x31044814b818282 0x343c1708af09207 0xd5412e8351056a 0x145df8b3895e3) (w 0x33142f44bbf80ba 0x2ec415f84830ab2 0x1745df89c108ba 0x156609281a9035a))) (q (q (w 0x215c5458bbb1941 0x17a651c87cb17fe 0x2eee2de84591799 0x12c058800f14e1) (w 0x295c217885f024e 0x283c4f1826103ce 0xc44189830b0f96 0x17a401a80251162)) (q (w 0xc4c2ac85c31776 0x16f44b2803515e2 0x3b42e280ed1206 0x242a507c33f1207) (w 0x3262485c355068e 0x242c578c2fd0616 0xd407685531217 0x16f4481834b141e))))) (q (q (q (q (w 0x178417d4bbb81da 0x2ce410383930af2 0x6a40ae81ad1382 0x17860928575189a) (w 0x1d7445081b7196d 0x2efe42b8d710f06 0x12e45e6c4dd1161 0x1f2c5df845902ce)) (q (w 0x333c2e185871472 0xb417c82bf024e 0xa040f1820115ae 0x16f41aa8b2f0696) (w 0x945b880350bc2 0x2d32016c0ed006a 0xc2c6a54201868e 0xb4599834b178a))) (q (q (w 0x17144818a0f1776 0x17842ac402d81da 0xcec17840ed8aea 0x1cdc4fc8af115aa) (w 0xb42da8943067a 0x6c4230819e85e3 0x30fa230c84d0282 0x11843cf85598696)) (q (w 0x246416d897d0ef2 0xb44a180250f82 0x1f4441088f285b7 0x11863e287bb0f9a) (w 0x23722f0c6e718a1 0x17843d588591ace 0x1184341865d006a 0xb6c01685b512b6)))) (q (q (q (w 0x1786178803512b6 0x67c04b85b91129 0x1ebc3c48141181e 0x25f423085e110ba) (w 0xb6c247802d1232 0xb6e178803512b6 0xb41a589431215 0xb6c17880350b6a)) (q (w 0x250c60d42db805a 0x11862da865485e3 0x11841a58d81027d 0x20944a182f112b6) (w 0xb42db802d05b6 0x5245cf8896827f 0x8e4678860b0542 0x1c6c426879f115e))) (q (q (w 0x182a16dc035004a 0x1f243df8239195e 0x2145ba42f18f72 0x118642587950e9a) (w 0x11645d787b315d5 0x246c6de892a8bc3 0x4942ba81a9035a 0x32840cd89d88cab)) (q (w 0x19746ac807708c2 0x2ffc48c868312fa 0x98c4f142f185e2 0xa7421c83550886) (w 0xb6c245848f05e2 0x250c32a85e1006a 0xb462485b50e36 0x4ec30542db827e)))))) (q (q (q (q (q (w 0xbc611c81250352 0x19744f382a11871 0x27343f046558d06 0x19546c18459173e) (w 0x2e5464a82f1183a 0x250c16d834b068e 0x16d4624871b006a 0x290a09fc02d027e)) (q (w 0x16dc09f42db82a6 0xc44393413f805a 0x1b9e22e88188cab 0xb601685bb027d) (w 0xd4c159413f8682 0xace09f802d0692 0xacc1a4855106a9 0x6c41e642b3805a))) (q (q (w 0x326c25982c9012e 0x15465ca83cd8fb2 0x2b52393c4db175d 0x11643934819963e) (w 0x16ac03a83f48e4f 0x5fc4ac89c1081e 0x122c539848314ba 0xafc2ef87e11336)) (q (w 0x2e0203ac54305de 0x22bc3e0879f0472 0x3744393440f909a 0x1f2a2d5c45909b6) (w 0x215c2d58a391af2 0xa5c23045ab8b7e 0x1ee45ca897d0362 0x2e3448c87710f2a)))) (q (q (q (w 0x46420782a10e4e 0xd5413e834f1032 0x4fc01a80250aea 0x103e38d802d0692) (w 0x2bea230c91b0e91 0x17b41b2817f0916 0x1d64db854300ea 0x17941a682a115e5)) (q (w 0x103c18888b100ea 0xd4012871b0b92 0xb41a482b3027e 0x326c62f807080eb) (w 0x22c414085ab052e 0xd5413e8025069e 0xacc03a85bf0aea 0x4fc01a802d0692))) (q (q (w 0x1e2c0de8744881f 0xb222d5cbff155e 0xa5c03887d90362 0xd3c08c840f0b56) (w 0x942ba835504fa 0xacc01a802d0692 0xd3c1a6855080e3 0x1c4189831108c2)) (q (w 0xacc1a480750b7e 0x1c609f802d006a 0xf3a03ac1490a11 0xace32a81198692) (w 0xc4e1a68c0d1a95 0x170438d82b30c0e 0x1c609f802d00e2 0x250c1a4834d161d))))) (q (q (q (q (w 0xd40128071005a 0x103e2dc8c9a8567 0x16445e38d83076e 0x2c342918c030b0a) (w 0x16d464a8239197a 0xcb43938c9e88c3 0x1c0c2598461069e 0x1a0c39b82f10cba)) (q (w 0xd3464a8b950472 0x1c6c15989430692 0x4fc01680350b6a 0x1c603885bb00e2) (w 0x120a09fc2db1a21 0x12d42aa80650b16 0x116426d87270972 0x2ef41788c948567))) (q (q (w 0xea40d48557069a 0x16f401a8349024a 0xbc60388553005a 0xf321d4c34d1729) (w 0xea41a7848f069a 0x31642a985c305e2 0x1c41a080350692 0x37145d842f1805a)) (q (w 0xea6092874908ba 0xea424782b30bd1 0x170c2de8341006a 0xb41788c5900e2) (w 0x6c416d8ca0879b 0x1f642598d83012e 0xd3464a8c9b0592 0x123c15983cd1666)))) (q (q (q (w 0x170c1d48857069e 0xd241a0803505e2 0xb403885bd18b2 0x23ca159c0710b8a) (w 0x16dc15942db92b2 0x29fc5d8407180e2 0x57c376411b8236 0x34ac44142b382d6)) (q (w 0x5b45e942f19092 0xf3622985e68753 0x1002229c9ff0271 0x5bc3784401857e) (w 0x336c378446182d6 0x291c646869e8aa3 0x2de05b8b9a8aaf 0x1ef21d4c1710751))) (q (q (w 0x33022c5c7c90a12 0x143444145df823e 0x18422f4ccb10f7e 0x2e84527848512de) (w 0x2914004826908b2 0xefc50084168c0f 0x1d1653882688c23 0x230c53847498012)) (q (w 0x1084308482184d2 0x181c00480051042 0x49c1c882690e36 0x143444446118b8e) (w 0x143444748258f8a 0xd0430889038f96 0x31dc389821e8c23 0xa84472863b8c76))))))) (q (q (q (q (q (q (w 0x29a462582fb05fa 0x208421083bf082e 0x1c6c3038a450012 0x49c1c882690c22) (w 0xa8417e863a8723 0x17241018bd505f2 0xe4452289bd024e 0xe4638d86070c22)) (q (w 0x249a308c1271441 0x80c05382d502e6 0x18442e48127000a 0xe4638d86070722) (w 0xddc00484d90d91 0x9a42dc88250e92 0x1442246118722 0x184438d8607024e))) (q (q (w 0x6a21c8c3910b76 0x49c308839102e6 0x16dc2bc82f88723 0xe4c22c85310aba) (w 0x49c1c88207076a 0x2b844e68748840f 0x163a1c8c26908b2 0x1504412824b078e)) (q (w 0xd2c026424b83ce 0x5e416a81ff068e 0x9a412587491492 0xe4429780050006) (w 0x20920bcc127040e 0x1a02125c7490b7e 0xcdc02682d58b46 0xbe417d830b0622)))) (q (q (q (w 0xcdc16a42fb86f2 0xde409382f71902 0xb5612182d4866f 0x7fc19b830b0099) (w 0x9a4524837905f6 0x49c1c883c305aa 0x81c0bc824b040e 0x16f401b82070b82)) (q (w 0x142c450404d840e 0x5e602681278f96 0x7fe3e2850b1135 0x2e220bcc03702f1) (w 0x1458d4207800a 0xdc42cf8b008497 0x16e401b85e885ab 0x2b1a026c179009a))) (q (q (w 0x12441be417982e2 0x1374575896105f7 0x12d426d84d909ae 0x494177803314be) (w 0x10044e6804d04d2 0xce22c8a8f0bda 0x29740e984d91375 0x13413480331336)) (q (w 0x11642f68401139a 0x1af428687e68067 0x9a45438a7085df 0x178219bc459139a) (w 0x1c9c26c84d705f6 0xcdc0328167096a 0x2e6c09282ef001e 0x9a42008a8f0066))))) (q (q (q (q (w 0xce22c89cd009a 0xcc1b38aa90e35 0xbee22c89cd04d2 0xcde35e850b0fd5) (w 0x2baa1c8c6050799 0xed6246848508fe 0xbee01b82fb024d 0x29721e6c5c70825)) (q (w 0x1006245801308aa 0x1b8a22ac47f0969 0x1234378450b809a 0xefc46184008a1b) (w 0x2d9426c88208803 0x47c22d8b9b0802 0x134134850b0026 0x5dc1e64401824e))) (q (q (w 0xbec02684550976 0xf3620083c90016 0x230c200800f0e89 0xf3613483cd09b2) (w 0x29c4200c3c50969 0x1156007826908fe 0xf3609383cd1205 0xcde0078013066d)) (q (w 0xea609283a90351 0x14c61e6850b809a 0x1340d680ab0235 0xf34092804d1382) (w 0x2ae1e6812509fa 0x4945cd8a7b016d 0xbec1e685310156 0x2de2dc80ab809a)))) (q (q (q (w 0x12ea08dc11f1739 0x29c420983c502ee 0x3c412826908aa 0x16ec026811b05de) (w 0x17a40558bdf0066 0x20941348c2d016e 0x17a408d82ef001e 0x9a2019c04d016e)) (q (w 0xdc01940ab8a3e 0x28ea05bc5c30067 0x4c177411b88b6 0x100455042ef801e) (w 0x1341778c2c85f7 0x2ac05b882504d2 0x2ec21d4c04d0752 0x17424189c10ab6))) (q (q (w 0x1340d481ad08da 0x2dc1d485e9024a 0x3b21e6c0ab0066 0x1744ac89c11406) (w 0x6a40d6848d0916 0x2a240268269079a 0xea42f48c5d024a 0x16dc0558033016e)) (q (w 0x209453840ed8066 0x134177842d0753 0x240c07682690852 0x12343f18a70879b) (w 0x136426b88ee8803 0x2de05b83cc8827 0x2ec413c43cd8a16 0x6b4090805d040a)))))) (q (q (q (q (q (w 0x9a42428bf90352 0x317409280ed009a 0xf345448033016e 0x10844ce8a70809b) (w 0x15141348c5d009a 0xce05b80ed0066 0x240a026c00905dd 0x209413484850d36)) (q (w 0x208205bc0ab009a 0x259c05584290842 0x176a05bc269016e 0x16e42f440ed93ba) (w 0x81600483368243 0x7fc2f48a770155 0x2ae05b820504d2 0x10a42108a6302fd))) (q (q (w 0x136402683a8816f 0x266a026c0ab04d2 0x7fe00480130252 0x21fc1be420594e2) (w 0x9e6246848b1196 0x136401988c30409 0x16e4134848f0156 0x1360908033809a)) (q (w 0xce0268033024d 0xca026c1231655 0x115c5504033806e 0x444510403786ee) (w 0x48622d8bb28157 0x1ea093c17108dd 0x81605e80c304be 0x97e41d89d91051)))) (q (q (q (w 0x9a6548832306a9 0xbbe0b5816f0dc5 0xcde1aa89db13c5 0xea6461887706f9) (w 0xd9c1b28013171d 0x48c05481ae879b 0x11560918a208853 0x115e64989a3147d)) (q (w 0x239a236c0331201 0x1424453446f8c7e 0x229a27ec8e1112a 0x1e3c284450b97ae) (w 0x156e18387808a63 0x1d4a2aec63f11c9 0xcc695873d010e 0x1ef425587c88af3))) (q (q (w 0x15e417845a38f7e 0x54c25642f18066 0x111425545798066 0x17a63c785788bc3) (w 0x36943bc8cb50f81 0x181e47b8b0e8c0b 0x2522308ca310fa1 0x1a06019863b8292)) (q (w 0x1eb43b28aed0f25 0xedc34047138066 0xcc6b78a9c8e4f 0x1d266cf8d4a8e8b) (w 0x1f2a3f1c2970189 0x2e2a410c8a11a0a 0xcc03848258246 0xcc6968c88908b))))) (q (q (q (q (w 0x240e11c872691df 0x242e1b8837309ed 0x1d8a48dc3b71291 0xcc44a8c431a1a) (w 0x256e0a988ee924f 0x1a3e01981f50d1d 0x168c3d9844515d5 0x267625f85b70e36)) (q (w 0xcc4428531115d 0x9e0138b7c8a63 0x1ecc57584450bd1 0xcc25f85b70e36) (w 0xd2c5488b0e8bd3 0x9e0198026936f 0x8b24deccab0ab1 0xfac14e85cd0946))) (q (q (w 0x23ba4e0c3f307e2 0x15e42d148ef8292 0x7a429e8c3893b3 0x279e22e82c293bb) (w 0x236c3d48d710e4d 0x3743a349ff864a 0xfa612d83e88e8f 0x8b2500c94b1239)) (q (w 0x23b2116c3eb07e6 0xcc57e4a0f88de 0x157447787a89487 0x16dc4504a458b6e) (w 0x123425f8a4514bb 0x18fc03882c2948b 0x273446589dd08ba 0x23ba4eec03303d2)))) (q (q (q (w 0x220c449879b0c7e 0x1e9c2ca846294d3 0x16ec2da87f5006a 0x18643d485fb0bf2) (w 0x1c4c381871d060e 0x1e343cb87650f26 0x1cdc48087ad0f4a 0x118e019807111de)) (q (w 0x28343d6872711bd 0x157431f85bb0b6a 0x118e534832508c6 0x218c2da8595113d) (w 0x17e42b185611142 0x18bc316861b0bf6 0x20c4396871d060e 0x18fc03887371202))) (q (q (w 0x118c4528777113a 0x31ac5388a4507a6 0x12fc246848f13ba 0x1f02231c033064a) (w 0x26b4284461b92b6 0x4540d487370276 0x22c2389c033094a 0x22143898727937a)) (q (w 0x28c43e04713915e 0xedc23984bf0e26 0x1c4e0198885115e 0x225c38987271361) (w 0x2ce2389c90b09f6 0xcc3f38737168e 0x1c3c2228b388e4f 0x1e360198509095a))))))))) (q (q (q (q (q (q (q (q (w 0x1e5e01987270f1e 0x1bac3a9841f0a25 0x220c3f58919013a 0x4ec0ae815b0f2e) (w 0xcc49b81150352 0x1e5c4ad87bc8f2f 0x19044858473094a 0x12fc23184fb0e26)) (q (w 0x1e5c2f4899c90c7 0x19044858473094a 0x12fc23184fb0e26 0x26b441088da8bd3) (w 0x17a401986410e6e 0x11cc252879710c6 0x13ec38986411216 0x3122f4c4bf08c6))) (q (q (w 0xa7422188218086 0x2a7445081bb0ea6 0x12943cb85e90f7e 0xfac48584fb097e) (w 0x11cc27b83f307e2 0xcc23187130c82 0x218e1a58c9a8bd3 0x218a480c3471956)) (q (w 0x1d140e187511b3e 0x1d161a387751202 0x1a3c3a8c0890029 0x3254003823916c2) (w 0x3401a8027197a 0x32ac2dd834b0022 0xcc1bc85b71382 0x2d346cf8ab0804f)))) (q (q (q (w 0x246437585130ce2 0x1d1401388638066 0xfcc1f584bf068e 0x13dc48584fb0c82) (w 0x17a424a871308e6 0x2d240d445e988c6 0xcc49b8115005e 0x1cdc4d6861b0e27)) (q (w 0x186e0198c07112e 0x1cdc4d687131141 0x1f2a3a2c0330b6a 0xcc39b894b123a) (w 0x186c3a285b51142 0x17a230dc4a5180e 0x218a480c46312be 0x1254431c3470b6a))) (q (q (w 0x6e43e5491d8c82 0x24041f9891c92b7 0x13dc1f585bd0c36 0x11cc23184fb1216) (w 0x31ea231c5e9097e 0x34443e045e9863a 0x10ec196461b912e 0x142c19285bb006a)) (q (w 0x11bc39b49018066 0x1b7c4d6865d1202 0xcc28588ed09fa 0x24062da88e688df) (w 0x12fc2468c6b08de 0x2baa237c463119e 0x238438d891d8bc2 0xedc3cb8610933b))))) (q (q (q (q (w 0xcc44a88a711c2 0x12fc2528c071202 0x118c45b890b09f6 0x239a308c47308de) (w 0x9e44a8347004e 0xd40e186cd124d 0x27042dd8c430ec6 0xedc25f80271ade)) (q (w 0xcc44a88a711c2 0x22da013c4950f12 0x233c53384bf10c6 0x16d46b746cd87e6) (w 0x125401388b70d9a 0x242c45b84f70c22 0x11cc231846f09f6 0x1d603a879e804f))) (q (q (w 0x22bc6548ae50f81 0xcc4b5819c88c7 0xcc3c7846288df 0x18461b8893888c7) (w 0x5241db82391291 0x226c44487a3117e 0x13a41d446cd8066 0x279c2f143a989da)) (q (w 0x1e3e2e2871b1786 0x1e5e44286431125 0x218e587864318b5 0x8e45068643115d) (w 0x24060198325006a 0x242e4528643112d 0xc3408a8a991755 0x27342f088be924f)))) (q (q (q (w 0x1d444249399112 0x1cdc47e89ad115e 0x1d601984bf1272 0x49415086571065) (w 0x17bc53285e701fa 0x118c2558733088a 0x22bc44288ab097e 0x32a431d44638066)) (q (w 0x23f4457879f1202 0x16ec01a80750d9a 0x18ee0198027097e 0x1c423183071065) (w 0x18ea231c033116a 0xea231dc027069e 0x274403a43a98916 0x1d6013863b0752))) (q (q (w 0x13d424984630ef1 0x2744455807509e6 0x1d6013863b0752 0x1d44af85b50751) (w 0x18d42f14075804e 0x1c4c4ec84450753 0x129425f8737135a 0x11cc30885b70e36)) (q (w 0xcc01380750a1e 0x237c0a4891a88c7 0x190c48087970f5a 0x143c25f85bb08c6) (w 0x109a231c03300ea 0xc340d4845d164a 0x28142c544f3822a 0x26b427984f5995e)))))) (q (q (q (q (q (w 0xcc1928737153a 0x13d22c5c50f13a2 0x1cdc54e89ad0e26 0xcc28789d10b16) (w 0x12fc30884a508c6 0xd3c03a850f08e6 0x28143e54463804e 0x143c4e88a9d0e8a)) (q (w 0x184425285b50066 0x143c23984bf0b7a 0x9c1a7846300ea 0x45422e8b1480eb) (w 0x1efc3a985b7124e 0x2a740da81c11142 0x225c3218a67097e 0x12943ce8325114a))) (q (q (w 0x11cc27c83f30c22 0x9c03a889b11fa 0x1d6013834f0066 0x223a231c1490d51) (w 0x26ac62a44f593fe 0x1e3c2e283150e36 0x13e630083570692 0x1c6c2c5c56d1921)) (q (w 0x13d427c80348c77 0x9c19284bf06ae 0x228227ac03300ea 0x1d427a84f986ae) (w 0x13d6013834f004e 0xd52231c03308c5 0xd5c587831f07ce 0x1d2433846a9869a)))) (q (q (q (w 0x1ea228ac0330a2a 0x367c6c7446388c6 0x118c372851516f2 0xd5c1a683490d52) (w 0x13e424a8601091a 0x1d401384bf0b7a 0x9e013834f09ea 0xdb41b7863509fd)) (q (w 0x333c24684f680eb 0x2b9a231c36d06de 0x1d4231860109e2 0xd841b783cd0bc6) (w 0x9c1b3836b06ca 0x1b6c6d04027864a 0x22543d788e10fa2 0x1e6c25587a680eb))) (q (q (w 0x4ec3c6872689eb 0x26640d481ad135a 0x2bac22e83b50e6e 0x1c6c1da44f98066) (w 0x4ec3dc81a90b6e 0x1cdc4d685091556 0x2154424884b097e 0xcc27d80270f2a)) (q (w 0x217442d863f10ae 0x2cd427a4515804e 0xcc2d18737135a 0x4ec0d4807509eb) (w 0xcc39b89ad095a 0x110c56885cc8b47 0x2afc19d80068d53 0x32fc08289ce8d9b))))) (q (q (q (q (w 0x18fc3c387cf1082 0x16ac01985a300ea 0xa6414e86cd1472 0x123c23f86a90502) (w 0xfac1f88445067a 0x121427f8aeb06f2 0x16dc5ef840918ce 0x14545f884bf0b76)) (q (w 0x2b3441e407589f6 0xa8447280330f06 0x120c07e865f0bce 0x25942478aeb0aaa) (w 0x168e27d848509f6 0x111423f83450959 0x12fc39b89ad0b46 0x157450743458066))) (q (q (w 0x1f2c60c85568abb 0x2aac3e845578066 0x168e44a87af11c2 0x2bac2aa85110aad) (w 0x26b42d184f5088a 0xd14019855d0e6e 0x17142048485091e 0x157427d8bf1097e)) (q (w 0x13d44ce8894868b 0x1724575844509f2 0x15741a2871b090a 0x13ec28a84bf00ea) (w 0xed467986a880eb 0x13fc1f883eb0e36 0x2fc420481f5090a 0x1a4c4188a5d113a)))) (q (q (q (w 0x13ec01685bb0d06 0x1d445388a50c7e 0xa0435443458066 0xd143df809712f2) (w 0xb441885bb0812 0x227445388a50c7e 0x121427f83f107d6 0x13ec03a888314ba)) (q (w 0x1d4450803317e2 0x32c2fc82b080eb 0x1ccc1758561059e 0xc1c0fa890d149a) (w 0x21d43c188d3107a 0x1a0c35288e51182 0x239c2e085cf0066 0x170420483d3004e))) (q (q (w 0x15740168bf109fe 0x16d401984fb091e 0x13ec03a85bd090a 0x1a3a016c4fb091a) (w 0x7d43a54075812e 0x1ecc48e42b18eb2 0x216c31f85b70e36 0x12fc424885510ba)) (q (w 0xd16016833f004e 0x19044e0893f1571 0xedc246884d09ee 0x212442a885d006a) (w 0x190444a43b58066 0xcfc1da4409910a 0xd142db871b0f66 0xd1601680270b76))))))) (q (q (q (q (q (q (w 0x9c1a2833f1095 0xedc46d4345805a 0x2c8a1dac033080e 0x20f43e58783020a) (w 0x9140e844f58066 0xd1419f885689ef 0x215a1a2c027005a 0xd1427cc0270b6a)) (q (w 0x20f2016c02d067e 0x1f2a1a2c8d303ea 0x1d6469883d00ea 0xb228acd6f1161) (w 0x155e013885111fa 0x21243dc8d751a51 0x6fc27987708b47 0x171401a85a30b4e))) (q (q (w 0x1e5442688551096 0x43c5cd44f38066 0x17845c784a5000a 0x12fc279871b08e6) (w 0x190c424884b10aa 0x1844013884d10b6 0x1296016834f0aae 0xb4279c35710ad)) (q (w 0x129627c84a5004e 0x2a7227cc0330e71 0xcc54f45578066 0xb41a084a48b47) (w 0x169e5fe87c8894b 0x21321f3c22307cd 0x2144038864311fa 0xb4013803310b6)))) (q (q (q (w 0x1c60168341094a 0x202c1a1830f0fe1 0x13cc3008a29057a 0x9c01684a500e2) (w 0xd941d48462804f 0x224a013c02706ce 0x287c5a2402d97b6 0xcc39040718656)) (q (w 0x676019819c857b 0x146a0d0c0330341 0xcc28b430f8066 0x67e019819e8687) (w 0x12ba0d1c0330345 0xcc25643a98066 0x1296019851888c7 0x12c2256c0330a25))) (q (q (w 0xcc20144af8066 0x101601984048807 0x1cf2203c033080d 0xcc55144b18066) (w 0x144e0198a9a89e7 0x1cca28bc0330cad 0xcc34145198066 0x178601987368a37)) (q (w 0x18f232bc0331231 0xcc565463d8066 0x1a7e019869e8d07 0x20a2e9c0330ba5) (w 0xcc01a40838066 0x1b360198904806b 0x2c6236dc0331499 0xcc48447138066))))) (q (q (q (q (w 0x1c9e019880c8e43 0x2cea399c0331941 0xcc57b47378066 0x1cf60198c888e73) (w 0x32ea3a2c0331985 0xcc656478d8066 0x1fc60198ca48f1f 0x33c22bec0330af9)) (q (w 0xcc588480b8066 0x1aae01986aa901b 0x2482482c03314b1 0xcc4bc49098066) (w 0x182e019860a9233 0x2c1a48dc0331609 0xcc69f491d8066 0x88601982209243))) (q (q (w 0x992012c0330049 0xcc60542658066 0x192e019864a924f 0x314a49cc03312d1) (w 0xcc03b493f8066 0x25260198ab480ef 0x2df22eec0330bb9 0xcc48649658066)) (q (w 0x25a60198db6921b 0x2b0240fc033103d 0xcc2b7496b8066 0x25e60198d2a8adf) (w 0x195a019c0331645 0xd5c47549999a6e 0x6a24cec64111c6 0xc7c40849ab81fa)))) (q (q (q (w 0x15c61ab81e10ae2 0x36ba408c1491519 0x16c42e649b1856a 0x32ca111c1df0446) (w 0x34824e0c19d1432 0x21c0d049cf9862 0x48c08e86c093b3 0xd24eecb93035a)) (q (w 0x25c20249e78b8a 0x106c26184a493ff 0x283e0a0819e894b 0x34623280d10d71) (w 0x32623480c90d71 0x119600287fd1735 0x30cc0d4815b0d81 0x26436041a7834e))) (q (q (w 0x4543c24469813a 0x336c3af81c30ffb 0x44408686c0943f 0x1d7c23489dc9453) (w 0x287c51487850386 0x6fc3fe4a1f823a 0x36c23feca1f0f56 0xc645864a1f852e)) (q (w 0x287c1aa8a29863a 0x1e143af87ab0696 0x1f340dc81bb036a 0x2aec58647fd8ffa) (w 0xd2c51480f5143f 0x4e40218db09463 0xd2c5148a31148b 0x6ec0da875f0f56)))))) (q (q (q (q (q (w 0x28c63fe81a90f9a 0xd2c0c58a291489 0x29366a08b0c948b 0x6d43af8a450f55) (w 0x291651887fd0376 0xd3c475864115b9 0x1b0445180a911fe 0x1740ad8161034e)) (q (w 0x165c31741a7835a 0xecc1db84670a0a 0x1c4c28186eb0e56 0x23a432b846d0b46) (w 0xd3425188eb180e 0x143c43c82510522 0x2d544714503898e 0x216445185031452))) (q (q (w 0x11a4448816b02da 0x1eac0e0875f0142 0x29143e681ad034e 0x69e3fe8a310276) (w 0x6a40ad84690359 0x1f343af87ab0a07 0x1e140dc81c3037e 0x3120d3c7fd034e)) (q (w 0x19f428d45058326 0x29c23fec1a30b2f 0x21ec4638a3195f2 0x147a522c1a71166) (w 0x22cc43d88c718d6 0x92c3604a59834e 0x56c0ae816114bb 0x29c424283ef1586)))) (q (q (q (w 0x1f340d388b313ba 0x29645338785036e 0x29143af88c710f6 0xd542da8222948b) (w 0x18dc2e64a598532 0x29661aa822b14b2 0x2964586826114ad 0xa7421c8d011522)) (q (w 0x1eac0de875f11c6 0x69c4598785148a 0x1a4c1798270948b 0x295e28d87390c16) (w 0x69c459848f1489 0x29160b78b58834f 0xd252cc5bf1121 0x7cc32d4a698b82))) (q (q (w 0x29ee11c868294ef 0x23a253fc59f0f69 0x2eca4cec643133a 0x31206fc17501be) (w 0x237a544c25d04c2 0x16fc38d4a8f8a46 0x2a7636e85089537 0x1c560fa82ad0e29)) (q (w 0x1c6a12ac2550659 0xab4176454f8a9e 0x2a8e2da8872953f 0x19e620186791611) (w 0x2aa600780130029 0x67a555c4190805 0x24644144aaf810a 0x212a558cccd10a6))))) (q (q (q (q (w 0x23ba49fc93f1382 0x132440648ef8992 0x205e40b85e0901b 0x12f24e0c1430e4d) (w 0x160c31e43c7878e 0x2ad626283428b07 0x180a05ac0b51a8d 0x1c1431e46038636)) (q (w 0x2b0607282c69573 0xdf2563c4c70751 0x2d9c54b803712ea 0x2b3609d83a89597) (w 0x35922c1c3b70b05 0x1f3a568c2b917be 0xd3c2ae49af935e 0x2b5e1ea835a95ab))) (q (q (w 0xea233cc0870cf1 0x134c5214add8292 0x5245634ae58c82 0x10ce2198a60958f) (w 0x2564573c48d0ab9 0x147c24588c310ee 0x13c467a855c95db 0x2bc628f88c310ee)) (q (w 0x2bb6458841915d9 0xa6e25a829b0971 0x215a55ccab90b09 0x2912579c8a102a6) (w 0x18dc2d84af7966e 0x2b4c28d45b184c6 0x2b4e15686828c6f 0x2bee3a083070ec1)))) (q (q (q (w 0x73e18a81cf06a9 0x2bf631f848d11d1 0x30c062805900f5 0x1b3c555851e80f7) (w 0x2c061f18b569557 0x2c0ba87d51765 0xa4c14c8b0c960b 0x2c260828978960f)) (q (w 0x12f2588c0850441 0x175a504c4bb1412 0x6e43bf4b158e2e 0x29d258cc7c7115a) (w 0xd040e74b1b95f2 0x2c7e60287c0839f 0x247a591c6711161 0xf9c60b491f8b2e))) (q (q (w 0xa441aa43e78436 0x252c150861c964b 0x1e7a30ec67505ea 0x225c45788851206) (w 0x213233ac9d5109a 0x240650689010c86 0x1e5e3cb83570811 0xd52595c6410fa1)) (q (w 0x343c5bf4b35851a 0x2cee1448354966f 0x2ea41018c111791 0xc5417c82f718aa) (w 0xc5459d4203908a 0xb8464d4b3b908a 0x211418a81fd189e 0x274c59b4b3b9676)))))))) (q (q (q (q (q (q (q (w 0x302406e8861062a 0xc5459d8355108a 0x80e2e38203108a 0xa5c14889b11b59) (w 0x302418a861306aa 0x9601288b09363 0x2cde01a8845091a 0x2cba59dc25d1b5d)) (q (w 0x2cea10dc3550436 0x184c1aa8b3305ae 0x80c59b4b3b862a 0xd542e188188407) (w 0x20664478315166a 0x2cde2ae8b330231 0x80c59b8b3b1031 0x20640fe821a9033))) (q (q (w 0x2b6c6534b3b8622 0xc440f08b3b182e 0x21dc0bf8af095b7 0x14544aa8497111e) (w 0x78c0f0820315b6 0x2a2c11044978622 0x2141aa8281069e 0x8e42ba87cb036e)) (q (w 0x16fc2e388db006a 0x21dc3ae89570f06 0x223c4e8855d10ae 0x80c0f18311092e) (w 0x4642ae42219032 0x326a101c2210406 0x2b8a24bc34d0692 0xad43018c090756)))) (q (q (q (w 0x223c2e38b2e856b 0x20641108203062a 0x88631f88088407 0x2bf4475460398b6) (w 0x255e60388449033 0x2b6e3aa86430ec1 0x2b8e1a6834910c5 0x2c42578c3571286)) (q (w 0x16e41014afd8282 0x80c4a184969623 0x18fc44944979622 0x326a5a3c8451677) (w 0x250c1aa82590526 0x125c44a8b47062a 0x1572101cb110406 0x80c24bc8450682))) (q (q (w 0x80a588c203039e 0x88460d4b47839e 0xd2420742218676 0x21144a1833d0442) (w 0x80e5a38b110406 0x9e2207c4011661 0x5bc1594279890a 0x178e30085e28567)) (q (w 0x2522531c37714c5 0x138c57749498c82 0x2ad63208ab49623 0xbea16ac37905a9) (w 0x2c06f42fb9376 0x26c60e789b081bf 0x11c24ddc3410441 0x8a41c544718786))))) (q (q (q (q (w 0x207e0cb881e8717 0x88a15ec6430579 0x19044b542238456 0x3461ae80d092d7) (w 0x6b257bc00b15ed 0x10ac05084170902 0xb561b682d4968f 0x1002232c11f08c9)) (q (w 0x184c13244018a3a 0xc7418c80069693 0x5b41c981d4969b 0x11643048cc10906) (w 0x2d5e0a4879e8c13 0x255c4228af113a1 0x2b26564895492af 0xeac56483530b99))) (q (q (w 0x157450585b70b62 0x10cc26e83ab908a 0x136426b88cf06fa 0x136c2ae863f1102) (w 0x1732505c957108a 0x2bc614c8ac98ae6 0xcec2d8833d1012 0x22041be84331416)) (q (w 0x136426b863f119e 0x255c42284db0aba 0x306c2d88af09417 0x135c465837d0866) (w 0x1574505887f09b2 0xeac4ab884509b6 0x232c43f837d0866 0x136426e84d71416)))) (q (q (q (w 0x255c42284db0aba 0x211426d855d0b76 0x136c2ae85b512ae 0x23ca1d5c957108a) (w 0x15741d588cb10fe 0x23ca219c957108a 0x18fc44088cf0756 0x255c422855d0866)) (q (w 0x233e44088f28867 0x2942505c1971515 0x25b4364842d08d6 0xbd2528cb3112ce) (w 0x303431c821b0e46 0x352c1f6896f0622 0x294459b843f1826 0x2cc41a6834912ea))) (q (q (w 0x259c422820307ee 0xeae1d589570866 0x110a219c1490e21 0x18fc45345a98b52) (w 0x18fc3b04723914a 0x25943ae496f8ec6 0x2bc42dd8b3695e3 0x80c04b8087006a)) (q (w 0x1fcc02d818095e3 0x26ec259834f0356 0x30454882610c06 0x2cdc5998439053a) (w 0x3632060c3ab12ae 0x2594044896f0692 0x1f457880c10406 0x2244b24b339286)))))) (q (q (q (q (q (w 0x80c599834d12de 0x2cce03e8af10182 0x2241a483130069 0x304599875d0aba) (w 0x211403e820315e2 0x9841318ce88183 0xd2c5f986a88627 0x2bc61498263069a)) (q (w 0x2cce42d863f10b9 0xeac4ab851d15e1 0x142c31f87ac96b3 0x9e2285c7230292) (w 0x255c578842d0c7e 0x2d6446783ab108a 0x10b64ab834d03ce 0x3f40f689890345))) (q (q (w 0xc2c0608d0f05ee 0xb5c4b28a910502 0x884599850b0c06 0xeac422842d1286) (w 0x8842ba89ae8443 0x250c42286030616 0x12fc5554221885a 0x8e419686810d5e)) (q (w 0x16d40a48c95076e 0x360c1648341172a 0xeac4ab82210692 0x10b44b289430182) (w 0xd3c30142218406 0x250c1108347108a 0xc2e24b8221885a 0x10b61108ad51089)))) (q (q (q (w 0x2dd224bc3110ae9 0x125c3e581b30c3a 0x86c21687a90eba 0x3041888b3710ae) (w 0xeac450830b181a 0xd241e788450442 0x30611088450aba 0x784060831507cd)) (q (w 0x15b465385528437 0xbd2110c0c1062a 0x184c4098daf0206 0x86a081c0c1062a) (w 0xd541a481030442 0x88624680c08437 0x86e06083150435 0x86c17ac48d0a29))) (q (q (w 0x30418a81cf04fa 0x86e1a6821a8617 0x86a188cc010181 0x30d210dc0c1039e) (w 0x96110830b004a 0xb6453543ab8b82 0x86c18a8a850caa 0x73c60480250b8a)) (q (w 0x2c8413f42d98182 0x184c4098c4b0756 0xb6415a81cf062a 0x9fe06080250b8a) (w 0x161c1aa828917dd 0x37416c82b504fe 0x30418a8c0905f2 0x255213fc0250b8a))))) (q (q (q (q (w 0xad4081834b067a 0x7f410d80c1062a 0x7f601285c504fe 0x86c0fe82e10c1d) (w 0x3042e2831517f6 0x2fea0fec02504fe 0xbdc17c8b9b1822 0xc5410183f7024a)) (q (w 0x86e0fe80030182 0x213444b88ef0f3d 0x884458427f916e 0xfdc33886cc856b) (w 0x80e18582b50406 0x80c06083151669 0xb664d880c0856b 0xad416c8d9f0415))) (q (q (w 0x7f400180c10406 0xc13b8abc8407 0x86c24a86048417 0x73c1aa820b1362) (w 0x88406083150406 0x171401241cf83fa 0x9640814025839e 0x30418882930532)) (q (w 0xf2c2ab4025804a 0x318c3bc40c18d9a 0x41441841039b0e 0x41428b41cf8eee) (w 0x1f043bc88b5060e 0xc1c28c41fd9066 0x220c0a988488407 0x1f4c0cf420b8f7a)))) (q (q (q (w 0x2c243ba421b8e66 0x9662cb819e8443 0x290a13bcb2b0f81 0x12c215ac1bb083e) (w 0x155a16cc1b9020a 0x88442442f7898e 0xbe61318ade8443 0x1ef44418221105d)) (q (w 0xc2e0878c468443 0x1f2c188c097111d 0xeae08780e6862b 0x2d1a1e5c3470da5) (w 0xf9e5f9842b0cfe 0x6b2216cc7911d5 0x24c2011c1110046 0x3352088c0e301c2))) (q (q (w 0x125e1a1830f083a 0x3052285c5bb0f95 0xafe15f845d0dce 0x1f4425f87370f9d) (w 0x1f143dd87cd12b2 0x30845b484b28aa7 0x154e24685528adb 0x1f143dd8a61004d)) (q (w 0x154e3e585b90aa6 0x1e522bac3b70805 0x25622c3c143195e 0x165e27887a30f32) (w 0x161e64f85871095 0x11e14b804700f5 0x20c203dc2390c15 0x297c013460f9a76))))))) (q (q (q (q (w 0x19560028bce8c3b 0x19fe11b808f0d1d 0xf561ea83dd0afd 0x84610c82110a95) (w 0x26fa10cc52b084d 0x148c42943dd820e 0x2f8c41d46e790aa 0x1f1611c89148e67)) (q (w 0x3223e9c07d1239 0x13ac28f40c9873e 0x8fe344823e873f 0x1ae224fc49f14c1) (w 0x111c63080550706 0x101c1ea83990896 0x15d425585230a12 0x18f438286cf076e))) (q (q (w 0x182a1ccc6570dba 0x1b32223c73905e6 0x2ada225c41f0386 0x1f2a344c161198e) (w 0x353a35cc75d010a 0x1bb2422c6430c82 0x357c64848cf8a0e 0x5b40b98ba29263)) (q (w 0x293a304ccc10c12 0x250e22c84b90cbe 0x197e01c865f0bcd 0x48c18b81c30029) (w 0x117401c4317823a 0x255e30085e30bca 0x262644680890eb5 0x48c08e817103a9)))) (q (q (q (w 0x14f422c8609150e 0x11645d1829b0c13 0xd1c1a580108537 0x263405387dc9363) (w 0x38c5cd40a78356 0x73463087f694d7 0x131452141cd8392 0xcf45144a858c82)) (q (w 0x48c0b786c09557 0x297255ec1ad0356 0x2af40d4817302de 0x2f9c3604ad59406) (w 0x2af456a81a50056 0x1b020d2c0251406 0x2af60268cdb0f22 0xcec0128a03058d))) (q (q (w 0x28a448e878495ab 0x2c1c19e835505fa 0x214012883f11c6 0xa84411875f034e) (w 0x247615b8ad50f9a 0x2936555833d1499 0x2f9250fc33d143d 0xcfc3c28c690fa6)) (q (w 0xbf458682970452 0x287c19e8025107e 0xadc06c891d149a 0x1f34150800b01ba) (w 0xade012862915aa 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(17,87421443186823),(18,183),(19,133605495619790),(22,9298276038911934242894),(23,1035943376841785487),(24,8929151952371149299727),(25,10551893420373096783894),(26,1425454),(27,8966171583096624423118),(28,102266796662930),(31,932347937874485393),(35,524949448326766572244862992529),(36,7379494858986439647366),(37,53198934853679317580349574),(38,10671497351),(39,1121483179171127326),(49,133605361016971),(51,130305953980587),(52,386577386038278509654456906192164514570246),(53,13651113095330943262770),(56,37783396492987538063376410),(58,594280738806936855074572722218),(59,708167595791243854139286085654),(61,576519580135317530),(65,12322888955985366491143),(83,6862977012776253407290),(85,113810125037703),(90,564563831446252120141510877327),(91,626471110756047178741516460226),(96,76169927396920721639481376),(100,136128400686889749762659555718424179056646),(104,2028471242300489109506482273075206),(105,111838108835827811588194388),(111,8634062628076712550547),(117,1012654900665982928595003260938),(118,1418697111117643826),(119,1859759),(129,8264852999535111446559),(136,1139547611231117459),(137,716156463526002742),(140,16980508840),(141,120960977428627),(144,8634062628074497925258),(147,1058466873409265803),(158,15503392792),(159,32342123337929554871451679),(172,1825580289944514897476308764278790),(188,986402128519151755),(190,981886983952629915),(191,8412728724089973891266),(195,123157852962846),(206,1288047087694594070),(207,1288047087694594062),(208,1288047087694561294),(209,1288046537603203086),(210,133053457621106),(211,16241279009),(226,80273610948643),(230,1630431714076123171),(231,8043600154838469697559),(232,873792345753075846),(233,873796743799586950),(234,124804368777350),(235,14905419600110310195234),(236,5132043911673302753448106061742252),(237,873793445264703622),(238,873797843311214726),(245,107214464712872),(248,13208413748962376736809),(253,10847144907794660253702),(254,614085966046773530726624919602),(255,107214598815896),(256,11879555217),(257,576527280541982745),(258,62871669594184056575180936),(259,1089990970483851399),(260,1035927981531660455),(261,8043708259925788049435),(262,55919534564749182701256838),(264,1612345298024603689),(265,891425031574011810672575840326),(268,1094503917570711699),(269,86446239720617418101612558),(271,916151800548492188690220367922),(272,4422075381114015667669158718980128),(273,76171219020328988810092713),(278,8597178146578054185105),(287,14905446625006609326090),(293,133055537864839),(294,1053937981860438154),(295,70729023469513376347185294),(298,1414190210337841178),(300,576478346570055694),(303,94909310753744476157894682),(306,1135043461781520440),(308,1116992774958547096),(315,1135030262003933214),(316,15101165688),(318,1507501),(319,623995230308496479277219315808),(330,8892141388778314014750),(333,4929197528484506434755265257767058),(335,1080963428250927248),(344,8486322008206566809616),(345,842260551895662620),(346,4722803382616336883729),(347,1089973926174769266),(349,132501754986526),(350,4464634536726974890016),(351,1094503366204514451),(353,837769598330101906),(354,1089973376620331187),(355,1089971177462849682),(356,810742502202245148),(360,1819518574713471015),(361,15532680958410100195348),(362,1139544861915750605),(364,4722803362272150495246),(365,9335137994166656106690),(366,1135043461982617785),(375,1080966725577695366),(376,4422075381112613579960434238414870),(377,247607957310063223079140941863),(378,138555177173121),(379,576514084724539421),(380,1139547611231649965),(381,1053963273782313099),(388,247605237042488134778759692312),(389,828748653367812232),(390,8043618173089700036754),(391,1585337444088807456),(392,1080977163420950543),(393,8892267489019131265169),(394,1080977170870165519),(395,5866744738157469376545),(407,113810125070475),(410,102815814115470),(411,76171477058551796005568664),(417,1585337444088905760),(418,1080990366620311591),(427,16980582641),(429,12175256455500821782538),(436,14794739153262386675778),(450,1468216364308684806),(451,1765467133854670854),(453,101715027239046),(454,8117553796212875042955),(455,127007687565462),(456,139104530112690),(458,1035941177416278150),(460,174243681686432774924282416076835116040206),(463,8412728721890346549405),(466,157783878352922),(468,1558296054712582170),(469,7748434236364347834515),(474,100954161428869262558674958),(477,1621361843598065704),(478,12175328519691929477130),(483,1058466323049865370),(485,1008905832937685025),(486,133603750527158),(487,139104328515752),(488,1080965076914143279),(490,1630361895557537869),(494,2008094739883495912427413026521098),(496,282270278373146871828672757766),(498,125359158288584),(499,623990696873566424110306918545),(500,102266259726495),(512,9335142497766283550914),(513,1504246261309063182),(514,1504246261309030414),(515,1504245711217672206),(516,1135030265225158734),(518,76171477058551796274004120),(519,76473487341701395587489986),(521,8412728729038447321282),(522,8265127720761850642528),(529,8412670175645416308881),(530,138554573168849),(531,133605830647955),(532,113810125045895),(534,9298249004116675018845),(537,32644945142695013541863453),(539,8892357580805304238225),(541,9298212957725321977899),(544,1080987069898670224),(545,74962293209714411527602344),(547,316942875637783676450943328282),(549,576514083919175697),(550,1522266157712302098),(551,1751962932847730706),(553,55616786497414924738887814),(554,13892837511),(555,4243016880121228509206),(560,9150427321111833264248),(561,1558296054712647706),(562,1035941176275222675),(564,8928940284290255675506),(566,3383424),(567,16926990787607296603275286),(568,76473229078273864857125019),(571,6789163014883785252999),(574,950373884477653134),(587,8276094666767776804783862839787552),(589,878300895263424657),(591,8412728729038447198361),(593,16711549081),(594,106390194929469433955590176),(597,4722848418613416312911),(598,1585337444088905808),(599,1558295504352788506),(600,576478346570022926),(601,810742502202261534),(615,122408351372412926619615298),(618,13318999609771288756258),(623,9335079443522806939842),(624,8412710713539151020189),(627,138555110105300),(629,8412728729037172129949),(633,16926990841650492131688462),(634,708174244735740890132368449568),(635,7158178969948368552070),(636,3440768),(637,1135030266232520860),(638,856730678146176996341057290266),(641,8928940290337905188978),(642,8154397726069675401352),(643,120407194738827),(644,12765628834750780792858),(645,11745345566),(646,1013390189769310328),(648,14094483479),(649,68727597850680),(650,138554573062273),(651,576491542320398358),(652,70376865300536),(653,3539072),(658,194620672491619),(659,896375582583995310105178890287),(660,194621209395299),(662,6715326495144419672203),(663,16242229475),(664,579423645832091459789945266202),(679,15705383139),(680,74959267587867864047075448),(681,1013431425616298014),(683,70375254491168),(684,123156577886304),(685,8633760840166997958711),(686,138555110064257),(690,113652309276035493841911880),(691,13724936103172250435636),(692,9298276025712023183453),(694,8892141386029535010846),(695,8855139800493929013340),(696,136905439977641),(698,12322906976431257542670),(699,1117020816129196200),(700,12765561280206010277919),(702,7708172342585058639872490431930394),(705,4722852930459380867114),(707,8043618172539943247899),(709,9187577554025263235241),(713,626472924476854024459007885506),(715,1139534415615557660),(716,1639378441399271468),(717,15101141145),(720,8265123232005697019962),(721,576511335945879578),(722,8633913996085943459883),(723,8634058098081557733406),(724,614091104940949280307501441192),(725,711654513233231905),(726,1135039063399415980),(727,1080994218401956012),(728,15906717917),(729,138554573168844),(741,138555110105268),(744,623996742166823858302160109778),(745,7708172398800220013494626989596701),(750,871585958027251672001020698656),(751,8966144560946687983763),(752,3408000),(753,1139547611231699154),(756,11745435801),(763,13651153627726985224245),(766,13724936101522781667380),(767,101715093700662),(769,9298276004824792498305),(770,1008893188151312417),(771,67706487500997273770532895),(772,73450766959788301871399071),(773,70372703944730),(774,9335169527061367455956),(775,8043618185727237677083),(776,1008927827197239452),(781,5801323809674264364125649811922976),(782,1094496219311980698),(784,67707889381477186628796509),(787,1247046469598402444111371694857564723497525701960879218163743306932296),(792,8929066404872709161106),(795,576490992228941846),(797,9187577555674530676905),(798,3473536),(802,14351864145614343323654),(803,13651153631026661179442),(804,14499438098204019736582),(805,14206428078128464511811598),(806,14315123789751604543522),(807,14942159955973048975366),(808,15089733908562725388294),(809,96217939026059),(810,1094501167113879699),(811,3506304),(812,3481903),(813,2028404386284037923462673126735878),(814,3547451),(815,74962366929137810527404178),(817,774711505421729808),(820,3449113),(821,3514649),(822,5756032695184325312527),(823,3514653),(824,1080977169931051089),(825,3383583),(826,5111746643766496111482519551737903),(828,24181431311140196295327761),(829,9335034388280784339082),(830,3547423),(831,38689426612764127604891659),(832,3394610777814538207261),(833,576493191252230170),(834,990912328437547147),(836,120407194837127),(839,4722830383870988599310),(841,3547439),(843,9150593983438795243670),(844,3187043),(845,8892357587952331268290),(847,576478346570055702),(850,3547447),(851,15503441950),(852,9150670557826466250928),(853,70372704010282),(857,7261870236196289693586831184281622),(858,80273610948709),(859,14647165200672710262850),(860,1080950781651574799),(861,14942313105852063088706),(862,711649014735487006),(863,1035908187906162790),(864,1089951383434608754),(865,15052993570294320398402),(867,3187019),(868,8892357587952868163778),(870,70375254392864),(871,3481935),(872,3514703),(873,1008893188419747873),(876,3383643),(877,11437765008663691845682),(878,3514715),(880,1026915284316037259),(881,131951194357894),(883,8634112156672665083962),(884,2892057),(885,3514721),(886,702641815480746012),(888,1116972981198831736),(891,3449191),(892,3481959),(894,94909679945352030904270907),(897,3416427),(898,3481963),(901,1085495067505197165),(902,37480722140563735033741346),(903,1053922586415644778),(904,3984978645767281827866),(905,4722780864068108902429),(906,2353044271366085089298874074783786),(907,3449203),(909,15705358563),(911,3121529),(912,4722884455657577693222),(913,1135043460169998426),(914,87421510361227),(915,10551785325185745502233),(916,4722803375466290036753),(918,3416445),(919,1026944423790395545),(921,8634112154473641828406),(922,7637699726526800527495),(923,68727597850716),(924,70372704010266),(925,68725987041312),(926,73448811159008440918695962),(927,1414180314733232157),(930,10551803352778528759833),(931,102266997989527),(932,1121528260691591313),(936,44131105699797614385815567),(949,684627416971264024),(966,1585333595798208592),(967,66526963695648),(968,10671595667),(971,1085490669324083278),(985,133605831188693),(986,136904500150466),(994,91277847448039477437923375),(1002,1053958323832209555),(1004,810742502202212376),(1006,837749804301860922),(1008,1026919683100868776),(1009,936841640957542536),(1011,927821796849270862),(1013,981864992377716826),(1015,1008886590141939808),(1016,4746623636261903210980570399236110),(1017,10671513742),(1018,2454431560583041301546289728946210),(1020,8412701696994047139994),(1022,576477796478664718),(1024,91282754872004453815599118),(1026,128654538793098),(1028,1135006073687965820),(1029,576519580135342127),(1030,1032515441575166157706720682010),(1032,32342123247851515010064398),(1033,15369437304),(1034,2176968032516785356826),(1035,576524531696025650),(1036,1135040162104877170),(1038,8412701700842472407194),(1039,708167596529302768272017711126),(1040,7674638261116592070796),(1042,873796744672108682),(1043,113810125013137),(1058,128651518361697),(1071,1026944424125579409),(1073,9150593965844059193473),(1078,8633918497494601515146),(1127,66194555391158202903085084),(1143,8965694149300729634845),(1144,31131869222130632009891854),(1145,1085492869623152834),(1146,8264979067335235330075),(1147,6346436645264831029279),(1148,125358017364121),(1149,8486484160886587252763),(1150,1139536065151606978),(1151,8929151952371149709393),(1152,74962034901242087692312619),(1153,32342160285471893740707869),(1154,68725987049504),(1155,9298212975316300472413),(1156,576487143736950822),(1157,1117015867520983130),(1158,70376865202232),(1159,1058466873409683663),(1160,133605428519114),(1161,125358554357963),(1162,11142297321521979711530),(1163,1080983767806124125),(1164,4722830383871055749134),(1165,4722722284834474082321),(1167,4722776342873476685838),(1168,576523978181894170),(1169,11142315338119512449038),(1170,601707171482019217629267410998),(1171,76171477310776467701071968),(1172,626472622245376600603949727894),(1173,8043618171440365453455),(1174,837771247731761298),(1175,8412728728488691384474),(1176,9335174031760170967212),(1177,13872496542762679066649),(1178,10671571097),(1179,10671562894),(1180,12322861933837510909966),(1181,873791246241448070),(1182,86871955701790),(1183,86446239720617418101612566),(1184,125909182128248),(1185,1117026313419055258),(1186,3449143),(1187,133605360787591),(1188,1585335794820972573),(1189,3416379),(1190,2580767),(1191,1134987379708313724),(1192,6862904954082770862138),(1193,1135009372759793820),(1194,1135009373028253852),(1195,9335174031210079273142),(1196,9335079445721964413122),(1197,1080950778497343513),(1198,11437499272096421175334),(1199,15772418144),(1200,878304192523108507),(1201,1026944424864284875),(1202,1974318),(1203,14765744323),(1204,4178636939805184104210838994542614),(1205,68725986557981),(1206,16980418780),(1207,1135043455203942416),(1208,2547999),(1209,1139544860908986573),(1210,15101296841),(1211,819735405792378934),(1212,4722776342873476685846),(1213,76472970792326687528386754),(1214,3514655),(1215,113810125045899),(1216,113812004135051),(1217,133605831123122),(1218,1139534415481290906),(1219,56523997397979358288265270),(1220,8634004047191259602959),(1221,14315123807345938333762),(1222,96217939001483),(1223,87421510426771),(1224,102815008759955),(1225,16309330098),(1226,16980476117),(1227,842260551895662682),(1228,4722776328030002585614),(1229,1597590),(1230,133049564938337),(1231,932341340804694166),(1232,1139539913039519898),(1233,2580791),(1234,2176963526167573512214),(1235,1139547611231699122),(1236,14698143891),(1237,10671570967),(1238,3416411),(1239,1135043456143466526),(1240,125355601141907),(1241,1117015863494451230),(1242,1117015865105063990),(1243,1008903084829810784),(1244,954862087452139666),(1245,1116995523469181057),(1246,1121528813400072288),(1247,29922832695026112912244742),(1248,10551947467966604615705),(1249,8633787858466026315806),(1250,16712073240),(1251,8080597228530393317516),(1252,8265123215508995563547),(1253,1117019166458519654),(1254,16309330130),(1255,564566551271195428713596698780),(1256,136355549806721),(1257,16711983288),(1258,1135030266030686301),(1259,1035935120370294823),(1260,10551893412126692392977),(1261,1116994424628682904),(1262,1089958531535323250),(1263,11437445227251558137903),(1264,8486484158686758821927),(1265,1135009373095297180),(1266,14094508182),(1267,1892398),(1268,16711999512),(1269,15503835214),(1270,1400645325454360590),(1271,3947868971642804027406),(1272,7600878300365559554063),(1273,2028404384168011861222355525255174),(1274,2170465435547780508135207559380998),(1275,9298275992726473170974),(1276,3416435),(1277,11142315338119445266446),(1278,55617118538808251510825103),(1279,12322785372643577421855),(1280,126039482375448200147853343),(1281,12550660243),(1282,1080949678985715743),(1283,8523422703179470684310),(1284,76170591763467142023053466),(1285,1080966175619538971),(1286,9150639005139001606187),(1287,10551803340134145040398),(1288,8486511180284925698087),(1289,990912328639144095),(1290,626471110534645705914879328410),(1291,1135044011537260713),(1292,10551947470165694996502),(1293,87421509361679),(1294,13208332681418425950255),(1296,113810125013127),(1297,100615985537169),(1298,1711498159119638644),(1299,8264857500385557954656),(1300,1089972826193207410),(1301,1117015866649149592),(1302,139104060407925),(1303,711647911263723535),(1304,1026944423119003793),(1305,94018915745931),(1306,12987052816778052313120),(1307,1053962723153666195),(1308,927828394320977935),(1309,990912328639144083),(1310,16309305557),(1311,1414193508872806426),(1312,1711436585662947419),(1313,576514084792041504),(1314,1058448728715944075),(1315,4722722293080878473238),(1316,1058469622188712090),(1317,14698438810),(1319,134156727894235),(1320,9335137992517053276366),(1321,9298086821201158496334),(1322,15771828248),(1323,2596396037224723877486678037970958),(1324,133056678477902),(1325,9335151511563212128460),(1326,8929205996668136276082),(1327,133605361270938),(1328,8412728729038447247554),(1329,9335147007963584798933),(1330,1026942225169875094),(1331,125359158337730),(1332,1925166),(1333,8486430100651850752134),(1334,120407194755214),(1335,1085495068377850032),(1336,125359426732226),(1337,115462613680263),(1338,1121521666641985730),(1339,16616688732438838669019731254139215882),(1340,990879339733221515),(1341,4722848400468722704410),(1342,1695939),(1343,9335174027912148713666),(1344,1507377),(1345,7600896314770914394139),(1346,563003285842821152),(1347,120410617782426),(1348,114360820310152),(1349,1080966175754780699),(1350,3947868970543292301326),(1351,9150638968851158327395),(1352,1482928),(1353,131953543463056),(1354,16107970680),(1355,123709823754385),(1356,62871522033746114272919691),(1357,15436898511),(1358,15827788350986566361114),(1359,11437499272096353927190),(1360,8634067138824709456076),(1361,16174833770),(1362,104576695564619044209549341),(1363,1094477525197996179),(1364,107212048482320),(1365,1089973926577250418),(1366,8892357587952868016281),(1367,10551749296938616569873),(1368,6125867125761287662362824324538382),(1369,127007485812883),(1370,1585335794821455904),(1371,120407194837134),(1372,576519582752784426),(1373,12349415569),(1374,1089958531535347826),(1375,7600842272124739649670),(1376,1089987120515678387),(1377,66498742214450520209424524),(1378,11812544649),(1379,12765583798203610259485),(1380,8892393607402762928297),(1381,601709589665870997896386068625),(1382,1558330689396105290),(1383,1441849),(1384,133606837543093),(1385,4722884429266077171738),(1387,12175256457150223441930),(1388,1414162721943052317),(1389,1117015862554927120),(1390,12765561280205473407005),(1391,1139547611231781084),(1392,1058469622188753101),(1393,1139547060200341633),(1394,563003285104230429),(1395,138554573070465),(1396,1058466873409683661),(1397,9298276039463033012434),(1398,131950053163089),(1399,9335169527061703000269),(1401,1080983769818849307),(1402,986403780672577675),(1403,8929282580404407361675),(1404,123708816728209),(1405,9150269686871960772624),(1406,146091433479693359695507202065),(1407,15101239504),(1408,923349533773119624),(1409,10671538315),(1410,8634062628076712738963),(1411,1090003613055852658),(1413,1053937981860438159),(1414,1089970077414260850),(1415,1008905284121591904),(1416,9335169527061702992077),(1417,8966176091094701007042),(1418,1896079222515712050),(1419,539804123671108462435275817104),(1420,8486511167094544711713),(1421,9187505493130475708561),(1422,120407194837142),(1423,9298167939323516395550),(1424,1026919682966675591),(1425,1080987069696835665),(1426,12349448337),(1427,466993),(1428,47153494062834282639663137),(1430,10671472663),(1431,1080965077316993168),(1432,139103322202320),(1433,1135043458022514746),(1434,12349464721),(1436,14094033031),(1437,1117005965943611470),(1438,901329760961706433388141428779),(1439,1139547061408858332),(1440,9335151509363786129602),(1441,6715331001493094449206),(1442,1711436585998639196),(1444,1135040163111444536),(1445,8080606234080112173199),(1446,1026922431410020487),(1447,1058448728716075162),(1448,10671472775),(1449,127007687123079),(1450,16174743697),(1451,8264843959346414444571),(1453,123615100291544634567647238),(1454,12349505681),(1455,986403780672577695),(1456,819754099772031030),(1457,133606435250389),(1458,120960977551507),(1459,123709823770769),(1460,11812544665),(1461,11342651537),(1462,100066833702966),(1463,102816552386614),(1465,101716369547318),(1467,13892829214),(1468,702645114417979425),(1469,12349415561),(1471,68915929865480813361356946),(1473,13651113095330338922551),(1474,1950085030084952078),(1475,128655344099466),(1477,873796744135131270),(1479,8966135548799832473746),(1480,14020102025498824892461),(1481,87421711663243),(1482,837768498281513018),(1483,986391134678106271),(1484,96217938993287),(1485,1035943376841785478),(1487,133605831172274),(1488,133605831172277),(1489,8966135553747634798738),(1490,8929066404873044705419),(1491,120407194804371),(1493,981872140075745370),(1494,9298276039463032791218),(1497,8634062630277010899082),(1498,1026919682631098536),(1499,1135026963334570077),(1500,8264857502583775559738),(1504,67705712670180088998838368),(1505,1099011912761753775),(1509,115460466196614),(1510,1080985421301915744),(1512,96217939001479),(1513,824246152782233734),(1516,8486484144393913065499),(1518,9298248963432396005392),(1519,1974499),(1520,15772074038),(1522,53199082445646305766228104),(1524,123707272921142),(1525,11745353863),(1526,6789199049178161004692),(1529,1135030815786868892),(1530,16711549097),(1531,102816552026166),(1532,8412728724089973784721),(1537,13355929156955920621615),(1539,138555109933185),(1548,1080950782457741345),(1550,92369581219870),(1551,133053457694834),(1553,1085467577835462710),(1554,6863008536317665730587),(1555,819754100107386934),(1556,8412728727937257545882),(1557,1026944424864243906),(1558,1026944424931451074),(1559,123707272380440),(1561,87421443252359),(1563,9298167906338033598497),(1564,9298276039463032750258),(1565,120406858768467),(1566,13208386729564038815782),(1567,1008900885806555232),(1579,96217938968721),(1581,1116991675178483832),(1584,13355924648408021327914),(1589,1026944424931246237),(1591,76171477310752275358351477),(1592,124806650757288),(1595,1135040163111444597),(1598,9150404784419448447030),(1599,1058466323049701515),(1609,11437499272096421175318),(1610,1053941280395296874),(1613,927840490828922958),(1614,8486430115490425069607),(1619,1139547611231748280),(1621,16712081577),(1630,1035926881885814886),(1631,9150620988537844391975),(1632,1094500068474699926),(1636,10671571079),(1637,8634112112688173015079),(1639,138555110088899),(1641,87421711753363),(1643,96217939001489),(1644,1914089222441812010),(1645,87421711687819),(1646,117570471193471488694116358),(1647,108202698242201285848326219),(1648,117570471175457090184601610),(1649,9187564041576979857602),(1650,8412728728487013326993),(1651,123323642009937538569273382),(1653,11437526291494759424041),(1660,549957784193497929607120731413282958934050),(1661,1360188245690073102),(1662,122406174417886809864421391),(1663,950361788171845811),(1664,132506252443793),(1665,1089998668676251814),(1667,1414189110826254383),(1672,86441553765684210439553055),(1674,9187505493132220842129),(1676,15369650290),(1677,125355601141899),(1678,9298140877039728304144),(1679,1080983767805583387),(1683,123314123386407213708361757),(1689,206716776947813),(1696,6789163011584847675537),(1697,8154397742011788673160),(1699,68916483330841323259461772),(1701,131953476337832),(1702,122407096840672632358789126),(1703,128651182932074),(1704,6862891410292029530143),(1705,108203104088588605979025455),(1710,76473745663674068514472104),(1713,139104865288312),(1714,133605830860978),(1718,6862837367096501084191),(1720,1080992565912002603),(1722,7600896314764337471503),(1727,6862891436128740794384),(1729,981883686357368922),(1731,711654513232846881),(1733,9150566947541339070491),(1734,810742502202146832),(1735,54408008319310178454085665),(1736,6862837345655286128655),(1741,1135039057962475613),(1743,16711491729),(1747,76170370100764090078830625),(1749,1080949682677227553),(1753,119858043002970),(1770,1135043461848514770)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577435 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd04475863f0a35 0x307a314c67d11d2 0x1f4e19e8a291576 0x2aba48ec1b3155d) (w 0x18a43e9875f034e 0x16dc47146299046 0x9441f868f11aa 0x23a431f875f010a)) (q (w 0x208c3e98339045e 0x18a409d834111d6 0x11dc60f42b7856e 0x5bc360815f1556) (w 0xadc3e68991126a 0x6943e642b7892a 0x18a62dc88e2834b 0x69c0d28105148d))) (q (q (w 0x20fc41186291122 0x69615b8785004a 0x267445983411031 0x12fc59f41a5834a) (w 0x8e438886810b22 0x16e4448848d076e 0x20641a787ab0292 0x228c42c899d1166)) (q (w 0xadc2da88dc856f 0xade47181a51046 0x193c12a86f30a4d 0x4ec34182ab0cb6) (w 0x21403f87cd0356 0x9bc0f981ef00fa 0x21e43ff89090f8a 0x8e4012883f118a)))) (q (q (q (w 0x1c1428d865d0d26 0x204139407f8c7a 0x1ec0ab865b03e6 0x1fc14282831016) (w 0x9441f88c510f2 0x1fe28d86930472 0x2c3421c82231a01 0x1eac1a7834b11c6)) (q (w 0x2a441aa807b0292 0x149e03f875f0af6 0x4ec0a981ab0f99 0x23c12a89be8e23) (w 0x170c448858318c2 0xb2c38886830556 0x7cc0f788d500fa 0x24243e2826f161a))) (q (q (w 0x149c14082970522 0x9441f807f0ebe 0x1a4c42c82391146 0x18f4382851b0cba) (w 0x2140d3891e80ff 0x9563af88a30f9a 0xd5417e844705d5 0x1a9452b82810557)) (q (w 0x57452e45278a36 0x3f40d481ad02b6 0x20fc46288790a4e 0x27722c1c255004a) (w 0x216412a858300fa 0x353417f81d68b07 0xc9c0f981ef0a2e 0x1a4c13782710462))))) (q (q (q (q (w 0x29dc17546838a36 0xa0c1aa82fd0a2e 0x1e143418281050a 0x6a403e80fd022a) (w 0x160c09d81570e22 0x21e43ff851b0d4a 0x228c012883f118a 0x216415b82550ebe)) (q (w 0x2372141c823034a 0x69415b807f0b7e 0x3f458b42859046 0x52414280310a4e) (w 0x21e412a82830f56 0x2164012883f118a 0x208c0d282b71146 0x7bc16589f28063))) (q (q (w 0x2c3411b823103e6 0xa5c148826f04e2 0x231443c87ff0502 0x196a12ac025107e) (w 0x28a41078785020e 0x20fc4628879161a 0x113c3304283804a 0x18b423383b300da)) (q (w 0x10b42d187130312 0x8c4141834d11d6 0xd543058739046e 0x1f406382551522) (w 0x6a40d6805d0302 0x195c33780b301fa 0x1784396851b0d26 0x228c42c87ab0292)))) (q (q (q (w 0x1a94155406d834e 0x128447441898a36 0xbac18183050f0a 0x1ce422382310cb6) (w 0x20fc28d86a50c16 0x23c43c88c5004a 0x21e40368527012a 0x524012883f118a)) (q (w 0x1b645188590f56 0x1f34141c1a71a21 0x25f4451885900da 0x140c3e6406d8cae) (w 0x1f32141c0fd0506 0x21e42938097157a 0xa0c012883f118a 0x147a141c65712fa))) (q (q (w 0xc8c05a82290a0a 0x2c6c06a8a9106aa 0x11a40d4825519a6 0x54c38887cd00fa) (w 0x1b4141813b02aa 0x21ec463851b0d26 0x29644518859004a 0x208c03f88dd0062)) (q (w 0xd52018c2b7034a 0xd3c3d5406d960e 0x1cec2ab88eb098e 0x22cc15b88a3034e) (w 0x69c36640318062 0x28dc234407f933a 0xd5411480c30b6a 0x2e9c36040b5853a)))))) (q (q (q (q (q (w 0x2c3454483130076 0x141c14e8a91016a 0x1fc20c88ff11c6 0x20fa03fc3f70062) (w 0x25c4ce802505b2 0xd1c514806c816b 0x283c3d588e30696 0x1e140d3865712fa)) (q (w 0x1fc3e68097016a 0x208c0d28859133a 0x166c5308aac80db 0x231c43d8c2c80ff) (w 0x1b445988e311e6 0xc6463887b0062 0x1b667184d914e9 0xc601886291121))) (q (q (w 0x1b0a05ac1050065 0x155c36684c1083a 0x30e32b86eb094a 0x53434f80cd095d) (w 0x238a06ac6570dba 0x2762018c0310b76 0x54c0d14155836e 0xaa422485da8347)) (q (w 0x1c1c38486450d6e 0x95c10b85990e1a 0x24241cd8053003e 0x146c3498c3d04e6) (w 0x17844fc863d0df2 0x6962918ab907b2 0x69e3ba85b90f05 0x2bba12ac4590df9)))) (q (q (q (w 0xa9c184428392b2 0x2e4410885d7055a 0x13e439586f70e2e 0x18fc28985f108da) (w 0xc429182830f12 0x1dcc3be877b0ed2 0x23ca141c7870efe 0xa163b9877d097e)) (q (w 0xa143c3863f0c59 0x18fc236872b0f06 0x23ca142c48d0f0e 0xaa652782a7804e) (w 0xfdc3c482850bde 0x1e0c3b882830e36 0x29543c081a7027a 0x122c3be877314e2))) (q (q (w 0x1e0c24582db091a 0xa0e1a0877d0ee6 0xa3c3b680891231 0xa16012876f0502) (w 0x1d041428a250b99 0xbf430a8b550abe 0x11b428c871d0e56 0x1a6c09e877f034e)) (q (w 0x1df43b984850f06 0x1e1c14187890c7e 0xaa40184285891a 0x1e2414285ef0be2) (w 0x4f438d87830506 0x1e1c0d383f714aa 0xa0e3b9877d091a 0x9a142c5b50f01))))) (q (q (q (q (w 0x12a440b42a98826 0x17c415687371242 0x1304261898a8557 0x1343c8876a856f) (w 0x2e7c01842d999b6 0x1e1c1ab878285b7 0x11d427343098c86 0xd2c1a387d91b3e)) (q (w 0x37453243b3869e 0x9542f3865f09ca 0x4ec61d425588b2 0xab449087370bb2) (w 0x1c5c12a80310be2 0x1e1c28d84f90cba 0xd1c3b887d91b3e 0x1df41d9833f0696))) (q (q (w 0x1e2432080250ede 0x1e1a12ac779069e 0x1fe4222856b0c8e 0xdfc3bf8d03097a) (w 0xbb420281ed03ea 0xab435286d10e2e 0x1dc428d865709f2 0x1e2401886310c82)) (q (w 0x1db41a78a5f083e 0x2634030877501fa 0x1f4052805f0352 0x26a455b81610ed6) (w 0x95430287410d12 0x943b787790efa 0x1344d4876a83db 0x7b46c38b790a0e)))) (q (q (q (w 0xc243c441ed8ef2 0x1b7c32e873e84ab 0x131c52a87810a12 0x69c012876f055a) (w 0xc40b787710276 0x69e3bc80990356 0x1e0a12ac64104a9 0x168c2228b8f17be)) (q (w 0x6ac0b7813b004a 0x131c12a81a70ed6 0x1dac04c87790eee 0xedc14241a7809a) (w 0x2843ba856f0e26 0x280c08e8771035a 0x1d946c384c7034e 0x7b43bb877904aa))) (q (q (w 0x1e245008030834f 0x1d9c0a9834f1242 0x7b43bb85e105b2 0x1de412a876f034e) (w 0xa0c3bc4285804a 0x1d2c043882e8613 0x95612a87788767 0x1f3c3b081bb1169)) (q (w 0x10b6321830e8827 0x1a7c25881411b21 0x35c2224c4b10cda 0x113e01a890106ae) (w 0x11a6422848d115d 0x21cc250c8fd11e5 0x12a642288af117e 0x12be2dc84db14a1))))))) (q (q (q (q (q (q (w 0x283431f84a90875 0x11a646d826708d2 0x3252254c4a911b5 0x237c655833d0676) (w 0x11a425488e10c7e 0x190421d446991b6 0x8e4133844f109a 0x128442b443b88d2)) (q (w 0x11a411c8851108e 0x18fc43f444f8682 0x78c30144a99102 0xa644dd44c383d2) (w 0x1a6c47983f10d52 0xcf425484c314e2 0x123424584850aba 0x2cec44a43f1889e))) (q (q (w 0xabc15289f489cb 0x14162468b328a07 0x11a411c844f07e2 0x2c3c320880887e3) (w 0x32ac234c33b089f 0x301a2b5c33d06ae 0x14522c1c56b0682 0xfc421d85830682)) (q (w 0x10ee082828287e3 0x23622c1c0251079 0x1d522ccc8ad0c82 0x1e222cdc7630c82) (w 0x1de22eccc07092a 0x301c2ec8641092a 0x18a601781ae8bb3 0xbb2234c33d08d1)))) (q (q (q (w 0x211445746619436 0x20cc32088428cdb 0x18fc4204683804a 0x6cc57e46b79086) (w 0x147c27680468d83 0x253455746fd97f2 0x282c3ae85ab0652 0x2da437e87cb10ae)) (q (w 0x298c0d489cd0fc2 0x4c06e80e101ca 0xd3c1a68039058a 0xfc40128ae70682) (w 0x2bf2384c2d70542 0x1ea442b875d0b56 0xa5c11281390f96 0x3640d489cd0fc2))) (q (q (w 0xb1406e80e101ca 0x941a0834f0072 0xd4c14082d707e2 0x1c26573870904ba) (w 0x3742db85b90ca9 0xcf4388c039058a 0x1c2416b80250c06 0x3946ea4713891a)) (q (w 0x16dc38d80250072 0x1ade01286b68ebf 0x13cc3d281b10efd 0x139404b843b11e2) (w 0x1adc1aa82fd0b72 0x250c15344f396d2 0x12a43af83330b72 0x1c4c2db871b03c6))))) (q (q (q (q (w 0x26ba3afc48d0e12 0xccc06e84f30352 0x1d7c16282c7067e 0x9424687130b6e) (w 0x1c2416b82a107e2 0x1c4e246860289e7 0xb5c279825d0532 0xd0438844f38e12)) (q (w 0xb5c2798709004a 0x1c262dc879689e7 0x13cc1ab89b3012e 0x25c2dc84088e23) (w 0x13cc388840984ee 0x2134321885a8e23 0xa8466087f08ebf 0x1b4c18e8d408ecb))) (q (q (w 0x78c3af87650206 0x26cc06e80e101b2 0xd5c01c82c510c6 0x941a0834f069a) (w 0x36638884f305ae 0x21723b2c5b70b31 0x17623b4c84d0c82 0x16dc2cc88f1020a)) (q (w 0x13cc34182a107e2 0x13cc38880d904ee 0x1c6c2c58c7081b3 0xb1407286010bc6) (w 0x14541a0834d0072 0x162e16b802513a2 0x7d42ecc66113dd 0x1ab44a285b71396)))) (q (q (q (w 0x26d43af80e10652 0x941a083570072 0x268c2ec45e38542 0xe43b480e10652) (w 0x15ac34182a1004a 0x1a0c2db859903ea 0x162c06c85e3180e 0x3661f884f30cda)) (q (w 0x2572279ccab180d 0x19644a28915164e 0xab419486af0d5a 0x1f459645d983ea) (w 0x19644a2827305d6 0xbaa2f1c6af0d5a 0x6ac07e807d13da 0x178c196813b0352))) (q (q (w 0x1da40fa835505fa 0xfc434184f308d2 0x9746b2844e8cc3 0xfc42ec80310cc2) (w 0x151438d868301b2 0x1d9427984690ed2 0x1ebc320879e88d3 0x40c0dc89bc89e7)) (q (w 0x16640fa84090c96 0x4141f88c070b6e 0x11a413b868304aa 0xd1c36084f28813) (w 0x15ac227859b0ed2 0xa0412e8299053a 0x10241908355180e 0xfc4603846904ee)))))) (q (q (q (q (q (w 0x10265d6803084ef 0x3641f886b70bb2 0x20ba227c5450e36 0x123422744698b72) (w 0xd5413b850504ee 0x13ce2468276889f 0x6a40d681730495 0x10ec4d74505957e)) (q (w 0x251417580fd0a0a 0x2245d682730d1a 0x7d45b485b909ca 0x13cc35b89bb12de) (w 0x113c19e835505fa 0xfc413385450e36 0x235a227c27701b2 0x16dc282c8d90c7e))) (q (q (w 0x23ca227c44f09e6 0x9da111c2770446 0x128c2bb456b8e26 0x2a242e683af0b6e) (w 0x10e42b582630626 0xebe13b844f1522 0xd5465584a90445 0x78c13b844f0872)) (q (w 0x16e44454223875e 0x326c6308d82875f 0x238431f88de8873 0x148c1538030889f) (w 0xc2153c4a718c2 0x30b4479456b8bda 0x16e427282a70e46 0x141448a868b0e06)))) (q (q (q (w 0x12a41f882770502 0x88c14984c30d6e 0x88e2db84f3089e 0x23f413bc5b910c1) (w 0x16e444442a78446 0x9dc25042a7854e 0xa9e11182a712da 0x21fa227c96d0941)) (q (w 0x1c22254c8670c86 0x297c48542a7854e 0x100c2ba813b0762 0x1a444a586d1065a) (w 0x2b6c04482730d16 0x7d42548419086e 0x1aa2254c025136a 0x260c25485cd0ae6))) (q (q (w 0x1c6c14c81e301b2 0xd043af85b71396 0xd5c1f882a70cda 0x17644da44a98446) (w 0x12a401844c3804a 0x1d7c2db89cb0986 0x88c1ab83f10682 0x36431985e48953)) (q (w 0x151438d82230952 0x13962db89ca8987 0x130e11183570986 0x1c142c0852309c9) (w 0x1d7c15683290d5e 0x941ab89b50682 0x12a42c884c30062 0x2b8c111866d07e2))))) (q (q (q (q (w 0x211a254c22306ae 0x21943cc83411206 0x130e153822310e6 0x360a227c1eb089d) (w 0x113c25f84db1206 0xd2464a8b950592 0x88c1a0834f069a 0x2b22227c4a9054e)) (q (w 0x16c426189590d36 0x12a425f84db09d2 0xd3c227829903c6 0x78c47944c38446) (w 0x1396261844f0952 0x211c3cc83b70865 0x1644272887310ca 0xd3c1a082a70c72))) (q (q (w 0x1832153c4c30446 0x941b7c36f079a 0x78c364443386ae 0xd0415386330866) (w 0x12a411184c3089e 0x88c1538633132a 0x88e11184a9095e 0x1452153c4db12cd)) (q (w 0x100a219c22315ce 0x2a04137444f95da 0xfc4254c6af0cb2 0x28541f685928987) (w 0xab445080311496 0xcb4194813b0292 0x20f442b87a90986 0x9419089d3074e)))) (q (q (q (w 0xd3c1a0822307e2 0x12ec45043a78866 0x244c546813b0292 0x2da414084990a3a) (w 0x215c6a587a903c6 0x88c1d389d111b6 0xd241a6834f0682 0xa0440843a78866)) (q (w 0x1ea45988b691142 0x274446d88571a96 0x153c65344998446 0xab401884e5934e) (w 0x20f442b84c30652 0x941d384990642 0xd0411180d907e2 0x10cc1a4834d069e))) (q (q (w 0xab42548328874f 0x352c18f84e50062 0xfc4012883d10ae 0xd341a0822301b2) (w 0x9ca24cc4330692 0xfc401284a9868a 0xa9c49744c38446 0x4ec0a488a109b6)) (q (w 0xa6c68144e593a2 0xdfc45081d916ca 0x10142ba89750762 0x1a444784bf089e) (w 0x21dc57684c30b86 0x1fec46088750f06 0x143c1d380250eba 0x19bc367820f13a2)))))))) (q (q (q (q (q (q (q (w 0xd5410e822b0d62 0x7cc46d8a8d0502 0xcb4357865904e6 0xd346a581e309ca) (w 0x215c1a787a90692 0x160c1f884330682 0x1bf2034c2230932 0x136c15384b508d6)) (q (w 0x113c1d883b71142 0x1a446985c3111e 0x1964367827303ea 0x78c272832d0d5e) (w 0x215c6a587a90a1e 0x12644e8858311b6 0xd041a7834d0692 0x1a611183f10866))) (q (q (w 0x10843ae8089111d 0x76210ec9d1152e 0x147c10e85af06de 0x944b68975069a) (w 0x88c4e8855d00d2 0x11142ec856a83b3 0x170c231871b11a6 0xedc358888f0dba)) (q (w 0x22840a48681065a 0x215c0ec84bf09b6 0x236c2c180d907e2 0x15744e8834f0f52) (w 0x88c2ae83410446 0x1d2210ec48d03b3 0xf3a14dc515069a 0xd241b7c51517ea)))) (q (q (q (w 0x88c0ec821d0a2a 0x1c541a08856874f 0xdfc20b8b410bde 0x16042a683b10b22) (w 0x1a3438186f70b0a 0xe9c140826d0d16 0x234c4d380310a46 0x223c2e1871b068a)) (q (w 0x230c43b875d0112 0x20f428a83490536 0x1f40ec821d0cda 0x3641f8802500d2) (w 0x18ec6ae40698446 0x6aa06cc9a70c02 0x1a20ecc7f30302 0x16d42ae421d8b7a))) (q (q (w 0x1a2111c069091a 0xd24111426d8b6a 0xe9e54b8a708537 0xf3e2bd8aa310ed) (w 0xfc603485b50231 0xc8c1f8827d0c05 0xa6e24680250536 0xd5427282fd08ad)) (q (w 0xc1c47243f18b06 0x7d40d8846f0867 0x10cc175444f8b06 0x10ce2c181f5128a) (w 0x196c13880810eb9 0x21f44648281052e 0x83c17e830706aa 0x20611882370b06))))) (q (q (q (q (w 0x14a42a6801b0261 0x21d4326865b0d32 0x1a8c37c866b1182 0x1a3404082eb0d42) (w 0x83c034857b0866 0xab415181cb03ea 0x6e11882370b06 0x77c1e783910df9)) (q (w 0x1a4111829b03c6 0xbf454089148103 0xcb435785e30cb2 0x2043ae81bd0036) (w 0xab4018844f0f96 0x234c0fa89a50542 0x215c2728583043a 0x78c1a787a90682))) (q (q (w 0x6e111848d0536 0xbc32a84590619 0x196467d40818b7e 0x28fc40a86af05fa) (w 0x1f40408031055a 0x3f408287cb035a 0xd0442b84e50036 0x234c0fa81e300d2)) (q (w 0xd3c3d48583043a 0x1e0c246829b0446 0x6e24780690b6a 0x352a040c29916d1) (w 0x7941b741cb8636 0x72a10ec01b04da 0x8741aa81cb863e 0x9c56f421d84da)))) (q (q (q (w 0x1a42a08a7e8447 0x6c13688770a2a 0x1ab44df8b148537 0x8dc083810105fe) (w 0x269440a832b0462 0x215c0a482ad0bb2 0x14541a783410f52 0x6c136883d03ea)) (q (w 0x89c31185ef004a 0x12546a58255041e 0x9b428a81cb0692 0x88c018834d0036) (w 0x16f4469821d0536 0x228403485150b7e 0x268210ec26d0036 0x274c3da422388e2))) (q (q (w 0x88c2c9852e844f 0x274c11383710b3e 0x21dc28a834d0396 0x1a42de801b04da) (w 0x16d44e8421d843a 0x6e00d821d00d2 0x29a2034c5c70069 0x2da412a421d8036)) (q (w 0xa3c14581188447 0x29d212ac01b006a 0x25b428f861f12e6 0xc41508bc284db) (w 0x1b7c32e8a3f0656 0x136c6c181490a12 0xd3c16484bf0c6a 0x326c10e8c9503d6)))))) (q (q (q (q (q (w 0xd2400d80350b8e 0x9b41aa429b869a 0xd340f582550536 0x9545fa426d8692) (w 0x9541aa426d84da 0xd42dd81188537 0x19e43e541198036 0x11fc450830d076e)) (q (w 0xd04012892d173e 0x87446d85c50e36 0xd42e3888f15da 0x1d740de850f0036) (w 0x11743c1834f0f52 0x1ea453184e50dfa 0xd341b2829b0b76 0x2da40f1821d069e))) (q (q (w 0xd412a826d0232 0x1d1c32a429b8036 0x942e385ed171e 0xd42e2871b0682) (w 0xa6c1aa821d0036 0xbc127429b84aa 0xfc407e843b0f96 0x16ec3d485c50b8e)) (q (w 0x8741a0834f06aa 0x9b408c8b6903c6 0xc412a801b006a 0x148c076424f8536) (w 0x171427288d3147e 0xd42dd87a911b6 0x78c10e834f0036 0xc4156826d0232)))) (q (q (q (w 0x3b612784450536 0x6c01a85bb13a1 0xbfc2b3411981da 0x3f435d8c930e32) (w 0xdfc44784830702 0xf4c2af85490b8e 0x184c31282270c46 0x251435786f910ee)) (q (w 0x119c29d835d088a 0x175c2f782230bb6 0x148c15686ad0e2e 0x28fc33685c511a6) (w 0x162c0f180d90062 0x72c00d8035043a 0x3b408c83571a96 0x36612a8349069a))) (q (q (w 0x12ec22d83c51275 0x89c5e884e3150e 0x5240a088a10f96 0x1ea46a580d90276) (w 0x4641ab81cb10ee 0xd3c1a6801b006a 0x6c4b240d98692 0x36606c858301db)) (q (w 0xd0406c85bb10ad 0xc206cc01b006a 0x179401841199872 0xd42dd855c8397) (w 0xbd200dc0d90036 0x6e00d80d901da 0x2d9c1bc837b09fd 0x16ec47240d987ce))))) (q (q (q (q (w 0x8765b4878681db 0xc2111caa70061 0x6dc10e42278caa 0x96210ec7610f9e) (w 0x1daa127c01b012e 0x23dc25942558386 0xf24270838c84b3 0xa6e044874c84db)) (q (w 0x18da17ac7510fcd 0x6c56982ad04d6 0xac40448c9c8637 0x1eec04b88608563) (w 0xdbe22c803086bb 0xc215cc2b90061 0x17ac018437b8bce 0xe3629580308703))) (q (q (w 0xc3a163c5cf058d 0x6c1a1430f8036 0xe4630080308687 0x18521e2c01b0c31) (w 0x6c30b43cf8036 0xfc622f803087cf 0x18ba219c45d0061 0x6c315444f8036)) (q (w 0x116600d84ac88af 0xb1222ec01b0c59 0xb0401842c58b9e 0x117e00d84b08583) (w 0x155a235ca5f0061 0x2bac01844718036 0x12b600d87288933 0xc2258c01b0a2d)))) (q (q (q (w 0x173c30644b58ba2 0x11b600d846c8987 0x1592272c01b0a31 0x6c28d44e98036) (w 0x13e600d84f889e7 0x195a282c01b0bc1 0x6c31e45158036 0x12ae00d84aa8a2f)) (q (w 0x1a7a28cc7b30061 0x6c2e9451b8036 0x14ae2e78b3e8a53 0xc2297cb630061) (w 0x2e8401845499746 0x155e00d86cc8a9f 0x2e922aec5cf0c61 0x249401845658b9e))) (q (q (w 0x15ce00d87208acf 0x2f722bbcbc30061 0x293c01845818b9e 0x164e00d8a428b17) (w 0x31ba2ccc5cf18ed 0x333c018459b8b9e 0x16c62e78a168b5f 0xc22e8cb8f0061)) (q (w 0x6c39c406380c6 0x6c39e80308ba7 0x178666080308bb3 0x202a2bec01b0af9) (w 0x6c35545e38036 0x179e00d89088bcb 0x24622f5c01b1a65 0x6c52345ed8036))))))) (q (q (q (q (q (q (w 0x180e00d860a8c03 0x2482305c01b1235 0x173c5a4460d8036 0x9962e782648c2b) (w 0xc230bc5cf124d 0x6c2ee46199626 0x87e2e7821e8bbb 0xc230fc01b1219)) (q (w 0x6c4b446239252 0x15be00d856e8c57 0x2c42316c01b12f1 0x173c125462f8b9e) (w 0x81e2e782068497 0xc2200c5cf0801 0x109c01845df8bbe 0x9e0138030884f))) (q (q (w 0xc2318c01b0d1d 0x24440184037806e 0x168e00d85a28c67 0x23ba1e6c3cd0061) (w 0xbc231ac0310036 0x6c03a42f18036 0xb62e7802c80eb 0x12922b8c5cf0ae1)) (q (w 0x6c55844a58036 0x18ee56580308c6f 0x266231ec01b15a5 0x6c55c463f8036) (w 0x190e56880308c83 0x2bda17bc01b05ed 0x6c3fe464b8b9e 0xc400d880c8cab)))) (q (q (q (w 0x103e2e7840e8caf 0x9fe00d827f0061 0xc2060c01b0181 0xbe401846619326) (w 0x446088803085f3 0x29ea30ec61d0061 0x6c101466d8036 0x7f600d81fc8407)) (q (w 0x125a337c01b123d 0x6c11044978036 0xafe15f80308443 0xc233cc01b0cfd) (w 0x6c0c4467f92ae 0x1ee00d807a8313 0xc2223c01b088d 0x197c01842198432))) (q (q (w 0x14c600d85308cbf 0xad21ccc01b0731 0x6c06142b58036 0x1a0651e80308187) (w 0x2b02293c01b0a4d 0x375401845cf8b9e 0x2de05b80308d07 0xc2225c01b0895)) (q (w 0x250c01846098c12 0x1a364a380308d17 0x69206ac01b01a9 0xaa401841a58036) (w 0xaa600d82aa8063 0x339200dc01b0891 0x14a413f42ab893e 0x26b44a5884d0306))))) (q (q (q (q (w 0x22dc44b85050e5a 0xbb44a284f884ff 0x28c50186e28893 0x28e2dd8beb0356) (w 0x127e2648a9d0a29 0x4ec24f8341129d 0x170438789970566 0x2fac0b785c70fce)) (q (w 0x2eca051c0a302d6 0x2f4c4bb468f86de 0x13242be832c8d23 0xab4258457d8292) (w 0x145c2918cd88d33 0x1a7e1a787a68d37 0x1a8642a857310a5 0x1f1c3e489c31805))) (q (q (w 0x214c6a988288d53 0x1345e046ab90aa 0x21342d084708d5b 0x19b6156866c8d5f) (w 0x1e4466d804d12ed 0x70c3db874b0d63 0x1343a546b78372 0x20cc308844b1686)) (q (w 0x1b060df84708c23 0x1dbc30881610f26 0x12fc24584931066 0x1254360876e8c23) (w 0x1e4c41987371082 0x137c0b08a611086 0x137e25f882d106e 0x20f428485b51075)))) (q (q (q (w 0x20bc09d85150dba 0x137e26f8831097e 0x137a366c7371085 0x11c226fc82f0c22) (w 0x2cc44198611836a 0x5f63c987b702fa 0x5f237ec8fd1065 0x20dc4168a6709be)) (q (w 0x16e441e417d897e 0x1cdc421817d0e13 0x1dba0bec4bf1082 0x6d40df87b7126a) (w 0x210c47e883308e2 0x20dc420817d0e6e 0x5f63c984bf105a 0x12343b786c11065))) (q (q (w 0x12fc0be86c1892a 0x25ac421417d8f26 0x1e4c25f86c08e23 0x1c4e0df896a8d83) (w 0x1b0442083410d99 0xd0438846c1897e 0x12343b78833037e 0x20f2366c793092a)) (q (w 0x2a5c3a547118b6e 0x92c0d64715837a 0x1b2441e47218246 0x20b441b8723890a) (w 0x1cda360c6c10e53 0x21043c9873989a6 0x1b34360883317ee 0x20dc391817d0d83)))))) (q (q (q (q (q (w 0xdc4515417d905a 0x2b5c3fa8cde8d9b 0x15fc11e82350bea 0x20e4399869b01a6) (w 0x13e438b86f70fae 0xda436a85170e0a 0x20ac41a898b0d8e 0xe5c2ab87110af6)) (q (w 0x34c5f0883a81a7 0x15fc2db873281a7 0xec45f0883b14b6 0xdf423a845112f6) (w 0x14ac2c886cd01a6 0x131c26884cd1062 0x11c43828843097e 0x20dc42085170e26))) (q (q (w 0x4ac3608829105a 0x1e4c0be8833037e 0x210c1ab883c81a7 0x1e4c0be88330e26) (w 0x2d5441e40d381a6 0x1d2c095c34d16e6 0x20f211ac3430382 0x8d426388310c5e)) (q (w 0x11b437287391086 0x1dbc47c84951082 0x20dc0be883301a6 0x25da069c793105a) (w 0x30cc0becba70a0e 0x8d63db876f0e96 0xd1c1aa8c231079 0x34c11ec51305fa)))) (q (q (q (w 0x100428f439797d2 0x210c41b882d09e2 0x2b0a1cbc0d3072e 0x1214278c37d07de) (w 0x58426e89750a3e 0xe5c23888328a57 0x309c41045f5897e 0x1d2c0c9834716da)) (q (w 0x17d40dc81bb0ede 0x1edc1cb883301a6 0x64e41b882d14ce 0x34c1a7823d1085) (w 0x1ac43c9423d9082 0x70c0df87b70e96 0x20dc3b786fd0372 0x70437e45f5905a))) (q (q (w 0x20b441b812b0e96 0xd3c3c945f58bea 0x20ca2fac5f50c5f 0x1e4c1d3c1bf074e) (w 0x1dbc2fa882d106e 0x20ca095c34f0256 0x7043b785f5891e 0x1d2c1a78793037a)) (q (w 0x1c54617412b8256 0x14a431a46b18f26 0x2dcc55d8b6f1052 0x6fc3b781c10e96) (w 0x1b74236872b1066 0x210c279865d0a2a 0x4dc4aa46c18256 0x1dbc09581e51512))))) (q (q (q (q (w 0x1e4c0e0874b037e 0x2dcc4fe83548d8f 0x6b44c880d70d8e 0x30cc08989770352) (w 0x7043a581bf0ede 0x1e4c41981b50f6e 0x1b1c04c89368d8f 0x7043a581b50f6e)) (q (w 0x1ac441981bf0ede 0x1ce431a46c78f26 0x128c1aa88410bfe 0x5f4418812b1086) (w 0x1d2c0da87b71866 0x20cc0df876f0382 0x1b1c21b883c8bff 0x1ac441981c10e96))) (q (q (w 0x1e4c416883706ee 0x1b1e37284588d63 0x1b022ffc5ff0f25 0x20c43c985ff0522) (w 0x20dc6728c3302fa 0xe9c3b7417d905a 0x1e4c416883702fa 0x1dbc397883282fb)) (q (w 0x5f43a581bd0382 0x1ac43c9882d106e 0x20cc672874a82fb 0x6c40da81b30ede) (w 0x20b441b817d0f6e 0x6d411a417d8f26 0x20cc27d81bf0382 0x8d63c9817d0256)))) (q (q (q (w 0x4de1aa81370189 0x9a1d3c48f0469 0x4ac26c80d9072e 0x29d22ffc23502fa) (w 0x17fc11a882d106e 0x2bfc39b80308d63 0x210c416883709fe 0x8d40be84bf0256)) (q (w 0xc635888410bfe 0x298426b8435008d 0x11c06c8030808f 0x2a4435889db0646) (w 0x4ac416883706aa 0x17fc1d3823502fa 0xc414e883c8063 0x1d2c0de8c2e8063))) (q (q (w 0xc63c982350062 0x1e4c11a81b1185d 0x23e2018c0310f6e 0x1e4095c82d106e) (w 0xc205ec031017a 0xfbc095417d831e 0xc41a38c268257 0x2f605e812b0176)) (q (w 0x4ae05e80b906a9 0xac018830b12ed 0x18720c7c0bd0272 0x18402e81950326) (w 0x63c04c806f0136 0x312037c0bd0062 0x309c037812b02fa 0x1be018806f01ea))))))))) (q (q (q (q (q (q (q (q (w 0x1bc018831d16d9 0x38c070837a80df 0x10c5b68030817b 0x44c09c404380de) (w 0x1be5b48a79044a 0x3163db81bb0be9 0x1d2c0188b6d00de 0xd2c5b9406f8086)) (q (w 0x1cba037c03100de 0x25fc4bb40f589de 0x1edc66980ab1686 0x1bc07a88330376) (w 0x10c3a58837105a 0x57449a412b8062 0x20cc0dd87b702fb 0x20b4018806f01ea))) (q (q (w 0x63e021874b106e 0x6a458e84df004d 0x1edc095818f0226 0x1bc07a88330376) (w 0x1d2c018882d106e 0x44c0d4818b0086 0x314018817d0062 0xdea021c0430e96)) (q (w 0x20dc635406f8542 0x23cc01880c5905a 0x3d641e8837105a 0xc407a86b71065) (w 0x30a2018c0430ede 0x31ac615404382c2 0x316062872881eb 0x44e0cf867d09e5)))) (q (q (q (w 0x164a095c4dd004d 0x11620bec84d0b42 0x114221418f8832 0x9740ef83131512) (w 0x64e5ab8896808b 0x8963d681491149 0x8d618c831d0019 0xc2e3f781b50dd9)) (q (w 0xc4e3f781bb0029 0x19521d3c5bf004d 0x474513431b8636 0x110e18384b0886b) (w 0x1d4c3ce81bd0eed 0x137e6c387c089af 0x141c02689a90dd9 0xab409d85d289df))) (q (q (w 0x2ea2d0c1a909ff 0x26a43f745f5958a 0x2e6a2ffc04d0a0e 0x8341aa46b18b7a) (w 0x36340e082c88d6f 0x157458581aa8d83 0x1bf60b78565148a 0x3c009830b0f75)) (q (w 0xb442eb430b8012 0xca42f182310a4a 0x7d40f9864f0de6 0x12c4176814f0296) (w 0x197435282ad0636 0xb4627c871709e6 0xb4616881990c19 0xb6c21380dd0bc1))))) (q (q (q (q (w 0xccc543431b8a92 0xca616d836f14e2 0xc6c25c833305b5 0x1ed22a4c36f106e) (w 0x20dc1b7882d150e 0xecc61380be8de7 0x1f42418a730052 0xc40ce819f01fa)) (q (w 0x1b940b986730f6e 0x159c1f583f30686 0x4ec0b481770a02 0xdbc01884990de6) (w 0x143c41b831b0a9e 0x67205fc519097e 0x1bbc532867d01fa 0x20cc05f834309c6))) (q (q (w 0xc40b987b70652 0x20dc18d836f105a 0x1bcc34540bf897e 0x5a409d80be82d3) (w 0x2f8438d40bf8a92 0x2fc1b784830726 0x48c28d87b682d3 0x4ec0b480fd0062)) (q (w 0xe520b4c36f0972 0x11d41be83bf0aaa 0x384241837b0746 0x1940b4897701b6) (w 0x20dc41686330972 0x1ba05fc0bf06de 0xc4238406f8bde 0x20b46168833097e)))) (q (q (q (w 0x1ed205fc837017e 0x34a0b4c837105a 0x8f21cac843069e 0x1c44399416982d2) (w 0x20e21d1c83d0b6a 0x184c41d87110c4e 0x13e438b86f7047a 0x1bfc1d185050e06)) (q (w 0x10741b486d5099e 0x155c39d8709105e 0xc423884cb106a 0xf4c1ca83971066) (w 0xfd211ec82b02d2 0x1e411e83c30b3a 0x1c24417841f0e96 0x20c425f8419107a))) (q (q (w 0xc439d84710aae 0x5a41cb883301a6 0xb5c1624079872a 0x5a613f879e81a7) (w 0x36aa11ec4190d8d 0xd0a13fca91053a 0x10409c42c5897e 0xda62b488b48083)) (q (w 0x5c60b681710fb9 0x19821cac4db12d9 0x33fc68c43a38542 0xd21dfc1e90cc2) (w 0x16ec46143c38bc6 0xfce2da88c287a7 0xf4c01a85e3117e 0x9441b83bf055a)))))) (q (q (q (q (q (w 0x274a1e9c34110a2 0xcfc3d144758642 0xf4c28988088933 0x132e0f481e303ce) (w 0x1a9426583a305cd 0x16dc65e81f509e6 0x20dc0f481e303ce 0x230c2dd8035004a)) (q (w 0x173414085ec8747 0xdd43ab843d0112 0x20dc2a0853f06f2 0x16dc65e850f004a) (w 0x206c0f481e703c6 0xdd646183f70b76 0x2d5446582fd0745 0xdd61ba88c308ea))) (q (q (w 0x25743d1833f10a1 0xb9c15081cb0e26 0x7d42a1853d05fa 0xf4c40484f30d4a) (w 0x78c0f385b7197a 0x230c2dd881b03d2 0xdd43be8025106e 0x204c18383a286f3)) (q (w 0x20dc1ba877d06f2 0x16e44614375804a 0xdd61ba888906f3 0xefa1d1c48f0875) (w 0x17b21e9c341004a 0x1234191443d964e 0xdd445581e303d2 0x30f42c54475804a)))) (q (q (q (w 0x20dc0fa85430a7a 0x1bf443644cb804a 0x175c156885102e6 0x1c5c29185f1058e) (w 0x22fc012883709f2 0x230c2da8379146e 0xdd445583951012 0xe560f481e703c6)) (q (w 0xa840b989ab05d9 0x14f41ca81cb077e 0x13cc35281f50a86 0xe560128035106e) (w 0x11143d184c90955 0xefc68c8809067e 0x79c0f181e907a6 0xefe1bc8889004a))) (q (q (w 0xd043be859b0405 0x10e411c8851091e 0xe5444d83bf0a46 0x78c0f485b5117e) (w 0x230c282870303ce 0xdd44558035106e 0xe563098379004a 0xe54409894108e9)) (q (w 0x178a1cac3751156 0x16dc46143bf855a 0xe561ca83d39176 0x27fc20c85cd1185) (w 0x145c36785410a7e 0x25c41b85ed0502 0x79c0f183950966 0xd41bc888903d2))))) (q (q (q (q (w 0x140c2eb4439804a 0x162c2b185470b36 0x78c29e81e90996 0x21a429981e70a86) (w 0x13e438b86f7106e 0xde44448383004a 0xdd4455848d1196 0x226c552849886eb)) (q (w 0x21441a0880906ea 0x7d4318843913f6 0xe542598097106e 0x1a4c0f481e703c6) (w 0xd428289ad09e6 0x22fc1bc8889004a 0x230c2dd83d307e6 0x258426e896683c7))) (q (q (w 0x78c39785aa83cf 0x26c211841683d3 0xde6042845e86eb 0x215a1bac1e306e9) (w 0x1af20d1c7cb0346 0x6ec1bc43138626 0x1e2a1bcc759115a 0x164c4584395869e)) (q (w 0x1c3c0fa857287a7 0x346a1f9c9770d7e 0x124c136441783c6 0x2132136c1e3001e) (w 0x7d417682ad1ada 0x25f41bc80770062 0x1de27c89450a2a 0x1edc3dc81f5153d)))) (q (q (q (w 0x13e44a280770f8e 0xcfc2e1865f00ef 0x3c07a8025032a 0x78c039826d006a) (w 0x1dc38d85d086f3 0xde40b285c30b7e 0x23e424483c106ea 0x9b42408133092a)) (q (w 0x11fc07a85c7006a 0xc094800f01fa 0xdea136c1e3004a 0x941a7803909ce) (w 0x2ec14b86e086f3 0x78c02e80730696 0xd3c1a585ac8177 0x116445843c187ea))) (q (q (w 0xd42e083c1097e 0x9428a86eb00ee 0xf0203bcb230882 0xde403b818d0b7a) (w 0x5940b3806500e6 0x123c24a80bb0882 0x78c00788f90912 0x11640d1889680cb)) (q (w 0x28e428a897d0dd6 0x123c2f48b23006a 0xcfc4e38195097e 0x1cc1a3834b001a) (w 0x1f8c0f1800f11f2 0x351c1a3834b001a 0x4d447c807300ca 0x3c07e847f0266))))))) (q (q (q (q (q (q (w 0x9b401280030252 0x78c518406583c6 0x194040841680ef 0x19601280030252) (w 0x16a205dc1e30f69 0x2e12099c3710526 0x4d62f384f30562 0x23e20b2c1e306f9)) (q (w 0x78c497416783c6 0x5fe0f1817e831b 0x258a0cac1e314e1 0x78c25a41a383c6) (w 0x460f1801084db 0x1a006c1e30019 0x78c479400783c6 0xde60f186c88563))) (q (q (w 0x20721bec1e309c1 0x78c3f043c183c6 0x10e60f18a068847 0x2c82220c1e316fd) (w 0x78c1f2447583c6 0x12060f18a6487cb 0x2ed224cc1e30bc1 0x78c42f44b583c6)) (q (w 0x133e0f186188997 0x177a200c1e30801 0x78c47e44e183c6 0x139e0f18a6089c7) (w 0x13aa280c1e318d5 0x78c21b44eb83c6 0x140e0f189ce886f 0x30a228cc1e30c75)))) (q (q (q (w 0x78c207453383c6 0x14f60f18b4c881f 0xe7a29fc1e31361 0x78c03f439f83c6) (w 0x2de0f180b680ff 0x3452036c1e300d9 0x78c250454183c6 0xaae0f182aa8943)) (q (w 0x14aa278c1e309e1 0x78c023452b83c6 0x3d60f180f4808f 0x8d2021c1e30085) (w 0x78c18d423583c6 0xca60f183288637 0xde20f1c1e31859 0xdb41bb837109d6))) (q (q (w 0x942db8a1086e3 0x4ec03d4377806a 0xde64fd807d0356 0x1a4c01a88af06ee) (w 0xdde42685bb09e6 0x4c2275c5bb1161 0x3261ed812f0192 0x145a1edc71b05b5)) (q (w 0x203c0fa854d0df2 0xd642db886f0b76 0x3f424c435986be 0xd661ac887486bf) (w 0x20aa2a1c4e30a3d 0x67a1acc359004a 0x3aa0a8c08d02a2 0x10e2075c35901fe))))) (q (q (q (q (w 0x3fe232845b023e 0x276091809d035d 0x120208fc3ad0409 0x154208dc11b01ba) (w 0x1a5a102c791009a 0x96c25a43ad88e6 0xe961d2819c88cb 0x652239ca970329)) (q (w 0x1a04136454795c2 0x3382136c38d0866 0x15261ac824f00aa 0x7e608581f90d65) (w 0x103a1e7c561079d 0x2fc418454f89b6 0x155638d831a8aa3 0x72a033c0670985))) (q (q (w 0x130e15081cb8bde 0x10740a88ce1056d 0x14542ab847112fa 0x10741c3456186b2) (w 0x42c20184070c92 0xd6428a845f0da2 0xba44b8819c870f 0x159e1a088e6883b)) (q (w 0x1b8a2b4c33f0f51 0x215a2c5c17502ee 0x9441e817509fe 0xb6c54d82268b37) (w 0x36e2cd80e101b6 0x6cc45882ab0eb9 0x1ea43e58c19036a 0x2acc18a89e68b37)))) (q (q (q (w 0x1f2c28a897d141e 0x166c3d4817510ae 0x36c009816d02c6 0xaf20b1c4e101b7) (w 0x239445883070372 0x5b625f849103c6 0x1f2c2cd81b91799 0x11e40b68164857b)) (q (w 0x1f2c3c1837b0bde 0x126408e810f01ba 0x36c25c8a870026 0x58e0b1883d07e2) (w 0x34a1f8c4391735 0x46a069c163004a 0x36c07280d3150e 0xab42f1885681a7))) (q (q (w 0x58c01a8025107a 0x36c22d83c711b6 0x21b208dc5c710ae 0xf1c2e3800b01a6) (w 0x46e22d80db0236 0x2c0098b8b07e1 0x1d2072c0e5000a 0x10e407f8339045e)) (q (w 0x99c08d888f01b6 0x223c3e5860101fa 0x264407d40758236 0x39c16f847b0322) (w 0x36c03a811d1426 0x1d74543804680eb 0x36ac0de8a131162 0xcfc6a587a90b36)))))) (q (q (q (q (q (w 0x11e3c1833b067a 0x11c4c8833f0b35 0x11e06d801300ea 0x11c01a8b4f1765) (w 0x116c06d811b0016 0x11e08d80db01ca 0x352a03ac52311b5 0xd2072c31d0632)) (q (w 0x22c40dc84f5166a 0x1ea43ae82fd00ee 0x4143a281550962 0x14544be87cb0f06) (w 0x174a073c83d055a 0x39c1d580f31516 0x4c012883d055a 0x215c08d888f01b6))) (q (q (w 0x116c0698163008e 0x2bc0d540479352 0x245c24788b081a7 0x36e4c7815b008e) (w 0x1ea40e088270eb9 0x36c23840e79162 0x56c24780e71162 0xed206dc98f021a)) (q (w 0x86428a837f0da2 0x38c45082270906 0x1f4306888f008e 0x215c09d810d035a) (w 0x20f44c7800505de 0xd0a06dc0db004a 0x1ea2073c9171b56 0x197415687910e7e)))) (q (q (q (w 0x11c450883d09e6 0x16fc15f40fb804a 0x8c411b83dc81ff 0xbfc31882ed0a9a) (w 0x1b6c03e83450606 0x3844cf81af006a 0x36c3c180c70542 0x20f4241837f11a6)) (q (w 0x145c37c84f30d4a 0x3ec219838f01fe 0x22c43c880e6821b 0x17bc10188e5091a) (w 0x36c3c1810d06f6 0x3fc23686e5107a 0x47402380fb0866 0x3fe07388b081f7))) (q (q (w 0x147c01384ed04c9 0x239420283070832 0x120c246819506fe 0x764071807d111e) (w 0x47428a86d10352 0x36c3c1800b0026 0x11c3c880fb064a 0x3fa07dc025107a)) (q (w 0x3ec07fc46d0dca 0x36e06d80470f22 0x36e06d8a0310ad 0x147c210860b111d) (w 0x4c0db81950a02 0x1d74012883d0876 0x36c3e5848f0f06 0x146a07dc01300ee))))) (q (q (q (q (w 0x36c3e580fb1a3e 0x123c60c410d808e 0xe8c06d80fb021a 0x3ee2c180db0f96) (w 0x4361db8b3d18c1 0x46e07d84711161 0x245c262834f11cd 0x22c402388a10236)) (q (w 0x39455d404781f6 0x1d743d4834b0a7e 0x6e40dd81b50f06 0x22c406d87cb008e) (w 0xd644fa404781f6 0x61ac800081cb 0x194208dc3590c9d 0xd6435d415b86b2))) (q (q (w 0x6be1ac898a8323 0x191210cc3590d85 0xd64324426586b2 0xbfe1ac8b5a857f) (w 0x3382181c35919f9 0xd6432d437f86b2 0xeae1ac8cdc871f 0x349a179c35905e5)) (q (w 0xd640ac43b586b2 0xf1e1ac83e082b3 0x6221eec359092d 0xd64223418986b2) (w 0xe661ac839887c3 0x149a061c3590185 0xd640d243f186b2 0xade1ac82b6834b)))) (q (q (q (w 0x322168c35905a1 0x1a9417540c986b2 0xc1c54a435989e6 0x239c38984b11162) (w 0x1e0c0d480fd0682 0xcfc17787a9126a 0xc1508025107a 0x11e02386e2880b)) (q (w 0x18e2c580630671 0xd0447386570a09 0x1ea403188a11a3e 0x1f2c023800b00ca) (w 0xbf45ae875c80c7 0x347c28d84b10366 0x19415082b90f52 0x65c02380630016))) (q (q (w 0x6ce07e8025107a 0xbbc2028a330671 0x6aa15cc0db0dc6 0x59c094440580c2) (w 0xb041b7858b150e 0xae43e580630366 0x1262031c02510ee 0x245c30841b38b16)) (q (w 0x123c458833f0f52 0xb0603181b30573 0x1e0c210c9c10ad1 0x25f4450883d0582) (w 0x9403181b30a2a 0x6cc0d487ca8367 0x6cc3e5406380c6 0x350a031c06305de)))))))) (q (q (q (q (q (q (w 0x1d74580863307d6 0x123c0b388b1095a 0x29cc447868d10ee 0xa61b784830052) (w 0xca20d9c9490acd 0x6cc45884cf0e36 0x1e0c39386730dca 0x21dc24183930052)) (q (w 0x18c1b78025107a 0xa407e851a8053 0x21dc3d4817b0b36 0x4ec03180050006) (w 0x159a014c33f032e 0x2ce422285a30992 0x1ea4091813b035a 0x1f2c0b988a1067e))) (q (q (w 0x1f2a014c0630052 0x5ee01489350572 0x25f466484210f95 0x22840bd87830a2a) (w 0xa40318025107a 0x1a9415082e882f7 0xd0c2f786ef06f6 0x239415e830702da)) (q (w 0x2ec3c187cb1162 0x48c25f83e503c6 0x12e454380fd022e 0x5ec1b784bd0932) (w 0x9441e80630052 0x4ec28d402990ee 0x139403784b080c7 0x5b607e847f00df)))) (q (q (q (w 0x161a081c1970205 0x2c032417b832e 0x40e08184de80cb 0x4ca0d9c0250071) (w 0x942ae413383be 0xaf6012840c8573 0x18aa160c1b505ed 0x9419b42e9832e)) (q (w 0xbc619282f08653 0x11f219bc07d1001 0x12fc25e83d30832 0xe4e1e485b90976) (w 0x11f203ac07511a5 0x6ec3e543c18782 0xe4c3ae88b107cb 0x12f423f81790b72))) (q (q (w 0xf2425d81e30792 0xf2425e4179801e 0xdd21c9c3c90782 0x3c1c983730712) (w 0x28420bcc1790792 0x16e43ae833707ca 0x170c2df84f30d26 0x171c01a800b0572)) (q (w 0x5e4052805f0136 0xdce01283c908d6 0x7a626e84d903d1 0x12dc28f845102fd) (w 0xf24007837303d2 0x26e0bc80a50136 0x5fe00781e30d09 0x157419b84711421))))) (q (q (q (q (w 0x1a4c02f800b0b72 0x12fc2e185bf09e6 0x171c01a80250976 0x11ac0bf809b02f2) (w 0x16fc2aa409b8792 0x5e6012809b02ee 0x13cc32e813b04bd 0x16fc012809b02ee)) (q (w 0x215a0bfc5c7006a 0x183442a41e98cda 0x4ec0bc817f03d2 0x16fc2dc85c7006a) (w 0x20a204dc09b02ee 0x5e601a85a50c06 0x12e204dc5c30135 0x95400a417f86de))) (q (q (w 0x224c183877483d3 0x2bec5aa88e484ab 0x97e17e81c3060e 0xcde20c870b089d) (w 0xc8c227822b0e15 0x1932115c3551522 0xa74115437384ca 0x116420c841f0e82)) (q (w 0x145423686eb0e56 0x1e243bb84c50f06 0xd1c04082588457 0x96628786050696) (w 0x266a1bac34b0cc5 0x20b21c4c2ed01fa 0x17144024393804a 0x123c09443c18b7a)))) (q (q (q (w 0x7d41c443c99336 0x15aa1c4c4f9128a 0x7440ea83650662 0x21dc1ff827687d7) (w 0x1c3c1f985230b0a 0x9de35f85170e0a 0x9dc2df833506b9 0x8bc171863100fa)) (q (w 0xfac01a83c10d7e 0x9de0e8839303a2 0x9de13b85bb0dc5 0xb8e13b85c1170d) (w 0xe2219ac0250799 0xcd40128977055a 0x9dc3ee82e3006a 0x9de1e086bf03a2))) (q (q (w 0xada0f3c1e71495 0x1bac0a88a3506fe 0x131440388cd12fa 0xcd60ad80c285c7) (w 0x146c049814d02b5 0x20d406180eb08be 0x14544be81510fae 0x100c1eb859281d7)) (q (w 0xd7628a86d10836 0x1c21c4c1050c01 0x35443dc4393855a 0x1e1c0dc87ce8783) (w 0x6e4289893c87af 0x9401883071b0e 0x2c64297803687d7 0x3f436d8697075a)))))) (q (q (q (q (q (w 0xdbc1bd806f0542 0x16ec27986a50062 0xcdc3c64037804a 0x17bc2af8037163e) (w 0x187c4ad86e50e56 0x307414b846d0406 0xc1c1f5834f127a 0x143c3028d8707ae)) (q (w 0xde01280310372 0xe419bcbdf0231 0xeb60128791068e 0x2de41ebc29d0651) (w 0x97c4ef43ad875a 0x190c08c87a50542 0x28c38d8035067e 0x6fc2da83ad0b6e))) (q (q (w 0xc427986a5006e 0x27542b7425f804a 0x13437143ad8a1e 0x1e4422c867119b6) (w 0x253c26287ea87d7 0x1e4468e8cdb009a 0x97c1d683eb07e7 0x11b437280370386)) (q (w 0xc6c03081d484bf 0x2adc344833f097a 0x26a41b7802502c2 0x2de402688ce875b) (w 0x6fc12f89a9075a 0x4ec0c4425f806e 0x15dc07e81ab006a 0x1bb40d9830d0132)))) (q (q (q (w 0x6263ca87a10f32 0x10cc5f28623005d 0x8a40c4800b023a 0x17bc14b834106aa) (w 0x13bc1a482031b1e 0x2de43d6804d069a 0x9401881bf0a1e 0x97c1a7803704be)) (q (w 0x1d842c082028313 0x97e2f882028453 0x13466d8205129e 0xc43c8834f0452) (w 0x62401b81c3004a 0xfae07e85a08453 0x1a941a087951926 0xc1c28984f30f5e))) (q (q (w 0xdc0c482290f5a 0xde0128031037e 0x1e9435281f505d5 0x171c01a85c309e6) (w 0x1eb4413830701fa 0x6fc287810316f2 0x62601b80250062 0x11fc183869900dd)) (q (w 0x209c10287dd01fa 0xcbc3c8803f009a 0x5418b8a20807f 0x70c3c8832f007e) (w 0x2dda01fc0250062 0xdc0c4803f0372 0x257409682ec806f 0x13c6c3403f855a))))) (q (q (q (w 0xcec6c7404f8c0a 0x4b66cf8795067a 0xd1c1a5833f1729 0xdc6cf81bf025a) (w 0x7bc12b838e825b 0x113c175826f03e6 0x1a4c3528157064e 0x13cc25883f10e56)) (q (w 0xeb43f583f308da 0x8041aa82fd0d32 0x1f401a834f129e 0x6a40d58cd701fa) (w 0x1343c88cdb0d6a 0x1114306856a82af 0x62601280310b46 0x1fac0c4834f07e5))) (q (q (w 0x31c40ab813b02c2 0x1e441a58cdb0846 0x70c0128031068e 0xdc0968d9f009a) (w 0xe2c0c78a88825b 0xa441a6835513aa 0x11b413f86e50592 0xdc6cf804d0a1e)) (w 0x4b609681bf09de 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(3,98967590600839),(6,98967590600843),(8,98967590600851),(10,657604719695413264),(13,56220806644775441016283158),(17,87421443186823),(18,183),(19,121510666289266),(20,16107659378),(22,9298276019114752237646),(23,1035943376841785487),(24,12214255649),(25,10551893420373096783894),(26,1425454),(27,1116976276981424153),(28,102266796662930),(31,93695994037013331371630617),(32,6789163011584847675527),(33,1013430325702025373),(34,9150670557826466029713),(35,16107257990),(36,7379494858986439647366),(37,53198934853679317580349574),(38,10671497351),(39,75263897124007998522662942),(49,85214298890262),(50,86871955923083),(51,626472621396740794924316057715),(52,1695790),(53,13651113095330943262770),(54,1121528813467689154),(55,7748177509188844838934),(56,37783396492987538063376410),(58,1080992568865349731),(59,123708078530705),(60,12214755382),(61,58827831894042),(63,1085491219952844953),(64,16174620825),(65,12322888955985366491143),(77,14698537099),(78,87421510361223),(81,12550791327),(83,6862977012776253407290),(85,113810125037703),(90,86441110935733452277014553),(91,76473192180276620386910322),(93,16711778498),(94,134150821666930),(95,120408737988662),(96,9298086840444423774240),(97,15052993577442152669216),(98,123707273224246),(100,3122240456194974080037490165967386910644060166),(104,2028471242300489109506482273075206),(105,62266099893248066233385094),(106,409868250168680467),(108,76170628652453336196546705),(109,16107430035),(111,8634062628076712550547),(114,264949393471234821048244518918),(115,12987588811659330912353),(117,450639494108667310295430193177),(118,16644431992),(119,1859759),(122,123708951249053),(125,16107970707),(127,1080987070502240408),(129,1008893188419813409),(134,901329760961706433389148102732),(136,1139547605325471858),(137,17594266632206),(140,9298276030114096889970),(141,1823976541990764550),(143,62871669796852087322165386),(144,8634062628074497925258),(147,1058466873409265803),(149,1013431426018943090),(150,5866749242304100573209),(153,1117025212699353261),(154,69520835506133846121111594),(155,936845489785151628),(158,15503392792),(159,32342123337929554871451679),(168,10551947481160811274251),(170,10551893411576533925905),(171,393712388513421051591813160976),(172,222846737750257574251306500102),(173,1841990940500246534),(177,131956093378674),(178,116561924391106),(179,13691797657),(180,9298167939325395959904),(182,680110071837294647),(184,8080511661237051899962),(188,8633913996093996580890),(189,981886983817388059),(190,67707889516590669115113504),(191,120960977158258),(195,123157852962846),(198,1013430877135847578),(200,1824012830304206920),(201,8265123215508995792923),(202,15101165762),(206,1288047087694594070),(207,1288047087694594062),(208,1288047087694561294),(209,123709823811787),(210,168799163856272483143475468774585410043938),(211,8264843990136363687960),(215,1747451636638908488),(217,12483715218),(226,80273610948643),(229,124256760275058),(230,1630431714076123171),(231,8043600154838469697559),(232,873792345753075846),(233,873796743799586950),(234,124804368777350),(235,14905419600110310195234),(236,8043618173089699971210),(237,873793445264703622),(238,873797843311214726),(241,123709890977986),(243,1013430325769355422),(244,45944568243219653464956961),(245,107214464712872),(246,1008926723255050264),(248,13208413748962376736809),(252,7261870236196289693586831184224263),(253,10847144907794660253702),(254,74961665777194034512265266),(255,107214598815896),(257,66528238559257),(259,981898528287678579),(260,1035927981531660455),(261,8043708259925788049435),(262,55919534564749182701256838),(264,1612345298024603689),(265,891425031574011810672575840326),(268,1837523629186318408),(269,86446239720617418101612558),(270,74959894831216162702819361),(271,916151800548483178192161366066),(272,539804123671144490682269941792),(273,842266599142613106),(274,9150566931048664883227),(275,1035941174060408946),(277,623996741244247920396930244632),(278,8597178146578054185105),(282,101716369547403),(286,226513421869148),(287,14905446625006609326090),(293,119856365101171),(294,1053937981860438154),(295,355810211233259546),(298,9150512885651294593079),(300,8892042298590455668769),(303,563016481592762393),(306,1751918947952836614),(308,1116992774958547096),(310,9298276035065321513074),(315,94018043199622),(316,15101165688),(318,1507501),(321,15100739608),(322,8264825971883792146456),(330,8892141388778314014750),(333,6862837357200896548879),(335,1080963428250927248),(339,139103322202307),(340,4612231017210325721143),(341,1013430325701976209),(344,132506252443842),(345,842260551895662620),(346,436899746691670033),(347,14315123814493904920648),(348,842266599142604915),(349,132501754986526),(350,9298276008123864154264),(351,1769933346462318598),(352,53332421107741),(353,837769598330101906),(354,193528878342176),(355,819754100241612915),(356,810742502202245148),(360,34758794277445106810495007),(361,15532680958410100195348),(362,1139544861915750605),(364,716158662616424472),(365,124259512238194),(366,1135043461982617785),(369,583966414772609378673503750622413647503383),(372,62266542601536204991356950),(375,1080966725577695366),(376,65894057876106442438860822),(377,30225322453892447301099559),(378,62265066808017147323080719),(379,53332421115933),(380,1139547609687761010),(381,1053963273782313099),(383,15089702383366206349318),(385,14942074387581001416719),(388,10201333784),(389,1008913529519177761),(390,8043618173089700036754),(391,193520556703776),(392,1080977163420950543),(393,67705675727151245697269793),(394,1080977170870165519),(395,5866744738157469376545),(397,1017933924792713330),(404,9298276008123595718808),(407,113810125070475),(410,2028481148238765541104496117104646),(411,9298276038360434098290),(417,193520556802080),(418,1080990366620311591),(427,16980582641),(428,30790016876566),(429,12175256455500821782538),(430,436892599731879950),(431,120406858940439),(436,9298276029017134923869),(439,14698569842),(440,132506252320925),(441,247603725516224686323537100806),(442,92369514004496),(443,8892384608998594437216),(444,11142549551689152978982),(445,134154512908402),(446,995415927595483293),(447,14351814606019314769930),(448,1099002567986659442),(450,1468216364308684806),(451,138851324195685375636296540695680367312906),(452,2914833287466285522969),(454,129208120270962),(455,247605841542286926641138581510),(456,139104933027954),(457,37783396492987538063417370),(458,139098824359964),(459,123707272880182),(460,2332742054721878788405404268511246),(463,1013424278791012509),(465,123698749366295),(466,2176904969476343283734),(467,129207449108594),(468,1558296054712582170),(469,14351832620417824284678),(471,132506587021390),(473,7600878292668978028559),(474,15052993577442286829597),(477,1621361843598065704),(478,12175328519691929477130),(479,517972784979566639),(480,6862900449929494741025),(481,95664692748338),(482,206716307144760),(483,34456525915544701768908806),(484,8301913135162797998214),(485,1008905832937685025),(486,107214867447922),(487,1693419988130259017),(488,1080965076914143279),(489,1080987062045900832),(490,1630361895557537869),(491,76171477306251973191991441),(493,1053968771340189810),(494,123323420671525002857275424),(496,3689614557359649382426),(498,1080950778497343505),(499,1693419988130267192),(500,102266259726495),(501,716135566630379543),(504,30225322453890246868385806),(505,76170370132296434296004624),(512,1139534414810202227),(513,1504246261309063182),(514,111611101790347),(515,1504245711217672206),(516,9298276030114432434290),(519,9335065932174168965235),(521,9150593953747551846433),(522,8265127720761850642528),(523,11275575435),(526,16926990841650492131721238),(529,98968060395688),(530,138554573168849),(531,124255217016946),(532,113810125045895),(534,1585333595798110240),(537,14161174642),(538,1008893737839968352),(539,1085484072456175761),(541,1013393482733314071),(542,463902101391925262),(544,7158147446950403104914),(545,544965794837241878),(548,30239925518358),(549,53331615752209),(550,1522266157712302098),(553,55616786497414924738887814),(554,13892837511),(555,208915598835820),(556,193520556802128),(558,208915598835804),(559,17594266599438),(560,9150427321111833264248),(561,1558296054712647706),(562,12080996520),(564,132503365599286),(565,120410080493682),(566,413),(567,16926990787607296603275286),(568,6510313504),(569,123709823664273),(570,98967926202503),(571,6789163014883785252999),(576,121510129402006),(588,120406859235442),(589,878300895263424657),(591,4612167953620597448730),(592,139104395993282),(593,16711549081),(594,12986944727088460570656),(596,91282754853987856282894350),(597,481935743771099215),(599,139104395993307),(600,30790016974870),(601,810742502202261534),(602,98967590625448),(609,124252666609715),(613,123709085106321),(615,1058469622188621938),(618,13318999609771288756258),(619,8043483061251782426657),(625,139103322218690),(626,8121122872),(627,1013431426891710658),(628,13873572905823675138120),(629,15033819232),(632,4462655062553778140784560132276376),(633,432),(635,7158178969948368552070),(636,420),(637,1135030266232520860),(638,856730678146176996341057290266),(639,85219869155383),(640,123709890773149),(641,65893357062023359596052636),(642,416),(643,120407194738827),(644,12765628834750780792858),(645,11745345566),(646,1013390189769310328),(648,14094483479),(649,68727597850680),(650,428),(651,424),(652,70730462473201303583596658),(653,17594266632214),(658,194620672491619),(660,940939013525403965817992208413),(661,8302021228150991855768),(662,6715326495144419672203),(664,70730425516595134570651674),(665,1013430325702008986),(670,101716369547399),(671,11275575443),(672,1121520017038917777),(673,139103322112194),(675,1058469622188753090),(676,7890052946971171092316472484290583),(679,1139534415481290867),(680,100063209275446),(681,1013431425616298014),(682,8634112174819372351602),(683,6510215200),(684,123156577886304),(685,8633760840166997958711),(686,6899902032168378056819),(688,2028481148238765635681188743208983),(690,6899902034917157068915),(693,124258908258418),(694,8892141386029535010846),(696,136905372278899),(697,517972787932479526),(698,12322906976431257542670),(700,12765561280206010277919),(702,940939013525403961419945697309),(705,1966134),(713,53332488618016),(715,1139534415615557660),(716,1135039055613829235),(721,50583642456090),(723,8634058098081557733406),(725,711654513233231905),(727,138555109695602),(728,1135044010798555251),(729,138554573168844),(741,138555110105268),(743,950359589014364275),(744,8338874179505261527154),(748,6567603902872359231514),(750,106394770266998495117058080),(753,58827831918639),(754,3959832618),(755,26391433527334),(756,11745435801),(757,25233924197),(758,463901001410535438),(762,792726452881703052),(763,13651153627726985224245),(766,13724936101522781667380),(767,1008926723725729888),(768,355810211233259542),(769,3959767066),(770,1008893188151312417),(771,67706487500997273770532895),(772,69823841890955329526816882),(774,63225878470682),(775,8043618185727237677083),(778,1135039055613812792),(779,76171477229708371712434272),(781,5801323809674264364125649811922976),(782,995408780903792754),(783,8121024568),(784,67707889381477186628796509),(785,626472621802623209937055170674),(788,8486448143088510779542),(790,409860003831472150),(791,139100435169308),(792,463901001343385614),(793,120960977551474),(794,563012631691485213),(795,747786514375157185341655736334),(798,517946396431958042),(799,409845160357371918),(800,58830449360938),(801,132503701987442),(803,13651153631026661179442),(805,8670811987840037118067),(806,14315123789751604543522),(809,96217939026059),(810,17044175241230),(811,126037084298727963754733594),(812,3481903),(814,3547451),(815,74961555222845776997793906),(820,3449113),(821,3514649),(822,4243233054552609906714),(823,409860003831472142),(825,3383583),(826,5111746643766496111482519551737903),(828,3800385095994014294027),(829,9335034388280784339082),(830,3547423),(831,9335174021861546049650),(833,1135043460707532914),(836,120407194837127),(838,120406120915058),(839,8634062628074497851506),(840,716152614362857526),(841,3547439),(844,517946396499173398),(845,517973337956999210),(847,139103925256220),(848,70730646787462470421659686),(850,3547447),(851,15503441950),(852,7342811701979354568379362254905374),(853,7261682063565781206096727329161263),(854,8264857503684092895328),(855,8265123232005696733216),(856,1058461374978637958),(859,6715407572583371096198),(860,1080950781651574799),(863,1035908187906162790),(864,54408008319310177917214753),(867,226505905635408),(870,136354475909272),(872,3514703),(873,1008893188419747873),(876,3383643),(878,3514715),(881,131951194357894),(883,8634112156672665083962),(884,2892057),(885,3514721),(886,702641815480746012),(888,1116972981198831736),(891,3449191),(892,3481959),(897,3416427),(898,3481963),(900,13893025846),(901,1085495067505197165),(902,37480722140563735033741346),(903,1053922586415644778),(907,3449203),(909,15705358563),(911,3121529),(912,119857438842995),(914,87421510361227),(918,3416445),(921,8634112154473641828406),(922,7637699726526800527495),(923,68727597850716),(924,563016481593106461),(925,68725987041312),(967,66526963695648),(968,10671595667),(1002,1053958323832209555),(1006,837749804301860922),(1011,927821796849270862),(1013,981864992377716826),(1015,1008886590141939808),(1024,91282754872004453815599118),(1028,1135006073687965820),(1039,708167596529302768272017711126),(1042,873796744672108682),(1043,113810125013137),(1078,8633918497494601515146),(1146,8264979067335235330075),(1149,8486484160886587252763),(1154,68725987049504),(1155,9298212975316300472413),(1159,1058466873409683663),(1166,10551749296388726538257),(1169,11142315338119512449038),(1173,8043618171440365453455),(1176,9335174031760170967212),(1177,13872496542762679066649),(1178,10671571097),(1179,10671562894),(1180,12322861933837510909966),(1181,873791246241448070),(1182,86871955701790),(1183,86446239720617418101612566),(1186,3449143),(1188,1585335794820972573),(1189,3416379),(1191,1134987379708313724),(1192,6862904954082770862138),(1193,1135009372759793820),(1194,1135009373028253852),(1198,11437499272096421175334),(1199,15772418144),(1202,1974318),(1205,68725986557981),(1210,15101296841),(1211,819735405792378934),(1214,3514655),(1216,113812004135051),(1218,1139534415481290906),(1219,56523997397979358288265270),(1220,8634004047191259602959),(1222,96217939001483),(1224,102815008759955),(1227,842260551895662682),(1229,1597590),(1236,14698143891),(1238,3416411),(1243,1008903084829810784),(1244,954862087452139666),(1247,29922832695026112912244742),(1248,10551947467966604615705),(1249,8633787858466026315806),(1250,16712073240),(1252,8265123215508995563547),(1258,1135030266030686301),(1259,1035935120370294823),(1260,10551893412126692392977),(1264,8486484158686758821927),(1265,1135009373095297180),(1266,14094508182),(1267,1892398),(1268,16711999512),(1269,15503835214),(1272,7600878300365559554063),(1275,9298275992726473170974),(1277,11142315338119445266446),(1278,55617118538808251510825103),(1281,12550660243),(1282,1080949678985715743),(1284,76170591763467142023053466),(1286,9150639005139001606187),(1287,10551803340134145040398),(1288,8486511180284925698087),(1292,10551947470165694996502),(1294,13208332681418425950255),(1297,100615985537169),(1302,139104060407925),(1303,711647911263723535),(1305,94018915745931),(1306,12987052816778052313120),(1307,1053962723153666195),(1308,927828394320977935),(1309,990912328639144083),(1311,1414193508872806426),(1312,1711436585662947419),(1316,1058469622188712090),(1317,14698438810),(1321,9298086821201158496334),(1332,1925166),(1333,8486430100651850752134),(1334,120407194755214),(1335,1085495068377850032),(1340,990879339733221515),(1342,1695939),(1345,7600896314770914394139),(1346,563003285842821152),(1347,120410617782426),(1349,1080966175754780699),(1351,9150638968851158327395),(1352,1482928),(1353,131953543463056),(1355,123709823754385),(1356,62871522033746114272919691),(1360,8634067138824709456076),(1362,104576695564619044209549341),(1364,107212048482320),(1367,10551749296938616569873),(1370,1585335794821455904),(1373,12349415569),(1377,66498742214450520209424524),(1378,11812544649),(1379,12765583798203610259485),(1382,1558330689396105290),(1383,1441849),(1388,1414162721943052317),(1390,12765561280205473407005),(1394,563003285104230429),(1396,1058466873409683661),(1401,1080983769818849307),(1402,986403780672577675),(1404,123708816728209),(1405,9150269686871960772624),(1409,10671538315),(1410,8634062628076712738963),(1415,1008905284121591904),(1422,120407194837142),(1425,1080987069696835665),(1426,12349448337),(1428,47153494062834282639663137),(1431,1080965077316993168),(1434,12349464721),(1436,14094033031),(1442,1711436585998639196),(1445,8080606234080112173199),(1448,10671472775),(1449,127007687123079),(1450,16174743697),(1455,986403780672577695),(1456,819754099772031030),(1459,123709823770769),(1460,11812544665),(1461,11342651537),(1467,13892829214),(1468,702645114417979425),(1469,12349415561),(1473,13651113095330338922551),(1477,873796744135131270),(1481,87421711663243),(1482,837768498281513018),(1483,986391134678106271),(1484,96217938993287),(1485,1035943376841785478),(1493,981872140075745370),(1497,8634062630277010899082),(1499,1135026963334570077),(1500,8264857502583775559738),(1509,115460466196614),(1516,8486484144393913065499),(1519,1974499),(1522,53199082445646305766228104),(1525,11745353863),(1526,6789199049178161004692),(1529,1135030815786868892),(1530,16711549097),(1537,13355929156955920621615),(1548,1080950782457741345),(1550,92369581219870),(1554,6863008536317665730587),(1561,87421443252359),(1563,9298167906338033598497),(1566,13208386729564038815782),(1567,1008900885806555232),(1579,96217938968721),(1581,1116991675178483832),(1592,124806650757288),(1598,9150404784419448447030),(1599,1058466323049701515),(1609,11437499272096421175318),(1610,1053941280395296874),(1613,927840490828922958),(1614,8486430115490425069607),(1621,16712081577),(1631,9150620988537844391975),(1636,10671571079),(1637,8634112112688173015079),(1641,87421711753363),(1645,87421711687819),(1651,123323642009937538569273382),(1653,11437526291494759424041),(1660,549957784193497929607120731413282958934050),(1664,132506252443793),(1667,1414189110826254383),(1672,86441553765684210439553055),(1679,1080983767805583387),(1701,131953476337832),(1703,128651182932074),(1705,108203104088588605979025455),(1713,139104865288312),(1722,7600896314764337471503),(1727,6862891436128740794384),(1729,981883686357368922),(1731,711654513232846881),(1733,9150566947541339070491),(1734,810742502202146832),(1741,1135039057962475613),(1743,16711491729),(1747,76170370100764090078830625),(1753,119858043002970)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577435 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6260d68b93062d 0x1d741a58cab1b19 0xdc0968b79068e 0x7d401f412d8386) (w 0x4b4027403f8d4a 0xde28781b9006e 0x13e01282d10061 0x1dc2096c4450b45)) (q (w 0x361c01b833f050a 0x2de20c7c50f0c0a 0x11620d3c50f034e 0x1dd420f834f1b4e) (w 0x1b9412581e9065e 0x1e4428781ed08da 0x69c16c81890e82 0x7a20dcc18f006e))) (q (q (w 0x118a054c32f0152 0x369c22c86e50db2 0x111409d834f0eee 0x7a418b8b390352) (w 0xd1c24380f714f2 0x143c0f681b9004e 0x6240548775083e 0x69c16c87410f22)) (q (w 0x8aa07bc037031e 0x2a43ba80f7069e 0x69c3c882d90312 0x143c01b81ed031e) (w 0x1e443564037804a 0x3de1bb88b08153 0x62619f803712be 0x280c5dc87250fdd)))) (q (q (q (w 0x17620c7c04d064a 0x225c3cf84c90c1a 0x22da0d3c84d0326 0xa4458781a70692) (w 0x17d402541a7852e 0x6ac02d8039034e 0x94018800b0132 0x1d540c785ff009a)) (q (w 0xc240c4879f037a 0x444311400b806e 0x38c11385bd0cea 0x19b435888ae8097) (w 0x27c07180350096 0x1fbc0d681a9104e 0x21340c9800b086a 0x1d5402685ff031e))) (q (q (w 0xc40c4879f037a 0x2e01b8309004a 0x1932025c4e308e5 0x8dc2eb82650a76) (w 0x2660e482ad0462 0x44642d825f10b9 0x8c411b89bf0131 0x9c40f981ef0222)) (q (w 0x9c349871704de 0x147c27984f90596 0xa5c14880b90022 0x123402583290502) (w 0x1f40508013018e 0x13ca04cc1d90302 0x1c3c2de86bf007e 0x5c40ea831b0cda))))) (q (q (q (q (w 0xfe09d80311352 0xe042f7820304f1 0x7540d983650c1a 0x1e4403b8af912a2) (w 0xc409d803f0132 0x2c01b8309004a 0x11fc2b5403f809a 0x1dc1a5849a8133)) (q (w 0xbf4376834706aa 0xab430684b10292 0x75407e8bab0132 0x4740d9804d0fba) (w 0x12c4183850c8133 0x1f7404c831b055a 0x6a407e811d03aa 0xc240128031007e))) (q (q (w 0xfe026800b006e 0x6a404cca4b1049 0x16ba05cc173172e 0xd04012855d091a) (w 0xce40d48a03104a 0x31e0268a0304ee 0x44626487370a19 0x15ac08c83650a81)) (q (w 0x36419d8111004e 0x1fac0ea8341129e 0x57c50182770172 0xccc02680c70566) (w 0xfe005803f018e 0x2fcc54c842f0329 0x141c392804b00b6 0x2c01f800f19b6)))) (q (q (q (w 0x1d340de8794807f 0x31e2dc87a880b7 0x31c3cd808907e1 0x6b407e87a10e86) (w 0x1d8457d806e818f 0x3f4306847f091a 0x16c06381bd00df 0x4ec0ae805d035a)) (q (w 0xdc18480250062 0x1ba063c00b007e 0xc423584d70292 0x18400581a9004a) (w 0x16c0de80c70356 0xdc184803f0306 0x4462468afa80df 0x16c03782ad0962))) (q (q (w 0x940188183037a 0x3f401f80370612 0x1be00580c70352 0x13c43d6830702d9) (w 0x25d428f8485091a 0x3c01b83090c3a 0x294030806f0352 0xc400580c70356)) (q (w 0x12343d640a5804a 0x16c15684b1060e 0x2b0a02dc0250062 0x234a0a4c4850a02) (w 0x16a0b6c80103ea 0xc2403780a50292 0x3f4007803f006e 0x6ac02c800b0352)))))) (q (q (q (q (q (w 0x6f43d44059818e 0xc242dc805b8eba 0x254a037c03f006e 0x2ba052c329053e) (w 0x76401380c78496 0x1bc02d82b103c6 0x99c00580370612 0x1e62037c059007e)) (q (w 0x1bc0c1c74f037a 0x1be01f80370612 0x17441a785131101 0xd941b68279060e) (w 0xc24012803106ce 0x6260058791006e 0x1f413883e110ad 0x2cbc140893b16a2))) (q (q (w 0x13cc349826706aa 0x8c411b838e8327 0x13cc32e832b0c06 0x24ec00b8857034f) (w 0x17ac0c98323041e 0x64e236871d004a 0x5e00b820f034d 0x1bc442d88c918b6)) (q (w 0x4ec1a3834b0326 0x14041cf837109e2 0x1214245848d032a 0x16403781890f22) (w 0xfc00580250062 0x1d8c0de87ae80b3 0x16419f805a80df 0x64e01b8309007e)))) (q (q (q (w 0x5cc66482770171 0x18415c861c8173 0x63405c809b00be 0x280c0b981ab1496) (w 0xcfc39b806e80c3 0x12841588027097e 0x1be030800f1302 0x31a05cccc901a5)) (q (w 0x6f415940c784ce 0x31c0d68123002a 0x18450182670172 0x57c0c182b1004e) (w 0x64c03785b90172 0xfc13380370612 0x56005805900c2 0x12343d681bd0ec1))) (q (q (w 0x2c01f80370612 0x5602c833f002a 0x83201fc36d04f1 0x9459a828d013e) (w 0x3c009800904ee 0x1640c4818280b3 0xd405180370612 0x2fac3714061802a)) (q (w 0x194c3c8819506e2 0x1bc2dd805a80df 0xd403080370612 0x80a02dc00b002a) (w 0x96c10640c7945a 0x27c03b804b13c6 0x16c0268b35051a 0x5401a80a300c2))))) (q (q (q (q (w 0x3062005c0250016 0x5603b800b0b76 0xd9400981291795 0x2c01280150012) (w 0x1eec0db874e802b 0x12c4150840880b7 0x1d341aa80ef0d32 0xcfc1a7828b17ea)) (q (w 0x6dc082811106ea 0xdc18480250062 0x18600580150b56 0x144c09582b10f95) (w 0x2fd41aa821d05fa 0x18449e8c1d0516 0x542d5805b01ea 0x13ac00580370612))) (q (q (w 0xdc4db4015806e 0xa8419b88b080c3 0xd3c42686990bc6 0xd417e831f067e) (w 0x78418487c1020a 0x940188355115e 0x18400a800b006e 0x27e18181d680c3)) (q (w 0xd62069ca110891 0xbf401285bd1422 0x1f04082806106aa 0xdc18480250062) (w 0x5600a80350016 0x1dc00480130791 0x560058025002a 0x30fc01281ff00ed)))) (q (q (q (w 0xdc00a82970522 0x154c54b40158016 0x1eec030c48b032a 0x6541168a6e81df) (w 0x1e642398c19053a 0x5408180ef0362 0x5600580370612 0xdc184805b0a01)) (q (w 0x2c00a86050b56 0x44615f86c481df 0xac43e581b70eb9 0x54302805b01de) (w 0x2e01b83090016 0xdfc32a4015891e 0x16e5b5800a806f 0x3be1a3834b1011))) (q (q (w 0x1562094c05b069e 0x540948db3098a 0x144c62d412980b6 0xc6c1aa82fd0642) (w 0xd1c1a580ef18e2 0x2c0128129069e 0x2b3c649412980b6 0x1c439881990d4a)) (q (w 0xab42518c5b168a 0x3bc6388b950636 0xd3c1a3834b183a 0x16c01280310016) (w 0xe4c2b540718252 0x31c41908c5b025a 0x4ae5ca815306aa 0x1cac51f81cb1481))))))) (q (q (q (q (q (q (w 0x15e436f86d90cba 0x60e5ca815318e2 0x36cc01c812b01dd 0xd1c1a58c1d0a7e) (w 0xc40948071069e 0xcfc02d800b004a 0xc4168831a80e3 0x7146388b95004a)) (q (w 0x4a60038011001a 0x60c095c4450ad5 0x7146c184c5009e 0x31c40038b0f0252) (w 0x14fc01c80ef172a 0xd3c1a38c1d082e 0xa341488035067e 0x94018805b00e2))) (q (q (w 0x6d4587404f802a 0x1f2a02dc2c90966 0x18d43df831b17be 0x30dc39c878b0782) (w 0x16c3e7834d067a 0x2c012831d0642 0x13c3c580150f82 0x384087849880e3)) (q (w 0xdbc2f7837b0072 0x18d439587bf08ba 0x1c4592403988da 0x3bc55d84b281df) (w 0x2dac02d407180e2 0x281400a88b080b7 0x10da038c071009e 0xc2c25180450912)))) (q (q (q (w 0x98c0058071053a 0x2c02d804f002a 0x2d52022c015009e 0x16e00580450632) (w 0x1f3c26987390071 0xe63e0878b0f72 0x195c1bd836f112d 0x21340a085050c1a)) (q (w 0xc401c8a050f3e 0x5461b800b004a 0xd2417082d7092a 0x13c02d800b008a) (w 0xda01cc0450676 0x7bc0f9864d0756 0x9bc13882370462 0xf2a01bc4f30d26))) (q (q (w 0x1a022c0150072 0x10608b853d0082 0x2c08780650625 0x13e00a80390da6) (w 0xd2c18e86071839 0xc745bd405b8da6 0x5401c86d30a7e 0x8d45bd40658016)) (q (w 0x1040328313082e 0x5401c86d30696 0x4e2032c00b008a 0x104027806500b6) (w 0xe4369800b0696 0x2c3a027c045002a 0xa64369829304b2 0x1c006831280cb))))) (q (q (q (q (w 0x3cc0328b6900e3 0xe4369800b009e 0x1b4c1a58045002a 0x1f42032c0150072) (w 0x3be45b87630376 0xb4a087c4950015 0x13e418082a30bf6 0x22a43e0884d006e)) (q (w 0x9f403840378fda 0x1b4c022804f01e6 0x1c600580150072 0x1d7201bc085006d) (w 0xdc3aa408587ca 0x104c14080850f82 0x43c012803106aa 0x1b4c19f804f01d2))) (q (q (w 0x17a401a80150072 0x16c032800b00e2 0x5401c80450016 0x3bc1a786d2806f) (w 0x5600a8039006e 0x17a4275834f0d81 0x1041a780f8806f 0x109c3714039800a)) (q (w 0x16e42df85c30e36 0xd2401b8039015e 0x174244848f069a 0x2c00a8935126e) (w 0xd0430687dc806f 0x2da418e8bec8073 0xe2022c0d70022 0x4ec49b805d0156)))) (q (q (q (w 0xd3c23b4039926a 0xe4057853d000e 0x24dc02e8115008a 0x94018834d126a) (w 0xdc00580150692 0x2ca42a784148073 0x1140f5834f0302 0x28c1a685e91732)) (q (w 0x17408a80370072 0x541a48935126e 0xb6c33d40378016 0x7543ee82c30c1a) (w 0x1341a0834d008a 0x940188349006e 0x4ec49b805d022a 0xde0058015126a))) (q (q (w 0xe60ea812b0b45 0x1fbc16d8d83098a 0x7544a781d31276 0x24d409d805d008a) (w 0x24dc4cd848f009a 0x8f433a404f822a 0x9b44ea846d026e 0x76c25189a9044e)) (q (w 0xa4419e82610696 0x24d402e848f009e 0x24dc050804d1336 0x13e08a8c57006a) (w 0x16e0ea81d30231 0x141a5833d0301 0x24dc49a805d0d1a 0x1944dc804080cb)))))) (q (q (q (q (q (w 0x1062448935000a 0xe02032c18b08a5 0x19419082dd025a 0xb6c6c186c1098a) (w 0x253c0e9893b0fde 0x24dc02e804503aa 0x123c24489350276 0x10408a899b009e)) (q (w 0x13e0058015006e 0x38424a85cb06f5 0x10402781db0866 0xdc49a893700ba) (w 0x2c00a81151336 0x124c01180488083 0x24dc54882df0272 0xc640f08015022a))) (q (q (w 0x10602080238016 0x24ec5018cd306a1 0x24d449b805d03be 0x1cdc24a84608093) (w 0x1bb41a889970992 0x27f2027c94f126a 0x12402780650316 0x11449b805d1336)) (q (w 0x24d408a835504ba 0x104420583f48093 0x5a423686c6809f 0x275405781370832) (w 0x984027802f0b8a 0x24dc02e835304c6 0x12418e80111406 0x59424180410046)))) (q (q (q (w 0x4544f2899b0912 0x24d4071848f09f6 0x26a401b800b19a6 0x1c7c1e2402f802a) (w 0x1fac24787ef1482 0x278a027c5f100ba 0x76c027817302c2 0x266c017894f0de2)) (q (w 0x45402482fd0642 0x5449a893700ba 0x8c02080370016 0x12617e8512805f) (w 0x4ec024860d10b5 0x2c74125404992aa 0x1d8c45b81c10f5e 0x123c02680370082))) (q (q (w 0x5408a8937005e 0xc84024404f8016 0x24d40b9816112aa 0x8c017804f0496) (w 0x5449b80370082 0x2e01280310016 0x52200ac2810c6d 0x8e247815d00e6)) (q (w 0x132c0ca81250799 0x2e5a017c51f085e 0x6cc01c40318132 0x1e440b087eb0276) (w 0x16a01bc04d19b6 0xfcc01b403983ba 0x4ec0b0860d069e 0x288c4bb80b302ae))))) (q (q (q (q (w 0x336c02687910fba 0x10619f80a9006f 0x3252024c33f10a9 0x1d6c14e80811522) (w 0x155c20c841f0266 0x12542dc800b111a 0x1a7a027c87302ce 0x1584316405b898e)) (q (w 0x13e02788da80cb 0x236a038c09305fd 0x16e446d40738b76 0x134c19f87a6810b) (w 0x184c00584711a9e 0x56c1ee8d4e8133 0xab417681070202 0x234418d81f50cf2))) (q (q (w 0x2c45e87f70e36 0x13c3c080251076 0x26442a888d0c26 0x13cc352846d0dca) (w 0x2160398035010a 0x21604285b711b5 0x241a04cc00b08e1 0x21444f809900b6)) (q (w 0xd3c39d88e080b7 0xe92042c7a70016 0xc1c20e846f05e6 0x80c46f40a1820a) (w 0x1e04012883b00b6 0x11b433340a9809e 0xeac33280f1025e 0xd400587f70122)))) (q (q (q (w 0x16c46f830700e6 0x1e04012883b020a 0x322055c14b009e 0xbac21683430032) (w 0x19a44a286e50262 0x6618386770ce6 0x2a42fd85f90155 0x53c00c81a111c2)) (q (w 0x237c03980350142 0x4143fb88bd00b6 0x1e04012883b0f92 0x1e9c1a7800b009e) (w 0x5fa00cc7a70092 0xd0c49984bf0be2 0x238423686e50e3a 0x227c00c8161069e))) (q (q (w 0x9441d800b010a 0x13c3c0805b11be 0x8dc19640198f4e 0x56c1a08855028e) (w 0xe741da88e11296 0x187c238896b0a0a 0x2c45e87f70f1e 0x237c1838073006a)) (q (w 0x404083801900b6 0x13c3c080251076 0x17f416784b08093 0x4c2039c1910e32) (w 0xe741d0830f0dd2 0x124183861f00e6 0x13c3c0805b11be 0x22f400580251076)))))))) (q (q (q (q (q (q (q (w 0x6426984d1099a 0x1e0402d88df0406 0x11c4012883b009e 0x61451f40738016) (w 0x1a74335894b025e 0x2152042cc930d46 0x134c47080850682 0x6402480730132)) (q (w 0x1e0402d88df060e 0x2c012883b009e 0x1260a6851a8033 0x7e00e801f0ae5) (w 0x13e02a80570c81 0x1e2202bc2410069 0x23d444b405b8e76 0x2340a7865480e7))) (q (q (w 0xc140fd8687057e 0x1a941568c9305da 0x27643a6408589e6 0x7240e382728133) (w 0x2a60ad86f48143 0xea2055c5eb1191 0x20a2064c59307f6 0x210206bc84f0ac2)) (q (w 0x22f2070c8c90ac2 0x38e3838535021a 0xda426282e31085 0x25f40cf851b0192) (w 0x35c42640e98a2a 0xedc06a826481df 0x54441a883b035e 0x38a06ac51512fa)))) (q (q (q (w 0x28d406a806506fe 0x129406480e10982 0x146c0a881cd0dd6 0x14544be819f0126) (w 0x35603b8a3880cb 0x5fa070c41f0aad 0x11c428d84bf0276 0x3c603d803481c7)) (q (w 0x146a079c10b0341 0x56a038c45f00e2 0x1c6038810b0212 0x65c0d080d505d1) (w 0x103a06ac51512fa 0x225a07cc4db054e 0x54c03241018a62 0x67a032c5150dba))) (q (q (w 0x54c074408d811a 0x324a074c5150dba 0x131c06441078876 0x29a2064c5150dba) (w 0x2a1442e410d849e 0x24c079410f9096 0x3ce43280768127 0x4f411080b513cd)) (q (w 0x9428a897d091e 0x4fc4f340b5832e 0x20c441788291076 0x2d601285bd016a) (w 0xbf401a8b3515f5 0x10ec083838902aa 0x14544be848f027a 0x41a08bc4f9128a))))) (q (q (q (q (w 0x251408b848f04aa 0x3544f3410789f2 0x41c247843b108e 0x44a06ac025072e) (w 0xe3428c813b1472 0xdbc18d81e30972 0xd40cb81e7004a 0x2d605a80d50b8a)) (q (w 0x146c174813b0a65 0x2d206ac19703ce 0x15f43cd40b5891a 0x367c6d94107911a) (w 0x44e50c893f0ea6 0xe4433f82f91261 0x207c4f34117804a 0x212c55a86ef0cfa))) (q (q (w 0x2134013811710ba 0x12543b84125816a 0x44a092c125020a 0x14544be82f10166) (w 0x73c02d87788167 0x2cc082849500b7 0x940138117024a 0x18044f34113816a)) (q (w 0x4963168883022f 0x49609281171091 0x186c094c4eb0069 0x1c417f808c8257) (w 0x1fa444c88a707ba 0x25f423686e501d2 0xd3c10d40718a2a 0x1c42e28035012e)))) (q (q (q (w 0x42c0cb80250256 0x2252038c51512fa 0xb0439d879b069e 0x2d40388883110a) (w 0x2122038c1250226 0x1c43ed884b01de 0x1c605a8025024a 0x183c046c24f13cd)) (q (w 0x1c60128071105e 0x14544be8d1113cd 0x3a424a81ce81d3 0x82c30640e9804a) (w 0x1c40cb80b301d2 0x213c02483348167 0x14544be81510fb6 0x212c42480930ac2))) (q (q (w 0x2cc42787db109a 0x2ce28a897d016a 0x52c3f4801d0109 0x207c1768d8b0416) (w 0x65c22f851b0c5a 0x13e44a2851512fa 0x54c30640e9855a 0x8642f984e88227)) (q (w 0x93c1ae82ff0e02 0x28d42e28035012e 0x1fa444c88971106 0x3a40858113114a) (w 0x1c7437280b50a8a 0x3a6059807108da 0x12413282b708e1 0x28d4049815101de)))))) (q (q (q (q (q (w 0x216c426884b1092 0x2cc074884f0fb6 0x11b428a86e512fa 0x1c403c80b5004a) (w 0xf0c4574049804a 0xdf40b38ae909d6 0x2b64222879f13ca 0x1c615688670c8e)) (q (w 0x25c507834f0f3d 0x1c445b85c5006a 0x212038c84d01fa 0x1c428d80330296) (w 0x25f438b865d0126 0x145427c84f303fa 0x22d442687ed055a 0x2d42a28197004a))) (q (q (w 0x178c1de40718092 0xbfc0a786cb070e 0x25c050824f06ba 0xab4279869313ce) (w 0x42c08484a70a8a 0x2142db8856810b 0x1c608b804900e2 0x175c29282370151)) (q (w 0x1f9401685e30bca 0xb627c8717055a 0x19b4118830319f1 0x14544be863d033e) (w 0x13e44a28ceb0e2e 0xd3c5414085855a 0x171401a802d010a 0x15140cb81090216)))) (q (q (q (w 0x1f9442488871126 0xd3c016408580e2 0x7415f868703f6 0x1440a58a83060a) (w 0x117c28d84b105da 0xab427c8945010a 0x1c444988490fca 0x23200ec545032e)) (q (w 0x7402484990276 0x1714078402d81fa 0x4ec0168849111a 0x7407e85bd0932) (w 0x1c608b802d8092 0xb403880e31109 0x7602480b5003a 0x117c00e810513d1))) (q (q (w 0x27ac2e28035012e 0xb60128078803b 0x12400e80bf003a 0x237a00ec5c3004a) (w 0x252c08340498ab6 0x139a038c72d135a 0x10fa042c541093a 0x72046c51f12ea)) (q (w 0x64457401d8016 0x941df883c8127 0x9418d40a98126 0x7405ac71b0167) (w 0x2282054c0350152 0x1ea071c8e70e76 0x2a401a809315e6 0x175c233844c8153))))) (q (q (q (q (w 0x7e400040e98bb6 0x17bc233844d0daa 0x87c29185db0bae 0x251415688d30ff6) (w 0x7427c87170dee 0xc6c0a5814f02a6 0x160c049871b004a 0xc6a000caf3003a)) (q (w 0x2362077c0250c1a 0x38a083c89d0e76 0x13ac38d800101de 0x600e85830152) (w 0x44e0cb834f1515 0x19fc4508065111d 0x44c077860d0b8e 0x141438180010c4a))) (q (q (w 0x7438d80250b06 0x600580a909d6 0x2fc30740658b82 0x3be08289c48153) (w 0x44e3008c9d05d9 0x8544df830111c9 0x18c42f6895d0462 0x1b5c074852503ea)) (q (w 0x28417f80ef0dea 0x15ec0a7814b0336 0x129c27986930e2e 0x42df81130216) (w 0xd427c8945055a 0x1834012801d00ca 0x25740cd843c81d3 0x54c47d89e105da)))) (q (q (q (w 0x13e44a28035004a 0x3a430682ad003a 0x16fc44740e980ca 0x3be09d835f0c02) (w 0x243c57481670ee9 0xdbc1b38471097e 0x93c28d81050636 0x93c447411381de)) (q (w 0x3a40898af30b7e 0x19401a8001004a 0x3be0778af28227 0x3bc12785bf1109) (w 0xd4000811301d2 0x9405f400180ca 0x2c000858280cb 0x2a2074c5bb0003))) (q (q (w 0x18c444e40a9804a 0x3be09d819b06be 0x65c012831b0415 0x3bc28a897d0066) (w 0x7411c83bf02a6 0x7438d807b0b72 0x16e44f84033806a 0x65c01289fb01df)) (q (w 0xf744214113806a 0x1e4c365834f06b6 0x5040a9814f05fe 0x11b437287d7106a) (w 0x8e441c869b07b2 0x11a208bc01d004a 0x44c0fb8117049e 0x1ccc27986410d26))))))) (q (q (q (q (q (q (w 0xcc41c80350472 0x2a2089c025003a 0xd403d81130066 0xce000809301d2) (w 0xce01985b50001 0x24c27583bf0069 0xcc2da80251066 0x742aa40a98002)) (q (w 0x9401980a900e6 0x3c2039c0010b6a 0x1cc019809309d6 0x600580010b6a) (w 0x212c3ed80d71091 0x42408883848067 0xb341e340738216 0xbac048808b0153))) (q (q (w 0x35e28d845f05da 0xca074c00110ad 0x21342dc871b0636 0x4074801d004a) (w 0x20a442981f501ae 0x9400084f9128a 0x2a41754033803a 0x3a401989648153)) (q (w 0x16e42b088488067 0x3a442687db109e 0x35e00080251052 0x1a5414383b50569) (w 0x152410b815902b6 0x18c42f6804f0466 0x16e44248d75049e 0x1aac350839b01ae)))) (q (q (q (w 0x1f6c427819703ea 0x1bdc42a884d10a6 0xcc37380e909f2 0x20a4084810b003a) (w 0x3a44b280250002 0x65c2dc8d748067 0x4019845f12ca 0xbb2019c00b01d2)) (q (w 0x1440fa80910152 0x94c08d823e80a3 0x66c31885ed00aa 0x35d202ac1090216) (w 0x65c02a819f0b7e 0xcc2bd88530fb6 0x20a400e851512fa 0xcc5348001004a))) (q (q (w 0x35e2df80328153 0x117c06b8d7514d1 0x401981970152 0x15412740018016) (w 0x1440d04033806a 0x14633e86a5033a 0x20a4054c3a30001 0x170401940d7804a)) (q (w 0x7442987db0af6 0x29a2019c0251052 0x16fc42480330c02 0x9405483968067) (w 0x79c26740e98002 0x43441740f1832e 0x3a407880a90c1e 0x3a62df8001004a))))) (q (q (q (q (w 0x35600080d514d1 0x18b417880f302f5 0x3a406a80010a36 0xce00580330b7e) (w 0xaac042828d0651 0x35607a8000810b 0x3a626c811f09cd 0x6c03e842b16ce)) (q (w 0x35404d800108be 0x1e4c0a081788037 0x35400d80d70152 0x171c01a80250066) (w 0x2a4031401b8016 0x9400080c50a66 0x35fc4c2808480c7 0x117c09d8a83010e))) (q (q (w 0x172400081970a36 0x18c00e80330036 0x74054883c803b 0xac200ec00b004a) (w 0x18e000801d09ba 0x67a042c28f0651 0xba451c843b184a 0x12bc1eb8085006a)) (q (w 0x7403f819700da 0x9400d851512fa 0xf5a00dc0630002 0x6c2d5806d095e) (w 0x65c00e807f00c6 0x1ec41d401b8002 0x35c2e380350746 0x401280330a36)))) (q (q (q (w 0x2a428d401d82f6 0x35400d801c80c7 0x1dc000401d8016 0x941d180c480db) (w 0x26410540878002 0x1b4043819d05e2 0x25f400e801b032e 0x146a036c00b0a2a)) (q (w 0x5ec03140878746 0x11ca031c01b00da 0x145436e8509097e 0x18c41d8831105e) (w 0x740198001004a 0x7600d806d02f6 0xce01280631079 0x1b644180711129))) (q (q (w 0x19ba019c00b0065 0x18c41488310766 0xcc2dc8025003a 0x12da00dc00b0036) (w 0x504432879909ba 0xd8c1b2813b02a6 0x20b40058847010e 0x601280010036)) (q (w 0x341a00dc4bf0b25 0x69450e401d855a 0x1f1c354852303ea 0x141438184f90dee) (w 0xce11c87b10f86 0xbb2031c00116ed 0x215a038c2ad07d6 0x16fc049801d0b72)))))) (q (q (q (q (q (w 0x13cc32e85c7006a 0x109c23f85d0810f 0x5b204cc1ab035a 0x1c6c2dc809900fa) (w 0x1a4c01285c7006a 0x21c2df806309e6 0x1a4c1bc40638b86 0x16e42c1408789e6)) (q (w 0x43e5406380c6 0x17041a280348133 0x13cc352885700e2 0x1c2054c099004a) (w 0x35635f87dd03ea 0x35e344804d0181 0x141c0938b230035 0xd2c1a3856c8037))) (q (q (w 0x1ce4499878b0ece 0x11b438e87cf13ee 0x29ac0d440f18fa2 0x1a9439080d5023a) (w 0x1c2079c03509e6 0x1a94012884b13c2 0x7d45ec410d89e6 0x16f42da80a88223)) (q (w 0x2fac06d86e28153 0x2632089c0010f96 0x7401a811309fe 0x1f2c279865d10ae) (w 0x44e05480010126 0x222c4498a5300d5 0x1894019896480d7 0x43dc87c101e2)))) (q (q (q (w 0x2fac0b840338126 0x1c2a053c9a9014e 0xfe43a6857f053a 0x157c2ab8419083e) (w 0x29c01a86ab143a 0x1c0c27c86f7004a 0x29e37388530a0a 0xddc0be834f021d)) (q (w 0xff400a85cc81e3 0x28742af80f10832 0x16442dd80350d56 0x29c42583b70afe) (w 0x13cc3498093004a 0x141438184f90dee 0x214c424803306ee 0x744b240158dce))) (q (q (w 0x197404980150067 0xcc3dc401589e6 0x112c3a640338002 0x1f7449a85070ee2) (w 0x212406b89a902e2 0x13141fe8398814f 0x2874053884b021e 0x212442986e710ba)) (q (w 0xd5c37b884f0fb6 0x13e401985bb006a 0xd400e84f30cba 0x5401983770b76) (w 0x16dc04984f30cba 0x5608980a900c6 0x2d42019c5b50131 0x6c0b186e30d1a))))) (q (q (q (q (w 0x4541a7830c8037 0xd3c07340a781b6 0x18c00d80a7814e 0x1ea2054c5150dd6) (w 0x2a1431a8b23006e 0x2a442b88a111ce 0xcc00a80630036 0x197c319401b9162)) (q (w 0xc6c1b789a90b12 0x16d400d4033804a 0x18241628aa08037 0x1bac18d836f0e36) (w 0x18c04c80250a2a 0x29a054c0150036 0x2a404c85150dd6 0x2a407140a79162))) (q (q (w 0x3dc3e040a7814e 0x29e00d8001014e 0x2a601a81f5010d 0xe5206bc5b70169) (w 0x1ef43df85a7158e 0x1ea071c0010f72 0xd435780870222 0x38c2db85bb069e)) (q (w 0x24c06b85150dba 0x41bb87c081c7 0x35c39d87be81cf 0xf6a06bc0010fa2) (w 0x35c51b85b70366 0x6c05380e701c6 0x1772078c063002a 0x1b44244037806e)))) (q (q (q (w 0x24d4495893680db 0xdc5db847081ef 0x38c06b85150dd6 0x6c05380f101ce) (w 0x20f400ac01500c6 0x18ba00dc5b5004a 0xde41883b7158e 0xda016c0150059)) (q (w 0x20a428a86dd00ca 0x94049882f1066 0x5401680be806f 0x1cec4184065804a) (w 0xdc421883300ca 0x54031801b005a 0x275c0434015804a 0x6e2e380350b86))) (q (q (w 0x1d8c3a1857d0ea5 0xde11c8964805b 0x3dc49a81150089 0x18e2008542808b) (w 0x20c0d3406590ee 0x232444982250ec2 0x145410188570da2 0x20c10188d68107)) (q (w 0x17bc2c78c71041e 0x10640d182d50b3e 0x123c1418485032a 0xd341a4803507d2) (w 0xf3428f8473069e 0xcc1d385bf0b82 0x540328099004a 0x7466580708067))))))))) (q (q (q (q (q (q (q (q (w 0x196279865d0d4a 0x171c01a808390ae 0x21ca06bc099014f 0x150a00dc8470036) (w 0x35c00d80b7816e 0xd34022401b8132 0x2b742cb40458692 0x16404683b7097e)) (q (w 0x211c432886110e6 0xd4031836b06da 0x1b7404c80f90106 0x1ada02cc01b0a2a) (w 0x180c145807d045e 0x89446f8d630aea 0xfb40638893114a 0x2fac0ca841910ae))) (q (q (w 0x17241e6851f0612 0x1b442878027008a 0x2d41a780250a2a 0x6e04c801b00b2) (w 0x1a4c04389891001 0xcc00d404589e6 0x6e00a848d002a 0x236432384450a8d)) (q (w 0x170401a81f5197e 0x9442b82ad00e2 0x13e438b84f30d4a 0x35453440338132) (w 0xcc004800f0026 0xce04c84f30d4a 0x16bc00a801b099e 0xce00a801b0066)))) (q (q (q (w 0x216c47685291149 0xbac183885a80b3 0xaa446c406380e2 0x18c0fa8cbf10a6) (w 0x2c0c07e81150612 0x170401a80f3021a 0x1a9404c850f004a 0x5c0ea406389e6)) (q (w 0xd2c011813b18e2 0x2ac561858f017a 0xf8c2e582bd10ae 0x234242842507de) (w 0x2a4c01a83e9091e 0x9c2e0802f0a3e 0x18c236871d0132 0x6c01980150b7e))) (q (q (w 0x9dc2d9858e802f 0x3c009836306da 0x6c00b83670012 0x270c4fb8b82802f) (w 0x29c017c7b90f8e 0xc6c27c87170002 0x292019c0250e36 0x171c24780f501b2)) (q (w 0x112019c0330132 0xab410f406383ea 0x1c5c38d831b10ae 0x1ea2038c02509f2) (w 0x239c371857d0ca6 0x29606d88571142 0x1ea402c83070c29 0x1b74287830900de))))) (q (q (q (q (w 0x1cac279865d0a2a 0x1f2c041803508da 0x16624780710002 0x1b745f580a511b5) (w 0x1cac279865d0a2a 0x43e5807108da 0x1bc031803480df 0x164013885708e6)) (q (w 0x401987cb00e2 0x5400b887711a6 0x5e00a848d0036 0x21ca00dc0150942) (w 0x21c42da85bb0152 0x6c019c7bb108e 0x5a00dc0170002 0x9c15840598b6a))) (q (q (w 0xbc2dc80b300c7 0x1c6c00084f90e2e 0xc1c01b8770805f 0x6b407e82eb0092) (w 0x18dc506807d04d6 0xca41eb8281026a 0x1fc2dd852b006a 0x16e427986a50d26)) (q (w 0xac201bc025005e 0xa6c31b406f8a02 0xf5c01a828100ca 0x1bc03680850652) (w 0x1a4c28282b1004e 0x9401785b909e6 0x5402c848f006e 0x4019801b002e)))) (q (q (q (w 0x600a848d002e 0xd200bc2670411 0x99c057401b848e 0xce133824c805f) (w 0xd201bc2450069 0x9ec01a40598516 0x1be13380b080cb 0xd2038c2670b91)) (q (w 0xa2401a407f84ea 0x2161338a928107 0xd2052c2670fa9 0x110401a40a78aca) (w 0x2be23a80348153 0x21b2058c20d0069 0x99c58240b384ce 0x2f62858034816b))) (q (q (w 0xd2063c0ed0069 0x28c01a40d589ee 0x28e13380b8806b 0x5205cc03d17c9) (w 0x170c00040158016 0x2c00040d78016 0x5206cc5bd0003 0x279c00040db891a)) (q (w 0x4ec05583e081c7 0x279c28c818d008a 0x1c7406b80f909b6 0x364000809908da) (w 0x236a073c857002a 0x13cc32e80e3003a 0x52076c85701b2 0x80c11240f1891e)))))) (q (q (q (q (q (w 0x2ac31c83e10bde 0xa0c2a1808d07da 0x114236871d004e 0x279c1a780f10096) (w 0x26442b80e701da 0x400a80d901ae 0x1142508014808b 0x174400e80e2808b)) (q (w 0xd94009884710e6 0x13cc32e804506ce 0x144a022c02501b2 0x237c470848f0092) (w 0x13cc32e89e7003a 0x5406c8001008a 0x36446d401d90ae 0x14e41dc838e8093))) (q (q (w 0x190444785e304a2 0x46429083511806 0x141438182ab010a 0x28dc0d98043008a) (w 0x7bc0f9823901ae 0x36404c8049010e 0x5400089e710ae 0x1474074404b803a)) (q (w 0x9bc28c850700fa 0xca415e8281010a 0x279c02482390096 0x11427986930086) (w 0x5406c80010132 0x652021c01d10ae 0x1ec09d80a30046 0x9c239402380ee)))) (q (q (q (w 0xa044918089005a 0x3c4011806d0652 0x7402180e30092 0x141406b809910ae) (w 0x145436e846d0e56 0x364279865d0d26 0x42db8045002a 0x742db8876803b)) (q (w 0xe5a000c0db0002 0x42c1401d804a 0x1282016c5b50047 0x40128015105a) (w 0x210c2be85508087 0x197400e80230086 0x1454279872b0dba 0x20a4016883b08da))) (q (q (w 0x400a80c50f26 0x130c1734001804a 0x5627984e50d4a 0x120200ec4d50775) (w 0x25ac44a4023950e 0x2016c8850f36 0xa40004043864a 0x1161a080008053)) (q (w 0x2f2024c33f0001 0x2524473404b836a 0x1ea4025846d0dca 0x12e02281290092) (w 0xce405385cf1765 0x2036c0010676 0x90c00040778676 0x216124800080f7))))) (q (q (q (q (w 0x200dc01b0001 0x5d4000408782ee 0x2360b980008113 0x204cc16f0001) (w 0x57c00040a38666 0x2f60b580008157 0x206bc3390001 0xdc000405780ae)) (q (w 0x36619e8000806f 0x206dc3310001 0x261c00040e39322 0x3a64cb800081cf) (w 0x2052c0a50001 0x88c00040ed9476 0x3ce57a800081e3 0x207ac2b90001))) (q (q (w 0x10c5dc40a7814e 0x3e6501800081ef 0x2086cc7f0001 0xacc000410f830e) (w 0x44e17780008223 0x2059c0b30001 0x37c00041158a06 0x2d605a800081bf)) (q (w 0x208bc6430001 0x2d7c000411f8c96 0x49e2ae8000824b 0x206ac0d50001) (w 0x26040004035806a 0xc601880008253 0x152000c18f0001 0x10c02840558086)))) (q (q (q (w 0x33439985da8087 0x1a0a028c1090196 0x259402540cb86de 0x210c63e85d48097) (w 0x2a3c46b40cd8e66 0x46606d81188257 0xdfc03986fb0425 0x3a424f87e6825b)) (q (w 0x2f404c813b0222 0x12e01a804a81d3 0x44600d812101a9 0x29c0888a6900d9) (w 0x19c25d406d80d2 0x2e43ae406789b6 0x2da4141843b02aa 0x1fc05cc077000e))) (q (q (w 0x223c3e5853300ca 0x1c5c03380cd12ca 0x13e4222845112fa 0x6c02b8bb30a2a) (w 0x1a40368005024e 0x5fa033c04b014e 0x19e033804b03c6 0x25f40d0863f039d)) (q (w 0x1dc057406d8a2a 0x12c07d80d480ff 0x35621d8792815f 0x20f2057c965015d) (w 0xdc02b80490172 0x223c03f851512fa 0x35201bc0650f96 0x14544be81a100da))))))) (q (q (q (q (q (q (w 0x2bc4b2803680af 0xd5201bc04b00d2 0x1dc00840658162 0x1940418059024e) (w 0x445b5805680b3 0x49c03b8049015a 0x16403e80d9014e 0x4400281268023)) (q (w 0x12c01b80690f96 0x462008c96500ce 0x1c6c0088077008a 0xe8c221401b8036) (w 0x210c552882e806f 0xdc418883b0f26 0x36408a8b690506 0x35c15080770092))) (q (q (w 0x12c05485150dba 0x35c034807701e2 0x19c53480450f96 0x2594008801b018e) (w 0x146c1d1883c8023 0x1f2c008813b0096 0x12c246800b12ca 0x1afa008c025006a)) (q (w 0x4200dc089010e 0x50c24f401193ce 0x210c41788310f26 0x221201bc7b71076) (w 0x14542c986d10806 0x196451c84a88097 0x366c23840578a2e 0x2b145f240598c2e)))) (q (q (q (w 0x1b34504406580de 0x65202cc10300b2 0x1645f2824b1492 0x21413b8049007a) (w 0x15c5b582970b1a 0x4411780450b7e 0x19201ec07b096a 0xa5c01e80050092)) (q (w 0x1ec2df84b500ae 0xf61178011010a 0x24743c18b6b0eb9 0x3445081431382) (w 0x2cc06c87a90136 0x25f43e5883d0092 0xf403880db0a2a 0x1ae4139400d8022))) (q (q (w 0xf628b8659068a 0x12d2011c02301d9 0x4202bc0d91b3e 0x8bc0068057007a) (w 0x173c06e8b9a801b 0x49c06b85bf000a 0x87a02bc00d007b 0x3402280d70542)) (q (w 0x15e02b84f90e2e 0x228435c863f0f51 0x8c246810f0da6 0x108c05280dd1b3e) (w 0x12406c812701ae 0x440068057007a 0x117c02a819e801b 0xf62da800c8047))))) (q (q (q (q (w 0x14544be80a10045 0xb9a011c5170cb2 0x75a02ac2a50602 0x354c08d81f10a6e) (w 0x42c11d82330a46 0x284318802300a2 0x145c37c865908be 0x25140fa80550e2e)) (q (w 0x1f9404f405789f2 0x39434d85e704ae 0x221c29182af03e2 0x25c2dc888d00d6) (w 0x1be402a80570122 0x13e438b89450a2e 0x339a02bc01103ea 0x42c10b823b02b6))) (q (q (w 0x117c2f6863100a2 0x7d42a584f90e2e 0x224a02cc5170df2 0x237c02c80970b72) (w 0x4402b88030256 0x196172851280af 0x394182821707cd 0x19402a827104e6)) (q (w 0x117c028810b00cb 0x145c32c846d0e3a 0x22e427c8717128a 0xeba028c5f111a2) (w 0x23640288067812e 0x146008805711ae 0x7c2ca805306e5 0x7e318869b0c82)))) (q (q (q (w 0x7c07283830575 0x28742eb8055055e 0x1f444e181f503e2 0x1f1c4fb87cf0f92) (w 0x1be402887b10f86 0x13e438b89450a2e 0xf7c06840518022 0x15ca029c73708ae)) (q (w 0x13c02981f70042 0x14544be845f033e 0x11b438e83cf0e56 0x210463e883b01de) (w 0x1edc06688430e66 0x1443eb88351072 0x4401e84f90e2e 0x162010c045001a))) (q (q (w 0x196405080230a46 0x39400f40238a2e 0xbb406782cd0422 0xe6c096851b05d6) (w 0x1f942918d530ae6 0x16e44468895110e 0x8c04880970116 0x145c37c861303ea)) (q (w 0x7e00884f9128a 0x117c08284950efd 0x4400f8067003e 0x85c119801c803f) (w 0x2ea00ec5ed0c62 0x15fc2c885cd0862 0x28e43de829507fe 0xe6c2fb801d0b72)))))) (q (q (q (q (q (w 0x270c6a98a1d0abe 0x1f0c3e387c90fa2 0x1c1438b801f0f62 0xf428b84f90df2) (w 0x8430980450022 0x15c45b0401f801a 0x34010801f01b2 0x1ca006c0770016)) (q (w 0x36464d401f8736 0x16fc18a40219b3e 0x16d428a897d033e 0x1f2c008800d0276) (w 0x1843e040238b6a 0x2dac00b8734807b 0x123c45640178076 0x1dfc00b801b020e))) (q (q (w 0x2abc127888b0eb2 0x1f428d810501fa 0x4428a897d033e 0x7c2a540178276) (w 0x1be43fd8075143a 0x93c2dc81f50a2e 0x25f40cf808b0a36 0x8c00b813b0a2a)) (q (w 0x15ca00dc011001a 0x22343f28d53003e 0x1be400b81f50036 0x22c28d824f0a2e) (w 0x8c28a897d033e 0x5e008800d0276 0x7c42eb82af01c9 0x17dc318801d0be2)))) (q (q (q (w 0x15cc1cd84f90e2e 0x145c37c8d5303ea 0x7600b8b768037 0xf40248ae50f15) (w 0x1ec400d8a2f07fa 0x7d42b983830f86 0x270c00e87bd0022 0x1f1c01187c90fa2)) (q (w 0x20ba00bc045002e 0x5c3db824f0e12 0x36008800d0276 0x1dc23240178b7a) (w 0x347a00ec0b501ea 0x4ec2d8801d0092 0x5c28a897d033e 0x76008800d008a))) (q (q (w 0x28e404b80770041 0x19200ec011003a 0x230446d88e50b32 0x11b438e86a511ce) (w 0x42c08484f30d26 0x74188801108be 0x16dc0088017008a 0x342db87cb001a)) (q (w 0x9403c800d0b86 0x744093400d8016 0xb1c0f28032802f 0x81a00ec0b3024e) (w 0x2d2c536401f8246 0x3408f80168043 0x26c5c580b28047 0x17c09340338022))))) (q (q (q (q (w 0x3d451980168077 0x9a200bc025001a 0xf4a01ec025053a 0x5a027cb2313aa) (w 0x22c200bc00d01f2 0x12404e80450182 0x742da800d002e 0x1400180250022)) (q (w 0x16d400c4003802e 0x114404811301d2 0x3dc49d81dd03b6 0x3400180bd0132) (w 0x1142da804e800b 0x134001808d0156 0x402002c00d000a 0x1144ea84fd120a))) (q (q (w 0x4ec28a86dd000a 0x34001808d0156 0x74a002c5bf0007 0x26c01980b30042) (w 0x3fc00bc4290022 0xc0248005126a 0x16e40014005801a 0x18842384005800a)) (q (w 0x2ac04c80f70033 0x23400f808d017a 0xe001800d000a 0xa002c03b0039) (w 0x3e401140038016 0x6a40d5802b004a 0x474002401d801a 0x6a40d580250022)))) (q (q (q (w 0x253a002c01d001a 0x2f404c870f01d2 0x7e2468002803b 0x24ec0ee803d1a95) (w 0x7c00280bd0132 0x34026800d01b2 0xc8c2da83d08043 0x264008893b03ba)) (q (w 0x340128005017a 0x1c8200fc021003e 0x34002801f011a 0x7c390801c803f) (w 0x34002808d008a 0x742478002803b 0x3408980048007 0x762dc8002800b))) (q (q (w 0x3400e84550009 0x180400840038006 0x37c2964005820a 0xda006c4990d1e) (w 0xc200ec0bf018a 0x1264086812304ee 0x7e046836f01f2 0x23423584050d1d)) (q (w 0xc2da80288043 0x1804021888a8047 0xae008800309e6 0x144474031820a) (w 0x162db87830b6e 0x20f2019c48d1065 0x942db86a7000a 0x3405182da800b)))))))) (q (q (q (q (q (w 0x41402d400d804a 0x114012800d0c02 0x44002871b0006 0x1dd2006c48d0046) (w 0x16002800d0062 0x942a8802501d5 0x14417876f0066 0x43a002c003004a)) (q (w 0xa2002c005091a 0x73a006c0030b6e 0x32c3bd87790ac2 0xac32c81050142) (w 0x9438d80030a2e 0xaa019c011012e 0x20ca015c0330876 0x2fc00e883101d6))) (q (q (w 0x114001802b0ede 0x94002800d0046 0x1dd4018882e803b 0x76012800d003a) (w 0x1f3c0fa83070029 0x743b387b70f8e 0x8c002800d0e36 0x1601280030022)) (q (w 0x10c46940158b86 0x13cc0018011020a 0x1400a85b90f06 0x1c2400285b90f96) (w 0x32a002c005004a 0xa200ac0450006 0xa6001801d8b72 0x27541a18001009d)))) (q (q (q (w 0x16d42df846d0dca 0xc024801f008a 0x5c0104001800a 0x11c200bc003011a) (w 0x124022801713aa 0x34a00fc001000a 0x18a42b580fd0542 0x404255813b088a)) (q (w 0x9400f8885112e 0x5c4ea80110126 0x4006871b008a 0x7400180050092) (w 0x5403140018006 0x1c6c001801100e2 0x5e00180b6802b 0x4a400b84550071))) (q (q (w 0x3e40068023002a 0x14000848d0006 0x2fc17b88308003 0x20cc00180490f26) (w 0x20f2006c001004a 0xc00080bf00c6 0x39a006c025001a 0x3e400683f708aa)) (q (w 0x2c0028001004a 0x1d52002c4950003 0x31c2006c00b08e2 0x45b580d900ee) (w 0xc02280050196 0x12fc1d8804a802b 0x2d4c0ea82fb01e6 0x4005836f0196))))) (q (q (q (q (w 0x28e42de80b5008a 0x16dc00a8b230022 0x32a00ac0050006 0xc00a871b000a) (w 0x452002c0450046 0x45b5807701b2 0x13a00ac049000a 0x27241274017808a)) (q (w 0xb200ec7c1110a 0x275400e800d01c2 0x1400880150092 0x24d2002c00b008a) (w 0x360028001011a 0x24d402e84950071 0x30cc0718003126e 0x5600280450002))) (q (q (w 0x540068049002d 0x1c017400d8016 0x24d449b8099022e 0x36404080030022) (w 0x1400680150002 0x6000848f0052 0xd9400040038012 0x1e1b08000800b)) (q (w 0x2004c00f0001 0xd8c000400d8026 0x463ef8000801f 0x11a009c86b0001) (w 0x180200ac0030012 0x14430800b0a22 0x43dd8001000e 0x1c4b28014800f)))) (q (q (q (w 0x2c0208018800f 0x145436889391552 0x1c0928865076e 0x218400a85b510e6) (w 0x34001800910ce 0x5e00780050002 0x30c064814502b5 0x218400580410f32)) (q (w 0x219c003812510ca 0x1400080130022 0xbd40478095001e 0xc0048861002e) (w 0x1c32005c001001a 0x158c00d857f07aa 0x1a9461e852300aa 0x1c0c27c86f709e6))) (q (q (w 0x2c01f85750a0a 0x21941db84070706 0x218428a86d1024a 0x21c4318823303ea) (w 0x21cc00386910b6e 0x4c00880150b6a 0xc00680090002 0x147a008c00f000a)) (q (w 0x10640058011004e 0x1c09288650aea 0x21cc43085150da2 0x1400080150b6a) (w 0x11801e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,194),(1,135),(2,211),(3,1687710),(4,139),(5,15034073135),(6,147),(7,203),(8,13824811022),(10,240),(26,1302574),(146,120410617757855),(378,62265066808017147323080719),(650,428),(878,3514715),(1342,1695939),(1382,1558330689396105290),(1664,132506252443793)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577435 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (w 0x34040d584bf1599 0x2c008807d05ea 0x21941db85150dba 0x21cc4308007024a) (w 0xc00480150b6a 0x3c0028001001a 0x453e8007006a 0x0)) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  intro h31 h55 h56 h59 h61 h80 h94 h95 h96 h107 h108 h111 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577435 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4012,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z952,(R Z1979 u55 55),Z2992⟩,⟨⟨Z306,Z4102,Z306,Z306⟩,Z1182,(R u108 (R u107 Z2205 107) 108),Z3489⟩,⟨Z515,Z1398,Z2381,Z3800⟩,⟨Z669,Z1752,(R (R Z2722 u55 55) u61 61),Z3935⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4030 u56 56),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1000 82),Z2039,(R u108 Z3117 108)⟩,⟨⟨Z335,(R Z4129 u56 56),Z335,Z335⟩,Z1235,(R u108 Z2268 108),Z3577⟩,⟨Z555,(R u96 Z1439 96),Z2488,Z3860⟩,⟨(R Z749 u31 31),(R u34 Z1815 34),Z2788,Z3953⟩⟩,⟨⟨⟨Z175,Z4048,Z175,Z175⟩,Z1051,Z2061,(R u63 Z3267 63)⟩,⟨⟨(R Z403 u80 80),(R Z4145 u56 56),(R Z403 u80 80),(R Z403 u80 80)⟩,Z1280,Z2330,Z3639⟩,⟨Z621,(R u96 (R u94 Z1530 94) 96),(R u98 (R u82 Z2586 82) 98),Z3895⟩,⟨Z792,Z1882,(R u127 (R u119 Z2847 119) 127),Z3972⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4080,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u94 (R u82 Z1119 82) 94),Z2115,Z3372⟩,⟨⟨(R u65 Z449 65),Z4161,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u94 (R u82 Z1332 82) 94),Z2362,Z3745⟩,⟨Z648,(R u98 (R u65 Z1689 65) 98),Z2655,Z3916⟩,⟨(R u82 Z907 82),(R u34 Z1924 34),Z2958,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4016,(R u65 Z27 65),(R u65 Z27 65)⟩,Z965,(R u119 Z1987 119),Z3003⟩,⟨⟨Z310,Z4107,Z310,Z310⟩,(R u96 Z1210 96),(R u108 (R u107 Z2253 107) 108),Z3524⟩,⟨Z524,(R Z1415 u32 32),(R u63 Z2396 63),Z3813⟩,⟨(R Z695 u30 30),(R u107 Z1777 107),(R u119 Z2738 119),Z3939⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4034,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1010 82),Z2045,(R Z3198 u61 61)⟩,⟨⟨Z344,Z4133,Z344,Z344⟩,Z1245,Z2283,Z3589⟩,⟨Z559,(R (R (R Z1469 u30 30) u31 31) u61 61),Z2513,Z3868⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u98 Z1838 98),Z2795,(R Z3957 u56 56)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4053,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1069,Z2074,Z3319⟩,⟨⟨(R u1 Z411 1),Z4149,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1286,Z2339,Z3665⟩,⟨Z628,(R u96 (R u94 Z1539 94) 96),(R (R Z2615 u55 55) u59 59),Z3900⟩,⟨(R u18 (R u1 Z836 1) 18),Z1893,(R u119 Z2855 119),Z3976⟩⟩,⟨⟨⟨Z249,Z4088,Z249,Z249⟩,Z1132,(R u34 Z2135 34),Z3434⟩,⟨⟨Z459,Z4165,Z459,Z459⟩,(R (R Z1364 u31 31) u59 59),Z2367,Z3760⟩,⟨Z654,(R u34 (R Z1729 u2 2) 34),Z2678,Z3920⟩,⟨(R u82 Z914 82),(R u98 Z1938 98),(R Z2962 u123 123),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4021,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z972 18),Z1997,Z3017⟩,⟨⟨Z317,Z4111,Z317,Z317⟩,(R u96 Z1222 96),(R u108 (R u107 Z2257 107) 108),Z3542⟩,⟨Z543,(R u96 Z1425 96),Z2450,Z3830⟩,⟨(R u94 Z716 94),(R u107 Z1790 107),Z2753,Z3943⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4040,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1025,Z2053,Z3220⟩,⟨⟨Z352,(R Z4137 u56 56),Z352,Z352⟩,Z1260,(R Z2302 u61 61),Z3595⟩,⟨(R Z590 u44 44),(R u94 Z1478 94),Z2539,Z3879⟩,⟨Z778,Z1852,Z2804,Z3961⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4058,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1076,(R u107 Z2091 107),Z3327⟩,⟨⟨(R u1 Z424 1),Z4153,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1303 18),Z2344,Z3686⟩,⟨Z633,(R u94 Z1551 94),(R u119 Z2627 119),Z3906⟩,⟨(R u82 (R u65 Z862 65) 82),Z1904,Z2920,Z3980⟩⟩,⟨⟨⟨Z276,Z4092,Z276,Z276⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2152 98),Z3458⟩,⟨(R Z484 u2 2),Z1381,Z2371,Z3765⟩,⟨Z659,(R u98 Z1735 98),Z2691,Z3924⟩,⟨Z926,(R u98 Z1948 98),Z2966,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4026,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z985 18),Z2011,(R (R Z3094 u44 44) u59 59)⟩,⟨⟨Z328,Z4125,Z328,Z328⟩,(R u96 Z1226 96),(R u108 Z2262 108),Z3566⟩,⟨(R u107 Z548 107),(R u96 Z1432 96),Z2459,Z3848⟩,⟨Z725,(R u34 Z1800 34),(R Z2779 u56 56),Z3948⟩⟩,⟨⟨⟨Z159,Z4044,Z159,Z159⟩,Z1038,Z2057,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z389,Z4141,Z389,Z389⟩,Z1268,(R (R Z2325 u111 111) u125 125),Z3632⟩,⟨(R Z612 u80 80),(R (R Z1499 u95 95) u125 125),(R u34 (R u18 Z2560 18) 34),Z3883⟩,⟨Z784,Z1868,(R u127 (R u119 Z2840 119) 127),Z3965⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4062,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1095 18),(R u107 Z2102 107),Z3335⟩,⟨⟨(R u65 Z440 65),Z4157,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1323 82),Z2357,Z3733⟩,⟨Z643,(R u34 (R u1 Z1663 1) 34),Z2636,Z3912⟩,⟨(R u82 Z901 82),(R u34 Z1911 34),(R (R Z2935 u59 59) u61 61),Z3984⟩⟩,⟨⟨⟨Z288,Z4097,Z288,Z288⟩,(R u119 Z1165 119),(R u98 Z2160 98),Z3464⟩,⟨(R Z510 u66 66),(R (R Z1392 u95 95) u123 123),Z2377,Z3789⟩,⟨Z665,(R u98 Z1740 98),Z2699,Z3931⟩,⟨Z937,Z1959,Z2977,Z4008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4013,(R u65 Z24 65),(R u65 Z24 65)⟩,Z960,(R Z1982 u55 55),Z2995⟩,⟨⟨Z307,Z4104,Z307,Z307⟩,Z1185,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3495⟩,⟨Z517,Z1402,(R u63 Z2385 63),Z3803⟩,⟨Z671,Z1765,(R (R Z2724 u55 55) u61 61),(R Z3936 u56 56)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4031,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1007 82),Z2041,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z340,Z4130,Z340,Z340⟩,Z1236,(R u108 Z2269 108),Z3578⟩,⟨(R u107 Z556 107),Z1444,Z2499,Z3861⟩,⟨(R Z750 u31 31),(R u108 (R u98 Z1827 98) 108),Z2789,Z3954⟩⟩,⟨⟨⟨Z184,Z4049,Z184,Z184⟩,Z1058,Z2062,(R u63 Z3270 63)⟩,⟨⟨(R Z404 u80 80),(R Z4146 u56 56),(R Z404 u80 80),(R Z404 u80 80)⟩,Z1282,Z2331,Z3641⟩,⟨Z622,(R u94 Z1535 94),(R u98 (R u82 Z2587 82) 98),Z3896⟩,⟨Z795,Z1886,(R u127 (R u119 Z2849 119) 127),Z3973⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4083,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u94 (R u82 Z1120 82) 94),Z2117,Z3375⟩,⟨⟨(R u65 Z450 65),(R Z4162 u56 56),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1341,Z2363,Z3756⟩,⟨Z651,(R u98 (R u65 Z1692 65) 98),Z2656,Z3917⟩,⟨(R u82 Z909 82),(R u98 Z1932 98),(R (R Z2959 u123 123) u125 125),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4017,(R u65 Z28 65),(R u65 Z28 65)⟩,Z966,Z1991,Z3004⟩,⟨⟨Z314,Z4108,Z314,Z314⟩,(R u96 Z1213 96),(R u108 (R u107 Z2254 107) 108),Z3538⟩,⟨Z529,(R u96 Z1421 96),(R u63 Z2398 63),Z3816⟩,⟨(R u94 Z703 94),(R u107 Z1780 107),(R u119 Z2739 119),Z3940⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4036,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1011 82),Z2046,(R (R Z3199 u30 30) u61 61)⟩,⟨⟨Z346,Z4134,Z346,Z346⟩,Z1247,(R Z2297 u61 61),Z3591⟩,⟨Z565,(R (R (R Z1470 u30 30) u31 31) u61 61),Z2525,Z3873⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u108 (R u98 Z1839 98) 108),Z2799,Z3958⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4055,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1070,Z2083,Z3321⟩,⟨⟨(R u1 Z420 1),Z4150,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1288,Z2341,Z3670⟩,⟨Z630,(R u96 (R u94 Z1540 94) 96),(R (R Z2616 u55 55) u59 59),Z3901⟩,⟨(R u18 (R u1 Z838 1) 18),Z1898,(R u119 Z2891 119),(R Z3977 u56 56)⟩⟩,⟨⟨⟨Z261,Z4089,Z261,Z261⟩,Z1141,(R u108 (R u98 Z2145 98) 108),Z3437⟩,⟨⟨Z460,Z4166,Z460,Z460⟩,(R (R Z1366 u31 31) u59 59),Z2368,Z3762⟩,⟨Z656,(R u98 Z1730 98),Z2681,Z3921⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1942 98),(R Z2963 u125 125),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4022,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z974 18),(R u119 Z2000 119),Z3071⟩,⟨⟨Z318,Z4112,Z318,Z318⟩,(R u96 Z1223 96),(R u108 (R u107 Z2258 107) 108),Z3543⟩,⟨Z544,(R u96 Z1426 96),(R Z2456 u44 44),Z3833⟩,⟨(R u94 Z717 94),(R u107 Z1792 107),Z2761,Z3944⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4041,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1027,Z2054,(R u94 Z3221 94)⟩,⟨⟨Z353,Z4138,Z353,Z353⟩,Z1262,Z2309,Z3596⟩,⟨(R u108 Z595 108),(R u94 Z1479 94),Z2541,Z3880⟩,⟨Z779,Z1854,Z2805,Z3962⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4059,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1077 18),(R u107 Z2093 107),Z3328⟩,⟨⟨(R u1 Z426 1),(R Z4154 u56 56),(R u1 Z426 1),(R u1 Z426 1)⟩,(R Z1311 u30 30),Z2345,Z3697⟩,⟨Z634,(R u96 (R u94 Z1643 94) 96),Z2630,Z3908⟩,⟨(R u82 (R u65 Z864 65) 82),Z1905,Z2922,Z3981⟩⟩,⟨⟨⟨Z282,Z4094,Z282,Z282⟩,(R (R Z1155 u31 31) u55 55),(R u108 (R u98 Z2154 98) 108),Z3460⟩,⟨Z486,(R Z1388 u95 95),Z2374,Z3773⟩,⟨Z660,(R u98 Z1736 98),Z2692,Z3927⟩,⟨Z934,(R u98 Z1949 98),Z2968,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4027,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z997 82),Z2013,(R (R Z3096 u44 44) u59 59)⟩,⟨⟨Z330,Z4126,Z330,Z330⟩,Z1227,(R u108 Z2265 108),Z3572⟩,⟨Z550,(R u96 Z1433 96),(R Z2460 u44 44),Z3854⟩,⟨Z735,(R u34 Z1802 34),Z2781,Z3949⟩⟩,⟨⟨⟨Z172,Z4045,Z172,Z172⟩,Z1039,Z2058,(R u63 Z3235 63)⟩,⟨⟨(R Z400 u80 80),Z4142,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1273,(R (R Z2326 u111 111) u125 125),Z3633⟩,⟨Z618,(R u96 (R u94 Z1527 94) 96),(R u34 (R u18 Z2561 18) 34),Z3884⟩,⟨Z786,Z1874,(R u127 (R u119 Z2841 119) 127),Z3968⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4063,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u94 (R u82 Z1107 82) 94),(R u107 Z2103 107),Z3337⟩,⟨⟨(R u65 Z443 65),(R Z4158 u56 56),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u94 (R u82 Z1325 82) 94),Z2358,Z3735⟩,⟨Z645,(R u34 (R u1 Z1666 1) 34),(R u119 Z2639 119),Z3913⟩,⟨(R u82 Z902 82),(R u34 Z1916 34),(R (R Z2938 u59 59) u61 61),Z3985⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4098,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u119 Z1171 119),(R u98 Z2161 98),Z3465⟩,⟨(R Z511 u66 66),(R (R Z1393 u95 95) u123 123),Z2378,Z3793⟩,⟨Z666,(R u98 Z1742 98),Z2700,Z3932⟩,⟨Z940,Z1962,Z2978,(R Z4009 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4014,(R u65 Z25 65),(R u65 Z25 65)⟩,Z961,(R Z1983 u55 55),Z2997⟩,⟨⟨Z308,Z4105,Z308,Z308⟩,Z1188,(R u108 (R u107 Z2250 107) 108),Z3496⟩,⟨Z518,Z1403,(R u63 Z2390 63),Z3806⟩,⟨Z678,(R Z1768 u43 43),(R (R Z2726 u55 55) u61 61),Z3937⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4032,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1008 82),Z2042,Z3177⟩,⟨⟨Z341,Z4131,Z341,Z341⟩,Z1239,(R u108 Z2275 108),Z3579⟩,⟨(R u107 Z557 107),Z1447,Z2511,Z3863⟩,⟨Z761,(R u98 Z1829 98),Z2793,Z3955⟩⟩,⟨⟨⟨Z185,Z4051,Z185,Z185⟩,Z1063,Z2064,Z3317⟩,⟨⟨(R Z405 u80 80),Z4147,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1283,Z2332,Z3644⟩,⟨Z625,(R u94 Z1536 94),Z2594,Z3897⟩,⟨Z830,Z1887,(R u127 (R u119 Z2850 119) 127),Z3974⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4084,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1121 82),(R u34 Z2122 34),Z3412⟩,⟨⟨(R u65 Z452 65),(R Z4163 u56 56),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1349,Z2364,Z3758⟩,⟨Z652,(R u98 (R u65 Z1694 65) 98),(R Z2670 u56 56),Z3918⟩,⟨(R u82 Z910 82),(R u98 Z1936 98),(R (R Z2960 u123 123) u125 125),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4018,(R u65 Z29 65),(R u65 Z29 65)⟩,Z967,(R u119 Z1994 119),Z3015⟩,⟨⟨Z315,Z4109,Z315,Z315⟩,(R u96 Z1216 96),(R u108 (R u107 Z2255 107) 108),Z3539⟩,⟨Z539,Z1423,(R u63 Z2402 63),Z3817⟩,⟨(R u94 Z707 94),(R u107 Z1781 107),(R u119 Z2742 119),Z3941⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4037,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1012 82),Z2051,(R (R Z3200 u30 30) u61 61)⟩,⟨⟨Z348,Z4135,Z348,Z348⟩,Z1248,(R Z2299 u61 61),Z3593⟩,⟨Z571,(R (R (R Z1471 u30 30) u31 31) u61 61),Z2537,Z3874⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u108 (R u98 Z1840 98) 108),Z2801,Z3959⟩⟩,⟨⟨⟨Z194,Z4056,Z194,Z194⟩,Z1072,(R Z2086 u43 43),Z3323⟩,⟨⟨(R u1 Z421 1),Z4151,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1290 18),Z2342,Z3680⟩,⟨Z631,(R u96 (R u94 Z1541 94) 96),(R (R Z2620 u55 55) u59 59),Z3902⟩,⟨(R u18 (R u1 Z840 1) 18),Z1901,(R Z2911 u128 128),Z3978⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4090,(R Z270 u2 2),(R Z270 u2 2)⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2148 98),Z3445⟩,⟨⟨Z471,Z4167,Z471,Z471⟩,(R (R Z1367 u31 31) u59 59),Z2369,Z3763⟩,⟨Z657,(R u98 Z1731 98),Z2682,Z3922⟩,⟨Z917,(R u98 Z1943 98),(R (R Z2964 u123 123) u125 125),Z3999⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4024,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z981 18),(R u119 Z2003 119),(R (R Z3092 u44 44) u59 59)⟩,⟨⟨Z319,Z4113,Z319,Z319⟩,Z1224,(R u108 (R u107 Z2259 107) 108),Z3545⟩,⟨(R u107 Z545 107),(R u96 Z1427 96),(R Z2457 u44 44),Z3835⟩,⟨(R Z719 u80 80),Z1795,Z2762,Z3945⟩⟩,⟨⟨⟨Z139,Z4042,Z139,Z139⟩,Z1032,Z2055,(R u94 Z3222 94)⟩,⟨⟨Z383,Z4139,Z383,Z383⟩,Z1265,(R (R Z2323 u111 111) u125 125),Z3613⟩,⟨(R u108 Z600 108),(R u94 Z1481 94),(R u34 (R u18 Z2551 18) 34),Z3881⟩,⟨Z781,Z1855,(R u127 (R u119 Z2834 119) 127),Z3963⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4060,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1083 18),(R u107 Z2094 107),Z3331⟩,⟨⟨(R u65 Z434 65),Z4155,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1316 82),Z2354,Z3703⟩,⟨Z637,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R u119 Z2632 119),Z3909⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1906 34),(R (R Z2933 u59 59) u61 61),Z3982⟩⟩,⟨⟨⟨Z283,(R Z4095 u56 56),Z283,Z283⟩,(R u119 Z1159 119),(R u108 (R u98 Z2157 98) 108),Z3462⟩,⟨Z497,(R (R Z1389 u95 95) u123 123),Z2375,Z3774⟩,⟨Z663,(R u98 Z1737 98),Z2696,Z3928⟩,⟨Z935,Z1955,Z2969,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4028,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z998 82),Z2016,(R u108 Z3111 108)⟩,⟨⟨Z331,Z4127,Z331,Z331⟩,(R u96 Z1228 96),(R u108 Z2266 108),Z3574⟩,⟨(R u107 Z551 107),(R u96 Z1437 96),(R u108 Z2472 108),Z3858⟩,⟨(R Z747 u31 31),(R u34 Z1811 34),Z2782,Z3951⟩⟩,⟨⟨⟨Z173,(R Z4046 u56 56),Z173,Z173⟩,Z1043,Z2059,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R Z401 u80 80),Z4143,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1274,(R (R Z2328 u111 111) u125 125),Z3635⟩,⟨Z619,(R u96 (R u94 Z1528 94) 96),(R u98 (R u82 Z2577 82) 98),Z3885⟩,⟨Z788,Z1877,(R u127 (R u119 Z2843 119) 127),Z3969⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4064,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u94 (R u82 Z1113 82) 94),(R u107 Z2106 107),Z3339⟩,⟨⟨(R u65 Z446 65),Z4159,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1329 82),Z2359,Z3739⟩,⟨Z646,(R u34 (R u1 Z1668 1) 34),(R Z2644 u123 123),(R Z3914 u56 56)⟩,⟨(R u82 Z903 82),(R u34 Z1917 34),Z2947,Z3986⟩⟩,⟨⟨⟨Z300,Z4099,Z300,Z300⟩,(R u119 Z1174 119),(R u108 (R u107 Z2198 107) 108),Z3467⟩,⟨Z512,Z1394,Z2379,Z3794⟩,⟨Z667,(R u98 (R Z1745 u66 66) 98),Z2710,Z3933⟩,⟨Z948,Z1965,Z2990,(R Z4010 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4015,(R u65 Z26 65),(R u65 Z26 65)⟩,Z963,(R Z1984 u55 55),Z2998⟩,⟨⟨Z309,Z4106,Z309,Z309⟩,(R (R Z1208 u32 32) u56 56),(R u108 (R u107 Z2252 107) 108),Z3500⟩,⟨Z520,Z1404,(R u63 Z2392 63),Z3810⟩,⟨(R Z694 u30 30),(R Z1770 u43 43),Z2736,Z3938⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4033,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1009 82),Z2044,Z3194⟩,⟨⟨Z343,Z4132,Z343,Z343⟩,Z1242,Z2276,Z3582⟩,⟨(R u107 Z558 107),Z1464,Z2512,Z3866⟩,⟨(R (R Z771 u80 80) u95 95),(R u108 (R u98 Z1836 98) 108),Z2794,Z3956⟩⟩,⟨⟨⟨Z186,Z4052,Z186,Z186⟩,Z1064,Z2070,Z3318⟩,⟨⟨Z406,Z4148,Z406,Z406⟩,Z1285,Z2333,Z3661⟩,⟨Z626,(R u96 (R u94 Z1538 94) 96),Z2597,Z3899⟩,⟨(R u18 (R u1 Z833 1) 18),Z1892,(R u127 (R u119 Z2852 119) 127),Z3975⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4086,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1129,(R u34 Z2125 34),Z3432⟩,⟨⟨Z455,(R Z4164 u56 56),Z455,Z455⟩,(R (R Z1363 u31 31) u59 59),Z2365,Z3759⟩,⟨Z653,(R u98 (R u65 Z1695 65) 98),(R Z2673 u56 56),Z3919⟩,⟨(R u82 Z912 82),(R u98 Z1937 98),(R (R Z2961 u123 123) u125 125),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4020,(R u65 Z30 65),(R u65 Z30 65)⟩,Z970,(R u119 Z1996 119),Z3016⟩,⟨⟨Z316,(R Z4110 u56 56),Z316,Z316⟩,(R u96 Z1217 96),(R u108 (R u107 Z2256 107) 108),Z3540⟩,⟨(R u107 Z542 107),Z1424,Z2435,Z3823⟩,⟨(R u94 Z714 94),(R u107 Z1789 107),(R Z2751 u125 125),Z3942⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4038,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1023,Z2052,(R (R Z3201 u30 30) u61 61)⟩,⟨⟨Z349,Z4136,Z349,Z349⟩,Z1251,(R Z2300 u61 61),Z3594⟩,⟨(R Z588 u44 44),(R (R Z1473 u31 31) u61 61),Z2538,Z3875⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1841 98),Z2802,Z3960⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4057,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1074,(R Z2088 u43 43),Z3325⟩,⟨⟨(R u1 Z423 1),Z4152,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1297 18),Z2343,Z3684⟩,⟨Z632,(R u96 (R u94 Z1542 94) 96),(R u119 Z2621 119),Z3905⟩,⟨(R u82 (R u65 Z859 65) 82),Z1903,Z2912,Z3979⟩⟩,⟨⟨⟨Z275,Z4091,Z275,Z275⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z2151 98),Z3456⟩,⟨Z472,Z1370,Z2370,Z3764⟩,⟨Z658,(R u98 Z1732 98),Z2690,Z3923⟩,⟨Z922,(R u98 Z1944 98),Z2965,Z4000⟩⟩⟩,⟨⟨⟨⟨Z88,Z4025,Z88,Z88⟩,(R u18 Z983 18),(R Z2006 u111 111),(R Z3093 u59 59)⟩,⟨⟨Z320,Z4124,Z320,Z320⟩,(R u96 Z1225 96),(R u108 Z2261 108),Z3560⟩,⟨(R u107 Z547 107),Z1429,(R Z2458 u44 44),Z3837⟩,⟨Z724,Z1799,(R Z2776 u56 56),Z3947⟩⟩,⟨⟨⟨Z146,Z4043,Z146,Z146⟩,Z1037,Z2056,(R u94 Z3223 94)⟩,⟨⟨Z385,Z4140,Z385,Z385⟩,Z1267,(R Z2324 u111 111),Z3620⟩,⟨(R u108 Z611 108),Z1490,(R u34 (R u18 Z2557 18) 34),Z3882⟩,⟨Z782,Z1866,(R u127 (R u119 Z2837 119) 127),Z3964⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4061 u56 56),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1089 18),Z2096,Z3333⟩,⟨⟨(R u65 Z437 65),Z4156,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u94 (R u82 Z1319 82) 94),Z2356,Z3706⟩,⟨Z638,Z1659,(R u119 Z2633 119),Z3911⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1910 34),(R (R Z2934 u59 59) u61 61),Z3983⟩⟩,⟨⟨⟨Z287,(R Z4096 u56 56),Z287,Z287⟩,(R u119 Z1162 119),(R u108 (R u98 Z2158 98) 108),Z3463⟩,⟨(R Z509 u66 66),(R (R Z1390 u95 95) u123 123),Z2376,Z3787⟩,⟨Z664,(R u98 Z1739 98),Z2697,Z3930⟩,⟨Z936,Z1958,Z2972,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4029,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z999 82),Z2020,(R u108 Z3113 108)⟩,⟨⟨Z334,Z4128,Z334,Z334⟩,Z1231,(R u108 Z2267 108),Z3575⟩,⟨(R u107 Z554 107),(R u96 Z1438 96),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3859⟩,⟨(R Z748 u31 31),(R u34 Z1812 34),Z2787,Z3952⟩⟩,⟨⟨⟨Z174,Z4047,Z174,Z174⟩,Z1048,Z2060,(R u63 Z3265 63)⟩,⟨⟨Z402,Z4144,Z402,Z402⟩,Z1277,Z2329,Z3637⟩,⟨Z620,(R u96 (R u94 Z1529 94) 96),(R u98 (R u82 Z2583 82) 98),Z3886⟩,⟨Z790,Z1880,(R u127 (R u119 Z2846 119) 127),Z3971⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4079,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1114 82),Z2109,Z3341⟩,⟨⟨(R u65 Z447 65),Z4160,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u94 (R u82 Z1331 82) 94),Z2361,Z3741⟩,⟨Z647,(R u34 (R u1 Z1669 1) 34),Z2647,Z3915⟩,⟨(R u82 Z906 82),(R u34 Z1922 34),Z2948,Z3990⟩⟩,⟨⟨⟨Z303,Z4100,Z303,Z303⟩,(R Z1176 u95 95),(R u108 (R u107 Z2200 107) 108),Z3488⟩,⟨Z513,Z1397,Z2380,Z3799⟩,⟨Z668,Z1746,(R (R Z2721 u55 55) u61 61),Z3934⟩,⟨Z951,Z1971,Z2991,Z4011⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
